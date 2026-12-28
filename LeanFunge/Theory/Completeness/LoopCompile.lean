/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Completeness.LoopProgram
public import LeanFunge.Theory.Completeness.TwoCounter
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Compiling Loop Programs to Two Counters

Loop programs use many registers; a two-counter machine has two counters. The
registers `s 0, s 1, …` are kept in the first counter as the single number
`2 ^ s 0 * 3 ^ s 1 * 5 ^ s 2 * …`, and the second counter is scratch space.
Incrementing a register multiplies by its prime. Testing and decrementing one
divides by its prime, or restores the number if it does not divide.

## Main definitions

* `CMInstr.Reaches`: One machine state leads to another.
* `CMInstr.ReachesPos`: The same, with at least one step.
* `Placed`: A block of code sits at a given position of a program.
* `transferCode`: Move one counter into the other, multiplied by a constant.
* `mulCode`: Multiply the first counter by a constant.
* `divCode`: Divide the first counter by a constant, or jump if it does not
  divide.
* `regPrime`: The prime that stands for a register.
* `encodeStore`: The number that stands for the registers.
* `cm`: A machine state, by its program counter and counters.
* `loopSize`: The length of the compiled code.
* `loopCode`: The compiler.

## Theorems

* `run_add`: Runs compose.
* `refl`: A state leads to itself.
* `trans`: Leading to is transitive.
* `head`: A single step followed by more.
* `reaches`: Forgetting that there was a step.
* `snoc`: Any run followed by a single step.
* `placed_append`: Placing two blocks one after the other.
* `placed_get`: Reading an instruction of a placed block.
* `placed_self`: A block sits where it was put.
* `reaches_incs`: A row of increments.
* `transferCode_length`: The length of `transferCode`.
* `reaches_transfer`: Running `transferCode`.
* `mulCode_length`: The length of `mulCode`.
* `reaches_mul`: Running `mulCode`.
* `divCode_length`: The length of `divCode`.
* `reaches_decs`: A row of decrements.
* `reaches_div_round`: The rounds of a division.
* `placed_div`: The parts of a placed `divCode`.
* `reaches_div_exact`: Running `divCode` when the constant divides.
* `reaches_div_not`: Running `divCode` when it does not.
* `regPrime_prime`: Every `regPrime` is prime.
* `encodeStore_pos`: The encoding is positive.
* `encodeStore_update`: Splitting one register off the encoding.
* `encodeStore_inc`: Incrementing a register multiplies the encoding.
* `regPrime_dvd_encodeStore`: A prime divides the encoding exactly when its
  register is not zero.
* `loopCode_length`: The length of the compiled code.
* `reaches_loop_head`: One pass of a compiled loop.
* `reaches_loop_exit`: Leaving a compiled loop.
* `reaches_loopCode`: The compiled code does what the loop program does.
-/

@[expose] public section

namespace LeanFunge

namespace Completeness

open CMInstr Function

/-! ### Runs -/

/-- Runs compose. -/
theorem run_add (prog : CMProgram) (m n : ℕ) (s : CMState) :
    CMInstr.run prog (m + n) s = (CMInstr.run prog m s).bind (CMInstr.run prog n) := by
  induction n with
  | zero => exact (Option.bind_fun_some _).symm
  | succ n ih =>
      rw [← Nat.add_assoc, CMInstr.run_succ, ih, Option.bind_assoc]
      rfl

/-- `Reaches prog a b`: state `a` becomes state `b` after some number of steps. -/
def CMInstr.Reaches (prog : CMProgram) (a b : CMState) : Prop :=
  ∃ n, CMInstr.run prog n a = some b

/-- A state leads to itself. -/
theorem CMInstr.Reaches.refl (prog : CMProgram) (a : CMState) : Reaches prog a a :=
  ⟨0, rfl⟩

/-- Leading to is transitive. -/
theorem CMInstr.Reaches.trans {prog : CMProgram} {a b c : CMState} (hab : Reaches prog a b)
    (hbc : Reaches prog b c) : Reaches prog a c := by
  obtain ⟨m, hm⟩ := hab
  obtain ⟨n, hn⟩ := hbc
  exact ⟨m + n, by rw [run_add, hm, Option.bind_some, hn]⟩

/-- A single step followed by more. -/
theorem CMInstr.Reaches.head {prog : CMProgram} {a b c : CMState}
    (hab : CMInstr.step prog a = some b) (hbc : Reaches prog b c) : Reaches prog a c :=
  Reaches.trans ⟨1, hab⟩ hbc

/-- `ReachesPos prog a b`: as `Reaches`, with at least one step. -/
def CMInstr.ReachesPos (prog : CMProgram) (a b : CMState) : Prop :=
  ∃ n, CMInstr.run prog (n + 1) a = some b

/-- Forgetting that there was a step. -/
theorem CMInstr.ReachesPos.reaches {prog : CMProgram} {a b : CMState}
    (h : ReachesPos prog a b) : Reaches prog a b :=
  let ⟨n, hn⟩ := h
  ⟨n + 1, hn⟩

/-- Any run followed by a single step. -/
theorem CMInstr.Reaches.snoc {prog : CMProgram} {a b c : CMState} (hab : Reaches prog a b)
    (hbc : CMInstr.step prog b = some c) : ReachesPos prog a c := by
  obtain ⟨n, hn⟩ := hab
  exact ⟨n, by rw [CMInstr.run_succ, hn, Option.bind_some, hbc]⟩

/-! ### Placing code -/

/-- The block `l` sits at position `b` of the program. -/
def Placed (prog : CMProgram) : ℕ → CMProgram → Prop
  | _, [] => True
  | b, x :: l => instrAt prog b = x ∧ Placed prog (b + 1) l

/-- Placing two blocks one after the other. -/
theorem placed_append {prog : CMProgram} {l₁ l₂ : CMProgram} {b : ℕ} :
    Placed prog b (l₁ ++ l₂) ↔ Placed prog b l₁ ∧ Placed prog (b + l₁.length) l₂ := by
  induction l₁ generalizing b with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons x l ih =>
      rw [List.cons_append, List.length_cons, show b + (l.length + 1) = b + 1 + l.length by omega]
      exact (and_congr_right fun _ => ih).trans and_assoc.symm

/-- Reading an instruction of a placed block. -/
theorem placed_get {prog : CMProgram} {l : CMProgram} {b i : ℕ} {x : CMInstr}
    (h : Placed prog b l) (hx : l[i]? = some x) : instrAt prog (b + i) = x := by
  induction l generalizing b i with
  | nil => cases hx
  | cons y l ih =>
      cases i with
      | zero =>
          rw [List.getElem?_cons_zero, Option.some_inj] at hx
          exact h.1.trans hx
      | succ i =>
          rw [List.getElem?_cons_succ] at hx
          rw [show b + (i + 1) = b + 1 + i by omega]
          exact ih h.2 hx

/-- A block sits where it was put. -/
theorem placed_self (pre l post : CMProgram) : Placed (pre ++ l ++ post) pre.length l := by
  induction l generalizing pre with
  | nil => trivial
  | cons x l ih =>
      constructor
      · rw [instrAt, List.getD_eq_getElem?_getD, List.append_assoc,
          List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      · have h := ih (pre ++ [x])
        rw [List.length_append, List.append_assoc pre] at h
        exact h

/-! ### Moving a counter -/

/-- The machine state with the given counters. -/
abbrev cm (pc x y : ℕ) : CMState := ⟨pc, x, y⟩

/-- A row of increments. -/
theorem reaches_incs {prog : CMProgram} (k : ℕ) {b x y : ℕ} :
    (Placed prog b (List.replicate k (.inc 0)) →
      Reaches prog (cm b x y) (cm (b + k) (x + k) y)) ∧
    (Placed prog b (List.replicate k (.inc 1)) →
      Reaches prog (cm b x y) (cm (b + k) x (y + k))) := by
  induction k generalizing b x y with
  | zero => exact ⟨fun _ => .refl _ _, fun _ => .refl _ _⟩
  | succ k ih =>
      constructor
      · intro h
        have hr := (ih (b := b + 1) (x := x + 1) (y := y)).1 h.2
        rw [show b + 1 + k = b + (k + 1) by omega, show x + 1 + k = x + (k + 1) by omega] at hr
        exact .head (step_inc prog _ 0 h.1) hr
      · intro h
        have hr := (ih (b := b + 1) (x := x) (y := y + 1)).2 h.2
        rw [show b + 1 + k = b + (k + 1) by omega, show y + 1 + k = y + (k + 1) by omega] at hr
        exact .head (step_inc prog _ 1 h.1) hr

/-- Move counter `c` into counter `d`, multiplied by `p`. -/
def transferCode (c d : Fin 2) (p b : ℕ) : CMProgram :=
  .decz c (b + p + 2) :: (List.replicate p (.inc d) ++ [.jump b])

/-- Running `transferCode`, in either direction. -/
theorem reaches_transfer {prog : CMProgram} {p b : ℕ} (n x : ℕ) :
    (Placed prog b (transferCode 0 1 p b) →
      Reaches prog (cm b n x) (cm (b + p + 2) 0 (x + p * n))) ∧
    (Placed prog b (transferCode 1 0 p b) →
      Reaches prog (cm b x n) (cm (b + p + 2) (x + p * n) 0)) := by
  induction n generalizing x with
  | zero =>
      exact ⟨fun h => ⟨1, step_decz_zero prog _ 0 _ h.1 rfl⟩,
        fun h => ⟨1, step_decz_zero prog _ 1 _ h.1 rfl⟩⟩
  | succ n ih =>
      constructor
      · intro h
        obtain ⟨hincs, hjump⟩ := placed_append.mp h.2
        rw [List.length_replicate] at hjump
        have hr := (ih (x + p)).1 h
        rw [show x + p + p * n = x + p * (n + 1) by rw [Nat.mul_succ]; omega] at hr
        exact .head (step_decz_nonzero prog (cm b (n + 1) x) 0 _ h.1 (Nat.succ_ne_zero n))
          (((reaches_incs p).2 hincs).trans (.head (step_jump prog _ _ hjump.1) hr))
      · intro h
        obtain ⟨hincs, hjump⟩ := placed_append.mp h.2
        rw [List.length_replicate] at hjump
        have hr := (ih (x + p)).2 h
        rw [show x + p + p * n = x + p * (n + 1) by rw [Nat.mul_succ]; omega] at hr
        exact .head (step_decz_nonzero prog (cm b x (n + 1)) 1 _ h.1 (Nat.succ_ne_zero n))
          (((reaches_incs p).1 hincs).trans (.head (step_jump prog _ _ hjump.1) hr))

/-- The length of `transferCode`. -/
theorem transferCode_length (c d : Fin 2) (p b : ℕ) :
    (transferCode c d p b).length = p + 2 := by
  rw [transferCode, List.length_cons, List.length_append, List.length_replicate]
  rfl

/-- Multiply the first counter by `p`. -/
def mulCode (p b : ℕ) : CMProgram :=
  transferCode 0 1 p b ++ transferCode 1 0 1 (b + p + 2)

/-- The length of `mulCode`. -/
theorem mulCode_length (p b : ℕ) : (mulCode p b).length = p + 5 := by
  rw [mulCode, List.length_append, transferCode_length, transferCode_length]

/-- Running `mulCode`. -/
theorem reaches_mul {prog : CMProgram} {p b : ℕ} (h : Placed prog b (mulCode p b)) (n : ℕ) :
    Reaches prog (cm b n 0) (cm (b + p + 5) (n * p) 0) := by
  obtain ⟨h₁, h₂⟩ := placed_append.mp h
  rw [transferCode_length, ← Nat.add_assoc] at h₂
  have hr := ((reaches_transfer n 0).1 h₁).trans ((reaches_transfer _ 0).2 h₂)
  rw [show 0 + 1 * (0 + p * n) = n * p by rw [Nat.zero_add, Nat.zero_add, Nat.one_mul,
    Nat.mul_comm]] at hr
  exact hr

/-! ### Dividing -/

/-- Divide the first counter by `p` and carry on, or jump to `k` with the
    counter unchanged if `p` does not divide it. The first `p` instructions
    subtract; the `j`-th leaves for the place that adds the remainder `j` back. -/
def divCode (p b k : ℕ) : CMProgram :=
  ((List.range p).map fun j =>
      CMInstr.decz 0 (if j = 0 then b + 3 * p + 4 else b + p + 2 + (p - 1 - j))) ++
    ([.inc 1, .jump b] ++ (List.replicate (p - 1) (.inc 0) ++
      (transferCode 1 0 p (b + 2 * p + 1) ++ (.jump k :: transferCode 1 0 1 (b + 3 * p + 4)))))

/-- The length of `divCode`. -/
theorem divCode_length {p : ℕ} (hp : 0 < p) (b k : ℕ) :
    (divCode p b k).length = 3 * p + 7 := by
  simp only [divCode, List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil, List.length_replicate, transferCode_length]
  omega

/-- A row of decrements that never meets zero. -/
theorem reaches_decs {prog : CMProgram} {b p : ℕ} {t : ℕ → ℕ}
    (h : ∀ j < p, instrAt prog (b + j) = .decz 0 (t j)) (m x y : ℕ) (hm : m ≤ p) :
    Reaches prog (cm b (x + m) y) (cm (b + m) x y) := by
  induction m generalizing x with
  | zero => exact .refl _ _
  | succ m ih =>
      have hr := ih (x + 1) (by omega)
      rw [show x + 1 + m = x + (m + 1) by omega] at hr
      exact hr.trans ⟨1, step_decz_nonzero prog (cm (b + m) (x + 1) y) 0 _ (h m (by omega))
        (Nat.succ_ne_zero x)⟩

/-- The rounds of a division: the quotient collects in the second counter. -/
theorem reaches_div_round {prog : CMProgram} {b p : ℕ} {t : ℕ → ℕ}
    (h : ∀ j < p, instrAt prog (b + j) = .decz 0 (t j))
    (hinc : instrAt prog (b + p) = .inc 1) (hjump : instrAt prog (b + p + 1) = .jump b)
    (q j y : ℕ) (hj : j < p) :
    Reaches prog (cm b (p * q + j) y) (cm (t j) 0 (y + q)) := by
  induction q generalizing y with
  | zero =>
      have hr := reaches_decs h j 0 y (by omega)
      rw [Nat.zero_add] at hr
      rw [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      exact hr.trans ⟨1, step_decz_zero prog _ 0 _ (h j hj) rfl⟩
  | succ q ih =>
      have hr := reaches_decs h p (p * q + j) y le_rfl
      rw [show p * q + j + p = p * (q + 1) + j by rw [Nat.mul_succ]; omega] at hr
      have hr' := ih (y + 1)
      rw [show y + 1 + q = y + (q + 1) by omega] at hr'
      exact hr.trans (.head (step_inc prog _ 1 hinc) (.head (step_jump prog _ _ hjump) hr'))

/-- The parts of a placed `divCode`. -/
theorem placed_div {prog : CMProgram} {p b k : ℕ} (hp : 0 < p)
    (h : Placed prog b (divCode p b k)) :
    (∀ j < p, instrAt prog (b + j)
      = .decz 0 (if j = 0 then b + 3 * p + 4 else b + p + 2 + (p - 1 - j))) ∧
    instrAt prog (b + p) = .inc 1 ∧ instrAt prog (b + p + 1) = .jump b ∧
    Placed prog (b + p + 2) (List.replicate (p - 1) (.inc 0)) ∧
    Placed prog (b + 2 * p + 1) (transferCode 1 0 p (b + 2 * p + 1)) ∧
    instrAt prog (b + 3 * p + 3) = .jump k ∧
    Placed prog (b + 3 * p + 4) (transferCode 1 0 1 (b + 3 * p + 4)) := by
  obtain ⟨h₁, h₂⟩ := placed_append.mp h
  rw [List.length_map, List.length_range] at h₂
  obtain ⟨h₂, h₃⟩ := placed_append.mp h₂
  obtain ⟨h₃, h₄⟩ := placed_append.mp h₃
  obtain ⟨h₄, h₅⟩ := placed_append.mp h₄
  rw [List.length_replicate, List.length_cons, List.length_singleton,
    show b + p + (1 + 1) + (p - 1) = b + 2 * p + 1 by omega] at h₄ h₅
  rw [transferCode_length, show b + 2 * p + 1 + (p + 2) = b + 3 * p + 3 by omega] at h₅
  refine ⟨fun j hj => placed_get h₁ ?_, h₂.1, h₂.2.1, h₃, h₄, h₅.1, h₅.2⟩
  rw [List.getElem?_map, List.getElem?_range hj]
  rfl

/-- Running `divCode` when `p` divides the counter. -/
theorem reaches_div_exact {prog : CMProgram} {p b k : ℕ} (hp : 0 < p)
    (h : Placed prog b (divCode p b k)) (q : ℕ) :
    Reaches prog (cm b (q * p) 0) (cm (b + 3 * p + 7) q 0) := by
  obtain ⟨hdecs, hinc, hjump, -, -, -, hback⟩ := placed_div hp h
  have hr := (reaches_div_round hdecs hinc hjump q 0 0 hp).trans
    ((reaches_transfer _ 0).2 hback)
  rw [Nat.zero_add, Nat.zero_add, Nat.one_mul, Nat.add_zero, Nat.mul_comm] at hr
  exact hr

/-- Running `divCode` when `p` does not divide the counter. -/
theorem reaches_div_not {prog : CMProgram} {p b k : ℕ} (hp : 0 < p)
    (h : Placed prog b (divCode p b k)) (n : ℕ) (hn : ¬ p ∣ n) :
    Reaches prog (cm b n 0) (cm k n 0) := by
  obtain ⟨hdecs, hinc, hjump, hincs, hback, hout, -⟩ := placed_div hp h
  have hj : n % p ≠ 0 := fun h0 => hn (Nat.dvd_of_mod_eq_zero h0)
  have hlt := Nat.mod_lt n hp
  have hround := reaches_div_round hdecs hinc hjump (n / p) (n % p) 0 hlt
  rw [Nat.div_add_mod, ite_eq_right hj, Nat.zero_add] at hround
  rw [show p - 1 = (p - 1 - n % p) + n % p by omega, List.replicate_add] at hincs
  have hrest := (placed_append.mp hincs).2
  rw [List.length_replicate] at hrest
  have hadd := (reaches_incs (n % p) (x := 0) (y := n / p)).1 hrest
  rw [Nat.zero_add, show b + p + 2 + (p - 1 - n % p) + n % p = b + 2 * p + 1 by omega] at hadd
  have hmove := (reaches_transfer (n / p) (n % p)).2 hback
  rw [Nat.mod_add_div, show b + 2 * p + 1 + p + 2 = b + 3 * p + 3 by omega] at hmove
  exact hround.trans (hadd.trans (hmove.trans ⟨1, step_jump prog _ _ hout⟩))

/-! ### Registers as exponents -/

/-- The prime that stands for register `r`. -/
noncomputable def regPrime (r : ℕ) : ℕ := Nat.nth Nat.Prime r

/-- Every `regPrime` is prime. -/
theorem regPrime_prime (r : ℕ) : (regPrime r).Prime := Nat.prime_nth_prime r

/-- The number that stands for registers `0` to `R - 1`. -/
noncomputable def encodeStore (R : ℕ) (s : Store) : ℕ :=
  ∏ r ∈ Finset.range R, regPrime r ^ s r

/-- The encoding is positive. -/
theorem encodeStore_pos (R : ℕ) (s : Store) : 0 < encodeStore R s :=
  Finset.prod_pos fun r _ => Nat.pow_pos (regPrime_prime r).pos

/-- Splitting register `r` off the encoding. -/
theorem encodeStore_update {R r : ℕ} (hr : r < R) (s : Store) (v : ℕ) :
    encodeStore R (update s r v)
      = regPrime r ^ v * ∏ i ∈ (Finset.range R).erase r, regPrime i ^ s i := by
  rw [encodeStore, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hr), update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Raising a register by one multiplies the encoding by its prime. -/
theorem encodeStore_inc {R r : ℕ} (hr : r < R) (s : Store) (v : ℕ) :
    encodeStore R (update s r (v + 1)) = encodeStore R (update s r v) * regPrime r := by
  rw [encodeStore_update hr, encodeStore_update hr, Nat.pow_succ]
  exact Nat.mul_right_comm _ _ _

/-- A prime divides the encoding exactly when its register is not zero. -/
theorem regPrime_dvd_encodeStore {R r : ℕ} (hr : r < R) (s : Store) :
    regPrime r ∣ encodeStore R s ↔ s r ≠ 0 := by
  constructor
  · intro h h0
    obtain ⟨i, -, hi⟩ := (regPrime_prime r).prime.exists_mem_finset_dvd h
    have hdvd := (regPrime_prime r).dvd_of_dvd_pow hi
    have heq := (Nat.prime_dvd_prime_iff_eq (regPrime_prime r) (regPrime_prime i)).mp hdvd
    have hir := Nat.nth_injective Nat.infinite_setOfPred_prime heq
    rw [← hir, h0, Nat.pow_zero, Nat.dvd_one] at hi
    exact (regPrime_prime r).ne_one hi
  · intro h
    exact (dvd_pow_self _ h).trans (Finset.dvd_prod_of_mem (fun i => regPrime i ^ s i)
      (Finset.mem_range.mpr hr))

/-! ### The compiler -/

/-- The length of the compiled code. -/
noncomputable def loopSize : LoopProg → ℕ
  | .skip => 0
  | .inc r => regPrime r + 5
  | .seq p q => loopSize p + loopSize q
  | .loop r body => 3 * regPrime r + 7 + loopSize body + 1

/-- Compile a loop program to two-counter code placed at `b`. -/
noncomputable def loopCode : LoopProg → ℕ → CMProgram
  | .skip, _ => []
  | .inc r, b => mulCode (regPrime r) b
  | .seq p q, b => loopCode p b ++ loopCode q (b + loopSize p)
  | .loop r body, b =>
      divCode (regPrime r) b (b + loopSize (.loop r body)) ++
        (loopCode body (b + (3 * regPrime r + 7)) ++ [.jump b])

/-- The length of the compiled code. -/
theorem loopCode_length (p : LoopProg) (b : ℕ) : (loopCode p b).length = loopSize p := by
  induction p generalizing b with
  | skip => rfl
  | inc r => exact mulCode_length _ _
  | seq p q ihp ihq => rw [loopCode, List.length_append, ihp, ihq, loopSize]
  | loop r body ih =>
      rw [loopCode, List.length_append, List.length_append, divCode_length (regPrime_prime r).pos,
        ih, loopSize, List.length_singleton, ← Nat.add_assoc]

/-- One pass of a compiled loop, given that the body works. -/
theorem reaches_loop_head {prog : CMProgram} {R r b m : ℕ} {body : LoopProg} {s t : Store}
    (hr : r < R) (h : Placed prog b (loopCode (.loop r body) b)) (hs : s r = m + 1)
    (hbody : ∀ c, Placed prog c (loopCode body c) →
      Reaches prog (cm c (encodeStore R (update s r m)) 0)
        (cm (c + loopSize body) (encodeStore R t) 0)) :
    ReachesPos prog (cm b (encodeStore R s) 0) (cm b (encodeStore R t) 0) := by
  obtain ⟨hdiv, hrest⟩ := placed_append.mp h
  rw [divCode_length (regPrime_prime r).pos] at hrest
  obtain ⟨hcode, hjump⟩ := placed_append.mp hrest
  rw [loopCode_length] at hjump
  have henc := encodeStore_inc hr s m
  rw [← hs, update_eq_self] at henc
  rw [henc]
  exact ((reaches_div_exact (regPrime_prime r).pos hdiv _).trans (hbody _ hcode)).snoc
    (step_jump prog _ _ hjump.1)

/-- Leaving a compiled loop. -/
theorem reaches_loop_exit {prog : CMProgram} {R r b : ℕ} {body : LoopProg} {s : Store}
    (hr : r < R) (h : Placed prog b (loopCode (.loop r body) b)) (hs : s r = 0) :
    Reaches prog (cm b (encodeStore R s) 0)
      (cm (b + loopSize (.loop r body)) (encodeStore R s) 0) :=
  reaches_div_not (regPrime_prime r).pos (placed_append.mp h).1 _ fun hdvd =>
    (regPrime_dvd_encodeStore hr s).mp hdvd hs

/-- The compiled code does what the loop program does. -/
theorem reaches_loopCode {prog : CMProgram} {R : ℕ} {p : LoopProg} {s t : Store}
    (h : LoopProg.Eval p s t) (hR : p.bound ≤ R) (b : ℕ) (hb : Placed prog b (loopCode p b)) :
    Reaches prog (cm b (encodeStore R s) 0) (cm (b + loopSize p) (encodeStore R t) 0) := by
  induction h generalizing b with
  | skip s => exact .refl _ _
  | inc r s =>
      have hr := reaches_mul hb (encodeStore R s)
      rw [encodeStore_inc hR s (s r), update_eq_self]
      exact hr
  | seq _ _ ihp ihq =>
      obtain ⟨hp, hq⟩ := placed_append.mp hb
      rw [loopCode_length] at hq
      rw [loopSize, ← Nat.add_assoc]
      exact (ihp ((le_max_left _ _).trans hR) b hp).trans
        (ihq ((le_max_right _ _).trans hR) _ hq)
  | loop_zero hs => exact reaches_loop_exit ((le_max_left _ _).trans hR) hb hs
  | loop_succ hs _ _ ihbody ihloop =>
      exact (reaches_loop_head ((le_max_left _ _).trans hR) hb hs fun c hc =>
        ihbody ((le_max_right _ _).trans hR) c hc).reaches.trans (ihloop hR b hb)

end Completeness

end LeanFunge
