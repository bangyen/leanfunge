/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Completeness.Encodable
public import LeanFunge.Theory.Completeness.LoopCompile
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Nat.Prime.Nth

/-!
# Two-Counter Machines Are Universal

Minsky's theorem, in the form the undecidability result needs: every
recursively enumerable predicate reduces to the halting of two-counter machines
started with both counters at zero. In particular that halting is undecidable.

A partial recursive function `f` is defined at `n` exactly when some `k` makes a
certain primitive recursive `e k n` zero: "`f` has not finished on `n` within
`k` rounds". A loop program computes `e`, and one outer loop tries `k = 0, 1, …`.
The machine is the same for every `n`, apart from a loader at the end that puts
`n` into its register, so the map from `n` to the machine is primitive
recursive whatever the compiler does.

## Main definitions

* `searchStore`: The registers at the start of round `k`.
* `searchBody`: One round of the search, after the first.
* `searchProgram`: The whole search, as a loop program.
* `outputProgram`: What follows a successful search.
* `searchMachine`: The search as a two-counter machine, with its loader.
* `CMInstr.haltsAt`: A machine halts with a given value in its first counter.

## Theorems

* `exists_search`: Being defined is the existence of a zero.
* `halts_iff`: A state halts if and only if one it leads to does.
* `not_halts_of_reachesPos`: A run that keeps going never halts.
* `eval_searchBody`: What one round does.
* `eval_searchProgram`: What a successful search does.
* `eval_outputProgram`: What the output program does.
* `primrec_pow`: Raising a fixed number to a power is primitive recursive.
* `primrec_searchMachine`: Building the machine is primitive recursive.
* `searchMachine_placed`: The parts of the machine sit where they should.
* `encodeStore_searchStore`: The encoded registers for round `0`.
* `reaches_searchStore`: What the compiled code of a finished loop program does.
* `searchCode_not_halts`: A search that fails runs forever.
* `searchMachine_load`: The loader sets up the registers.
* `exists_searchProgram`: Every partial recursive function has a search.
* `exists_twoCounter`: A two-counter machine halts exactly where a given partial
  recursive function is defined.
* `exists_fixed_twoCounter`: One two-counter machine computes a given partial
  recursive function, from its input to its value.
* `twoCounter_halting_hard`: Every recursively enumerable predicate reduces to
  two-counter halting.
* `twoCounter_undecidable`: Two-counter halting is undecidable.
-/

@[expose] public section

namespace LeanFunge

namespace Completeness

open CMInstr Function

/-- A partial recursive function is defined at `n` exactly when some `k` makes a
    primitive recursive function of `k` and `n` zero, and then another one gives
    its value. -/
theorem exists_search {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ e v : List.Vector ℕ 2 → ℕ, Nat.Primrec' e ∧ Nat.Primrec' v ∧
      (∀ n, (f n).Dom ↔ ∃ k, e (k ::ᵥ n ::ᵥ List.Vector.nil) = 0) ∧
      ∀ n k, e (k ::ᵥ n ::ᵥ List.Vector.nil) = 0 → v (k ::ᵥ n ::ᵥ List.Vector.nil) ∈ f n := by
  obtain ⟨c, rfl⟩ := Nat.Partrec.Code.exists_code.mp hf
  have hget (i : Fin 2) : Primrec fun v : List.Vector ℕ 2 => v.get i :=
    Primrec.vector_get.comp .id (.const i)
  have hevaln : Primrec fun v : List.Vector ℕ 2 =>
      Nat.Partrec.Code.evaln (v.get 0) c (v.get 1) :=
    Nat.Partrec.Code.primrec_evaln.comp (((hget 0).pair (.const c)).pair (hget 1))
  have hzero (k n : ℕ) : (bif (Nat.Partrec.Code.evaln k c n).isSome then 0 else 1) = 0 ↔
      ∃ x, Nat.Partrec.Code.evaln k c n = some x := by
    cases Nat.Partrec.Code.evaln k c n with
    | none => exact ⟨fun h => absurd h Nat.one_ne_zero, fun ⟨_, h⟩ => by cases h⟩
    | some x => exact ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  refine ⟨fun v => bif (Nat.Partrec.Code.evaln (v.get 0) c (v.get 1)).isSome then 0 else 1,
    fun v => (Nat.Partrec.Code.evaln (v.get 0) c (v.get 1)).getD 0,
    Nat.Primrec'.of_prim (Primrec.cond (Primrec.option_isSome.comp hevaln) (.const 0) (.const 1)),
    Nat.Primrec'.of_prim (Primrec.option_getD.comp hevaln (.const 0)), fun n => ?_,
    fun n k hk => ?_⟩
  · rw [Part.dom_iff_mem]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hx
      exact ⟨k, (hzero k n).mpr ⟨x, hk⟩⟩
    · rintro ⟨k, hk⟩
      obtain ⟨x, hx⟩ := (hzero k n).mp hk
      exact ⟨x, Nat.Partrec.Code.evaln_complete.mpr ⟨k, hx⟩⟩
  · obtain ⟨x, hx⟩ := (hzero k n).mp hk
    change (Nat.Partrec.Code.evaln k c n).getD 0 ∈ _
    rw [hx]
    exact Nat.Partrec.Code.evaln_complete.mpr ⟨k, hx⟩

/-! ### Halting along a run -/

/-- A state halts if and only if one that it leads to does. -/
theorem CMInstr.Reaches.halts_iff {prog : CMProgram} {a b : CMState} (h : Reaches prog a b) :
    CMInstr.halts prog a ↔ CMInstr.halts prog b := by
  obtain ⟨n, hn⟩ := h
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hrun := run_halts_mono prog a (m := n) hm
    rwa [Nat.add_comm, run_add, hn, Option.bind_some] at hrun
  · rintro ⟨m, hm⟩
    exact ⟨n + m, by rw [run_add, hn, Option.bind_some, hm]⟩

/-- A run that passes through an endless sequence of states never halts. -/
theorem not_halts_of_reachesPos {prog : CMProgram} (A : ℕ → CMState)
    (h : ∀ k, ReachesPos prog (A k) (A (k + 1))) : ¬ CMInstr.halts prog (A 0) := by
  have hrun : ∀ N k, CMInstr.run prog N (A k) ≠ none := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
        intro k hk
        obtain ⟨n, hn⟩ := h k
        by_cases hle : N ≤ n + 1
        · have hnone := run_halts_mono prog (A k) (m := n + 1 - N) hk
          rw [show N + (n + 1 - N) = n + 1 by omega, hn] at hnone
          cases hnone
        · rw [show N = n + 1 + (N - (n + 1)) by omega, run_add, hn, Option.bind_some] at hk
          exact ih _ (by omega) _ hk
  exact fun ⟨N, hN⟩ => hrun N 0 hN

/-! ### The search -/

/-- The registers at the start of round `k`: the round in register `0` and the
    input in register `1`. -/
def searchStore (k n : ℕ) : Store := update (update (fun _ => 0) 1 n) 0 k

/-- One round of the search, after the first: clear the last answer, move on to
    the next `k`, and compute the new answer. -/
def searchBody (p : LoopProg) : LoopProg := .seq (.clear 2) (.seq (.inc 0) p)

/-- The whole search: compute the answer, and repeat until it is zero. -/
def searchProgram (p : LoopProg) : LoopProg := .seq p (.loop 2 (searchBody p))

/-- What follows a successful search: compute the value with `q`, then leave it
    alone in register `1`. -/
def outputProgram (q : LoopProg) : LoopProg :=
  .seq q (.seq (.clear 0) (.seq (.clear 1) (.move 2 1)))

/-- The search as a two-counter machine. It starts by jumping to a loader at the
    end, which puts the encoded input into the first counter. -/
noncomputable def searchMachine (p : LoopProg) (n : ℕ) : CMProgram :=
  (.jump (loopSize (searchProgram p) + 2) :: (loopCode (searchProgram p) 1 ++ [.halt])) ++
    (List.replicate (regPrime 1 ^ n) (.inc 0) ++ [.jump 1])

/-- What one round does to the registers, with the last answer already lowered
    to `m` by the loop. -/
theorem eval_searchBody {p : LoopProg} {e : ℕ → ℕ → ℕ}
    (hp : ∀ k n, LoopProg.Eval p (searchStore k n) (update (searchStore k n) 2 (e k n)))
    (k n v m : ℕ) :
    LoopProg.Eval (searchBody p) (update (update (searchStore k n) 2 v) 2 m)
      (update (searchStore (k + 1) n) 2 (e (k + 1) n)) := by
  have hstart : update (update (update (update (searchStore k n) 2 v) 2 m) 2 0) 0
      (update (update (update (searchStore k n) 2 v) 2 m) 2 0 0 + 1) = searchStore (k + 1) n := by
    funext j
    simp only [searchStore, update_apply]
    grind
  exact .seq (eval_clear _ _) (.seq ((LoopProg.Eval.inc _ _).cast hstart) (hp _ _))

/-- When the search succeeds, first at `k`, the loop program finishes with `k`
    and the input in their registers and nothing else. -/
theorem eval_searchProgram {p : LoopProg} {e : ℕ → ℕ → ℕ}
    (hp : ∀ k n, LoopProg.Eval p (searchStore k n) (update (searchStore k n) 2 (e k n)))
    {k n : ℕ} (hk : e k n = 0) (hmin : ∀ j < k, e j n ≠ 0) :
    LoopProg.Eval (searchProgram p) (searchStore 0 n) (searchStore k n) := by
  have hlast : update (searchStore k n) 2 (e k n) = searchStore k n := by
    rw [hk]
    funext j
    simp only [searchStore, update_apply]
    grind
  have hloop : ∀ d ≤ k, LoopProg.Eval (.loop 2 (searchBody p))
      (update (searchStore (k - d) n) 2 (e (k - d) n)) (searchStore k n) := by
    intro d
    induction d with
    | zero => exact fun _ => (LoopProg.Eval.loop_zero ((update_self ..).trans hk)).cast hlast
    | succ d ih =>
        intro hd
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hmin (k - (d + 1)) (by omega))
        have hbody := eval_searchBody hp (k - (d + 1)) n (e (k - (d + 1)) n) m
        rw [show k - (d + 1) + 1 = k - d by omega] at hbody
        exact .loop_succ ((update_self ..).trans hm) hbody (ih (by omega))
  have hall := hloop k le_rfl
  rw [Nat.sub_self] at hall
  exact .seq (hp 0 n) hall

/-- What the output program does: only the value is left, in register `1`. -/
theorem eval_outputProgram {q : LoopProg} {k n x : ℕ}
    (hq : LoopProg.Eval q (searchStore k n) (update (searchStore k n) 2 x)) :
    LoopProg.Eval (outputProgram q) (searchStore k n) (searchStore 0 x) := by
  refine .seq hq (.seq (eval_clear _ _) (.seq (eval_clear _ _)
    ((eval_move (by decide) _).cast ?_)))
  funext j
  simp only [searchStore, update_apply]
  grind

/-- Raising a fixed number to a power is primitive recursive. -/
theorem primrec_pow (b : ℕ) : Primrec fun n : ℕ => b ^ n :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp .snd (.const b)).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg (· * b) ih).trans (Nat.pow_succ ..).symm

/-- Building the machine from the input is primitive recursive. -/
theorem primrec_searchMachine (p : LoopProg) : Primrec (searchMachine p) := by
  have hrep : Primrec fun n : ℕ => List.replicate (regPrime 1 ^ n) (CMInstr.inc 0) :=
    (Primrec.list_map (Primrec.list_range.comp (primrec_pow _))
      (Primrec.const (CMInstr.inc 0)).to₂).of_eq
      fun n => by rw [List.map_const', List.length_range]
  exact Primrec.list_append.comp (.const _) (Primrec.list_append.comp hrep (.const _))

/-- The parts of the machine sit where they should. -/
theorem searchMachine_placed (p : LoopProg) (n : ℕ) :
    instrAt (searchMachine p n) 0 = .jump (loopSize (searchProgram p) + 2) ∧
    Placed (searchMachine p n) 1 (loopCode (searchProgram p) 1) ∧
    instrAt (searchMachine p n) (1 + loopSize (searchProgram p)) = .halt ∧
    Placed (searchMachine p n) (loopSize (searchProgram p) + 2)
      (List.replicate (regPrime 1 ^ n) (.inc 0)) ∧
    instrAt (searchMachine p n) (loopSize (searchProgram p) + 2 + regPrime 1 ^ n) = .jump 1 := by
  have h := placed_self [] (searchMachine p n) []
  rw [List.append_nil] at h
  obtain ⟨hmain, hload⟩ := placed_append.mp h
  obtain ⟨hcode, hhalt⟩ := placed_append.mp hmain.2
  rw [loopCode_length] at hhalt
  rw [List.length_cons, List.length_append, loopCode_length, List.length_singleton,
    List.length_nil, Nat.zero_add] at hload
  obtain ⟨hincs, hjump⟩ := placed_append.mp hload
  rw [List.length_replicate] at hjump
  exact ⟨hmain.1, hcode, hhalt.1, hincs, hjump.1⟩

/-- The encoded registers for round `0` are a power of the prime of register `1`. -/
theorem encodeStore_searchStore (n : ℕ) {R : ℕ} (hR : 2 ≤ R) :
    encodeStore R (searchStore 0 n) = regPrime 1 ^ n := by
  have hstore : searchStore 0 n = update (fun _ => 0) 1 n := by
    funext j
    simp only [searchStore, update_apply]
    grind
  rw [hstore, encodeStore_update (by omega)]
  exact (congrArg _ (Finset.prod_eq_one fun i _ => Nat.pow_zero _)).trans (Nat.mul_one _)

/-- A loop program that takes `n` to `x` compiles to code that takes `3 ^ n` to
    `3 ^ x` in the first counter. -/
theorem reaches_searchStore {p : LoopProg} {n x : ℕ}
    (hp : LoopProg.Eval p (searchStore 0 n) (searchStore 0 x)) {prog : CMProgram} {b : ℕ}
    (hcode : Placed prog b (loopCode p b)) :
    Reaches prog (cm b (3 ^ n) 0) (cm (b + loopSize p) (3 ^ x) 0) := by
  have h := reaches_loopCode hp (le_max_left p.bound 2) b hcode
  rwa [encodeStore_searchStore n (le_max_right _ _), encodeStore_searchStore x (le_max_right _ _),
    show regPrime 1 = 3 from Nat.nth_prime_one_eq_three] at h

/-- If the search fails, its code never halts, wherever it is placed. -/
theorem searchCode_not_halts {p : LoopProg} {e : ℕ → ℕ → ℕ}
    (hp : ∀ k n, LoopProg.Eval p (searchStore k n) (update (searchStore k n) 2 (e k n)))
    {prog : CMProgram} {b : ℕ} (hcode : Placed prog b (loopCode (searchProgram p) b))
    {n : ℕ} (hn : ∀ k, e k n ≠ 0) : ¬ CMInstr.halts prog (cm b (3 ^ n) 0) := by
  let R := (searchProgram p).bound
  let A : ℕ → CMState := fun k =>
    cm (b + loopSize p) (encodeStore R (update (searchStore k n) 2 (e k n))) 0
  obtain ⟨hfirst, hloop⟩ := placed_append.mp hcode
  rw [loopCode_length] at hloop
  have hboundl : (LoopProg.loop 2 (searchBody p)).bound ≤ R := le_max_right _ _
  have h2 : 2 < R := (le_max_left _ _).trans hboundl
  have hbegin : Reaches prog (cm b (encodeStore R (searchStore 0 n)) 0) (A 0) :=
    reaches_loopCode (hp 0 n) (le_max_left _ _) b hfirst
  rw [encodeStore_searchStore n h2.le,
    show regPrime 1 = 3 from Nat.nth_prime_one_eq_three] at hbegin
  rw [hbegin.halts_iff]
  refine not_halts_of_reachesPos A fun k => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hn k)
  exact reaches_loop_head h2 hloop ((update_self ..).trans hm) fun c hc =>
    reaches_loopCode (eval_searchBody hp k n (e k n) m) ((le_max_right _ _).trans hboundl) c hc

/-- The loader sets up the registers for round `0`. -/
theorem searchMachine_load (p : LoopProg) (n : ℕ) :
    Reaches (searchMachine p n) (startCM 0 0) (cm 1 (3 ^ n) 0) := by
  obtain ⟨hstart, -, -, hincs, hjump⟩ := searchMachine_placed p n
  have hrun := (reaches_incs (regPrime 1 ^ n) (x := 0) (y := 0)).1 hincs
  rw [Nat.zero_add] at hrun
  rw [← Nat.nth_prime_one_eq_three]
  exact .head (step_jump _ _ _ hstart) (hrun.trans ⟨1, step_jump _ _ _ hjump⟩)

/-- Every partial recursive function `f` has loop programs for its search and for
    its value. If `f n` is defined, some program takes `n` to its value. -/
theorem exists_searchProgram {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ (p q : LoopProg) (e : ℕ → ℕ → ℕ),
      (∀ k n, LoopProg.Eval p (searchStore k n) (update (searchStore k n) 2 (e k n))) ∧
      (∀ n, ¬ (f n).Dom → ∀ k, e k n ≠ 0) ∧
      ∀ n x, x ∈ f n → ∃ k, LoopProg.Eval (searchProgram p) (searchStore 0 n) (searchStore k n) ∧
        LoopProg.Eval (outputProgram q) (searchStore k n) (searchStore 0 x) := by
  obtain ⟨e, v, he, hv, hdom, hval⟩ := exists_search hf
  obtain ⟨p, hp⟩ := computes_of_primrec' he (fun i => i) 2 (fun i => i.isLt)
  obtain ⟨q, hq⟩ := computes_of_primrec' hv (fun i => i) 2 (fun i => i.isLt)
  have hzero (k n : ℕ) : ∀ j, 2 ≤ j → searchStore k n j = 0 := fun j hj => by
    simp only [searchStore, update_apply]
    grind
  have hsearch : ∀ k n, LoopProg.Eval p (searchStore k n)
      (update (searchStore k n) 2 (e (k ::ᵥ n ::ᵥ List.Vector.nil))) :=
    fun k n => hp (searchStore k n) (hzero k n)
  refine ⟨p, q, fun k n => e (k ::ᵥ n ::ᵥ List.Vector.nil), hsearch,
    fun n hn k hk => hn ((hdom n).mpr ⟨k, hk⟩), fun n x hx => ?_⟩
  classical
  have hex := (hdom n).mp (Part.dom_iff_mem.mpr ⟨x, hx⟩)
  refine ⟨Nat.find hex, eval_searchProgram hsearch (Nat.find_spec hex)
    fun j hj => Nat.find_min hex hj, eval_outputProgram ?_⟩
  rw [Part.mem_unique hx (hval n _ (Nat.find_spec hex))]
  exact hq (searchStore _ n) (hzero _ n)

/-- For every partial recursive function there is a primitive recursive map from
    inputs to two-counter machines that halt exactly where it is defined. -/
theorem exists_twoCounter {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ g : ℕ → CMProgram, Primrec g ∧
      ∀ n, CMInstr.halts (g n) (startCM 0 0) ↔ (f n).Dom := by
  obtain ⟨p, q, e, hp, hfail, hsucc⟩ := exists_searchProgram hf
  refine ⟨searchMachine p, primrec_searchMachine p, fun n => ?_⟩
  obtain ⟨-, hcode, hhalt, -, -⟩ := searchMachine_placed p n
  rw [(searchMachine_load p n).halts_iff]
  constructor
  · intro h
    by_contra hn
    exact searchCode_not_halts hp hcode (hfail n hn) h
  · intro h
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp h
    obtain ⟨k, hk, -⟩ := hsucc n x hx
    have hreach := reaches_loopCode hk (le_max_left _ 2) 1 hcode
    rw [encodeStore_searchStore n (le_max_right _ _),
      show regPrime 1 = 3 from Nat.nth_prime_one_eq_three] at hreach
    exact hreach.halts_iff.mpr ⟨1, step_halt _ _ hhalt⟩

/-- A machine halts from `s` with `c` in its first counter and zero in its
    second. -/
def CMInstr.haltsAt (prog : CMProgram) (s : CMState) (c : ℕ) : Prop :=
  ∃ m t, CMInstr.run prog m s = some t ∧ CMInstr.step prog t = none ∧ t.c1 = c ∧ t.c2 = 0

/-- **Two-counter machines compute every partial recursive function.** A single
    machine takes the input as a power of three in its first counter, halts
    exactly where the function is defined, and leaves the value there as a power
    of three. -/
theorem exists_fixed_twoCounter {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ prog : CMProgram, ∀ n, (CMInstr.halts prog (startCM (3 ^ n) 0) ↔ (f n).Dom) ∧
      ∀ x ∈ f n, CMInstr.haltsAt prog (startCM (3 ^ n) 0) (3 ^ x) := by
  obtain ⟨p, q, e, hp, hfail, hsucc⟩ := exists_searchProgram hf
  let full : LoopProg := .seq (searchProgram p) (outputProgram q)
  have h := placed_self [] (loopCode full 0 ++ [.halt]) []
  rw [List.append_nil] at h
  obtain ⟨hcode, hhalt⟩ := placed_append.mp h
  rw [loopCode_length] at hhalt
  have hvalue : ∀ n, ∀ x ∈ f n,
      CMInstr.haltsAt (loopCode full 0 ++ [.halt]) (startCM (3 ^ n) 0) (3 ^ x) := by
    intro n x hx
    obtain ⟨k, hsearch, houtput⟩ := hsucc n x hx
    obtain ⟨m, hm⟩ := reaches_searchStore (.seq hsearch houtput) hcode
    exact ⟨m, _, hm, step_halt _ _ hhalt.1, rfl, rfl⟩
  refine ⟨loopCode full 0 ++ [.halt], fun n => ⟨⟨fun hhalts => ?_, fun hdom => ?_⟩, hvalue n⟩⟩
  · by_contra hn
    exact searchCode_not_halts hp (placed_append.mp hcode).1 (hfail n hn) hhalts
  · obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨m, t, hm, hstep, -⟩ := hvalue n x hx
    exact ⟨m + 1, by rw [run_succ, hm, Option.bind_some, hstep]⟩

/-! ### Consequences -/

/-- **Minsky's theorem**: every recursively enumerable predicate reduces to the
    halting of two-counter machines started with both counters at zero. -/
theorem twoCounter_halting_hard {α : Type*} [Primcodable α] {P : α → Prop} (hP : REPred P) :
    P ≤₀ fun prog : CMProgram => CMInstr.halts prog (startCM 0 0) := by
  obtain ⟨g, hg, hhalts⟩ := exists_twoCounter hP
  refine ⟨fun a => g (Encodable.encode a), hg.to_comp.comp Computable.encode, fun a => ?_⟩
  beta_reduce
  rw [hhalts, Encodable.encodek]
  exact ⟨fun h => ⟨trivial, h, trivial⟩, fun ⟨_, h, _⟩ => h⟩

/-- Two-counter halting is undecidable, even from zero counters. -/
theorem twoCounter_undecidable :
    ¬ ComputablePred fun prog : CMProgram => CMInstr.halts prog (startCM 0 0) := fun h =>
  ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible
    (twoCounter_halting_hard (ComputablePred.halting_problem_re 0)) h)

end Completeness

end LeanFunge
