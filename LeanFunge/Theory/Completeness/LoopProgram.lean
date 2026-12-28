/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Mathlib.Computability.Primrec.List

/-!
# Loop Programs

A small structured language over natural-number registers: increment, sequence,
and a loop that decrements its register on every pass until it is zero. It is
the stepping stone between mathlib's primitive recursive functions and
two-counter machines: this module writes a loop program for every primitive
recursive function, and `LoopCompile` turns loop programs into two-counter
code.

## Main definitions

* `Store`: The registers.
* `LoopProg`: The programs.
* `LoopProg.Eval`: Running a program from one store ends in another.
* `LoopProg.bound`: A bound above every register a program uses.
* `LoopProg.clear`, `LoopProg.move`, `LoopProg.copy`: Basic building blocks.
* `LoopProg.clearRange`: Clearing consecutive registers.
* `Computes`: A function is computed by loop programs that leave their inputs
  alone and use only registers above a given one.

## Theorems

* `cast`: Replacing the final store by an equal one.
* `eval_clear`: `clear` sets a register to zero.
* `eval_move`: `move` adds one register to another and clears it.
* `eval_copy`: `copy` adds one register to another and keeps it.
* `eval_clearRange`: `clearRange` sets consecutive registers to zero.
* `computes_zero`: The constant zero is computed.
* `computes_succ`: The successor is computed.
* `computes_get`: Each projection is computed.
* `computes_all`: Several functions are computed into consecutive registers.
* `computes_comp`: Compositions are computed.
* `eval_precLoop`: The main loop of a primitive recursion.
* `computes_prec`: Primitive recursions are computed.
* `computes_of_primrec'`: Every primitive recursive function is computed.
-/

@[expose] public section

namespace LeanFunge

namespace Completeness

/-- The registers: each number names a register holding a natural number. -/
abbrev Store := ℕ → ℕ

/-- A structured program over registers. -/
inductive LoopProg where
  /-- Do nothing. -/
  | skip
  /-- Increment register `r`. -/
  | inc (r : ℕ)
  /-- Run one program after another. -/
  | seq (p q : LoopProg)
  /-- While register `r` is not zero, decrement it and run the body. -/
  | loop (r : ℕ) (body : LoopProg)

namespace LoopProg

open Function

/-- `Eval p s t`: running `p` from store `s` ends in store `t`. -/
inductive Eval : LoopProg → Store → Store → Prop where
  | skip (s) : Eval skip s s
  | inc (r s) : Eval (inc r) s (update s r (s r + 1))
  | seq {p q s t u} : Eval p s t → Eval q t u → Eval (seq p q) s u
  | loop_zero {r body s} : s r = 0 → Eval (loop r body) s s
  | loop_succ {r body s t u m} : s r = m + 1 → Eval body (update s r m) t →
      Eval (loop r body) t u → Eval (loop r body) s u

/-- A bound above every register that a program uses. -/
def bound : LoopProg → ℕ
  | skip => 0
  | inc r => r + 1
  | seq p q => max p.bound q.bound
  | loop r body => max (r + 1) body.bound

/-- Set register `r` to zero. -/
def clear (r : ℕ) : LoopProg := loop r skip

/-- Add register `a` to register `b`, leaving `a` at zero. -/
def move (a b : ℕ) : LoopProg := loop a (inc b)

/-- Add register `a` to register `b`, using the empty register `t`. -/
def copy (a b t : ℕ) : LoopProg := seq (loop a (seq (inc b) (inc t))) (move t a)

/-- Set the `n` registers from `k` to zero. -/
def clearRange (k : ℕ) : ℕ → LoopProg
  | 0 => skip
  | n + 1 => seq (clearRange k n) (clear (k + n))

/-- Replacing the final store by an equal one. -/
theorem Eval.cast {p : LoopProg} {s t t' : Store} (h : Eval p s t) (ht : t = t') :
    Eval p s t' :=
  ht ▸ h

end LoopProg

open LoopProg Function

/-- `clear` sets a register to zero. -/
theorem eval_clear (r : ℕ) (s : Store) : Eval (clear r) s (update s r 0) := by
  induction hm : s r generalizing s with
  | zero => exact (Eval.loop_zero hm).cast (by rw [← hm, update_eq_self])
  | succ m ih =>
      refine .loop_succ hm (.skip _) ((ih _ (update_self ..)).cast ?_)
      rw [update_idem]

/-- `move` adds one register to another and clears it. -/
theorem eval_move {a b : ℕ} (hab : a ≠ b) (s : Store) :
    Eval (move a b) s (update (update s b (s b + s a)) a 0) := by
  induction hm : s a generalizing s with
  | zero => exact (Eval.loop_zero hm).cast (by funext j; simp only [update_apply]; grind)
  | succ m ih =>
      refine .loop_succ hm (.inc _ _) ((ih _ ?_).cast ?_)
      · simp only [update_apply]; grind
      · funext j; simp only [update_apply]; grind

/-- `copy` adds one register to another and keeps it. -/
theorem eval_copy {a b t : ℕ} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (s : Store)
    (ht : s t = 0) : Eval (copy a b t) s (update s b (s b + s a)) := by
  have hloop : ∀ (m : ℕ) (s : Store), s a = m → Eval (loop a (seq (inc b) (inc t))) s
      (update (update (update s b (s b + m)) t (s t + m)) a 0) := by
    intro m
    induction m with
    | zero =>
        intro s hm
        exact (Eval.loop_zero hm).cast (by funext j; simp only [update_apply]; grind)
    | succ m ih =>
        intro s hm
        refine .loop_succ hm (.seq (.inc _ _) (.inc _ _)) ((ih _ ?_).cast ?_)
        · simp only [update_apply]; grind
        · funext j; simp only [update_apply]; grind
  refine .seq (hloop _ s rfl) ((eval_move hat.symm _).cast ?_)
  funext j; simp only [update_apply]; grind

/-- `clearRange` sets consecutive registers to zero. -/
theorem eval_clearRange (k n : ℕ) (s : Store) :
    Eval (clearRange k n) s (fun j => if k ≤ j ∧ j < k + n then 0 else s j) := by
  induction n with
  | zero => exact (Eval.skip s).cast (by funext j; grind)
  | succ n ih =>
      refine .seq ih ((eval_clear _ _).cast ?_)
      funext j; simp only [update_apply]; grind

/-- `f` is computed by loop programs: for any input registers below `k`, some
    program puts the value of `f` in register `k` and changes nothing else,
    provided the registers from `k` on start at zero. -/
def Computes {n : ℕ} (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ (idx : Fin n → ℕ) (k : ℕ), (∀ i, idx i < k) →
    ∃ p : LoopProg, ∀ s : Store, (∀ j, k ≤ j → s j = 0) →
      Eval p s (update s k (f (List.Vector.ofFn fun i => s (idx i))))

/-- The constant zero is computed. -/
theorem computes_zero : Computes (n := 0) fun _ => 0 := by
  intro idx k _
  refine ⟨.skip, fun s hs => (Eval.skip s).cast ?_⟩
  have h := update_eq_self k s
  rw [hs k le_rfl] at h
  exact h.symm

/-- Each projection is computed. -/
theorem computes_get {n : ℕ} (i : Fin n) : Computes fun v : List.Vector ℕ n => v.get i := by
  intro idx k hk
  have hi := hk i
  refine ⟨copy (idx i) k (k + 1), fun s hs => ?_⟩
  refine (eval_copy (by omega) (by omega) (by omega) s (hs _ (by omega))).cast ?_
  beta_reduce
  rw [List.Vector.get_ofFn, hs k le_rfl, Nat.zero_add]

/-- The successor is computed. -/
theorem computes_succ : Computes (n := 1) fun v => Nat.succ v.head := by
  intro idx k hk
  obtain ⟨p, hp⟩ := computes_get (0 : Fin 1) idx k hk
  refine ⟨.seq p (.inc k), fun s hs => .seq (hp s hs) ((Eval.inc _ _).cast ?_)⟩
  beta_reduce
  rw [update_self, update_idem, List.Vector.get_zero]

/-- Several functions are computed into consecutive registers. -/
theorem computes_all {n m : ℕ} (g : Fin n → List.Vector ℕ m → ℕ) (hg : ∀ i, Computes (g i))
    (idx : Fin m → ℕ) (k : ℕ) (hk : ∀ i, idx i < k) (l : ℕ) (hl : l ≤ n) :
    ∃ p : LoopProg, ∀ s : Store, (∀ j, k ≤ j → s j = 0) →
      Eval p s (fun j => if h : k ≤ j ∧ j < k + l then
        g ⟨j - k, by omega⟩ (List.Vector.ofFn fun i => s (idx i)) else s j) := by
  induction l with
  | zero =>
      refine ⟨.skip, fun s _ => (Eval.skip s).cast ?_⟩
      funext j
      rw [dite_eq_right (by omega)]
  | succ l ih =>
      obtain ⟨p, hp⟩ := ih (by omega)
      obtain ⟨q, hq⟩ := hg ⟨l, by omega⟩ idx (k + l) (fun i => Nat.lt_add_right l (hk i))
      refine ⟨.seq p q, fun s hs => .seq (hp s hs) ((hq _ ?_).cast ?_)⟩
      · intro j hj
        rw [dite_eq_right (by omega)]
        exact hs j (by omega)
      · have hin : (fun i => if h : k ≤ idx i ∧ idx i < k + l then
            g ⟨idx i - k, by omega⟩ (List.Vector.ofFn fun i => s (idx i)) else s (idx i))
            = fun i => s (idx i) := by
          funext i
          have := hk i
          rw [dite_eq_right (by omega)]
        rw [hin]
        funext j
        rw [update_apply]
        by_cases hj : j = k + l
        · subst hj
          rw [ite_eq_left rfl, dite_eq_left (by omega)]
          congr 2
          omega
        · rw [ite_eq_right hj]
          by_cases h : k ≤ j ∧ j < k + l
          · rw [dite_eq_left h, dite_eq_left (by omega)]
          · rw [dite_eq_right h, dite_eq_right (by omega)]

/-- Compositions are computed. -/
theorem computes_comp {m n : ℕ} {f : List.Vector ℕ n → ℕ} (g : Fin n → List.Vector ℕ m → ℕ)
    (hf : Computes f) (hg : ∀ i, Computes (g i)) :
    Computes fun v => f (List.Vector.ofFn fun i => g i v) := by
  intro idx k hk
  obtain ⟨p, hp⟩ := computes_all g hg idx k hk n le_rfl
  obtain ⟨q, hq⟩ := hf (fun i => k + i) (k + n + 1) (fun i => by omega)
  refine ⟨.seq p (.seq q (.seq (clearRange k n) (move (k + n + 1) k))), fun s hs =>
    .seq (hp s hs) (.seq (hq _ ?_) (.seq (eval_clearRange _ _ _)
      ((eval_move (by omega) _).cast ?_)))⟩
  · intro j hj
    rw [dite_eq_right (by omega)]
    exact hs j (by omega)
  · have hin : (fun i : Fin n => if h : k ≤ k + (i : ℕ) ∧ k + (i : ℕ) < k + n then
        g ⟨k + i - k, by omega⟩ (List.Vector.ofFn fun i => s (idx i)) else s (k + i))
        = fun i => g i (List.Vector.ofFn fun i => s (idx i)) := by
      funext i
      rw [dite_eq_left (by omega)]
      congr 2
      omega
    rw [hin]
    have hk0 := hs k le_rfl
    have hk1 := hs (k + n + 1) (by omega)
    funext j
    have hj := hs j
    simp only [update_apply]
    grind

/-- The main loop of a primitive recursion: register `k` holds the value so
    far, `k + 1` the argument reached, and `k + 2` the passes left. -/
theorem eval_precLoop {body : LoopProg} {k : ℕ} (s : Store) (R : ℕ → ℕ)
    (hbody : ∀ y r, Eval body
      (update (update (update s k (R y)) (k + 1) y) (k + 2) r)
      (update (update (update s k (R (y + 1))) (k + 1) (y + 1)) (k + 2) r)) (r y : ℕ) :
    Eval (loop (k + 2) body)
      (update (update (update s k (R y)) (k + 1) y) (k + 2) r)
      (update (update (update s k (R (y + r))) (k + 1) (y + r)) (k + 2) 0) := by
  induction r generalizing y with
  | zero => exact .loop_zero (update_self ..)
  | succ r ih =>
      refine .loop_succ (update_self ..) ?_ ((ih (y + 1)).cast ?_)
      · rw [update_idem]
        exact hbody y r
      · rw [show y + 1 + r = y + (r + 1) by omega]

/-- Primitive recursions are computed. -/
theorem computes_prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    (hf : Computes f) (hg : Computes g) :
    Computes fun v : List.Vector ℕ (n + 1) =>
      v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail) := by
  intro idx k hk
  have hk0 := hk 0
  obtain ⟨p, hp⟩ := hf (fun i => idx i.succ) k (fun i => hk i.succ)
  obtain ⟨q, hq⟩ := hg (Fin.cons (k + 1) (Fin.cons k fun i => idx i.succ)) (k + 3) (by
    intro i
    refine Fin.cases (by exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)) (fun i => ?_) i
    refine Fin.cases (by exact Nat.lt_add_of_pos_right (by omega)) (fun i => ?_) i
    exact Nat.lt_add_right 3 (hk i.succ))
  refine ⟨.seq p (.seq (copy (idx 0) (k + 2) (k + 3)) (.seq (.loop (k + 2)
    (.seq q (.seq (clear k) (.seq (move (k + 3) k) (.inc (k + 1)))))) (clear (k + 1)))),
    fun s hs => ?_⟩
  let w : List.Vector ℕ n := List.Vector.ofFn fun i => s (idx i.succ)
  let R : ℕ → ℕ := fun y => y.rec (f w) fun y IH => g (y ::ᵥ IH ::ᵥ w)
  have hs0 := hs k le_rfl
  have hs1 := hs (k + 1) (by omega)
  have hs2 := hs (k + 2) (by omega)
  have hs3 := hs (k + 3) (by omega)
  have hloop := eval_precLoop (k := k) s R
    (body := .seq q (.seq (clear k) (.seq (move (k + 3) k) (.inc (k + 1))))) (by
      intro y r
      refine .seq (hq _ ?_) (.seq (eval_clear _ _) (.seq (eval_move (by omega) _)
        ((Eval.inc _ _).cast ?_)))
      · intro j hj
        have := hs j (by omega)
        simp only [update_apply]
        grind
      · have hv : (List.Vector.ofFn fun i => update (update (update s k (R y)) (k + 1) y)
            (k + 2) r ((Fin.cons (k + 1) (Fin.cons k fun i => idx i.succ) :
              Fin (n + 2) → ℕ) i)) = y ::ᵥ R y ::ᵥ w := by
          refine List.Vector.ext fun i => ?_
          rw [List.Vector.get_ofFn]
          refine Fin.cases ?_ (fun i => ?_) i
          · rw [Fin.cons_zero, List.Vector.get_cons_zero]
            simp only [update_apply]
            grind
          · rw [Fin.cons_succ, List.Vector.get_cons_succ]
            refine Fin.cases ?_ (fun i => ?_) i
            · rw [Fin.cons_zero, List.Vector.get_cons_zero]
              simp only [update_apply]
              grind
            · rw [Fin.cons_succ, List.Vector.get_cons_succ, List.Vector.get_ofFn]
              have := hk i.succ
              simp only [update_apply]
              grind
        rw [hv]
        have hR : R (y + 1) = g (y ::ᵥ R y ::ᵥ w) := rfl
        rw [hR]
        funext j
        simp only [update_apply]
        grind)
    (s (idx 0)) 0
  have hgoal : (List.Vector.ofFn fun i => s (idx i)).head.rec
      (f (List.Vector.ofFn fun i => s (idx i)).tail)
      (fun y IH => g (y ::ᵥ IH ::ᵥ (List.Vector.ofFn fun i => s (idx i)).tail))
      = R (s (idx 0)) := by
    rw [List.Vector.head_ofFn, List.Vector.tail_ofFn]
  beta_reduce
  rw [hgoal]
  refine .seq (hp s hs) (.seq ((eval_copy (by omega) (by omega) (by omega) _ ?_).cast ?_)
    (.seq hloop ((eval_clear _ _).cast ?_)))
  · simp only [update_apply]; grind
  · have hR : R 0 = f w := rfl
    rw [hR]
    funext j
    simp only [update_apply]
    grind
  · rw [Nat.zero_add]
    funext j
    simp only [update_apply]
    grind

/-- Every primitive recursive function is computed by loop programs. -/
theorem computes_of_primrec' {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    Computes f := by
  induction hf with
  | zero => exact computes_zero
  | succ => exact computes_succ
  | get i => exact computes_get i
  | comp g _ _ hf hg => exact computes_comp g hf hg
  | prec _ _ hf hg => exact computes_prec hf hg

end Completeness

end LeanFunge
