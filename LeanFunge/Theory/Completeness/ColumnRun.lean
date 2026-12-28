/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Completeness.LayoutCells
public import Mathlib.Data.Nat.Log

/-!
# Programs in One Column

A program whose cells all sit in one column of a playfield can still loop: `|`
sends the pointer back up, and a `v` at the top of the loop turns it round. A
loop body must do nothing on the way up, so every instruction in it is followed
by `#` and a space. Going down, the `#` skips the space; going up, it skips the
instruction.

`colStep` runs such a program on its own, without the playfield, and
`run_column` carries its runs over to any playfield that holds the column. This
module then runs the column that decodes a result, `haltColumn`, up to the point
where it prints. It takes a logarithm twice, by dividing until nothing is left
and counting the divisions.

## Main definitions

* `ColState`: The pointer and stack of a program in one column.
* `stackOp`: The effect on the stack of an instruction that does nothing else.
* `colStep`: One step of a program in one column.
* `colRun`: A run of a program in one column.
* `ColReach`: Whether such a program gets from one state to another.
* `ColState.embed`: The playfield state of a column state.

## Theorems

* `refl`, `trans`: Runs chain together.
* `of_run`: A run of a given length.
* `step_column`: A column step is a playfield step.
* `run_column`: A column run is a playfield run.
* `log_loop`: Dividing until nothing is left counts the digits.
* `loop_body`: The bottom of a counting loop, from its two halves.
* `haltColumn_loop_two`, `haltColumn_loop_three`: The loops of the decoding
  column.
* `haltColumn_reach`: The decoding column takes both logarithms.
-/

@[expose] public section

namespace LeanFunge

namespace Completeness

/-- The pointer and stack of a program in one column. -/
structure ColState where
  /-- The row, counted from the top of the column. -/
  row : ℕ
  /-- Whether the pointer is moving up. -/
  up : Bool
  /-- The stack. -/
  stack : Stack

/-- The effect on the stack of an instruction that does nothing else. -/
def stackOp : Instruction → Stack → Option Stack
  | .push n, s => some (Stack.push s n)
  | .add, s => some (Stack.applyBinary (· + ·) s)
  | .sub, s => some (Stack.applyBinary (· - ·) s)
  | .mul, s => some (Stack.applyBinary (· * ·) s)
  | .div, s => some (Stack.applyBinary (· / ·) s)
  | .dup, s => some (Stack.dup s)
  | .swap, s => some (Stack.swap s)
  | .drop, s => some (Stack.drop s)
  | .nop, s => some s
  | _, _ => none

/-- One step of a program in one column. It is `none` when the instruction is not
    one that this small machine knows, or when the pointer would leave. -/
def colStep (cells : List Char) (c : ColState) : Option ColState :=
  if c.row < cells.length ∧ (c.up = true → 2 ≤ c.row) then
    match decodeChar (cells.getD c.row ' ') with
    | .trampoline => some { c with row := if c.up then c.row - 2 else c.row + 2 }
    | .down => some { c with row := c.row + 1, up := false }
    | .chooseV =>
        if c.row = 0 then none
        else some (if Stack.top c.stack = 0 then ⟨c.row + 1, false, Stack.drop c.stack⟩
          else ⟨c.row - 1, true, Stack.drop c.stack⟩)
    | i => (stackOp i c.stack).map fun s =>
        { c with row := if c.up then c.row - 1 else c.row + 1, stack := s }
  else none

/-- Run a program in one column for `n` steps. -/
def colRun (cells : List Char) : ℕ → ColState → Option ColState
  | 0, c => some c
  | n + 1, c => (colStep cells c).bind (colRun cells n)

/-- Whether a program in one column gets from one state to another. -/
def ColReach (cells : List Char) (a b : ColState) : Prop :=
  ∃ n, colRun cells n a = some b

theorem ColReach.refl (cells : List Char) (a : ColState) : ColReach cells a a :=
  ⟨0, rfl⟩

theorem ColReach.of_run {cells : List Char} {a b : ColState} (n : ℕ)
    (h : colRun cells n a = some b) : ColReach cells a b :=
  ⟨n, h⟩

theorem ColReach.trans {cells : List Char} {a b c : ColState} (h : ColReach cells a b)
    (h' : ColReach cells b c) : ColReach cells a c := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  refine ⟨n + m, ?_⟩
  induction n generalizing a with
  | zero =>
      cases hn
      rwa [Nat.zero_add]
  | succ n ih =>
      rw [Nat.succ_add]
      unfold colRun at hn ⊢
      cases hs : colStep cells a with
      | none => rw [hs] at hn; cases hn
      | some a' =>
          rw [hs] at hn
          exact ih hn

/-- The playfield state of a column state, for a column at `(D, y)`. -/
def ColState.embed {w h : ℕ} (s : State w h) (D y : ℕ) (c : ColState) : State w h :=
  { s with
    pc := (D, y + c.row)
    dir := if c.up then .up else .down
    stack := c.stack }

/-- A column step is a playfield step. -/
theorem step_column {w h : ℕ} {s : State w h} {D y : ℕ} {cells : List Char}
    (hD : D < w) (hh : y + cells.length + 1 < h) (hm : s.stringMode = false)
    (hget : ∀ r < cells.length, s.grid.get D (y + r) = cells.getD r ' ')
    {c c' : ColState} (hc : colStep cells c = some c') :
    step (c.embed s D y) = some (c'.embed s D y) := by
  obtain ⟨r, u, st⟩ := c
  unfold colStep at hc
  split at hc
  case isFalse => cases hc
  case isTrue hr =>
  obtain ⟨hr, hu⟩ := hr
  dsimp only at hr hu hc
  have hdown : ∀ q < y + cells.length + 1, stepPos w h .down (D, q) = (D, q + 1) := by
    intro q hq
    simp only [stepPos]
    rw [Nat.mod_eq_of_lt hD, Nat.mod_eq_of_lt (by omega)]
  have hup : ∀ q, 0 < q → q < h → stepPos w h .up (D, q) = (D, q - 1) := by
    intro q hq hqh
    simp only [stepPos]
    rw [Nat.mod_eq_of_lt hD, show q + h - 1 = q - 1 + h by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hd : stepPos w h .down (D, y + r) = (D, y + (r + 1)) := hdown (y + r) (by omega)
  have hd' : stepPos w h .down (D, y + (r + 1)) = (D, y + (r + 2)) :=
    hdown (y + (r + 1)) (by omega)
  unfold step ColState.embed
  dsimp only
  rw [hm, hget r hr]
  generalize decodeChar (cells.getD r ' ') = i at hc ⊢
  cases u with
  | false =>
      cases i <;> simp only [stackOp, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq, Bool.false_eq_true, ite_false] at hc
      case chooseV =>
        split at hc
        case isTrue => cases hc
        case isFalse h0 =>
        rw [Option.some.injEq] at hc
        subst hc
        by_cases hv : Stack.top st = 0
        · simp only [stepState, Direction.chooseV, hv, ite_true, hd, Bool.false_eq_true,
            ite_false]
        · simp only [stepState, Direction.chooseV, hv, ite_false, ite_true,
            hup (y + r) (by omega) (by omega), show y + (r - 1) = y + r - 1 by omega]
      all_goals
        subst hc
        simp only [stepState, hd, hd', Bool.false_eq_true, ite_false]
  | true =>
      have hu := hu rfl
      have h1 := hup (y + r) (by omega) (by omega)
      have h2 := hup (y + r - 1) (by omega) (by omega)
      rw [Nat.sub_sub] at h2
      cases i <;> simp only [stackOp, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq, ite_true] at hc
      case chooseV =>
        split at hc
        case isTrue => cases hc
        case isFalse h0 =>
        rw [Option.some.injEq] at hc
        subst hc
        by_cases hv : Stack.top st = 0
        · simp only [stepState, Direction.chooseV, hv, ite_true, hd, Bool.false_eq_true,
            ite_false]
        · simp only [stepState, Direction.chooseV, hv, ite_false, ite_true, h1,
            show y + (r - 1) = y + r - 1 by omega]
      all_goals
        subst hc
        simp only [stepState, hd, h1, h2, Bool.false_eq_true, ite_false, ite_true,
          show y + (r - 1) = y + r - 1 by omega, show y + (r - 2) = y + r - 2 by omega]

/-- A column run is a playfield run. -/
theorem run_column {w h : ℕ} {s : State w h} {D y : ℕ} {cells : List Char}
    (hD : D < w) (hh : y + cells.length + 1 < h) (hm : s.stringMode = false)
    (hget : ∀ r < cells.length, s.grid.get D (y + r) = cells.getD r ' ')
    {c c' : ColState} (hc : ColReach cells c c') :
    ∃ n, run n (c.embed s D y) = some (c'.embed s D y) := by
  obtain ⟨n, hn⟩ := hc
  refine ⟨n, ?_⟩
  induction n generalizing c with
  | zero => cases hn; rfl
  | succ n ih =>
      unfold colRun at hn
      cases hs : colStep cells c with
      | none => rw [hs] at hn; cases hn
      | some a =>
          rw [hs] at hn
          rw [Nat.add_comm n 1]
          exact run_append _ _ _ 1 n (step_column hD hh hm hget hs) (ih hn)

/-- Dividing by `b` until nothing is left counts one more than the logarithm. -/
theorem log_loop {cells : List Char} {top exit b : ℕ} (hb : 1 < b)
    (hbody : ∀ (u : Bool) (n k : ℕ), ∃ u', ColReach cells ⟨top, u, [(n : ℤ), k]⟩
      (if n / b = 0 then ⟨exit, false, [((0 : ℕ) : ℤ), (k + 1 : ℕ)]⟩
        else ⟨top, u', [((n / b : ℕ) : ℤ), (k + 1 : ℕ)]⟩))
    (u : Bool) (n k : ℕ) :
    ColReach cells ⟨top, u, [(n : ℤ), k]⟩
      ⟨exit, false, [((0 : ℕ) : ℤ), (k + Nat.log b n + 1 : ℕ)]⟩ := by
  induction n using Nat.strong_induction_on generalizing u k with
  | ind n ih =>
      obtain ⟨u', h⟩ := hbody u n k
      by_cases h0 : n / b = 0
      · rw [ite_eq_left h0] at h
        have hlt : n < b := (Nat.div_eq_zero_iff.mp h0).resolve_left (by omega)
        rwa [Nat.log_of_lt hlt]
      · rw [ite_eq_right h0] at h
        have hle : b ≤ n := by
          by_contra hlt
          exact h0 (Nat.div_eq_of_lt (by omega))
        refine h.trans ?_
        have := ih (n / b) (Nat.div_lt_self (by omega) hb) u' (k + 1)
        rwa [show k + 1 + Nat.log b (n / b) + 1 = k + Nat.log b n + 1 by
          rw [Nat.log_of_one_lt_of_le hb hle]; omega] at this

/-- The bottom of a counting loop, given the run down it and the run back up. -/
theorem loop_body {cells : List Char} {top q : ℕ} {u : Bool} {st : Stack} {n k : ℕ}
    (hdown : ColReach cells ⟨top, u, st⟩ ⟨q, false, [(n : ℤ), n, (k : ℕ)]⟩)
    (hbar : colStep cells ⟨q, false, [(n : ℤ), n, (k : ℕ)]⟩ =
      some (if (n : ℤ) = 0 then ⟨q + 1, false, [(n : ℤ), (k : ℕ)]⟩
        else ⟨q - 1, true, [(n : ℤ), (k : ℕ)]⟩))
    (hup : ColReach cells ⟨q - 1, true, [(n : ℤ), (k : ℕ)]⟩ ⟨top, true, [(n : ℤ), (k : ℕ)]⟩) :
    ColReach cells ⟨top, u, st⟩ (if n = 0 then ⟨q + 1, false, [((0 : ℕ) : ℤ), (k : ℕ)]⟩
      else ⟨top, true, [(n : ℤ), (k : ℕ)]⟩) := by
  refine hdown.trans ?_
  by_cases h0 : n = 0
  · subst h0
    exact .of_run 1 (by unfold colRun; rw [hbar]; rfl)
  · rw [ite_eq_right h0]
    rw [ite_eq_right (by exact_mod_cast h0)] at hbar
    exact ColReach.trans (.of_run 1 (by unfold colRun; rw [hbar]; rfl)) hup

/-- The first loop of the decoding column. -/
theorem haltColumn_loop_two (u : Bool) (n k : ℕ) :
    ColReach haltColumn ⟨2, u, [(n : ℤ), k]⟩
      ⟨25, false, [((0 : ℕ) : ℤ), (k + Nat.log 2 n + 1 : ℕ)]⟩ :=
  log_loop (by omega) (fun u n k => ⟨true, loop_body
    (.of_run 15 (by cases u <;> rfl)) rfl (.of_run 14 rfl)⟩) u n k

/-- The second loop of the decoding column. -/
theorem haltColumn_loop_three (u : Bool) (n k : ℕ) :
    ColReach haltColumn ⟨30, u, [(n : ℤ), k]⟩
      ⟨53, false, [((0 : ℕ) : ℤ), (k + Nat.log 3 n + 1 : ℕ)]⟩ :=
  log_loop (by omega) (fun u n k => ⟨true, loop_body
    (.of_run 15 (by cases u <;> rfl)) rfl (.of_run 14 rfl)⟩) u n k

/-- The decoding column takes a base-2 logarithm and then a base-3 one, and stops
    just before it prints. -/
theorem haltColumn_reach (n : ℕ) :
    ColReach haltColumn ⟨0, false, [(n : ℤ)]⟩
      ⟨56, false, [(Nat.log 3 (Nat.log 2 n) : ℕ)]⟩ := by
  have h1 : ColReach haltColumn ⟨0, false, [(n : ℤ)]⟩ ⟨2, false, [(n : ℤ), (0 : ℕ)]⟩ :=
    .of_run 2 rfl
  have h2 : ColReach haltColumn ⟨25, false, [((0 : ℕ) : ℤ), (0 + Nat.log 2 n + 1 : ℕ)]⟩
      ⟨30, false, [((0 + Nat.log 2 n + 1 : ℕ) : ℤ) - 1, (0 : ℕ)]⟩ := .of_run 5 rfl
  have h3 : ColReach haltColumn
      ⟨53, false, [((0 : ℕ) : ℤ), (0 + Nat.log 3 (Nat.log 2 n) + 1 : ℕ)]⟩
      ⟨56, false, [((0 + Nat.log 3 (Nat.log 2 n) + 1 : ℕ) : ℤ) - 1]⟩ := .of_run 3 rfl
  have hsub : ∀ m : ℕ, ((0 + m + 1 : ℕ) : ℤ) - 1 = m := fun m => by omega
  rw [hsub] at h2 h3
  exact h1.trans ((haltColumn_loop_two _ _ _).trans
    (h2.trans ((haltColumn_loop_three _ _ _).trans h3)))

end Completeness

end LeanFunge
