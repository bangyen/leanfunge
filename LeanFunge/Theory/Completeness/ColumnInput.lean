/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Completeness.ColumnRun

/-!
# The Column That Encodes the Input

`inputColumn` is a program for column zero of a compiled playfield. It reads a
decimal number `n` and leaves `2 ^ 3 ^ n` on the stack, by multiplying a one by
three, and then a one by two, the right number of times.

Its last instruction changes its own first cell from `v` to `>`. The pointer
then falls off the bottom of the playfield, comes back in at the top, and leaves
the column to the right, where the compiled machine starts.

## Main definitions

* `inputColumn`: The program.

## Theorems

* `inputColumn_length`: Its length.
* `pow_loop`: Multiplying by `b` until a counter runs out gives a power of `b`.
* `cast_succ_sub_one`: Counting down by one.
* `inputColumn_loop_three`, `inputColumn_loop_two`: The loops of the column.
* `inputColumn_reach`: The run from just after the read to just before the write.
-/

@[expose] public section

namespace LeanFunge

namespace Completeness

/-- Reads `n` and leaves `2 ^ 3 ^ n`. -/
def inputColumn : List Char :=
  "v&1+1\\v\\# 3# *# \\# 1# -# :# |$3/1+1\\v\\# 2# *# \\# 1# -# :# |$2/78*6+00p".toList

theorem inputColumn_length : inputColumn.length = 70 := by
  decide

/-- Multiplying by `b` until a counter runs out gives a power of `b`. -/
theorem pow_loop {cells : List Char} {top exit b : ℕ}
    (hbody : ∀ (u : Bool) (a n : ℕ), ColReach cells ⟨top, u, [((n + 1 : ℕ) : ℤ), a]⟩
      (if n = 0 then ⟨exit, false, [((0 : ℕ) : ℤ), (a * b : ℕ)]⟩
        else ⟨top, true, [(n : ℤ), (a * b : ℕ)]⟩))
    (u : Bool) (a n : ℕ) : ColReach cells ⟨top, u, [((n + 1 : ℕ) : ℤ), a]⟩
      ⟨exit, false, [((0 : ℕ) : ℤ), (a * b ^ (n + 1) : ℕ)]⟩ := by
  induction n generalizing u a with
  | zero => simpa only [ite_true, Nat.zero_add, pow_one] using hbody u a 0
  | succ n ih =>
      have h := hbody u a (n + 1)
      rw [ite_eq_right (Nat.succ_ne_zero n)] at h
      have h' := h.trans (ih true (a * b))
      rwa [Nat.mul_assoc, ← Nat.pow_succ'] at h'

/-- Counting down by one. -/
theorem cast_succ_sub_one (n : ℕ) : ((n + 1 : ℕ) : ℤ) - 1 = n := by
  omega

/-- The first loop of the encoding column. -/
theorem inputColumn_loop_three (u : Bool) (a n : ℕ) :
    ColReach inputColumn ⟨6, u, [((n + 1 : ℕ) : ℤ), a]⟩
      ⟨29, false, [((0 : ℕ) : ℤ), (a * 3 ^ (n + 1) : ℕ)]⟩ := by
  refine pow_loop (fun u a n => loop_body ?_ rfl (.of_run 14 rfl)) u a n
  rw [← cast_succ_sub_one n]
  exact .of_run 15 (by cases u <;> rfl)

/-- The second loop of the encoding column. -/
theorem inputColumn_loop_two (u : Bool) (a n : ℕ) :
    ColReach inputColumn ⟨36, u, [((n + 1 : ℕ) : ℤ), a]⟩
      ⟨59, false, [((0 : ℕ) : ℤ), (a * 2 ^ (n + 1) : ℕ)]⟩ := by
  refine pow_loop (fun u a n => loop_body ?_ rfl (.of_run 14 rfl)) u a n
  rw [← cast_succ_sub_one n]
  exact .of_run 15 (by cases u <;> rfl)

/-- The encoding column, from just after it has read `n` to just before it writes
    `>`, the character 62, at the origin. -/
theorem inputColumn_reach (n : ℕ) :
    ColReach inputColumn ⟨2, false, [(n : ℤ)]⟩
      ⟨69, false, [0, 0, 62, ((2 ^ 3 ^ n : ℕ) : ℤ)]⟩ := by
  have h1 : ColReach inputColumn ⟨2, false, [(n : ℤ)]⟩
      ⟨6, false, [((n + 1 : ℕ) : ℤ), (1 : ℕ)]⟩ := .of_run 4 rfl
  have h2 : ColReach inputColumn ⟨29, false, [((0 : ℕ) : ℤ), (1 * 3 ^ (n + 1) : ℕ)]⟩
      ⟨36, false, [((1 * 3 ^ (n + 1) / 3 + 1 : ℕ) : ℤ), (1 : ℕ)]⟩ := .of_run 7 rfl
  have h3 : ColReach inputColumn ⟨59, false, [((0 : ℕ) : ℤ), (1 * 2 ^ (3 ^ n + 1) : ℕ)]⟩
      ⟨69, false, [0, 0, 62, ((1 * 2 ^ (3 ^ n + 1) / 2 : ℕ) : ℤ)]⟩ := .of_run 10 rfl
  rw [Nat.one_mul, Nat.pow_succ, Nat.mul_div_cancel _ (by omega)] at h2 h3
  have h4 := inputColumn_loop_three false 1 n
  have h5 := inputColumn_loop_two false 1 (3 ^ n)
  rw [Nat.one_mul, Nat.pow_succ] at h4 h5
  exact h1.trans (h4.trans (h2.trans (h5.trans h3)))

end Completeness

end LeanFunge
