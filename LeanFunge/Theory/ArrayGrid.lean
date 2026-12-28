/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Core.Grid
public import LeanFunge.Theory.Random
public import LeanFunge.Theory.Run.Grid

/-!
# Array-Backed Playfields

The command-line interpreter keeps its playfield in an array, because every
`Grid.put` wraps the cell function in another closure and would slow down later
reads. The theorems here show that this is invisible: the array-backed
playfield is *equal* to the one the semantics produces, at every step.

## Main definitions

* `writeArray`: Apply an optional write to an array of cells.

## Theorems

* `ofArray_toArray`: Moving a playfield into an array gives the same playfield.
* `size_toArray`: The array holds one character per cell.
* `size_writeArray`: Writing keeps the array's size.
* `cell_index_lt`: The index of an in-range cell is in bounds.
* `cell_index_inj`: Distinct in-range cells have distinct indices.
* `put_ofArray`: `putArray` implements `put`.
* `step_grid_ofArray`: Mirroring a step's write in the array gives the
  playfield that the step produces.
* `stepChoice_grid_ofArray`: The same, whichever direction a `?` takes.
-/

@[expose] public section

namespace LeanFunge

/-- Apply an optional write to an array of cells. -/
def writeArray (w h : ℕ) (cells : Array Char) : Option (ℕ × ℕ × Char) → Array Char
  | none => cells
  | some (x, y, c) => Grid.putArray w h cells x y c

/-- The array holds one character per cell. -/
theorem size_toArray (g : Grid w h) : g.toArray.size = w * h :=
  Array.size_ofFn

/-- Writing keeps the array's size. -/
theorem size_writeArray (w h : ℕ) (cells : Array Char) (wt : Option (ℕ × ℕ × Char)) :
    (writeArray w h cells wt).size = cells.size := by
  rcases wt with _ | ⟨x, y, c⟩
  · rfl
  · exact Array.size_setIfInBounds

/-- The index of an in-range cell is in bounds. -/
theorem cell_index_lt {w h x y : ℕ} (hx : x < w) (hy : y < h) : y * w + x < w * h := by
  calc y * w + x < y * w + w := Nat.add_lt_add_left hx _
    _ = (y + 1) * w := (Nat.succ_mul y w).symm
    _ ≤ h * w := Nat.mul_le_mul_right w hy
    _ = w * h := Nat.mul_comm h w

/-- Distinct in-range cells have distinct indices. -/
theorem cell_index_inj {w x y x' y' : ℕ} (hx : x < w) (hx' : x' < w)
    (heq : y * w + x = y' * w + x') : x = x' ∧ y = y' := by
  have hw : 0 < w := Nat.zero_lt_of_lt hx
  have hmod := congrArg (· % w) heq
  have hdiv := congrArg (· / w) heq
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at hmod
  simp only [Nat.add_comm _ x, Nat.add_comm _ x', Nat.add_mul_div_right _ _ hw,
    Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hx', Nat.zero_add] at hdiv
  exact ⟨hmod, hdiv⟩

/-- Moving a playfield into an array gives the same playfield. -/
theorem ofArray_toArray (g : Grid w h) : Grid.ofArray g.toArray g = g := by
  apply congrArg (fun f : ℕ → ℕ → Char => ({ cells := f } : Grid w h))
  funext y x
  by_cases hin : x < w ∧ y < h
  · have hw : 0 < w := Nat.zero_lt_of_lt hin.1
    have hdiv : (y * w + x) / w = y := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hin.1, Nat.zero_add]
    have hmod : (y * w + x) % w = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hin.1]
    unfold Grid.toArray
    rw [ite_eq_left hin, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
      dite_eq_left (cell_index_lt hin.1 hin.2), Option.getD_some]
    change g.cells ((y * w + x) / w) ((y * w + x) % w) = g.cells y x
    rw [hdiv, hmod]
  · exact ite_eq_right hin

/-- `putArray` implements `put`. -/
theorem put_ofArray (hw : 0 < w) (hh : 0 < h) (cells : Array Char)
    (hsize : cells.size = w * h) (outside : Grid w h) (x y : ℕ) (c : Char) :
    Grid.put (Grid.ofArray cells outside) x y c
      = Grid.ofArray (Grid.putArray w h cells x y c) outside := by
  apply congrArg (fun f : ℕ → ℕ → Char => ({ cells := f } : Grid w h))
  funext yy xx
  have hx := Nat.mod_lt x hw
  have hy := Nat.mod_lt y hh
  unfold Grid.ofArray Grid.putArray
  dsimp only
  by_cases hin : xx < w ∧ yy < h
  · rw [ite_eq_left hin, ite_eq_left hin, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds]
    by_cases heq : xx = x % w ∧ yy = y % h
    · rw [ite_eq_left heq, heq.1, heq.2, ite_eq_left rfl, ite_eq_left (hsize ▸ cell_index_lt hx hy),
        Option.getD_some]
    · rw [ite_eq_right heq, ite_eq_right]
      intro hidx
      have hcell := cell_index_inj hx hin.1 hidx
      exact heq ⟨hcell.1.symm, hcell.2.symm⟩
  · rw [ite_eq_right hin, ite_eq_right hin, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact hin ⟨hx, hy⟩

/-- Mirroring a step's write in the array gives the playfield that the step
    produces. With `ofArray_toArray` for the start of a run, this shows that an
    interpreter keeping its playfield in an array follows the semantics
    exactly. -/
theorem step_grid_ofArray {s s' : State w h} (hw : 0 < w) (hh : 0 < h)
    (cells : Array Char) (hsize : cells.size = w * h) (outside : Grid w h)
    (hgrid : s.grid = Grid.ofArray cells outside) (hstep : step s = some s') :
    s'.grid = Grid.ofArray (writeArray w h cells (stepWrite s)) outside := by
  rw [step_grid_applyWrite hstep, hgrid]
  rcases stepWrite s with _ | ⟨x, y, c⟩
  · rfl
  · exact put_ofArray hw hh cells hsize outside x y c

/-- Mirroring a step's write in the array gives the playfield that the step
    produces, whichever direction a `?` takes. -/
theorem stepChoice_grid_ofArray {s s' : State w h} (hw : 0 < w) (hh : 0 < h)
    (d : Direction) (cells : Array Char) (hsize : cells.size = w * h)
    (outside : Grid w h) (hgrid : s.grid = Grid.ofArray cells outside)
    (hstep : stepChoice d s = some s') :
    s'.grid = Grid.ofArray (writeArray w h cells (stepWrite s)) outside := by
  unfold stepChoice at hstep
  by_cases hr : atRandom s = true
  · obtain ⟨hm, hcell⟩ := (atRandom_iff s).mp hr
    have hwrite : stepWrite s = none := by
      unfold stepWrite
      simp only [hm, hcell, Bool.false_eq_true, reduceCtorEq, ↓reduceIte]
    rw [ite_eq_left hr] at hstep
    injection hstep with hs'
    rw [← hs', hwrite]
    exact hgrid
  · rw [ite_eq_right hr] at hstep
    exact step_grid_ofArray hw hh cells hsize outside hgrid hstep

end LeanFunge
