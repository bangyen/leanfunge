/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Batteries.Data.Char.Basic
public import LeanFunge.Core.Grid
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Notation

/-!
# Playfield Algebra

## Theorems

* `wrapCoord_of_nonneg`: A non-negative coordinate wraps by `ℕ` remainder.
* `wrapCoord_neg_one`: Coordinate `-1` is the last cell.
* `wrapCoord_add_size`: Shifting a coordinate by the size changes nothing.
* `wrapCoord_lt`: A wrapped coordinate is in range.
* `get_put_self`: Reading a cell immediately after writing returns the value.
* `put_put`: Writing twice is the same as writing only the last value.
* `get_put_other`: Writing to one cell does not disturb distinct cells.
* `put_get_roundtrip`: A value written by `p` is read back by `g`.
* `put_get_wrapped`: `put` writes the wrapped cell, and `get` at the wrapped
  coordinates reads it back.
* `ofRows_cells_out_of_rows`: Missing rows are spaces.
* `ofRows_cells_out_of_col`: Missing cells in a row are spaces.
* `get_eq_get_mod`: Reading a cell ignores any out-of-range coordinates.
-/

@[expose] public section

namespace LeanFunge
namespace Grid

/-- A non-negative coordinate wraps by the ordinary remainder. -/
theorem wrapCoord_of_nonneg (n : ℕ) {x : Int} (hx : 0 ≤ x) :
    wrapCoord n x = Int.toNat x % n := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  rfl

/-- Coordinate `-1` is the last cell. -/
theorem wrapCoord_neg_one {n : ℕ} (hn : 0 < n) : wrapCoord n (-1) = n - 1 := by
  unfold wrapCoord
  have h : (-1 : Int) % (n : Int) = (n : Int) - 1 := by
    rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  omega

/-- Shifting a coordinate by the playfield size addresses the same cell. -/
theorem wrapCoord_add_size (n : ℕ) (x : Int) :
    wrapCoord n (x + n) = wrapCoord n x := by
  unfold wrapCoord
  rw [Int.add_emod_right]

/-- A wrapped coordinate is in range. -/
theorem wrapCoord_lt {n : ℕ} (hn : 0 < n) (x : Int) : wrapCoord n x < n := by
  unfold wrapCoord
  have h0 := Int.emod_nonneg x (show (n : Int) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos x (show (0 : Int) < n by omega)
  omega

/-- Reading a cell immediately after writing returns the value. -/
theorem get_put_self (g : Grid w h) (x y : ℕ) (c : Char) :
    Grid.get (Grid.put g x y c) x y = c := by
  unfold Grid.get Grid.put
  change (if (x % w) = x % w ∧ (y % h) = y % h then c else g.cells (y % h) (x % w)) = c
  exact dite_eq_left ⟨rfl, rfl⟩

/-- Writing twice is the same as writing only the last value. -/
theorem put_put (g : Grid w h) (x y : ℕ) (c1 c2 : Char) :
    Grid.put (Grid.put g x y c1) x y c2 = Grid.put g x y c2 := by
  apply congrArg (fun f : ℕ → ℕ → Char => ({ cells := f } : Grid w h))
  funext yy xx
  let p : Prop := xx = x % w ∧ yy = y % h
  change (if p then c2 else (if p then c1 else g.cells yy xx)) =
    (if p then c2 else g.cells yy xx)
  by_cases hc : p
  · have h1 : (if p then c2 else (if p then c1 else g.cells yy xx)) = c2 := dite_eq_left hc
    have h2 : (if p then c2 else g.cells yy xx) = c2 := dite_eq_left hc
    exact h1.trans h2.symm
  · have h1 : (if p then c2 else (if p then c1 else g.cells yy xx)) = g.cells yy xx :=
      (dite_eq_right hc).trans (dite_eq_right hc)
    have h2 : (if p then c2 else g.cells yy xx) = g.cells yy xx := dite_eq_right hc
    exact h1.trans h2.symm

/-- Writing to one cell does not disturb distinct cells. -/
theorem get_put_other (g : Grid w h) (x1 y1 x2 y2 : ℕ) (c : Char)
    (hdist : x1 % w ≠ x2 % w ∨ y1 % h ≠ y2 % h) :
    Grid.get (Grid.put g x2 y2 c) x1 y1 = Grid.get g x1 y1 := by
  unfold Grid.get Grid.put
  let q : Prop := x1 % w = x2 % w ∧ y1 % h = y2 % h
  change (if q then c else g.cells (y1 % h) (x1 % w)) = g.cells (y1 % h) (x1 % w)
  by_cases hx : x1 % w = x2 % w
  · have hy : y1 % h ≠ y2 % h := by
      intro hEq
      rcases hdist with h | h
      · exact h hx
      · exact h hEq
    have hne : ¬ q := by
      intro hAnd
      exact hy hAnd.2
    exact dite_eq_right hne
  · have hne : ¬ q := by
      intro hAnd
      exact hx hAnd.1
    exact dite_eq_right hne

/-- The cell written by `p` holds the character `Char.ofNat (Int.toNat v)`, and
    `g` reading it back recovers the value `v` for a valid non-negative code:
    the interpreter's `p`/`g` round-trip. -/
theorem put_get_roundtrip {w h : ℕ} (g : Grid w h) (y x v : Int)
    (hvalid : (Int.toNat v).isValidChar) (hv : 0 ≤ v) :
    Int.ofNat
        ((Grid.put g (Grid.wrapCoord w x) (Grid.wrapCoord h y)
          (Char.ofNat (Int.toNat v))).get (Grid.wrapCoord w x)
            (Grid.wrapCoord h y)).toNat = v := by
  have hcode :
      (Grid.put g (Grid.wrapCoord w x) (Grid.wrapCoord h y)
        (Char.ofNat (Int.toNat v))).get (Grid.wrapCoord w x)
        (Grid.wrapCoord h y) = Char.ofNat (Int.toNat v) :=
    Grid.get_put_self g (Grid.wrapCoord w x) (Grid.wrapCoord h y) (Char.ofNat (Int.toNat v))
  rw [hcode]
  rw [Char.toNat_ofNat (Int.toNat v), ite_eq_left hvalid]
  change (Int.toNat v : Int) = v
  rw [Int.ofNat_toNat v]
  omega

/-- `put` writes the wrapped cell: `get` at the wrapped coordinates reads the
    stored value. -/
theorem put_get_wrapped (g : Grid w h) (x y : ℕ) (c : Char) :
    Grid.get (Grid.put g x y c) (x % w) (y % h) = c := by
  unfold Grid.get Grid.put
  have hx : (x % w) % w = x % w := Nat.mod_mod _ _
  have hy : (y % h) % h = y % h := Nat.mod_mod _ _
  rw [hx, hy]
  change (if (x % w) = x % w ∧ (y % h) = y % h then c else g.cells (y % h) (x % w)) = c
  exact dite_eq_left ⟨rfl, rfl⟩

/-- A playfield built by `ofRows` treats rows beyond the given list as spaces. -/
theorem ofRows_cells_out_of_rows (rows : List (List Char)) (hy : rows.length ≤ y) :
    (Grid.ofRows w h rows).cells y x = ' ' := by
  unfold Grid.ofRows
  change (rows.getD y []).getD x ' ' = ' '
  have h1 : rows.getD y [] = [] :=
    List.getD_eq_default (l := rows) (n := y) (d := []) hy
  rw [h1]
  rfl

/-- A playfield built by `ofRows` treats cells beyond a row's width as spaces. -/
theorem ofRows_cells_out_of_col (row : List Char) (hx : row.length ≤ x) :
    (List.getD row x ' ' : Char) = ' ' := by
  exact List.getD_eq_default (l := row) (n := x) (d := ' ') hx

end Grid

/-- Reading a cell ignores any out-of-range part of the coordinates: the
    playfield is a torus, so a pointer outside the grid still reads the
    wrapped cell. -/
theorem get_eq_get_mod (g : Grid w h) (x y : ℕ) :
    g.get x y = g.get (x % w) (y % h) := by
  unfold Grid.get
  simp only [Nat.mod_mod]

end LeanFunge
