/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Mathlib.Data.Nat.Notation

/-!
# The Playfield

## Main definitions

* `Grid`: A `w`×`h` playfield of characters.
* `Grid.wrapCoord`: Wrap a signed coordinate onto the torus.
* `Grid.get`: Read the cell at wrapped coordinates.
* `Grid.put`: Write a character at wrapped coordinates.
* `Grid.space`: The all-space playfield.
* `Grid.ofRows`: Build a playfield from a list of rows.
* `Grid.ofArray`: A playfield whose in-range cells are read from an array.
* `Grid.toArray`: The in-range cells of a playfield as an array.
* `Grid.putArray`: The array counterpart of `Grid.put`.
-/

@[expose] public section

namespace LeanFunge

/-- A playfield: an infinite function of cells, with accessors that reduce
    coordinates modulo the `w`×`h` size. -/
structure Grid (w h : ℕ) where
  /-- The raw cell function, indexed by row then column. -/
  cells : ℕ → ℕ → Char

namespace Grid

/-- Wrap a signed coordinate into `0, …, n - 1`. The remainder is Euclidean, so
    `-1` addresses the last cell rather than being clamped to the first. -/
def wrapCoord (n : ℕ) (x : Int) : ℕ :=
  Int.toNat (x % (n : Int))

/-- Read the cell at `(x, y)`, wrapping into the `w`×`h` playfield. -/
def get (g : Grid w h) (x y : ℕ) : Char :=
  g.cells (y % h) (x % w)

/-- Write a character at `(x, y)` (wrapped). -/
def put (g : Grid w h) (x y : ℕ) (c : Char) : Grid w h :=
  { cells := fun yy xx => if xx = x % w ∧ yy = y % h then c else g.cells yy xx }

/-- The all-space playfield. -/
def space (w h : ℕ) : Grid w h :=
  { cells := fun _ _ => ' ' }

/-- Build a playfield from a list of rows; missing cells are spaces. -/
def ofRows (w h : ℕ) (rows : List (List Char)) : Grid w h :=
  { cells := fun y x => (rows.getD y []).getD x ' ' }

/-- A playfield whose in-range cells are read from `cells`, row by row, and
    whose out-of-range cells are those of `outside`. -/
@[noinline]
def ofArray (cells : Array Char) (outside : Grid w h) : Grid w h :=
  { cells := fun y x =>
      if x < w ∧ y < h then cells.getD (y * w + x) ' ' else outside.cells y x }

/-- The in-range cells of a playfield, row by row. -/
def toArray (g : Grid w h) : Array Char :=
  Array.ofFn fun i : Fin (w * h) => g.cells (i / w) (i % w)

/-- The array counterpart of `put`: write a character at `(x, y)` (wrapped). -/
def putArray (w h : ℕ) (cells : Array Char) (x y : ℕ) (c : Char) : Array Char :=
  cells.setIfInBounds (y % h * w + x % w) c

end Grid

end LeanFunge
