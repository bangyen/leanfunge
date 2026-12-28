/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Grid

/-!
# Grid Tests
-/

@[expose] public section

namespace LeanFunge.Tests

open LeanFunge

example (n : ℕ) {x : Int} (hx : 0 ≤ x) : Grid.wrapCoord n x = Int.toNat x % n :=
  Grid.wrapCoord_of_nonneg n hx

example {n : ℕ} (hn : 0 < n) : Grid.wrapCoord n (-1) = n - 1 :=
  Grid.wrapCoord_neg_one hn

example (n : ℕ) (x : Int) : Grid.wrapCoord n (x + n) = Grid.wrapCoord n x :=
  Grid.wrapCoord_add_size n x

example {n : ℕ} (hn : 0 < n) (x : Int) : Grid.wrapCoord n x < n :=
  Grid.wrapCoord_lt hn x

example (g : Grid w h) (x y : ℕ) (c : Char) :
    Grid.get (Grid.put g x y c) x y = c :=
  Grid.get_put_self g x y c

example (g : Grid w h) (x y : ℕ) (c1 c2 : Char) :
    Grid.put (Grid.put g x y c1) x y c2 = Grid.put g x y c2 :=
  Grid.put_put g x y c1 c2

example (g : Grid w h) (x1 y1 x2 y2 : ℕ) (c : Char)
    (hdist : x1 % w ≠ x2 % w ∨ y1 % h ≠ y2 % h) :
    Grid.get (Grid.put g x2 y2 c) x1 y1 = Grid.get g x1 y1 :=
  Grid.get_put_other g x1 y1 x2 y2 c hdist

example (rows : List (List Char)) (hy : rows.length ≤ y) :
    (Grid.ofRows w h rows).cells y x = ' ' :=
  Grid.ofRows_cells_out_of_rows rows hy

example (row : List Char) (hx : row.length ≤ x) :
    (List.getD row x ' ' : Char) = ' ' :=
  Grid.ofRows_cells_out_of_col row hx

example (g : Grid w h) (y x v : Int) (hvalid : (Int.toNat v).isValidChar) (hv : 0 ≤ v) :
    Int.ofNat
        ((Grid.put g (Grid.wrapCoord w x) (Grid.wrapCoord h y)
          (Char.ofNat (Int.toNat v))).get (Grid.wrapCoord w x)
            (Grid.wrapCoord h y)).toNat = v :=
  Grid.put_get_roundtrip g y x v hvalid hv

example (g : Grid w h) (x y : ℕ) (c : Char) :
    Grid.get (Grid.put g x y c) (x % w) (y % h) = c :=
  Grid.put_get_wrapped g x y c

example {w h : ℕ} (g : Grid w h) (x y : ℕ) : g.get x y = g.get (x % w) (y % h) :=
  get_eq_get_mod g x y

end LeanFunge.Tests
