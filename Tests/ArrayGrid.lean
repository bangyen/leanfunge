/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.ArrayGrid

/-!
# Array-Backed Playfield Tests
-/

@[expose] public section

namespace LeanFunge.Tests

example (g : Grid w h) : Grid.ofArray g.toArray g = g :=
  ofArray_toArray g

example (hw : 0 < w) (hh : 0 < h) (cells : Array Char) (hsize : cells.size = w * h)
    (outside : Grid w h) (x y : ℕ) (c : Char) :
    Grid.put (Grid.ofArray cells outside) x y c
      = Grid.ofArray (Grid.putArray w h cells x y c) outside :=
  put_ofArray hw hh cells hsize outside x y c

example {s s' : State w h} (hw : 0 < w) (hh : 0 < h) (cells : Array Char)
    (hsize : cells.size = w * h) (outside : Grid w h)
    (hgrid : s.grid = Grid.ofArray cells outside) (hstep : step s = some s') :
    s'.grid = Grid.ofArray (writeArray w h cells (stepWrite s)) outside :=
  step_grid_ofArray hw hh cells hsize outside hgrid hstep

example {s s' : State w h} (hw : 0 < w) (hh : 0 < h) (d : Direction)
    (cells : Array Char) (hsize : cells.size = w * h) (outside : Grid w h)
    (hgrid : s.grid = Grid.ofArray cells outside) (hstep : stepChoice d s = some s') :
    s'.grid = Grid.ofArray (writeArray w h cells (stepWrite s)) outside :=
  stepChoice_grid_ofArray hw hh d cells hsize outside hgrid hstep

end LeanFunge.Tests
