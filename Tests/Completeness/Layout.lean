/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Completeness.Layout

/-!
# Block Layout Geometry Tests
-/

@[expose] public section

namespace LeanFunge.Tests

open LeanFunge.Completeness

example (instr : CMInstr) : 1 ≤ blockWidth instr :=
  blockWidth_pos instr

example (instr : CMInstr) : 1 ≤ blockHeight instr :=
  blockHeight_pos instr

example (prog : CMProgram) (i : ℕ) :
    entryColumn prog (i + 1) = entryColumn prog i + blockWidth (prog.getD i .halt) :=
  entryColumn_succ prog i

example (prog : CMProgram) (i : ℕ) :
    blockRow prog (i + 1) = blockRow prog i + blockHeight (prog.getD i .halt) :=
  blockRow_succ prog i

example (prog : CMProgram) {i j : ℕ} (h : i < j) : entryColumn prog i < entryColumn prog j :=
  entryColumn_strict_mono prog h

example (prog : CMProgram) {i j : ℕ} (h : i < j) : blockRow prog i < blockRow prog j :=
  blockRow_strict_mono prog h

example : (playfieldOf ['1'] layoutProgram).get 1 4 = '>' :=
  layout_entry

example : (playfieldOf ['1'] layoutProgram).get 8 6 = '|' :=
  layout_decz_branch

example : (playfieldOf ['1'] layoutProgram).get 9 9 = 'v' :=
  layout_jog

example : (playfieldOf ['1'] layoutProgram).get 12 13 = '0' :=
  layout_halt

end LeanFunge.Tests
