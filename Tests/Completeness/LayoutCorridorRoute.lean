/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Completeness.LayoutCorridor

/-!
# Corridor Route Tests
-/

@[expose] public section

namespace LeanFunge.Tests

open LeanFunge
open LeanFunge.Completeness

/-- A `decz` jump edge routes the pointer up, across, and down to its target. -/
example :
    ((run 20 { State.init (playfieldOf ['1'] layoutProgram) with
        pc := (8, 5), dir := .up }).map (fun s => s.pc))
      = some (12, 13) := by
  let S : State (playfieldWidth layoutProgram) (playfieldHeight layoutProgram) :=
    { State.init (playfieldOf ['1'] layoutProgram) with pc := (8, 5), dir := .up }
  change ((run ((blockRow layoutProgram 1 - 1)
      + (if entryColumn layoutProgram 3 ≥ branchColumn layoutProgram 1 then
           entryColumn layoutProgram 3 - branchColumn layoutProgram 1
         else branchColumn layoutProgram 1 - entryColumn layoutProgram 3)
      + (blockRow layoutProgram 3 - 1 - 1)) S).map (fun s => s.pc)) = some (12, 13)
  have hwell : wellFormed layoutProgram := by
    unfold wellFormed
    intro i hi c k hk
    change i < 4 at hi
    interval_cases i <;> rcases hk with hk | hk <;> cases hk
    decide
  have h := corridor_run layoutProgram 1 3 0 (by decide) (by decide) hwell
    (by decide) S rfl (by decide) rfl rfl
  simp only [h, Option.map]
  decide

/-- A `jump` edge to an earlier block routes the pointer up and left. -/
example :
    ((run 4 { State.init (playfieldOf ['1'] [.jump 0, .halt]) with
        pc := (2, 1), dir := .up }).map (fun s => s.pc))
      = some (1, 2) := by
  let prog : CMProgram := [.jump 0, .halt]
  let S : State (playfieldWidth prog) (playfieldHeight prog) :=
    { State.init (playfieldOf ['1'] prog) with pc := (2, 1), dir := .up }
  change ((run ((blockRow prog 0 - 0)
      + (if entryColumn prog 0 ≥ branchColumn prog 0 then
           entryColumn prog 0 - branchColumn prog 0
         else branchColumn prog 0 - entryColumn prog 0)
      + (blockRow prog 0 - 0 - 1)) S).map (fun s => s.pc)) = some (1, 2)
  have hwell : wellFormed prog := by
    unfold wellFormed
    intro i hi c k hk
    change i < 2 at hi
    interval_cases i <;> rcases hk with hk | hk <;> cases hk
    decide
  have h := corridor_run prog 0 0 0 (by decide) (by decide) hwell
    (by decide) S rfl (by decide) rfl rfl
  simp only [h, Option.map]
  decide

end LeanFunge.Tests
