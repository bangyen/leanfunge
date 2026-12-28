/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Completeness.LayoutRows
public import LeanFunge.Theory.Completeness.LayoutSimulation
public import LeanFunge.Theory.StepOps

/-!
# The Boot Prelude

`State.init` starts the interpreter at the origin, facing right, with an empty
stack; `playfieldStart` starts it at a block entry, facing down, carrying the
encoded machine state. The undecidability reduction has to begin from the
former (see `UNDECIDABILITY.md`), so the compiled playfield carries a prelude
that bridges the two.

The prelude is a program in column 0, which `entryColumn` is re-based to leave
free, and a `v` on row 0 at block 0's entry column. The program leaves the
encoded start state on the stack, and the `v` turns the pointer down into the
shared descent that every corridor into block 0 already uses.

The program is a parameter of the layout, called `boot`. Here it is the single
cell `1`, which pushes `encodeState (startCM 0 0)`. `LayoutInput` uses a longer
one that reads the start state from the input.

These lemmas need `wellPlaced` rather than `wellFormed`. A block's exit `v`
deliberately sits in its *successor's* entry column, so the strict column bound
holds only when the last instruction is a `halt` — which is exactly what
`wellPlaced` adds, and what `wellPlaced_normalize` supplies downstream.

## Theorems

* `blockCellList_col_lt`: Every block cell sits inside the playfield width.
* `playfield_column_zero`: Column zero holds the boot program and is otherwise
  empty.
* `boot_run`: The turn beside column zero leads to `playfieldStart`.
* `boot_halts_iff`: The compiled playfield halts exactly when the machine does.
* `step_push_one`: Pushing the digit one.
-/

@[expose] public section

namespace LeanFunge

namespace Completeness

variable {boot : List Char}

open Grid

/-- Every block cell of a well-placed program sits inside the playfield width.
    The exit `v` of an `inc` or `decz` block sits at its successor's entry
    column, so the bound is strict only because a well-placed program ends in a
    `halt` and those blocks are therefore never last. -/
theorem blockCellList_col_lt (prog : CMProgram) (j : ℕ) (c : (ℕ × ℕ) × Char)
    (hj : j < prog.length) (hwp : wellPlaced prog) (hc : c ∈ blockCellList prog j) :
    c.1.1 < playfieldWidth prog := by
  obtain ⟨hwell, hlast⟩ := hwp
  have hnext : entryColumn prog j + blockWidth (prog.getD j .halt)
      ≤ playfieldWidth prog := by
    rw [← entryColumn_succ]
    unfold playfieldWidth
    rcases Nat.lt_or_ge (j + 1) prog.length with hlt | hge
    · exact le_of_lt (entryColumn_strict_mono prog hlt)
    · have heq : j + 1 = prog.length := by omega
      rw [heq]
  have hep := entryColumn_pos prog j
  -- a non-halt block is never last, so its exit column is strictly inside
  have hstrict : prog.getD j .halt ≠ .halt →
      entryColumn prog j + blockWidth (prog.getD j .halt) < playfieldWidth prog := by
    intro hne
    have hj1 : j + 1 < prog.length := by
      rcases hlast j hj with h | h
      · exact absurd h hne
      · exact h
    rw [← entryColumn_succ]
    unfold playfieldWidth
    exact entryColumn_strict_mono prog hj1
  unfold blockCellList at hc
  cases hget : prog.getD j .halt with
  | inc cc =>
      have hs : entryColumn prog j + 3 < playfieldWidth prog := by
        have hst := hstrict (by rw [hget]; exact fun h => CMInstr.noConfusion h)
        rw [hget] at hst
        simpa only [blockWidth] using hst
      simp only [hget, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h | h | h <;> subst h <;> simp only [] <;> omega
  | halt =>
      rw [hget] at hnext
      simp only [blockWidth] at hnext
      simp only [hget] at hc
      have := (columnCells_mem hc).1
      omega
  | jump k =>
      have hk : k < prog.length := hwell j hj 0 k (Or.inr hget)
      have hek : entryColumn prog k < playfieldWidth prog := by
        unfold playfieldWidth; exact entryColumn_strict_mono prog hk
      rw [hget] at hnext
      simp only [blockWidth] at hnext
      simp only [hget, corridorCells, blockWidth, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h | h | h <;> subst h <;> simp only [] <;> omega
  | decz cc k =>
      have hk : k < prog.length := hwell j hj cc k (Or.inl hget)
      have hek : entryColumn prog k < playfieldWidth prog := by
        unfold playfieldWidth; exact entryColumn_strict_mono prog hk
      have hs : entryColumn prog j + 5 < playfieldWidth prog := by
        have hst := hstrict (by rw [hget]; exact fun h => CMInstr.noConfusion h)
        rw [hget] at hst
        simpa only [blockWidth] using hst
      simp only [hget, corridorCells, blockWidth, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> simp only [] <;> omega

/-- Column zero holds the boot program and is otherwise empty. No block cell lands
    in column zero, so the prelude cells survive every later fold. -/
theorem playfield_column_zero (prog : CMProgram) (hne : prog ≠ []) (hwp : wellPlaced prog)
    (hlen : boot.length ≤ playfieldHeight prog) (y : ℕ) (hy : y < playfieldHeight prog) :
    (playfieldOf boot prog).get 0 y = boot.getD y ' ' := by
  have hw : 0 < playfieldWidth prog := playfieldWidth_pos prog
  rw [playfieldOf_get_eq_lastCellAt]
  unfold playfieldCells
  rw [lastCellAt_append]
  rw [lastCellAt_skip_col_mod _ _ _ _ y
    (fun c hc => by
      rcases List.mem_flatMap.1 hc with ⟨j, hj, hcj⟩
      have hlt := blockCellList_col_lt prog j c (List.mem_range.1 hj) hwp hcj
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hlt]
      exact blockCell_ne_zero prog j c hcj)]
  unfold bootCells
  rw [lastCellAt_append, lastCellAt_column _ _ _ _ _ _ hw hw (by omega) hy,
    ite_eq_left ⟨rfl, Nat.zero_le _⟩, Nat.sub_zero]
  refine lastCellAt_skip _ _ _ _ _ _ fun c hc hm => ?_
  rw [List.mem_singleton] at hc
  subst hc
  have hw1 : 1 < playfieldWidth prog :=
    entryColumn_strict_mono prog (List.length_pos_of_ne_nil hne)
  have hmx : 1 % playfieldWidth prog = 0 % playfieldWidth prog := hm.1
  rw [Nat.mod_eq_of_lt hw1, Nat.zero_mod] at hmx
  omega

/-- Pushing the digit one. -/
theorem step_push_one {gw gh : ℕ} (s : State gw gh)
    (hm : s.stringMode = false)
    (hcell : s.grid.get s.pc.1 s.pc.2 = '1') :
    step s = some { s with
      stack := Stack.push s.stack 1,
      pc := stepPos gw gh s.dir s.pc } := by
  unfold step
  simp only [decodeChar, stepState, Stack.push, hm, hcell]

/-- From the turn beside column zero, with the encoded start state on the stack,
    the pointer turns down at block zero's entry column and descends the header
    rows, every one of which is a space or another edge's drop. -/
theorem boot_run (prog : CMProgram) (hne : prog ≠ []) (hwp : wellPlaced prog) (c1 c2 : ℕ) :
    run prog.length { State.init (playfieldOf boot prog) with
        stack := [encodeState (CMInstr.startCM c1 c2)], pc := (1, 0) }
      = some (playfieldStart boot prog (CMInstr.startCM c1 c2)) := by
  have hwell := hwp.1
  have hlen : 0 < prog.length := List.length_pos_of_ne_nil hne
  have he0 : entryColumn prog 0 = 1 := rfl
  have hw : 1 < playfieldWidth prog := by
    have := entryColumn_strict_mono prog hlen
    unfold playfieldWidth; omega
  have hbr0 : blockRow prog 0 = prog.length := rfl
  have hh : prog.length < playfieldHeight prog := by
    have := blockRow_strict_mono prog hlen
    unfold playfieldHeight; omega
  -- step one: the turn down at block zero's entry column
  have hhpos : 0 < playfieldHeight prog := by omega
  have hturn : step { State.init (playfieldOf boot prog) with
        stack := [encodeState (CMInstr.startCM c1 c2)], pc := (1, 0) }
      = some { State.init (playfieldOf boot prog) with
          stack := [encodeState (CMInstr.startCM c1 c2)], pc := (1, 1), dir := .down } := by
    rw [step_dir_down _ rfl (by
      have := playfield_boot_turn (boot := boot) prog hne
      rwa [he0] at this)]
    congr 1
    simp only [stepPos, Nat.mod_eq_of_lt hw,
      Nat.mod_eq_of_lt (by omega : (1:ℕ) < playfieldHeight prog)]
  -- the remaining steps descend the header rows to block zero's entry
  have hdesc : run (prog.length - 1)
      { State.init (playfieldOf boot prog) with
        stack := [encodeState (CMInstr.startCM c1 c2)], pc := (1, 1), dir := .down }
      = some { State.init (playfieldOf boot prog) with
          stack := [encodeState (CMInstr.startCM c1 c2)],
          pc := (1, prog.length), dir := .down } := by
    have hrun := run_down
      (s := { State.init (playfieldOf boot prog) with
              stack := [encodeState (CMInstr.startCM c1 c2)], pc := (1, 1), dir := .down })
      (n := prog.length - 1) (x := 1) (y := 1) rfl
      (by simp only [Nat.mod_eq_of_lt hw,
            Nat.mod_eq_of_lt (by omega : (1:ℕ) < playfieldHeight prog)])
      rfl
      (by
        intro k hk
        have hpos : runPos (playfieldWidth prog) (playfieldHeight prog) k .down
            (1 % playfieldWidth prog, 1 % playfieldHeight prog) = (1, 1 + k) := by
          have hstep := runPos_down_pos (playfieldWidth prog) (playfieldHeight prog) 1 1 k hw
            (by omega : 1 + k < playfieldHeight prog)
          simpa only [Nat.mod_eq_of_lt hw,
            Nat.mod_eq_of_lt (by omega : (1:ℕ) < playfieldHeight prog)] using hstep
        rw [hpos]
        have hlt : 1 + k < blockRow prog 0 := by rw [hbr0]; omega
        have hcell := corridorDown_cell (boot := boot) prog 0 hlen hwell (1 + k) hlt
        rw [he0] at hcell
        exact hcell)
    rw [hrun]
    congr 1
    have hpos : runPos (playfieldWidth prog) (playfieldHeight prog) (prog.length - 1) .down
        (1 % playfieldWidth prog, 1 % playfieldHeight prog) = (1, prog.length) := by
      have hstep := runPos_down_pos (playfieldWidth prog) (playfieldHeight prog) 1 1
        (prog.length - 1) hw (by omega)
      have hfix : (1 : ℕ) + (prog.length - 1) = prog.length := by omega
      rw [hfix] at hstep
      simpa only [Nat.mod_eq_of_lt hw,
        Nat.mod_eq_of_lt (by omega : (1:ℕ) < playfieldHeight prog)] using hstep
    rw [hpos]
  have htotal := run_append _ _ _ 1 (prog.length - 1) hturn hdesc
  rw [show 1 + (prog.length - 1) = prog.length by omega] at htotal
  rw [htotal]
  unfold playfieldStart blockEntry
  simp only [CMInstr.startCM, hbr0, he0]

/-- The compiled playfield, started the ordinary way, halts exactly when the
    machine does. -/
theorem boot_halts_iff (prog : CMProgram) (hne : prog ≠ []) (hwp : wellPlaced prog) :
    halts (State.init (playfieldOf ['1'] prog))
      ↔ CMInstr.halts prog (CMInstr.startCM 0 0) := by
  have hh := playfieldHeight_pos prog hne
  have hw : 1 < playfieldWidth prog :=
    entryColumn_strict_mono prog (List.length_pos_of_ne_nil hne)
  have hpush := step_push_one (State.init (playfieldOf ['1'] prog)) rfl
    (playfield_column_zero prog hne hwp (by rw [List.length_singleton]; omega) 0 hh)
  have hpc : stepPos (playfieldWidth prog) (playfieldHeight prog) .right (0, 0) = (1, 0) := by
    simp only [stepPos, Nat.zero_add, Nat.mod_eq_of_lt hw, Nat.zero_mod]
  dsimp only [State.init] at hpush
  rw [hpc] at hpush
  refine (halts_iff_of_run _ _ _ (run_append _ _ _ 1 _ hpush
    (boot_run prog hne hwp 0 0))).trans ?_
  exact simulation_halts_iff prog hwp _ (List.length_pos_of_ne_nil hne)

end Completeness

end LeanFunge
