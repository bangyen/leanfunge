/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Completeness.ColumnInput
public import LeanFunge.Theory.Completeness.LayoutBoot
public import LeanFunge.Theory.Output

/-!
# A Compiled Playfield That Reads Its Input

With `inputColumn` in column zero, a compiled playfield reads a decimal number
`n` and starts its machine with `3 ^ n` in the first counter. The start state is
the number `2 ^ 3 ^ n`, which the column computes.

The column's last step writes `>` over its first cell, so the machine does not
run on the playfield the program started with. It runs on the one whose column
zero starts with `>` instead, and that is again a generated playfield.

## Theorems

* `playfieldHeight_ge`: A well-placed program is taller than the input column.
* `put_playfieldOf`: Changing the first cell of column zero.
* `input_run`: The column carries the start to `playfieldStart`.
* `input_halts_iff`: The compiled playfield halts exactly when the machine does
  from `3 ^ n`.
-/

@[expose] public section

namespace LeanFunge

namespace Completeness

/-- A well-placed program ends in a `halt` block, which is taller than the input
    column. -/
theorem playfieldHeight_ge (prog : CMProgram) (hne : prog ≠ []) (hwp : wellPlaced prog) :
    80 < playfieldHeight prog := by
  have hlen : 0 < prog.length := List.length_pos_of_ne_nil hne
  have hlast : prog.getD (prog.length - 1) .halt = .halt :=
    (hwp.2 (prog.length - 1) (by omega)).resolve_right (by omega)
  have hrow := blockRow_succ prog (prog.length - 1)
  rw [hlast, Nat.sub_add_cancel hlen] at hrow
  have hge := blockRow_ge_length prog (prog.length - 1)
  change 80 < blockRow prog prog.length
  rw [hrow]
  change 80 < _ + 80
  omega

/-- Changing the first cell of column zero gives the playfield with that change
    made to its boot program. -/
theorem put_playfieldOf (prog : CMProgram) (hne : prog ≠ []) (hwp : wellPlaced prog)
    (c d : Char) (cs : List Char) (hlen : (d :: cs).length ≤ playfieldHeight prog) :
    Grid.put (playfieldOf (c :: cs) prog) 0 0 d = playfieldOf (d :: cs) prog := by
  have hw := playfieldWidth_pos prog
  have hh := playfieldHeight_pos prog hne
  have hcells : (Grid.put (playfieldOf (c :: cs) prog) 0 0 d).cells
      = (playfieldOf (d :: cs) prog).cells := by
    funext y x
    unfold Grid.put
    dsimp only
    rw [Nat.zero_mod, Nat.zero_mod]
    by_cases h0 : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h0
      rw [ite_eq_left ⟨rfl, rfl⟩]
      have := playfield_column_zero prog hne hwp hlen 0 hh
      unfold Grid.get at this
      rw [Nat.zero_mod, Nat.zero_mod] at this
      exact this.symm
    · rw [ite_eq_right h0]
      by_cases hin : x < playfieldWidth prog ∧ y < playfieldHeight prog
      · rw [playfieldOf_cells prog x y hin.1 hin.2, playfieldOf_cells prog x y hin.1 hin.2]
        have hsplit : ∀ e : Char, playfieldCells (e :: cs) prog
            = [((0, 0), e)] ++ (columnCells 0 1 cs ++ [((entryColumn prog 0, 0), 'v')]
              ++ List.flatMap (fun i => blockCellList prog i) (List.range prog.length)) := by
          intro e
          unfold playfieldCells bootCells
          rw [columnCells_cons]
          rfl
        have hfirst : ∀ e : Char, lastCellAt (playfieldWidth prog) (playfieldHeight prog) ' '
            [((0, 0), e)] x y = ' ' := by
          intro e
          refine lastCellAt_skip _ _ _ _ _ _ fun a ha hm => h0 ?_
          rw [List.mem_singleton] at ha
          subst ha
          obtain ⟨hx, hy⟩ := hm
          rw [Nat.zero_mod, Nat.mod_eq_of_lt hin.1] at hx
          rw [Nat.zero_mod, Nat.mod_eq_of_lt hin.2] at hy
          exact ⟨hx.symm, hy.symm⟩
        rw [hsplit c, hsplit d, lastCellAt_append _ _ _ [_], lastCellAt_append _ _ _ [_],
          hfirst, hfirst]
      · rw [playfieldOf_cells_out prog x y hin hne, playfieldOf_cells_out prog x y hin hne]
  exact congrArg Grid.mk hcells

/-- With `inputColumn` in column zero, the compiled playfield reads `n` and starts
    the machine with `3 ^ n` in its first counter. -/
theorem input_run (prog : CMProgram) (hne : prog ≠ []) (hwp : wellPlaced prog) (n : ℕ) :
    ∃ k, run k { State.init (playfieldOf inputColumn prog) with input := (toString n).toList }
      = some (playfieldStart ('>' :: inputColumn.tail) prog (CMInstr.startCM (3 ^ n) 0)) := by
  have hh := playfieldHeight_ge prog hne hwp
  have hw : 1 < playfieldWidth prog :=
    entryColumn_strict_mono prog (List.length_pos_of_ne_nil hne)
  have hlen := inputColumn_length
  have hzero := playfield_column_zero (boot := inputColumn) prog hne hwp (by omega)
  have hdown : ∀ y, y + 1 < playfieldHeight prog →
      stepPos (playfieldWidth prog) (playfieldHeight prog) .down (0, y) = (0, y + 1) :=
    fun y hy => stepPos_down _ _ _ _ (by omega) hy
  have hget : ∀ r < inputColumn.length,
      (playfieldOf inputColumn prog).get 0 (0 + r) = inputColumn.getD r ' ' := by
    intro r hr
    rw [Nat.zero_add]
    exact hzero r (by omega)
  -- the turn down, and the read
  have h1 : run 1 { State.init (playfieldOf inputColumn prog) with input := (toString n).toList }
      = some { State.init (playfieldOf inputColumn prog) with
          input := (toString n).toList, pc := (0, 1), dir := .down } := by
    refine (step_dir_down _ rfl (hzero 0 (by omega))).trans ?_
    rw [show ∀ s : State (playfieldWidth prog) (playfieldHeight prog),
      s.pc = (0, 0) → stepPos _ _ .down s.pc = (0, 1) from fun s hs => hs ▸ hdown 0 (by omega)]
    rfl
  have h2 : run 1 { State.init (playfieldOf inputColumn prog) with
        input := (toString n).toList, pc := (0, 1), dir := .down }
      = some ((⟨2, false, [(n : ℤ)]⟩ : ColState).embed
          (State.init (playfieldOf inputColumn prog)) 0 0) := by
    refine (step_inputInt _ rfl (hzero 1 (by omega)) [] _ (parseInt_toString n)).trans ?_
    dsimp only
    rw [hdown 1 (by omega)]
    rfl
  -- the column itself
  obtain ⟨k, h3⟩ := run_column (s := State.init (playfieldOf inputColumn prog)) (D := 0) (y := 0)
    (by omega) (by omega) rfl hget (inputColumn_reach n)
  -- the write
  have h4 : run 1 ((⟨69, false, [0, 0, 62, ((2 ^ 3 ^ n : ℕ) : ℤ)]⟩ : ColState).embed
        (State.init (playfieldOf inputColumn prog)) 0 0)
      = some { State.init (playfieldOf ('>' :: inputColumn.tail) prog) with
          stack := [((2 ^ 3 ^ n : ℕ) : ℤ)], pc := (0, 70), dir := .down } := by
    refine (step_put _ rfl (hzero 69 (by omega)) 0 0 62 _ rfl).trans ?_
    have hput := put_playfieldOf prog hne hwp 'v' '>' inputColumn.tail (by
      rw [List.length_cons, List.length_tail]; omega)
    have hwrap : ∀ m, Grid.wrapCoord m 0 = 0 := fun m => by
      unfold Grid.wrapCoord
      rw [Int.zero_emod]
      rfl
    rw [hwrap, hwrap]
    refine congrArg some ?_
    unfold ColState.embed
    dsimp only [State.init]
    rw [show (0, 0 + 69) = ((0, 69) : ℕ × ℕ) from rfl]
    simp only [Bool.false_eq_true, ite_false]
    rw [hdown 69 (by omega)]
    exact congrArg (fun g => ({ State.init g with
      stack := [((2 ^ 3 ^ n : ℕ) : ℤ)], pc := (0, 70), dir := .down } : State _ _)) hput
  -- off the bottom and back in at the top
  have hzero' := playfield_column_zero (boot := '>' :: inputColumn.tail) prog hne hwp (by
    rw [List.length_cons, List.length_tail]; omega)
  have hpos : ∀ k, 70 + k < playfieldHeight prog →
      runPos (playfieldWidth prog) (playfieldHeight prog) k .down
        (0 % playfieldWidth prog, 70 % playfieldHeight prog) = (0, 70 + k) := by
    intro k hk
    exact runPos_down_pos (playfieldWidth prog) (playfieldHeight prog) 0 70 k (by omega) hk
  have h5 := run_down (s := { State.init (playfieldOf ('>' :: inputColumn.tail) prog) with
      stack := [((2 ^ 3 ^ n : ℕ) : ℤ)], pc := (0, 70), dir := .down })
    (playfieldHeight prog - 71) 0 70 rfl
    (by rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)]) rfl (by
      intro k hk
      rw [hpos k (by omega)]
      left
      refine (hzero' (70 + k) (by omega)).trans ?_
      rw [List.getD_eq_default]
      rw [List.length_cons, List.length_tail]
      omega)
  rw [hpos _ (by omega), show 70 + (playfieldHeight prog - 71) = playfieldHeight prog - 1 by
    omega] at h5
  have h6 : run 1 { State.init (playfieldOf ('>' :: inputColumn.tail) prog) with
        stack := [((2 ^ 3 ^ n : ℕ) : ℤ)], pc := (0, playfieldHeight prog - 1), dir := .down }
      = some { State.init (playfieldOf ('>' :: inputColumn.tail) prog) with
          stack := [((2 ^ 3 ^ n : ℕ) : ℤ)], pc := (0, 0), dir := .down } := by
    refine (step_down_cell _ rfl rfl (Or.inl ?_)).trans ?_
    · refine (hzero' (playfieldHeight prog - 1) (by omega)).trans ?_
      rw [List.getD_eq_default]
      rw [List.length_cons, List.length_tail]
      omega
    · dsimp only
      simp only [stepPos, Nat.zero_mod]
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have h7 : run 1 { State.init (playfieldOf ('>' :: inputColumn.tail) prog) with
        stack := [((2 ^ 3 ^ n : ℕ) : ℤ)], pc := (0, 0), dir := .down }
      = some { State.init (playfieldOf ('>' :: inputColumn.tail) prog) with
          stack := [encodeState (CMInstr.startCM (3 ^ n) 0)], pc := (1, 0) } := by
    refine (step_dir_right _ rfl (hzero' 0 (by omega))).trans ?_
    have henc : encodeState (CMInstr.startCM (3 ^ n) 0) = ((2 ^ 3 ^ n : ℕ) : ℤ) := by
      simp only [encodeState, encode, CMInstr.startCM, pow_zero, mul_one, Int.ofNat_eq_natCast]
    rw [henc]
    simp only [stepPos, Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt hw, State.init]
  -- assemble
  have h12 := run_append _ _ _ 1 1 h1 h2
  have h13 := run_append _ _ _ _ k h12 h3
  have h14 := run_append _ _ _ _ 1 h13 h4
  have h15 := run_append _ _ _ _ _ h14 h5
  have h16 := run_append _ _ _ _ 1 h15 h6
  have h17 := run_append _ _ _ _ 1 h16 h7
  exact ⟨_, run_append _ _ _ _ _ h17 (boot_run prog hne hwp (3 ^ n) 0)⟩

/-- The compiled playfield halts on `n` exactly when the machine does from
    `3 ^ n`. -/
theorem input_halts_iff (prog : CMProgram) (hne : prog ≠ []) (hwp : wellPlaced prog) (n : ℕ) :
    halts { State.init (playfieldOf inputColumn prog) with input := (toString n).toList }
      ↔ CMInstr.halts prog (CMInstr.startCM (3 ^ n) 0) := by
  obtain ⟨k, hk⟩ := input_run prog hne hwp n
  exact (halts_iff_of_run _ _ _ hk).trans
    (simulation_halts_iff prog hwp _ (List.length_pos_of_ne_nil hne))

end Completeness

end LeanFunge
