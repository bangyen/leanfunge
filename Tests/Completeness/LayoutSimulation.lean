/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Completeness.LayoutSimulation
public import LeanFunge.Theory.Completeness.LayoutSimulationNormalize

/-!
# Simulation Tests
-/

@[expose] public section

namespace LeanFunge.Tests

open LeanFunge
open LeanFunge.Completeness

/-- `layoutProgram` is well placed: well-formed with a `halt` at the end. -/
example : wellPlaced layoutProgram := by
  constructor
  · unfold wellFormed
    intro i hi c k hk
    change i < 4 at hi
    interval_cases i <;> rcases hk with hk | hk <;> cases hk
    decide
  · intro i hi
    simp only [
      layoutProgram, Fin.isValue, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at hi
    interval_cases i <;> simp only [
      CMInstr.instrAt, layoutProgram, Fin.isValue, List.getD_eq_getElem?_getD, List.length_cons,
      List.length_nil, zero_add, Nat.reduceAdd, Nat.ofNat_pos, getElem?_pos, List.getElem_cons_zero,
      Option.getD_some, reduceCtorEq, Nat.one_lt_ofNat, or_true, List.getElem_cons_succ,
      Nat.reduceLT, Nat.lt_add_one, lt_self_iff_false, or_false]

/-- The two-counter machine run is simulated by the playfield run. -/
example :
    ∃ m, (run m (playfieldStart ['1'] layoutProgram (CMInstr.startCM 1 0))).map
      (fun s => (s.pc, s.stack))
      = (CMInstr.run layoutProgram 3 (CMInstr.startCM 1 0)).map
          (fun s => (blockEntry layoutProgram s.pc, [encodeState s])) := by
  have hwellPlaced : wellPlaced layoutProgram := by
    constructor
    · unfold wellFormed
      intro i hi c k hk
      change i < 4 at hi
      interval_cases i <;> rcases hk with hk | hk <;> cases hk
      decide
    · intro i hi
      simp only [
        layoutProgram, Fin.isValue, List.length_cons, List.length_nil, zero_add,
        Nat.reduceAdd] at hi
      interval_cases i <;> simp only [
        CMInstr.instrAt, layoutProgram, Fin.isValue, List.getD_eq_getElem?_getD, List.length_cons,
        List.length_nil, zero_add, Nat.reduceAdd, Nat.ofNat_pos, getElem?_pos,
        List.getElem_cons_zero, Option.getD_some, reduceCtorEq, Nat.one_lt_ofNat, or_true,
        List.getElem_cons_succ, Nat.reduceLT, Nat.lt_add_one, lt_self_iff_false, or_false]
  rcases (sim_run layoutProgram hwellPlaced (CMInstr.startCM 1 0) (by decide) 3) with
    ⟨m, hrun, _hgrow, hb⟩
  refine ⟨m, ?_⟩
  rw [hrun]
  rw [Option.map_map]
  congr 1

/-- The machine run leaves the counters `(1, 1)`. -/
example : CMInstr.run layoutProgram 3 (CMInstr.startCM 1 0)
    = some { pc := 3, c1 := 1, c2 := 1 } := by
  decide

/-- The playfield reaches the `halt` block entry with the encoding of `(1, 1)`
    after the inc, decz, and inc blocks. -/
example :
    ((run 20 (playfieldStart ['1'] layoutProgram (CMInstr.startCM 1 0))).map
      (fun s => (s.pc, s.stack)))
      = some (blockEntry layoutProgram 3, [encodeState { pc := 3, c1 := 1, c2 := 1 }]) := by
  decide

/-- The machine halts, and the playfield halts along with it. -/
example : CMInstr.halts layoutProgram (CMInstr.startCM 1 0) →
    halts (playfieldStart ['1'] layoutProgram (CMInstr.startCM 1 0)) := by
  have hwellPlaced : wellPlaced layoutProgram := by
    constructor
    · unfold wellFormed
      intro i hi c k hk
      change i < 4 at hi
      interval_cases i <;> rcases hk with hk | hk <;> cases hk
      decide
    · intro i hi
      simp only [
        layoutProgram, Fin.isValue, List.length_cons, List.length_nil, zero_add,
        Nat.reduceAdd] at hi
      interval_cases i <;> simp only [
        CMInstr.instrAt, layoutProgram, Fin.isValue, List.getD_eq_getElem?_getD, List.length_cons,
        List.length_nil, zero_add, Nat.reduceAdd, Nat.ofNat_pos, getElem?_pos,
        List.getElem_cons_zero, Option.getD_some, reduceCtorEq, Nat.one_lt_ofNat, or_true,
        List.getElem_cons_succ, Nat.reduceLT, Nat.lt_add_one, lt_self_iff_false, or_false]
  exact simulation_halts layoutProgram hwellPlaced (CMInstr.startCM 1 0) (by decide)

/-- The playfield run reflects the machine run's positions and encodings. -/
example :
    ∃ m, (run m (playfieldStart ['1'] layoutProgram (CMInstr.startCM 1 0))).map
      (fun s => (s.pc, s.stack))
      = (CMInstr.run layoutProgram 3 (CMInstr.startCM 1 0)).map
          (fun s => (blockEntry layoutProgram s.pc, [encodeState s])) := by
  have hwellPlaced : wellPlaced layoutProgram := by
    constructor
    · unfold wellFormed
      intro i hi c k hk
      change i < 4 at hi
      interval_cases i <;> rcases hk with hk | hk <;> cases hk
      decide
    · intro i hi
      simp only [
        layoutProgram, Fin.isValue, List.length_cons, List.length_nil, zero_add,
        Nat.reduceAdd] at hi
      interval_cases i <;> simp only [
        CMInstr.instrAt, layoutProgram, Fin.isValue, List.getD_eq_getElem?_getD, List.length_cons,
        List.length_nil, zero_add, Nat.reduceAdd, Nat.ofNat_pos, getElem?_pos,
        List.getElem_cons_zero, Option.getD_some, reduceCtorEq, Nat.one_lt_ofNat, or_true,
        List.getElem_cons_succ, Nat.reduceLT, Nat.lt_add_one, lt_self_iff_false, or_false]
  exact simulation_map layoutProgram hwellPlaced (CMInstr.startCM 1 0) (by decide) 3

/-- `layoutProgram` normalizes to itself with an appended `halt`. -/
example : normalize layoutProgram = [.inc 1, .decz 0 3, .inc 0, .halt, .halt] := by
  decide

/-- The normalization of `layoutProgram` is well placed. -/
example : wellPlaced (normalize layoutProgram) := by
  exact wellPlaced_normalize layoutProgram

/-- Every two-counter machine has a simulating playfield: the capstone. The
    playfield halts exactly when the machine does. -/
example :
    ∃ prog' : CMProgram, wellPlaced prog' ∧
      (halts (playfieldStart ['1'] prog' (CMInstr.startCM 1 0)) ↔
        CMInstr.halts layoutProgram (CMInstr.startCM 1 0)) := by
  rcases (universal_simulation layoutProgram (CMInstr.startCM 1 0) (by decide)) with
    ⟨prog', hw, hh, hr⟩
  exact ⟨prog', hw, hh⟩

/-- The playfield halts exactly when the machine halts. -/
example (prog : CMProgram) (hwellPlaced : wellPlaced prog) (s₀ : CMState)
    (hs₀ : s₀.pc < prog.length) :
    halts (playfieldStart ['1'] prog s₀) ↔ CMInstr.halts prog s₀ :=
  simulation_halts_iff prog hwellPlaced s₀ hs₀

/-- If the playfield halts, the machine halts. -/
example (prog : CMProgram) (hwellPlaced : wellPlaced prog) (s₀ : CMState)
    (hs₀ : s₀.pc < prog.length) :
    halts (playfieldStart ['1'] prog s₀) → CMInstr.halts prog s₀ :=
  simulation_halts_converse prog hwellPlaced s₀ hs₀

end LeanFunge.Tests
