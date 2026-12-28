/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Completeness.PrimrecStep
public import LeanFunge.Theory.Completeness.Universal

/-!
# How Hard Befunge-93 Halting Is

Befunge-93 halting is recursively enumerable: run the program and wait. Together
with the reductions in `Undecidable` and `Universal`, this places it exactly. It
is complete for recursively enumerable predicates, and so is the halting of one
universal program on its input.

## Theorems

* `halts_input_re`: Halting on a given input is recursively enumerable.
* `rePred_of_reduces`: Reducing to an enumerable predicate makes one enumerable.
* `befungeHalts_re`: Befunge-93 halting is recursively enumerable.
* `befungeHaltsOn_re`: So is the halting of a program on the number it reads.
* `rePred_iff_befungeHalts`: The recursively enumerable predicates are exactly
  those that reduce to Befunge-93 halting.
* `exists_complete_program`: The same holds for the halting of one program.
* `not_halting_not_re`: Running forever is not recursively enumerable.
-/

@[expose] public section

namespace LeanFunge

namespace Completeness

/-- Whether a program halts on a given input is recursively enumerable. -/
theorem halts_input_re : REPred fun q : ProgText × List Char =>
    halts { State.init (Grid.ofRows q.1.1 q.1.2.1 q.1.2.2) with input := q.2 } := by
  have hconf : Primrec fun q : ProgText × List Char =>
      (q.1, (([], [], q.2, (0, 0), .right, false) : Conf)) :=
    Primrec.fst.pair ((Primrec.const []).pair ((Primrec.const []).pair
      (Primrec.snd.pair (Primrec.const _))))
  have hstop : Primrec₂ fun (q : ProgText × List Char) (n : ℕ) =>
      (runConf q.1 ([], [], q.2, (0, 0), .right, false) n).isNone :=
    (Primrec.not.comp (Primrec.option_isSome.comp
      (primrec_runConf.comp (hconf.comp .fst) .snd))).of_eq fun p => Option.not_isSome _
  refine (Partrec.rfind hstop.to_comp.partrec₂).dom_re.of_eq fun q => ?_
  rw [halts_iff_runConf, Nat.rfind_dom]
  constructor
  · rintro ⟨n, hn, -⟩
    exact ⟨n, (Part.mem_some_iff.mp hn).symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, Part.mem_some_iff.mpr hn.symm, fun _ => trivial⟩

/-- Predicates that reduce to a recursively enumerable one are recursively
    enumerable. -/
theorem rePred_of_reduces {α β : Type*} [Primcodable α] [Primcodable β] {P : α → Prop}
    {Q : β → Prop} (h : P ≤₀ Q) (hQ : REPred Q) : REPred P := by
  obtain ⟨f, hf, hiff⟩ := h
  have hcomp : REPred fun a => Q (f a) := Partrec.comp hQ hf
  exact hcomp.of_eq fun a => (hiff a).symm

/-- Befunge-93 halting is recursively enumerable. -/
theorem befungeHalts_re : REPred befungeHalts :=
  rePred_of_reduces ⟨fun p => (p, []), (Primrec.id.pair (Primrec.const [])).to_comp,
    fun _ => Iff.rfl⟩ halts_input_re

/-- The halting of a program on the number it reads is recursively enumerable. -/
theorem befungeHaltsOn_re (p : ProgText) : REPred (befungeHaltsOn p) :=
  rePred_of_reduces ⟨fun n => (p, (toString n).toList),
    ((Primrec.const p).pair primrec_toString).to_comp, fun _ => Iff.rfl⟩ halts_input_re

/-- **Befunge-93 halting is complete**: a predicate is recursively enumerable
    exactly when it reduces to Befunge-93 halting. -/
theorem rePred_iff_befungeHalts {α : Type*} [Primcodable α] {P : α → Prop} :
    REPred P ↔ P ≤₀ befungeHalts :=
  ⟨befunge_halting_hard, fun h => rePred_of_reduces h befungeHalts_re⟩

/-- One Befunge-93 program is enough: a predicate is recursively enumerable
    exactly when it reduces to the halting of that program on its input. -/
theorem exists_complete_program :
    ∃ p, ∀ {α : Type*} [Primcodable α] {P : α → Prop}, REPred P ↔ P ≤₀ befungeHaltsOn p := by
  obtain ⟨p, hp⟩ := exists_universal_program
  exact ⟨p, ⟨hp, fun h => rePred_of_reduces h (befungeHaltsOn_re p)⟩⟩

/-- Running forever is not even recursively enumerable. -/
theorem not_halting_not_re : ¬ REPred fun p => ¬ befungeHalts p := fun h =>
  befunge_undecidable (ComputablePred.computable_iff_re_compl_re'.mpr ⟨befungeHalts_re, h⟩)

end Completeness

end LeanFunge
