/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanFunge.Theory.Completeness.Undecidable

/-!
# Universality and Undecidability Tests

The compiled building blocks are run on concrete numbers, and the headline
results are restated in full.
-/

namespace LeanFunge.Tests

open LeanFunge
open LeanFunge.Completeness

/-- Multiplying 4 by 3. -/
example : CMInstr.run (mulCode 3 0) 58 (cm 0 4 0) = some (cm 8 12 0) := by
  decide

/-- 12 is divisible by 3: the quotient is left and the code carries on. -/
example : CMInstr.run (divCode 3 0 99) 34 (cm 0 12 0) = some (cm 16 4 0) := by
  decide

/-- 14 is not divisible by 3: the counter is restored and the code jumps. -/
example : CMInstr.run (divCode 3 0 99) 47 (cm 0 14 0) = some (cm 99 14 0) := by
  decide

example {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) : Computes f :=
  computes_of_primrec' hf

example {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ g : ℕ → CMProgram, Primrec g ∧
      ∀ n, CMInstr.halts (g n) (CMInstr.startCM 0 0) ↔ (f n).Dom :=
  exists_twoCounter hf

example {α : Type} [Primcodable α] {P : α → Prop} (hP : REPred P) :
    ∃ f : α → CMProgram, Computable f ∧
      ∀ a, P a ↔ ∃ n, CMInstr.run (f a) n ⟨0, 0, 0⟩ = none :=
  twoCounter_halting_hard hP

/-- The undecidability result, with its definitions unfolded. -/
example : ¬ ComputablePred fun p : ℕ × ℕ × List (List Char) =>
    ∃ n, run n (State.init (Grid.ofRows p.1 p.2.1 p.2.2)) = none :=
  befunge_undecidable

example {α : Type} [Primcodable α] {P : α → Prop} (hP : REPred P) :
    ∃ f : α → ℕ × ℕ × List (List Char), Computable f ∧ ∀ a, P a ↔ befungeHalts (f a) :=
  befunge_halting_hard hP

example : befungeHalts (1, 1, ["@".toList]) :=
  ⟨1, by decide⟩

end LeanFunge.Tests
