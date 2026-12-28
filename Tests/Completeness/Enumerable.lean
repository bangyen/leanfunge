/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Completeness.Enumerable

/-!
# Recursive Enumerability Tests

The configuration interpreter is run on small programs, and the headline results
are restated in full.
-/

@[expose] public section

namespace LeanFunge.Tests

open LeanFunge
open LeanFunge.Completeness

/-- Configurations stop where the interpreter does: `1+@` on an empty stack. -/
example : (runConf (3, 1, ["1+@".toList]) ([], [], [], (0, 0), .right, false) 2).isSome = true := by
  decide

example : runConf (3, 1, ["1+@".toList]) ([], [], [], (0, 0), .right, false) 3 = none := by
  decide

/-- A `p` is recorded as a write, and reading the cell sees it. -/
example : cellOf ["ab".toList] [((1, 0), 'x')] 1 0 = 'x' := by
  decide

example : cellOf ["ab".toList] [((1, 0), 'x')] 0 0 = 'a' := by
  decide

/-- Outside the text there are spaces. -/
example : cellOf ["ab".toList] [] 5 7 = ' ' := by
  decide

/-- Completeness, with its definitions unfolded. -/
example {P : ℕ → Prop} : REPred P ↔ ∃ f : ℕ → ℕ × ℕ × List (List Char), Computable f ∧
    ∀ a, P a ↔ ∃ n, run n (State.init (Grid.ofRows (f a).1 (f a).2.1 (f a).2.2)) = none :=
  rePred_iff_befungeHalts

example : ∃ p, ∀ {P : ℕ → Prop}, REPred P ↔ P ≤₀ befungeHaltsOn p :=
  let ⟨p, hp⟩ := exists_complete_program
  ⟨p, hp⟩

example : ¬ REPred fun p => ¬ befungeHalts p :=
  not_halting_not_re

end LeanFunge.Tests
