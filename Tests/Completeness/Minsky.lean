/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanFunge.Theory.Completeness.Universal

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

/-- The universal program, with its definitions unfolded: a single playfield, and
    a number given as decimal input. -/
example : ∃ (w h : ℕ) (rows : List (List Char)), ¬ ComputablePred fun n : ℕ =>
    ∃ k, run k { State.init (Grid.ofRows w h rows) with input := (toString n).toList } = none :=
  let ⟨p, hp⟩ := exists_undecidable_program
  ⟨p.1, p.2.1, p.2.2, hp⟩

/-- A machine that halts exactly when its first counter is zero, compiled to read
    the counter from the input: `1 = 2 ^ 0` halts and `8 = 2 ^ 3` does not. -/
example : befungeHaltsOn (compileInput [.decz 0 2, .jump 1, .halt]) (2 ^ 0) :=
  (compileInput_halts_iff _ 0).mpr ⟨2, by decide⟩

example : ¬ befungeHaltsOn (compileInput [.decz 0 2, .jump 1, .halt]) (2 ^ 3) := by
  rw [compileInput_halts_iff]
  have hloop : ∀ n, CMInstr.run [.decz 0 2, .jump 1, .halt] n (cm 1 2 0) = some (cm 1 2 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [CMInstr.run_succ, ih]; rfl
  have hstep : CMInstr.Reaches [.decz 0 2, .jump 1, .halt] (CMInstr.startCM 3 0) (cm 1 2 0) :=
    ⟨1, by decide⟩
  rw [hstep.halts_iff]
  rintro ⟨n, hn⟩
  rw [hloop n] at hn
  cases hn

/-- Computing with input and output, with the definitions unfolded: one playfield
    halts exactly where `f` is defined, having printed exactly its value. -/
example {f : ℕ →. ℕ} (hf : Nat.Partrec f) : ∃ (w h : ℕ) (rows : List (List Char)), ∀ n,
    let start := { State.init (Grid.ofRows w h rows) with
      input := (toString (2 ^ 3 ^ n)).toList }
    ((∃ k, run k start = none) ↔ (f n).Dom) ∧
      ∀ x ∈ f n, ∃ k s, run k start = some s ∧ step s = none ∧
        s.output = toString (2 ^ 3 ^ x) :=
  let ⟨p, hp⟩ := exists_befunge_program hf
  ⟨p.1, p.2.1, p.2.2, hp⟩

/-- A machine that adds two to its first counter reads `2 ^ 3` and prints
    `2 ^ 5`. -/
example : befungePrints (compileInput [.inc 0, .inc 0, .halt]) (2 ^ 3) (toString (2 ^ 5)) :=
  compileInput_prints ⟨2, _, rfl, rfl, rfl, rfl⟩

end LeanFunge.Tests
