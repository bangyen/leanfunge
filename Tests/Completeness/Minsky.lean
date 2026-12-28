/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import all Init.Data.Repr
public import LeanFunge.Theory.Completeness.Universal

/-!
# Universality and Undecidability Tests

The compiled building blocks are run on concrete numbers, and the headline
results are restated in full.

## Main definitions

* `tripleCode`: A machine that triples its first counter.
-/

@[expose] public section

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

/-- A machine that halts exactly when its first counter is at most one, compiled to
    read `n` and start with `3 ^ n`: 0 halts and 1 does not. -/
example : befungeHaltsOn (compileInput [.decz 0 3, .decz 0 3, .jump 2, .halt]) 0 :=
  (compileInput_halts_iff _ 0).mpr ⟨3, by decide⟩

example : ¬ befungeHaltsOn (compileInput [.decz 0 3, .decz 0 3, .jump 2, .halt]) 1 := by
  rw [compileInput_halts_iff]
  have hloop : ∀ n, CMInstr.run [.decz 0 3, .decz 0 3, .jump 2, .halt] n (cm 2 1 0)
      = some (cm 2 1 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [CMInstr.run_succ, ih]; rfl
  have hstep : CMInstr.Reaches [.decz 0 3, .decz 0 3, .jump 2, .halt]
      (CMInstr.startCM (3 ^ 1) 0) (cm 2 1 0) :=
    ⟨2, by decide⟩
  rw [hstep.halts_iff]
  rintro ⟨n, hn⟩
  rw [hloop n] at hn
  cases hn

/-- Computing with input and output, with the definitions unfolded: one playfield
    reads `n` in decimal, halts exactly where `f` is defined, and has then printed
    exactly its value in decimal. -/
example {f : ℕ →. ℕ} (hf : Nat.Partrec f) : ∃ (w h : ℕ) (rows : List (List Char)), ∀ n,
    let start := { State.init (Grid.ofRows w h rows) with input := (toString n).toList }
    ((∃ k, run k start = none) ↔ (f n).Dom) ∧
      ∀ x ∈ f n, ∃ k s, run k start = some s ∧ step s = none ∧ s.output = toString x :=
  let ⟨p, hp⟩ := exists_befunge_program hf
  ⟨p.1, p.2.1, p.2.2, hp⟩

/-- A machine that triples its first counter, so that `3 ^ n` becomes
    `3 ^ (n + 1)`. -/
def tripleCode : CMProgram :=
  [.decz 0 5, .inc 1, .inc 1, .inc 1, .jump 0, .decz 1 8, .inc 0, .jump 5, .halt]

/-- Compiled, it reads 1 and prints 2. -/
example : befungePrints (compileInput tripleCode) 1 "2" :=
  compileInput_prints (prog := tripleCode) (n := 1) (x := 2)
    ⟨44, cm 8 9 0, by decide, by decide, rfl, rfl⟩

/-- The decoding column takes both logarithms: `2 ^ 3 ^ 2 = 512` gives 2. -/
example : colRun haltColumn 372 ⟨0, false, [512]⟩ = some ⟨56, false, [2]⟩ := by
  rfl

end LeanFunge.Tests
