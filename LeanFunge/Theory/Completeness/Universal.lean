/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanFunge.Theory.Completeness.Undecidable

/-!
# A Universal Befunge-93 Program

There is one Befunge-93 program whose halting, as a function of the number it is
given as input, is as hard as any recursively enumerable predicate. So
undecidability does not come from quantifying over programs: it is already there
for a single playfield.

The program is the compiled two-counter machine for the universal partial
recursive function, with `&` instead of `1` as its first cell. It reads its
first counter from the input, encoded as a power of two.

## Main definitions

* `befungeHaltsOn`: Whether a program, given as text, halts on a number.
* `compileInput`: The compiled playfield of a machine that reads its input.

## Theorems

* `compileInput_halts_iff`: The compiled playfield halts exactly when the machine
  does from the counter it is given.
* `exists_befunge_program`: Every partial recursive function has a Befunge-93
  program that halts exactly where it is defined.
* `exists_universal_program`: One Befunge-93 program to which every recursively
  enumerable predicate reduces.
* `exists_undecidable_program`: One Befunge-93 program whose halting is
  undecidable.
-/

namespace LeanFunge

namespace Completeness

open Nat.Partrec (Code)

/-- Whether a Befunge-93 program, given as a width, a height, and rows of text,
    halts when its input is the decimal number `n`. -/
def befungeHaltsOn (p : ℕ × ℕ × List (List Char)) (n : ℕ) : Prop :=
  halts { State.init (Grid.ofRows p.1 p.2.1 p.2.2) with input := (toString n).toList }

/-- The compiled playfield of a machine, as text, with `&` as its first cell. -/
def compileInput (prog : CMProgram) : ℕ × ℕ × List (List Char) :=
  (playfieldWidth (normalize prog),
    playfieldHeight (normalize prog),
    playfieldRowsOf '&' (normalize prog))

/-- The compiled playfield, given `2 ^ c`, halts exactly when the machine does
    with `c` in its first counter. -/
theorem compileInput_halts_iff (prog : CMProgram) (c : ℕ) :
    befungeHaltsOn (compileInput prog) (2 ^ c) ↔ CMInstr.halts prog (CMInstr.startCM c 0) := by
  have hne : normalize prog ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  unfold befungeHaltsOn compileInput
  rw [ofRows_playfieldRowsOf (normalize prog) hne]
  exact (boot_input_halts_iff _ hne (wellPlaced_normalize prog) c).trans
    (normalize_halts_iff prog _)

/-- Every partial recursive function has a Befunge-93 program that halts exactly
    where the function is defined. The input `n` is given as `2 ^ 3 ^ n`. -/
theorem exists_befunge_program {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ p, ∀ n, befungeHaltsOn p (2 ^ 3 ^ n) ↔ (f n).Dom := by
  obtain ⟨prog, hprog⟩ := exists_fixed_twoCounter hf
  exact ⟨compileInput prog, fun n => (compileInput_halts_iff prog _).trans (hprog n)⟩

/-- **A universal Befunge-93 program**: a single program to whose halting every
    recursively enumerable predicate reduces, through the input alone. -/
theorem exists_universal_program :
    ∃ p, ∀ {α : Type*} [Primcodable α] {P : α → Prop}, REPred P → P ≤₀ befungeHaltsOn p := by
  have huniv : Nat.Partrec fun m =>
      Code.eval (Denumerable.ofNat Code m.unpair.1) m.unpair.2 :=
    Partrec.nat_iff.mp (Code.eval_part.comp
      ((Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair))
      (Computable.snd.comp Computable.unpair))
  obtain ⟨p, hp⟩ := exists_befunge_program huniv
  refine ⟨p, fun {α} _ {P} hP => ?_⟩
  obtain ⟨c, hc⟩ := Code.exists_code.mp hP
  refine ⟨fun a => 2 ^ 3 ^ Nat.pair (Encodable.encode c) (Encodable.encode a),
    ((primrec_pow 2).comp ((primrec_pow 3).comp
      (Primrec₂.natPair.comp (.const _) Primrec.encode))).to_comp, fun a => ?_⟩
  rw [hp, Nat.unpair_pair, Denumerable.ofNat_encode, hc]
  beta_reduce
  rw [Encodable.encodek]
  exact ⟨fun h => ⟨trivial, h, trivial⟩, fun ⟨_, h, _⟩ => h⟩

/-- **A single Befunge-93 program with undecidable halting**: no algorithm
    decides on which inputs it halts. -/
theorem exists_undecidable_program : ∃ p, ¬ ComputablePred (befungeHaltsOn p) := by
  obtain ⟨p, hp⟩ := exists_universal_program
  exact ⟨p, fun h => ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible (hp (ComputablePred.halting_problem_re 0)) h)⟩

end Completeness

end LeanFunge
