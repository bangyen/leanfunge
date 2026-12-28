/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Completeness.LayoutInput
public import LeanFunge.Theory.Completeness.Undecidable

/-!
# A Universal Befunge-93 Program

There is one Befunge-93 program whose halting, as a function of the number it is
given as input, is as hard as any recursively enumerable predicate. So
undecidability does not come from quantifying over programs: it is already there
for a single playfield.

The program is the compiled two-counter machine for the universal partial
recursive function, with `inputColumn` in column zero. It reads a decimal number
and prints its result as one.

## Main definitions

* `befungeHaltsOn`: Whether a program, given as text, halts on a number.
* `befungePrints`: Whether it halts having printed a given text.
* `compileInput`: The compiled playfield of a machine that reads its input.

## Theorems

* `compileInput_halts_iff`: The compiled playfield halts exactly when the machine
  does from three to the power of the number it is given.
* `compileInput_prints`: The compiled playfield prints the machine's result.
* `exists_befunge_program`: Every partial recursive function is computed by a
  Befunge-93 program, from its input to its output.
* `exists_universal_program`: One Befunge-93 program to which every recursively
  enumerable predicate reduces.
* `exists_undecidable_program`: One Befunge-93 program whose halting is
  undecidable.
-/

@[expose] public section

namespace LeanFunge

namespace Completeness

open Nat.Partrec (Code)

/-- Whether a Befunge-93 program, given as a width, a height, and rows of text,
    halts when its input is the decimal number `n`. -/
def befungeHaltsOn (p : ℕ × ℕ × List (List Char)) (n : ℕ) : Prop :=
  halts { State.init (Grid.ofRows p.1 p.2.1 p.2.2) with input := (toString n).toList }

/-- Whether such a program, when its input is the decimal number `n`, halts having
    printed exactly `out`. -/
def befungePrints (p : ℕ × ℕ × List (List Char)) (n : ℕ) (out : String) : Prop :=
  haltsWith { State.init (Grid.ofRows p.1 p.2.1 p.2.2) with input := (toString n).toList } out

/-- The compiled playfield of a machine, as text, with `inputColumn` in column
    zero. -/
def compileInput (prog : CMProgram) : ℕ × ℕ × List (List Char) :=
  (playfieldWidth (normalize prog),
    playfieldHeight (normalize prog),
    playfieldRowsOf inputColumn (normalize prog))

/-- The compiled playfield, given `n`, halts exactly when the machine does with
    `3 ^ n` in its first counter. -/
theorem compileInput_halts_iff (prog : CMProgram) (n : ℕ) :
    befungeHaltsOn (compileInput prog) n
      ↔ CMInstr.halts prog (CMInstr.startCM (3 ^ n) 0) := by
  have hne : normalize prog ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  unfold befungeHaltsOn compileInput
  rw [ofRows_playfieldRowsOf (normalize prog) hne]
  exact (input_halts_iff _ hne (wellPlaced_normalize prog) n).trans
    (normalize_halts_iff prog _)

/-- If the machine halts with `3 ^ x` in its first counter, the compiled playfield
    prints `x`. -/
theorem compileInput_prints {prog : CMProgram} {n x : ℕ}
    (h : CMInstr.haltsAt prog (CMInstr.startCM (3 ^ n) 0) (3 ^ x)) :
    befungePrints (compileInput prog) n (toString x) := by
  have hne : normalize prog ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  obtain ⟨m, t, hrun, hstep, hc1, hc2⟩ := h
  obtain ⟨t', hrun', hstep', henc⟩ := normalize_run_last prog _ hrun hstep
  have hout := simulation_output (boot := '>' :: inputColumn.tail) _ (wellPlaced_normalize prog) _
    (List.length_pos_of_ne_nil hne) hrun' hstep'
  have hval : encode t'.c1 t'.c2 = 2 ^ 3 ^ x := by
    have henc' : ((encode t'.c1 t'.c2 : ℕ) : ℤ) = (encode t.c1 t.c2 : ℕ) := henc
    rw [Int.ofNat_inj.mp henc', hc1, hc2, encode, pow_zero, mul_one]
  rw [hval, Nat.log_pow (by omega), Nat.log_pow (by omega)] at hout
  unfold befungePrints compileInput
  rw [ofRows_playfieldRowsOf (normalize prog) hne]
  obtain ⟨k, hk⟩ := input_run _ hne (wellPlaced_normalize prog) n
  exact haltsWith_of_run hk hout

/-- **Befunge-93 computes every partial recursive function.** One program reads
    `n` in decimal, halts exactly where the function is defined, and prints its
    value in decimal. -/
theorem exists_befunge_program {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ p, ∀ n, (befungeHaltsOn p n ↔ (f n).Dom) ∧
      ∀ x ∈ f n, befungePrints p n (toString x) := by
  obtain ⟨prog, hprog⟩ := exists_fixed_twoCounter hf
  exact ⟨compileInput prog, fun n => ⟨(compileInput_halts_iff prog n).trans (hprog n).1,
    fun x hx => compileInput_prints ((hprog n).2 x hx)⟩⟩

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
  refine ⟨fun a => Nat.pair (Encodable.encode c) (Encodable.encode a),
    (Primrec₂.natPair.comp (.const _) Primrec.encode).to_comp, fun a => ?_⟩
  rw [(hp _).1, Nat.unpair_pair, Denumerable.ofNat_encode, hc]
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
