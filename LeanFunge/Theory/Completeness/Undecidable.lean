/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Completeness.Encodable
public import LeanFunge.Theory.Completeness.LayoutBoot
public import LeanFunge.Theory.Completeness.LayoutRows
public import LeanFunge.Theory.Completeness.LayoutSimulationNormalize
public import LeanFunge.Theory.Completeness.Minsky
public import LeanFunge.Theory.Completeness.PrimrecLayout
public import Mathlib.Computability.Halting

/-!
# Undecidability of Befunge-93 Halting

The halting of Befunge-93 programs is undecidable, and at least as hard as every
recursively enumerable predicate. `Minsky` proves both for two-counter machines,
and the compiler from two-counter machines to Befunge carries them over. Nothing
is assumed (see `UNDECIDABILITY.md`).

The statements are phrased over program *text* rather than over interpreter
states: `Grid` stores its cells as a
function `ℕ → ℕ → Char`, which is not `Primcodable`, so no predicate over grids
can be the domain of a `ComputablePred` at all.

## Main definitions

* `compile`: The compiled playfield of a machine, as text.
* `befungeHalts`: Whether a program, given as text, halts.

## Theorems

* `compile_halts_iff`: Halting of the compiled text is halting of the machine.
* `computable_compile`: The compiler is computable.
* `twoCounter_reduces_to_befunge`: Two-counter halting reduces to Befunge-93
  halting.
* `befunge_halting_hard`: Every recursively enumerable predicate reduces to
  Befunge-93 halting.
* `befunge_undecidable`: Befunge-93 halting is undecidable.
-/

@[expose] public section

namespace LeanFunge

namespace Completeness

open Grid

/-- The compiled playfield of a machine, as text: the dimensions and the rows.
    Normalizing first makes the compiler total — every program, well-placed or
    not, maps to a playfield that simulates it. -/
def compile (prog : CMProgram) : ℕ × ℕ × List (List Char) :=
  (playfieldWidth (normalize prog),
    playfieldHeight (normalize prog),
    playfieldRowsOf ['1'] (normalize prog))

/-- Halting of the compiled text is halting of the machine. -/
theorem compile_halts_iff (prog : CMProgram) :
    halts (State.init (Grid.ofRows (compile prog).1 (compile prog).2.1
        (compile prog).2.2))
      ↔ CMInstr.halts prog (CMInstr.startCM 0 0) := by
  have hne : normalize prog ≠ [] := by
    unfold normalize
    exact List.append_ne_nil_of_right_ne_nil _
      (by simp only [ne_eq, List.cons_ne_self, not_false_eq_true])
  have hwp : wellPlaced (normalize prog) := wellPlaced_normalize prog
  change halts (State.init (Grid.ofRows (playfieldWidth (normalize prog))
    (playfieldHeight (normalize prog)) (playfieldRowsOf ['1'] (normalize prog)))) ↔ _
  rw [ofRows_playfieldRowsOf (normalize prog) hne]
  exact (boot_halts_iff (normalize prog) hne hwp).trans
    (normalize_halts_iff prog (CMInstr.startCM 0 0))

/-- The compiler is computable. -/
theorem computable_compile : Computable compile :=
  (Primrec.pair (primrec_playfieldWidth.comp primrec_normalize)
    (Primrec.pair (primrec_playfieldHeight.comp primrec_normalize)
      (primrec_playfieldRowsOf.comp primrec_normalize))).to_comp

/-- Whether a Befunge-93 program halts from the origin with no input. The program
    is a width, a height, and rows of text. -/
def befungeHalts (p : ℕ × ℕ × List (List Char)) : Prop :=
  halts (State.init (Grid.ofRows p.1 p.2.1 p.2.2))

/-- Two-counter halting reduces to Befunge-93 halting. -/
theorem twoCounter_reduces_to_befunge :
    (fun prog : CMProgram => CMInstr.halts prog (CMInstr.startCM 0 0)) ≤₀ befungeHalts :=
  ⟨compile, computable_compile, fun prog => (compile_halts_iff prog).symm⟩

/-- **Befunge-93 halting is as hard as any recursively enumerable predicate**:
    each one reduces to it. -/
theorem befunge_halting_hard {α : Type*} [Primcodable α] {P : α → Prop} (hP : REPred P) :
    P ≤₀ befungeHalts :=
  (twoCounter_halting_hard hP).trans twoCounter_reduces_to_befunge

/-- **Befunge-93 halting is undecidable.** -/
theorem befunge_undecidable : ¬ ComputablePred befungeHalts := fun h =>
  twoCounter_undecidable
    (ComputablePred.computable_of_manyOneReducible twoCounter_reduces_to_befunge h)

end Completeness

end LeanFunge
