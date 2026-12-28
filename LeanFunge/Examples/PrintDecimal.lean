/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanFunge.Core.Semantics
import LeanFunge.Theory.Output
import LeanFunge.Theory.Run.Relational
import LeanFunge.Theory.Step

/-!
# Printing Any Number in Decimal

A program that reads a natural number `n` and prints its decimal digits one
character at a time with `,`, proved correct for every `n`.

```text
&>:55+%68*+\55+/:v
 ^               _$>:#,_@
```

The first loop replaces the top value `n` by `n / 10` and leaves the character
code of `n % 10` underneath it, until the quotient is `0`. The codes are then on
the stack with the first digit on top, and the second loop prints them until the
empty stack supplies a `0`.

`DecimalOutput` does the same job but keeps its value in a playfield cell, which
holds a character, so it is wrong for some numbers. Here everything stays on the
stack.

## Main definitions

* `printDecimalRows`, `printDecimalGrid`: The program and its playfield.
* `printDecimalState`: The initial state, reading `n`.
* `printDecimalAt`: A state of the run, with its stack and output.
* `digitCodes`: The character codes of a list of digits.

## Theorems

* `printDecimal_cells`: The cells that the run visits.
* `splitDigits_step`: One pass of the first loop.
* `splitDigits_exit`: Leaving the first loop.
* `splitDigits_run`: The whole first loop.
* `printDigits_step`: One pass of the second loop.
* `printDigits_exit`: Leaving the second loop.
* `printDigits_run`: The whole second loop.
* `printDecimal_read`: Reading the input.
* `printDecimal_run`: The state when the program reaches `@`.
* `printDecimal_output`: The program prints `n`.
* `printDecimal_halts`: The program halts.
-/

namespace LeanFunge.Examples

/-- The two rows of the program. -/
def printDecimalRows : List (List Char) :=
  [String.toList "&>:55+%68*+\\55+/:v",
   String.toList " ^               _$>:#,_@"]

/-- The playfield of the program, at the standard size. -/
def printDecimalGrid : Grid 80 25 :=
  Grid.ofRows 80 25 printDecimalRows

/-- The initial state, reading the decimal form of `n`. -/
def printDecimalState (n : ℕ) : State 80 25 :=
  { State.init printDecimalGrid with input := (toString n).toList }

/-- A state of the run: only the position, direction, stack, and output vary
    once the input has been read. -/
def printDecimalAt (pc : ℕ × ℕ) (dir : Direction) (stack : Stack) (output : String) :
    State 80 25 :=
  { grid := printDecimalGrid, stack, pc, dir, stringMode := false, output, input := [] }

/-- The character codes of a list of digits. -/
def digitCodes (ds : List ℕ) : Stack :=
  ds.map fun d : ℕ => (d : Int) + 48

/-- The cells that the run visits. -/
theorem printDecimal_cells :
    (printDecimalGrid.get 0 0 = '&' ∧ printDecimalGrid.get 1 0 = '>' ∧
    printDecimalGrid.get 2 0 = ':' ∧ printDecimalGrid.get 3 0 = '5' ∧
    printDecimalGrid.get 4 0 = '5' ∧ printDecimalGrid.get 5 0 = '+' ∧
    printDecimalGrid.get 6 0 = '%' ∧ printDecimalGrid.get 7 0 = '6' ∧
    printDecimalGrid.get 8 0 = '8' ∧ printDecimalGrid.get 9 0 = '*' ∧
    printDecimalGrid.get 10 0 = '+' ∧ printDecimalGrid.get 11 0 = '\\' ∧
    printDecimalGrid.get 12 0 = '5' ∧ printDecimalGrid.get 13 0 = '5' ∧
    printDecimalGrid.get 14 0 = '+' ∧ printDecimalGrid.get 15 0 = '/' ∧
    printDecimalGrid.get 16 0 = ':' ∧ printDecimalGrid.get 17 0 = 'v') ∧
    (printDecimalGrid.get 1 1 = '^' ∧ printDecimalGrid.get 2 1 = ' ' ∧
    printDecimalGrid.get 3 1 = ' ' ∧ printDecimalGrid.get 4 1 = ' ' ∧
    printDecimalGrid.get 5 1 = ' ' ∧ printDecimalGrid.get 6 1 = ' ' ∧
    printDecimalGrid.get 7 1 = ' ' ∧ printDecimalGrid.get 8 1 = ' ' ∧
    printDecimalGrid.get 9 1 = ' ' ∧ printDecimalGrid.get 10 1 = ' ' ∧
    printDecimalGrid.get 11 1 = ' ' ∧ printDecimalGrid.get 12 1 = ' ' ∧
    printDecimalGrid.get 13 1 = ' ' ∧ printDecimalGrid.get 14 1 = ' ' ∧
    printDecimalGrid.get 15 1 = ' ' ∧ printDecimalGrid.get 16 1 = ' ' ∧
    printDecimalGrid.get 17 1 = '_' ∧ printDecimalGrid.get 18 1 = '$' ∧
    printDecimalGrid.get 19 1 = '>' ∧ printDecimalGrid.get 20 1 = ':' ∧
    printDecimalGrid.get 21 1 = '#' ∧ printDecimalGrid.get 22 1 = ',' ∧
    printDecimalGrid.get 23 1 = '_' ∧ printDecimalGrid.get 24 1 = '@') := by
  decide

/-- One pass of the first loop, when digits remain. -/
theorem splitDigits_step (n : Int) (hn : n / 10 ≠ 0) (d : Direction) (rest : Stack)
    (out : String) :
    run 34 (printDecimalAt (1, 0) d (n :: rest) out)
      = some (printDecimalAt (1, 0) .up (n / 10 :: (n % 10 + 48) :: rest) out) := by
  simp only [
    run, step, stepState, printDecimalAt, printDecimal_cells, decodeChar, stepPos, Stack.push,
    Stack.top, Stack.pop, Stack.drop, Stack.dup, Stack.swap, Stack.applyBinary,
    Direction.chooseH, hn, Int.reduceAdd, Int.reduceMul, Option.bind_some, ↓Char.isValue,
    ↓reduceIte, Nat.add_one_sub_one, Nat.reduceAdd, Nat.reduceMod, Nat.zero_mod, Nat.one_mod,
    Nat.mod_self, zero_add, Char.reduceEq, imp_self]

/-- The first loop ends when the quotient is `0`, which `$` discards. -/
theorem splitDigits_exit (n : Int) (hn : n / 10 = 0) (d : Direction) (rest : Stack)
    (out : String) :
    run 19 (printDecimalAt (1, 0) d (n :: rest) out)
      = some (printDecimalAt (19, 1) .right ((n % 10 + 48) :: rest) out) := by
  simp only [
    run, step, stepState, printDecimalAt, printDecimal_cells, decodeChar, stepPos, Stack.push,
    Stack.top, Stack.pop, Stack.drop, Stack.dup, Stack.swap, Stack.applyBinary,
    Direction.chooseH, hn, Int.reduceAdd, Int.reduceMul, Option.bind_some, ↓Char.isValue,
    ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.zero_mod, Nat.one_mod, zero_add]

/-- The first loop turns `n` into the character codes of its digits. -/
theorem splitDigits_run (n : ℕ) (d : Direction) (rest : Stack) (out : String) :
    run (34 * (natDigits n).length - 15) (printDecimalAt (1, 0) d ((n : Int) :: rest) out)
      = some (printDecimalAt (19, 1) .right (digitCodes (natDigits n) ++ rest) out) := by
  induction n using Nat.strong_induction_on generalizing d rest with
  | ind n ih =>
      by_cases hn : n < 10
      · have hexit := splitDigits_exit (n : Int) (by omega) d rest out
        rw [show (n : Int) % 10 = n by omega] at hexit
        unfold natDigits
        rw [ite_eq_left hn]
        exact hexit
      · have hpass := splitDigits_step (n : Int) (by omega) d rest out
        have hrun := ih (n / 10) (by omega) .up ((((n % 10 : ℕ) : Int) + 48) :: rest)
        have hpos := List.length_pos_iff.mpr (natDigits_ne_empty (n / 10))
        unfold natDigits
        rw [ite_eq_right hn, List.length_append, List.length_singleton,
          show 34 * ((natDigits (n / 10)).length + 1) - 15
            = 34 + (34 * (natDigits (n / 10)).length - 15) by omega]
        rw [digitCodes, List.map_append, List.append_assoc]
        exact run_append _ _ _ _ _ hpass hrun

/-- One pass of the second loop prints a nonzero character code. -/
theorem printDigits_step (c : Int) (hc : c ≠ 0) (d : Direction) (rest : Stack) (out : String) :
    run 6 (printDecimalAt (19, 1) d (c :: rest) out)
      = some (printDecimalAt (19, 1) .left rest (out.push (Char.ofNat c.toNat))) := by
  simp only [
    run, step, stepState, printDecimalAt, printDecimal_cells, decodeChar, stepPos,
    Stack.top, Stack.pop, Stack.drop, Stack.dup, Direction.chooseH, hc, Option.bind_some,
    ↓Char.isValue, ↓reduceIte, Nat.add_one_sub_one, Nat.reduceAdd, Nat.reduceMod, Nat.one_mod]

/-- The second loop ends when the empty stack supplies a `0`. -/
theorem printDigits_exit (d : Direction) (out : String) :
    run 4 (printDecimalAt (19, 1) d [] out)
      = some (printDecimalAt (24, 1) .right [] out) := by
  simp only [
    run, step, stepState, printDecimalAt, printDecimal_cells, decodeChar, stepPos,
    Stack.top, Stack.pop, Stack.drop, Stack.dup, Direction.chooseH, Option.bind_some,
    ↓Char.isValue, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.one_mod]

/-- The second loop prints a stack of digit codes. -/
theorem printDigits_run (ds : List ℕ) (d : Direction) (out : String) :
    run (6 * ds.length + 4) (printDecimalAt (19, 1) d (digitCodes ds) out)
      = some (printDecimalAt (24, 1) .right []
          (out ++ String.ofList (ds.map digitChar))) := by
  induction ds generalizing d out with
  | nil =>
      rw [List.map_nil, String.ofList_nil, String.append_empty]
      exact printDigits_exit d out
  | cons a ds ih =>
      have hpass := printDigits_step ((a : Int) + 48) (by omega) d (digitCodes ds) out
      rw [show ((a : Int) + 48).toNat = a + 48 by omega] at hpass
      have hout : out ++ String.ofList ((a :: ds).map digitChar)
          = out.push (Char.ofNat (a + 48)) ++ String.ofList (ds.map digitChar) := by
        rw [← String.toList_inj]
        simp only [List.map_cons, String.toList_append, String.toList_ofList,
          String.toList_push, List.append_assoc, List.singleton_append, digitChar]
      rw [hout, List.length_cons, show 6 * (ds.length + 1) + 4 = 6 + (6 * ds.length + 4) by omega]
      exact run_append _ _ _ _ _ hpass (ih .left _)

/-- Reading the input leaves `n` on the stack. -/
theorem printDecimal_read (n : ℕ) :
    run 1 (printDecimalState n) = some (printDecimalAt (1, 0) .right [(n : Int)] "") := by
  have hparse : parseInt (toString n).toList = ([], (n : Int)) := by
    rw [← parseInt_formatNat n]
    exact congrArg parseInt (String.toList_ofList)
  simp only [
    run, step, stepState, printDecimalAt, printDecimalState, State.init, printDecimal_cells,
    decodeChar, stepPos, Stack.push, hparse, Option.bind_some, ↓Char.isValue, zero_add,
    Nat.one_mod, Nat.zero_mod]

/-- The program has printed `n` and reached `@` after `40 * k - 10` steps, where
    `k` is the number of digits. -/
theorem printDecimal_run (n : ℕ) :
    run (40 * (natDigits n).length - 10) (printDecimalState n)
      = some (printDecimalAt (24, 1) .right [] (toString n)) := by
  have hpos := List.length_pos_iff.mpr (natDigits_ne_empty n)
  have hsplit := splitDigits_run n .right [] ""
  rw [List.append_nil] at hsplit
  have h := run_append _ _ _ _ _ (printDecimal_read n)
    (run_append _ _ _ _ _ hsplit (printDigits_run (natDigits n) .right ""))
  rw [show 40 * (natDigits n).length - 10
    = 1 + (34 * (natDigits n).length - 15 + (6 * (natDigits n).length + 4)) by omega, h,
    String.empty_append, ← toDigits_natDigits]
  rfl

/-- **The program prints `n`**, for every natural number `n`. -/
theorem printDecimal_output (n : ℕ) :
    (run (40 * (natDigits n).length - 10) (printDecimalState n)).map (fun s => s.output)
      = some (toString n) := by
  rw [printDecimal_run n]
  rfl

/-- The program halts one step later, for every natural number `n`. -/
theorem printDecimal_halts (n : ℕ) :
    run (40 * (natDigits n).length - 10 + 1) (printDecimalState n) = none := by
  refine run_append _ _ _ _ 1 (printDecimal_run n) ?_
  simp only [
    run, step, printDecimalAt, printDecimal_cells, decodeChar, Option.bind_some, ↓Char.isValue]

end LeanFunge.Examples
