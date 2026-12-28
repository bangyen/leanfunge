/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import all Init.Data.Repr
public import LeanFunge.Core.Semantics
public import LeanFunge.Theory.Output
public import LeanFunge.Theory.Run.Relational
public import LeanFunge.Theory.Step
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Factorial of Any Input

A program that reads a natural number `n` and prints `n!`, proved correct for
every `n`. The other examples are checked by running them on fixed inputs; here
the two loops are handled by induction.

```text
&>:  v v *_$.@
 ^-1:_!>\:^
```

The first loop counts down, leaving `0, 1, …, n` on the stack with `0` on top.
Then `!` turns the `0` into a `1`, and the second loop multiplies the top two
values until only one is left. Everything stays on the stack, because a
playfield cell holds a character and could not store a large counter.

The playfield has the standard size of 80×25, so this is the program that
`lake exe befunge` runs when given these two lines.

## Main definitions

* `factorialInputRows`, `factorialInputGrid`: The program and its playfield.
* `factorialInputState`: The initial state, reading `n`.
* `factorialAt`: A state of the run, with its stack and output.
* `countUp`: The stack `1, 2, …, n` on top of another.

## Theorems

* `factorialInput_cells`: The cells that the run visits.
* `countDown_step`: One pass of the first loop.
* `countDown_exit`: Leaving the first loop.
* `countDown_run`: The whole first loop.
* `multiply_step`: One pass of the second loop.
* `multiply_run`: The whole second loop.
* `multiply_exit`: Leaving the second loop and printing.
* `factorialInput_read`: Reading the input.
* `factorialInput_run`: The state after `18 * n + 15` steps.
* `factorialInput_output`: The program prints `n!`.
* `factorialInput_halts`: The program halts after `18 * n + 16` steps.
-/

@[expose] public section

namespace LeanFunge.Examples

/-- The two rows of the program. -/
def factorialInputRows : List (List Char) :=
  [String.toList "&>:  v v *_$.@",
   String.toList " ^-1:_!>\\:^"]

/-- The playfield of the program, at the standard size. -/
def factorialInputGrid : Grid 80 25 :=
  Grid.ofRows 80 25 factorialInputRows

/-- The initial state, reading the decimal form of `n`. -/
def factorialInputState (n : ℕ) : State 80 25 :=
  { State.init factorialInputGrid with input := (toString n).toList }

/-- A state of the run: only the position, direction, stack, and output vary
    once the input has been read. -/
def factorialAt (pc : ℕ × ℕ) (dir : Direction) (stack : Stack) (output : String) :
    State 80 25 :=
  { grid := factorialInputGrid, stack, pc, dir, stringMode := false, output, input := [] }

/-- The stack `1, 2, …, n` on top of `rest`. -/
def countUp : ℕ → Stack → Stack
  | 0, rest => rest
  | n + 1, rest => countUp n (((n + 1 : ℕ) : Int) :: rest)

/-- The cells that the run visits. -/
theorem factorialInput_cells :
    factorialInputGrid.get 0 0 = '&' ∧ factorialInputGrid.get 1 0 = '>' ∧
    factorialInputGrid.get 2 0 = ':' ∧ factorialInputGrid.get 3 0 = ' ' ∧
    factorialInputGrid.get 4 0 = ' ' ∧ factorialInputGrid.get 5 0 = 'v' ∧
    factorialInputGrid.get 7 0 = 'v' ∧ factorialInputGrid.get 8 0 = ' ' ∧
    factorialInputGrid.get 9 0 = '*' ∧ factorialInputGrid.get 10 0 = '_' ∧
    factorialInputGrid.get 11 0 = '$' ∧ factorialInputGrid.get 12 0 = '.' ∧
    factorialInputGrid.get 13 0 = '@' ∧ factorialInputGrid.get 1 1 = '^' ∧
    factorialInputGrid.get 2 1 = '-' ∧ factorialInputGrid.get 3 1 = '1' ∧
    factorialInputGrid.get 4 1 = ':' ∧ factorialInputGrid.get 5 1 = '_' ∧
    factorialInputGrid.get 6 1 = '!' ∧ factorialInputGrid.get 7 1 = '>' ∧
    factorialInputGrid.get 8 1 = '\\' ∧ factorialInputGrid.get 9 1 = ':' ∧
    factorialInputGrid.get 10 1 = '^' := by
  decide

/-- One pass of the first loop pushes the predecessor of a nonzero top. -/
theorem countDown_step (k : Int) (hk : k ≠ 0) (d : Direction) (rest : Stack) (out : String) :
    run 10 (factorialAt (1, 0) d (k :: rest) out)
      = some (factorialAt (1, 0) .up ((k - 1) :: k :: rest) out) := by
  simp only [
    run, step, stepState, factorialAt, factorialInput_cells, decodeChar, stepPos, Stack.push,
    Stack.top, Stack.pop, Stack.drop, Stack.dup, Stack.applyBinary, Direction.chooseH, hk,
    Option.bind_some, ↓Char.isValue, ↓reduceIte, Nat.add_one_sub_one,
    Nat.reduceAdd, Nat.reduceMod, Nat.zero_mod, Nat.one_mod, Nat.mod_self, zero_add,
    Char.reduceEq, imp_self]

/-- The first loop ends at `0`, which `!` turns into `1`. -/
theorem countDown_exit (d : Direction) (rest : Stack) (out : String) :
    run 7 (factorialAt (1, 0) d (0 :: rest) out)
      = some (factorialAt (7, 1) .right (1 :: rest) out) := by
  simp only [
    run, step, stepState, factorialAt, factorialInput_cells, decodeChar, stepPos, Stack.push,
    Stack.top, Stack.pop, Stack.drop, Stack.dup, Direction.chooseH, Option.bind_some,
    ↓Char.isValue, ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.zero_mod,
    Nat.one_mod, zero_add, Char.reduceEq, imp_self]

/-- The first loop turns `n` into `1, 1, 2, …, n`. -/
theorem countDown_run (n : ℕ) (d : Direction) (rest : Stack) (out : String) :
    run (10 * n + 7) (factorialAt (1, 0) d ((n : Int) :: rest) out)
      = some (factorialAt (7, 1) .right (1 :: countUp n rest) out) := by
  induction n generalizing d rest with
  | zero => exact countDown_exit d rest out
  | succ n ih =>
      have hpass := countDown_step ((n + 1 : ℕ) : Int) (by omega) d rest out
      rw [show ((n + 1 : ℕ) : Int) - 1 = (n : Int) by omega] at hpass
      rw [show 10 * (n + 1) + 7 = 10 + (10 * n + 7) by omega]
      exact run_append _ _ _ _ _ hpass (ih .up _)

/-- One pass of the second loop multiplies the top two values, provided the
    second is nonzero. -/
theorem multiply_step (a b : Int) (hb : b ≠ 0) (d : Direction) (rest : Stack)
    (out : String) :
    run 8 (factorialAt (7, 1) d (a :: b :: rest) out)
      = some (factorialAt (7, 1) .down (a * b :: rest) out) := by
  simp only [
    run, step, stepState, factorialAt, factorialInput_cells, decodeChar, stepPos,
    Stack.top, Stack.pop, Stack.drop, Stack.dup, Stack.swap, Stack.applyBinary,
    Direction.chooseH, hb, Option.bind_some, ↓Char.isValue, ↓reduceIte, Nat.add_one_sub_one,
    Nat.reduceAdd, Nat.reduceMod, Nat.zero_mod, Nat.one_mod, Nat.mod_self, zero_add,
    Char.reduceEq, imp_self]

/-- The second loop multiplies `a` by `1, 2, …, n`. -/
theorem multiply_run (n : ℕ) (a : Int) (d : Direction) (rest : Stack) (out : String) :
    ∃ d' : Direction, run (8 * n) (factorialAt (7, 1) d (a :: countUp n rest) out)
      = some (factorialAt (7, 1) d' (a * (n.factorial : Int) :: rest) out) := by
  induction n generalizing rest with
  | zero => exact ⟨d, by rw [Nat.factorial_zero, Nat.cast_one, Int.mul_one]; rfl⟩
  | succ n ih =>
      obtain ⟨d', hrun⟩ := ih (((n + 1 : ℕ) : Int) :: rest)
      refine ⟨.down, ?_⟩
      have hpass := multiply_step (a * (n.factorial : Int)) ((n + 1 : ℕ) : Int) (by omega)
        d' rest out
      rw [Int.mul_assoc, ← Nat.cast_mul, Nat.mul_comm n.factorial,
        ← Nat.factorial_succ] at hpass
      exact run_append _ _ _ (8 * n) 8 hrun hpass

/-- With one value left, the second loop ends: the empty stack supplies a `0`,
    and the value is printed. -/
theorem multiply_exit (a : Int) (d : Direction) (out : String) :
    run 7 (factorialAt (7, 1) d [a] out)
      = some (factorialAt (13, 0) .right [] (out ++ String.ofList (formatInt a))) := by
  simp only [
    run, step, stepState, factorialAt, factorialInput_cells, decodeChar, stepPos,
    Stack.top, Stack.pop, Stack.drop, Stack.dup, Stack.swap, Direction.chooseH,
    Option.bind_some, ↓Char.isValue, ↓reduceIte, Nat.add_one_sub_one, Nat.reduceAdd,
    Nat.reduceMod, Nat.zero_mod, Nat.one_mod, Nat.mod_self]

/-- Reading the input leaves `n` on the stack. -/
theorem factorialInput_read (n : ℕ) :
    run 1 (factorialInputState n) = some (factorialAt (1, 0) .right [(n : Int)] "") := by
  have hparse : parseInt (toString n).toList = ([], (n : Int)) := by
    rw [← parseInt_formatNat n]
    exact congrArg parseInt (String.toList_ofList)
  simp only [
    run, step, stepState, factorialAt, factorialInputState, State.init, factorialInput_cells,
    decodeChar, stepPos, Stack.push, hparse, Option.bind_some, ↓Char.isValue, zero_add,
    Nat.one_mod, Nat.zero_mod]

/-- After `18 * n + 15` steps the program has printed `n!` and reached `@`. -/
theorem factorialInput_run (n : ℕ) :
    run (18 * n + 15) (factorialInputState n)
      = some (factorialAt (13, 0) .right [] (toString n.factorial)) := by
  obtain ⟨d, hmul⟩ := multiply_run n 1 .right [] ""
  rw [Int.one_mul] at hmul
  have hexit := multiply_exit (n.factorial : Int) d ""
  have h := run_append _ _ _ _ _ (factorialInput_read n)
    (run_append _ _ _ _ _ (countDown_run n .right [] "")
      (run_append _ _ _ _ _ hmul hexit))
  rw [show 18 * n + 15 = 1 + (10 * n + 7 + (8 * n + 7)) by omega, h, String.empty_append]
  rfl

/-- **The program prints `n!`**, for every natural number `n`. -/
theorem factorialInput_output (n : ℕ) :
    (run (18 * n + 15) (factorialInputState n)).map (fun s => s.output)
      = some (toString n.factorial) := by
  rw [factorialInput_run n]
  rfl

/-- The program halts after `18 * n + 16` steps, for every natural number `n`. -/
theorem factorialInput_halts (n : ℕ) :
    run (18 * n + 16) (factorialInputState n) = none := by
  refine run_append _ _ _ (18 * n + 15) 1 (factorialInput_run n) ?_
  simp only [
    run, step, factorialAt, factorialInput_cells, decodeChar, Option.bind_some, ↓Char.isValue]

end LeanFunge.Examples
