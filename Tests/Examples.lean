/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Examples

/-!
# Example Program Tests
-/

@[expose] public section

namespace LeanFunge.Tests

open LeanFunge.Examples

example : (run 26 helloState).map (fun s => s.output) = some "Hello World!" :=
  hello_world_output

example : run 27 helloState = none :=
  hello_world_halts

example : (run 3 arithmeticState).map (fun s => Stack.top s.stack) = some 5 :=
  arithmetic_stack_top

example : (run 4 arithmeticState).map (fun s => s.output) = some "5" :=
  arithmetic_output

example : run 5 arithmeticState = none :=
  arithmetic_halts

example : (run 4 trampState).map (fun s => s.stack) = some [3] :=
  trampoline_skips

example : run 5 trampState = none :=
  trampoline_halts

example : (run 8 putState).map (fun s => s.output) = some "5" :=
  put_get_roundtrip

example : run 9 putState = none :=
  put_get_halts

example : (run 131 countdownState).map (fun s => s.output) = some "321" :=
  countdown_output

example : run 133 countdownState = none :=
  countdown_halts

example : (run 133 factorialState).map (fun s => s.stack) = some [6] :=
  factorial_stack

example : run 134 factorialState = none :=
  factorial_halts

example (n : ℕ) :
    (run (18 * n + 15) (factorialInputState n)).map (fun s => s.output)
      = some (toString n.factorial) :=
  factorialInput_output n

example (n : ℕ) : run (18 * n + 16) (factorialInputState n) = none :=
  factorialInput_halts n

example (n : ℕ) : halts (factorialInputState n) :=
  halts_of_run_eq_none _ (factorialInput_halts n)

example (n : ℕ) :
    (run (40 * (natDigits n).length - 10) (printDecimalState n)).map (fun s => s.output)
      = some (toString n) :=
  printDecimal_output n

example (n : ℕ) : halts (printDecimalState n) :=
  halts_of_run_eq_none _ (printDecimal_halts n)

example : (run 4 inputState).map (fun s => s.output) = some "7" :=
  input_output

example : run 5 inputState = none :=
  input_halts

example : (run 2 multiState).map (fun s => s.output) = some "12" :=
  multi_output

example : run 3 multiState = none :=
  multi_halts

example : (run 1 negState).map (fun s => Stack.top s.stack) = some (-3) :=
  neg_stack

example : run 2 negState = none :=
  neg_halts

example : (run 8 selfmodState).map (fun s => s.grid.get 8 0) = some '@' :=
  selfmod_writes

example : run 9 selfmodState = none :=
  selfmod_halts

example : (run 7 execState).map (fun s => s.grid.get 7 0) = some '1' :=
  exec_writes

example : (run 9 execState).map (fun s => s.stack) = some [1] :=
  exec_stack

example : run 10 execState = none :=
  exec_halts

example : (run 2407 quineState).map (fun s => s.output) = some quineStr :=
  quine_output

example : run 2408 quineState = none :=
  quine_halts

example : (run 2 echoState).map (fun s => s.output) = some "x" :=
  echo_output

example : run 3 echoState = none :=
  echo_halts

example : (run 6 wrapState).map (fun s => (s.pc, s.grid.get 0 0)) = some ((0, 0), '@') :=
  wrap_writes

example : run 7 wrapState = none :=
  wrap_halts

example (d : Direction) :
    stepRel coinState (some (coinAfter d)) ∧
      decodeChar ((coinAfter d).grid.get (coinAfter d).pc.1 (coinAfter d).pc.2)
        = .halt :=
  coin_step_any d

example (d : Direction) : runRel 2 coinState none :=
  coin_halts_any d

example :
    (coinAfter .up).pc ≠ (coinAfter .down).pc ∧
      (coinAfter .left).pc ≠ (coinAfter .right).pc ∧
      runRel 2 coinState none :=
  coin_halts_nondeterministic

example : run 2 coinState = none :=
  coin_deterministic_halts

example (s' : Option (State 3 3)) (h : stepRel coinState s') :
    ∃ d : Direction, s' = some (coinAfter d) :=
  coin_step_only s' h

example (result : Option (State 3 3)) (h : runRel 2 coinState result) :
    result = none :=
  coin_halts_only result h

end LeanFunge.Tests
