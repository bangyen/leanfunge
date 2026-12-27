/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import Lean.Elab.Command
import LeanFunge.Cli

/-!
# Command-Line Interpreter Tests

These run the interpreter's compiled driver on in-memory streams.

## Main definitions

* `capture`: Run a command on in-memory streams.
* `expectOutput`: Require a program to halt with the given output.
* `expectStepLimit`: Require a program to reach its step limit.
* `expectError`: Require a command line to fail.
-/

namespace LeanFunge.Tests

open LeanFunge.Cli

/-- Run a command on in-memory streams, returning its exit code, output, and
    error output. -/
def capture (stdin : String)
    (command : IO.FS.Stream → IO.FS.Stream → IO.FS.Stream → IO UInt32) :
    IO (UInt32 × String × String) := do
  let input ← IO.mkRef { data := stdin.toUTF8 : IO.FS.Stream.Buffer }
  let output ← IO.mkRef {}
  let errors ← IO.mkRef {}
  let code ← command (.ofBuffer input) (.ofBuffer output) (.ofBuffer errors)
  return (code, String.fromUTF8! (← output.get).data, String.fromUTF8! (← errors.get).data)

/-- Run a program, failing unless it halts with the expected output. -/
def expectOutput (source stdin expected : String) (maxSteps : ℕ := 10000) : IO Unit := do
  let (code, output, errors) ← capture stdin (runSource source maxSteps)
  unless code = 0 ∧ output = expected ∧ errors = "" do
    throw (IO.userError s!"exit {code}, output {repr output}, errors {repr errors}")

/-- Run a program, failing unless it reaches the step limit having printed
    `expected`. -/
def expectStepLimit (source : String) (maxSteps : ℕ) (expected : String) : IO Unit := do
  let (code, output, errors) ← capture "" (runSource source maxSteps)
  unless code = 2 ∧ output = expected ∧
      (errors.splitOn s!"after {maxSteps} steps").length = 2 do
    throw (IO.userError s!"exit {code}, output {repr output}, errors {repr errors}")

/-- Run the command line, failing unless it exits with the given code and
    mentions `message` in its error output. -/
def expectError (args : List String) (code : UInt32) (message : String) : IO Unit := do
  let (actual, output, errors) ← capture "" (cli args)
  unless actual = code ∧ output = "" ∧ (errors.splitOn message).length > 1 do
    throw (IO.userError s!"exit {actual}, output {repr output}, errors {repr errors}")

run_cmd expectOutput "\"!dlroW olleH\",,,,,,,,,,,,@" "" "Hello World!"

-- Input: integers, characters, several lines, and end of input.
run_cmd expectOutput "&.~,@" "42x" "42x"

run_cmd expectOutput "~,~,~,~.@" "a\nb" "a\nb0"

run_cmd expectOutput "&.@" "" "0"

-- `&` skips whitespace, fetching as many lines as it takes to find a number.
run_cmd expectOutput "&&..@" "1\n2\n" "21"

run_cmd expectOutput "&&..@" "1\r\n\n \t\n-2" "-21"

run_cmd expectOutput "&.@" "\n \n" "0"

-- It leaves the line break after the number for `~`.
run_cmd expectOutput "&~~,,.@" "1\nx" "x\n1"

-- Characters in string mode are data, so `&` and `~` there read no input.
run_cmd expectOutput "\"~&\",,@" "unused" "&~"

-- Windows line endings load the same program.
run_cmd expectOutput "1v\r\n .\r\n @\r\n" "" "1"

-- A written cell is read back, executed, and wrapped at negative coordinates.
run_cmd expectOutput "\"A\"52p52g,@" "" "A"

run_cmd expectOutput ">88*80p" "" ""

run_cmd expectOutput "\"A\"01-0p\"O\"98*7+0g,@" "" "A"

-- Programs larger than 80×25 get a playfield that fits them.
run_cmd expectOutput (String.ofList (List.replicate 100 ' ') ++ "7.@") "" "7"

run_cmd expectOutput ("v" ++ String.join (List.replicate 30 "\n") ++ ">7.@") "" "7"

-- Halting takes a step, so a five-step program needs a limit of five.
run_cmd expectOutput "23+.@" "" "5" (maxSteps := 5)

run_cmd expectStepLimit "23+.@" 4 "5"

run_cmd expectError [] 1 "no program given"

run_cmd expectError ["a.bf", "b.bf"] 1 "more than one program"

run_cmd expectError ["--max-steps", "ten", "a.bf"] 1 "needs a number"

run_cmd expectError ["--fast", "a.bf"] 1 "unknown option"

run_cmd expectError ["/nonexistent/program.bf"] 1 "no such file"

end LeanFunge.Tests
