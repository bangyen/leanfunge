/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Cli

/-!
# The `befunge` Executable

Run it with `lake exe befunge program.bf`; see `LeanFunge.Cli`.

## Main definitions

* `main`: The executable's entry point.
-/

@[expose] public section

/-- Run the command-line interpreter on the process's own streams. -/
def main (args : List String) : IO UInt32 := do
  LeanFunge.Cli.cli args (← IO.getStdin) (← IO.getStdout) (← IO.getStderr)
