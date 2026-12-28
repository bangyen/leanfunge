/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Core.Semantics
public import Mathlib.Data.Nat.Notation

/-!
# Command-Line Interpreter

The driver behind `lake exe befunge`. Every transition is the verified
`LeanFunge.stepChoice`; this module only loads programs, draws the directions
taken at `?`, and performs input and output.

## Main definitions

* `Options`, `parseArgs`: The command line.
* `sourceRows`, `loadGrid`: Program text as a playfield.
* `seedGen`: The random generator for a seed.
* `randomDirection`: Draw a direction for a `?`.
* `needsInput`: Whether the next step reads from an exhausted input stream.
* `Outcome`, `runLoop`: Run a program against real streams.
* `runSource`: Run a program's text, returning the exit code.
* `cli`: The whole command.
-/

@[expose] public section

namespace LeanFunge.Cli

/-- The number of steps a program may take unless `--max-steps` says
    otherwise. -/
def defaultMaxSteps : ℕ := 100000000

/-- The parsed command line. -/
structure Options where
  /-- The program file. -/
  path : String
  /-- The number of steps the program may take. -/
  maxSteps : ℕ := defaultMaxSteps
  /-- The seed for `?`, or `none` for a fresh one. -/
  seed : Option ℕ := none

/-- The help text. -/
def usage : String :=
  "Usage: befunge [--max-steps N] [--seed N] PROGRAM\n\n\
   Run a Befunge-93 program, reading its input from stdin.\n\n\
   Options:\n  \
   --max-steps N  stop after N steps (default: " ++ toString defaultMaxSteps ++ ")\n  \
   --seed N       repeat the same random choices at each `?`\n  \
   -h, --help     show this help\n\n\
   Exit codes: 0 halted, 1 error, 2 step limit reached.\n"

/-- Parse the command line, given the options read so far. -/
def parseArgs (path : Option String) (maxSteps : ℕ) (seed : Option ℕ) :
    List String → Except String Options
  | [] =>
      match path with
      | some path => .ok { path, maxSteps, seed }
      | none => .error "no program given"
  | "--max-steps" :: n :: rest =>
      match n.toNat? with
      | some n => parseArgs path n seed rest
      | none => .error s!"--max-steps needs a number, got '{n}'"
  | "--seed" :: n :: rest =>
      match n.toNat? with
      | some n => parseArgs path maxSteps (some n) rest
      | none => .error s!"--seed needs a number, got '{n}'"
  | ["--max-steps"] => .error "--max-steps needs a number"
  | ["--seed"] => .error "--seed needs a number"
  | arg :: rest =>
      if arg.startsWith "-" then .error s!"unknown option '{arg}'"
      else if path.isSome then .error "more than one program given"
      else parseArgs (some arg) maxSteps seed rest

/-- The rows of a program's text, accepting Unix and Windows line endings. -/
def sourceRows (source : String) : List (List Char) :=
  ((source.replace "\r\n" "\n").splitOn "\n").map String.toList

/-- The playfield width for the given rows: at least the standard 80. -/
def gridWidth (rows : List (List Char)) : ℕ :=
  rows.foldl (fun n row => max n row.length) 80

/-- The playfield height for the given rows: at least the standard 25. -/
def gridHeight (rows : List (List Char)) : ℕ :=
  max 25 rows.length

/-- Load a program's rows into a playfield that fits them. -/
def loadGrid (rows : List (List Char)) : Grid (gridWidth rows) (gridHeight rows) :=
  Grid.ofRows _ _ rows

/-- The random generator for a seed. The first few draws of `mkStdGen` barely
    depend on small seeds, so they are discarded. -/
def seedGen (seed : ℕ) : StdGen :=
  (List.range 4).foldl (fun gen _ => (stdNext gen).2) (mkStdGen seed)

/-- Draw a direction for a `?`, each equally likely. -/
def randomDirection (gen : StdGen) : Direction × StdGen :=
  let (n, gen) := randNat gen 0 3
  match n with
  | 0 => (.up, gen)
  | 1 => (.down, gen)
  | 2 => (.left, gen)
  | _ => (.right, gen)

/-- Whether the next step may read past the input fetched so far: `~` needs a
    character, and `&` one that is not whitespace. -/
def needsInput (s : State w h) : Bool :=
  !s.stringMode &&
    match decodeChar (s.grid.get s.pc.1 s.pc.2) with
    | .inputInt => s.input.all Char.isWhitespace
    | .inputChar => s.input.isEmpty
    | _ => false

/-- How a run ended. -/
inductive Outcome where
  | halted
  | stepLimit

/-- Run up to `fuel` steps, printing output as it is produced. Input is fetched
    a line at a time, only when a step needs it, so prompts appear before the
    program waits; `eof` records that the stream is exhausted. Once `&`
    reaches a character that is not whitespace, it stops by the end of that
    line, so this agrees with supplying all of the input up front.

    `cells` holds the current playfield as an array, over the initial playfield
    `start`. By `LeanFunge.stepChoice_grid_ofArray`, swapping it in after a `p`
    leaves the state unchanged, so it affects only speed.

    `gen` supplies the direction taken at each `?`. By
    `LeanFunge.stepRel_iff_stepChoice`, every step is one that the
    nondeterministic semantics allows. -/
def runLoop (stdin stdout : IO.FS.Stream) (start : Grid w h) (fuel : ℕ)
    (cells : Array Char) (gen : StdGen) (eof : Bool) (s : State w h) : IO Outcome :=
  match fuel with
  | 0 => return .stepLimit
  | fuel + 1 => do
      let mut s := s
      let mut eof := eof
      while !eof && needsInput s do
        stdout.flush
        let line ← stdin.getLine
        eof := line.isEmpty
        s := { s with input := s.input ++ line.toList }
      let write := stepWrite s
      let printed := s.output.rawEndPos
      let (d, gen) := if atRandom s then randomDirection gen else (s.dir, gen)
      match stepChoice d s with
      | none => return .halted
      | some s' =>
          if printed < s'.output.rawEndPos then
            stdout.putStr (String.Pos.Raw.extract s'.output printed s'.output.rawEndPos)
          match write with
          | none => runLoop stdin stdout start fuel cells gen eof s'
          | some (x, y, c) =>
              let cells := Grid.putArray w h cells x y c
              runLoop stdin stdout start fuel cells gen eof
                { s' with grid := Grid.ofArray cells start }

/-- Run a program's text, returning the exit code. -/
def runSource (source : String) (maxSteps seed : ℕ)
    (stdin stdout stderr : IO.FS.Stream) : IO UInt32 := do
  let rows := sourceRows source
  let start := loadGrid rows
  let cells := start.toArray
  let outcome ← runLoop stdin stdout start maxSteps cells (seedGen seed) false
    (State.init (Grid.ofArray cells start))
  stdout.flush
  match outcome with
  | .halted => return 0
  | .stepLimit =>
      stderr.putStr s!"befunge: stopped after {maxSteps} steps \
        without halting; raise the limit with --max-steps\n"
      return 2

/-- The whole command: run the program named by `args` against the given
    streams, and return the exit code. -/
def cli (args : List String) (stdin stdout stderr : IO.FS.Stream) : IO UInt32 :=
  if args.contains "--help" || args.contains "-h" then do
    stdout.putStr usage
    return 0
  else
    match parseArgs none defaultMaxSteps none args with
    | .error msg => do
        stderr.putStr s!"befunge: {msg}\n\n{usage}"
        return 1
    | .ok opts =>
        tryCatch (do
          let source ← IO.FS.readFile opts.path
          let seed ← match opts.seed with
            | some seed => pure seed
            | none => IO.rand 0 (2 ^ 31)
          runSource source opts.maxSteps seed stdin stdout stderr) fun e => do
          stderr.putStr s!"befunge: {e}\n"
          return 1

end LeanFunge.Cli
