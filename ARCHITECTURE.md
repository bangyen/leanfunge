# LeanFunge Architecture

This document provides a technical overview of the `LeanFunge` project's design
patterns and core abstractions. It is intended for developers who wish to
contribute to the formal verification of the Befunge esolang.

## Core Abstractions

### Directions (`LeanFunge.Core.Direction`)

`Direction` is an inductive type with four constructors (`up`, `down`, `left`,
`right`). The `_` and `|` instructions pick a new direction from the top of the
stack via `Direction.chooseH` and `Direction.chooseV`:

- `chooseH v` = `.right` when `v = 0`, `.left` otherwise.
- `chooseV v` = `.down` when `v = 0`, `.up` otherwise.

`stepPos` moves a position one cell in a direction, reducing each coordinate
modulo the playfield size. This single function implements the toroidal wrap.

### The Stack (`LeanFunge.Core.Stack`)

`Stack` is an abbreviation for `List Int` with the top at the head. All
operations are total:

- `pop` returns `(rest, value)`; popping the empty stack yields `0`.
- `top`, `drop`, `dup`, and `swap` are defined in terms of `pop`/`push`.
- `applyBinary op` combines the top two elements; the first argument of `op` is
  the second-popped value (so `-` computes `second - top`).

> [!TIP]
> Because `pop` never fails, `step` remains a total function and every state
> transition is well-defined — no `Option` plumbing is needed for underflow.

### The Playfield (`LeanFunge.Core.Grid`)

A `Grid w h` is a structure wrapping a raw cell function `ℕ → ℕ → Char`.
Accessors reduce coordinates modulo `w`/`h`:

- `Grid.get g x y` reads `g.cells (y % h) (x % w)`.
- `Grid.put g x y c` writes the wrapped coordinate `(y % h, x % w)`.
- `Grid.wrapCoord n x` wraps a signed coordinate into `0, …, n - 1`. `p` and `g`
  apply it to the values they pop, so `-1` addresses the last column or row.

Because every access is modulo the playfield size, the playfield is a torus and
`p`/`g` may address any cell regardless of the program's bounding box.
`Grid.ofRows` builds a grid from a list of rows, treating missing cells as
spaces.

### Instructions (`LeanFunge.Core.Instruction`)

`Instruction` covers the Befunge-93 instruction set plus `.nop` for any
undecoded character. `decodeChar` is the total character decoder.

### State and Semantics (`LeanFunge.Core.State`, `LeanFunge.Core.Semantics`)

`State w h` bundles the playfield, stack, instruction pointer, direction,
string-mode flag, output string, and an explicit character input stream.

`stepString` and `stepState` implement the string-mode and normal steps. The
top-level transition `step : State w h → Option (State w h)` returns `none`
when `@` is executed outside string mode:

```
step s =
  let ch := s.grid.get s.pc.1 s.pc.2
  match (s.stringMode, decodeChar ch) with
  | (true, _)      => some (stepString s ch)   -- string mode: push codes
  | (false, halt)  => none                     -- @ halts
  | (false, instr) => some (stepState s instr)
```

`run n s` iterates `step` `n` times, threading `none` once the program halts,
and `halts s` asserts that some finite `run` reaches `none`.

> [!NOTE]
> The full nondeterminism of `?` is captured by the transition relation
> `stepRel : State w h → Option (State w h) → Prop`, which allows any of the
> four directions at a `?` outside string mode. The deterministic `step`
> fixes `?` to "keep the current direction" — one of the relation's possible
> outcomes — and `Theory.Random` proves this is a sound refinement of
> `stepRel`. `stepChoice d` takes direction `d` at a `?` instead, and is what the
> `befunge` command runs. Every verified example except `Random` is
> deterministic.

> [!NOTE]
> `~` consumes the head of the input stream and pushes its code (`0` at EOF).
> `&` parses a decimal integer from the input stream: leading whitespace,
> including line breaks, is skipped, an optional `-` sign is honored, and a maximal run of digits is
> consumed (`Core/Parser`). `Theory/Parser` proves that interpreting a
> number's decimal digits reconstructs the number.

## The Theory Layer

Theorems are kept separate from definitions (`LeanFunge/Theory`), mirroring the
project convention that `Core` files contain only definitions.

- `Theory/Stack.lean`: identity and involutive properties of the stack
  operations, together with the underflow semantics — every accessor on an
  empty or one-element stack (`pop_nil` through `applyBinary_singleton`),
  which fill missing operands with `0`. These proofs are definitional
  (`rfl`).
- `Theory/Grid.lean`: the `wrapCoord` lemmas for signed coordinates, and
  `get_put_self`, `put_put`, and `get_put_other` —
  algebra of the self-modifying playfield. The proofs expose the `if`/`dite`
  behind `put` with `change`, then reason with `dite_eq_left`/`dite_eq_right`.
  `ofRows_cells_out_of_rows` and `ofRows_cells_out_of_col` prove that the
  playfield construction fills missing rows and cells with spaces, and
  `put_get_roundtrip` proves the interpreter's `p`/`g` round-trip for valid
  non-negative codes.
- `Theory/Direction.lean`: toroidal wrapping (`stepPos_right_from_last`,
  `stepPos_left_from_zero`, `stepPos_down_from_last`, `stepPos_up_from_zero`),
  proved with `Nat.mod` arithmetic under `[NeZero]` assumptions;
  `runPos_right`/`runPos_down`/`runPos_up`/`runPos_left` generalize this to
  `k` steps in each direction, landing at the modular offset.
- `Theory/Step.lean`: single-step semantics for the instruction set. Each
  theorem unfolds `step`, rewrites the cell/stack/string-mode hypotheses, and
  simplifies with the relevant definitions. `run_halts_mono` shows that halting
  is monotone in the step count.
- `Theory/StepOps.lean`: single-step semantics for the remaining instructions —
  `/`, `%`, the comparison instruction, `:`, `\`, `$`, `~` (including the
  end-of-input case), and `&` — completing single-step coverage of the
  instruction set. Four lemmas prove that `#` skips across the torus wrap at
  every edge: `step_trampoline_right_from_last` (last column to column 1),
  `step_trampoline_left_from_first` (column 0 to column `w - 2`),
  `step_trampoline_down_from_last` (last row to row 1), and
  `step_trampoline_up_from_first` (row 0 to row `h - 2`). `step_div_zero` and
  `step_mod_zero` pin down division by zero, which is asymmetric: `/` pushes
  `0` but `%` pushes the dividend unchanged, inheriting Lean's `Int`
  conventions.
- `Theory/Invariance.lean`: program-level equivalence. A space is a pure no-op;
  every instruction except `p` leaves the playfield unchanged; and `p` writes
  exactly the addressed cell (bridging to `Theory/Grid`). These are the
  foundational "only `p` mutates the playfield" properties of the language.
- `Theory/Random.lean`: nondeterminism. The transition relation `stepRel`
  allows any direction at `?`; `step_refines_stepRel` shows the deterministic
  interpreter is a sound refinement, `stepRel_random_four` shows all four
  directions are reachable `?` outcomes, and the uniqueness/non-uniqueness
  theorems characterize the determinism boundary. `stepRel_iff_stepChoice` shows
  that `stepRel` permits exactly the outcomes of `stepChoice`.
- `Theory/Parser.lean`: integer input. `parseInt` (in `Core/Parser`) reads a
  signed decimal integer from the input stream; `natDigitsValue_natDigits`
  proves the decimal digits round-trip, and `parseInt_natDigits` shows parsing
  the digit characters of a number consumes the stream and recovers it.
- `Theory/Output.lean`: integer output. `formatInt` (in `Core/Parser`) is the
  redefinable decimal encoding used by the `.` instruction, a reducible
  counterpart of `toString`; `toDigits_natDigits` identifies it with the
  digits of `natDigits`, and `parseInt_formatInt` proves that re-parsing any
  `formatInt` output with `&` recovers the original integer — the generic dual
  of the `&` parser.
- `Theory/Run.lean`: run-level invariance and the memory model. A
  grid-preserving run leaves the playfield unchanged across the whole run
  (`run_grid_invariant`); a nop-only run leaves the stack unchanged
  (`run_stack_invariant`). A put step writes exactly one cell
  (`step_grid_put`, at the coordinates `putX`/`putY` with the character
  `putChar`), so a cell no step of a run writes keeps its value
  (`run_cell_invariant`), and the playfield after any number of steps is the
  initial playfield with the run's accumulated put writes (`runWrites`)
  applied in order (`run_grid_writes`).
- `Theory/ArrayGrid.lean`: the array-backed playfield used by the command-line
  interpreter. `Grid.put` wraps the cell function in a new closure each time, so
  reads slow down as a run writes. `ofArray_toArray` and `stepChoice_grid_ofArray`
  show that mirroring each write in an array gives an *equal* playfield.
- `Theory/Memory.lean`: the memory model of the example programs. A playfield
  with no put instruction anywhere (`gridNoPut`) is unchanged across any run
  (`run_grid_invariant_of_noPut`), which proves the quine never modifies
  itself at any number of steps (`quine_grid_invariant`) — a statement no
  fixed-step computation can make. The self-modifying programs each perform
  exactly one write (`selfmod_runWrites`, `exec_runWrites`), so their
  playfields are the initial playfield plus that write (`selfmod_grid`,
  `exec_grid`) and every other cell is unchanged (`selfmod_grid_other`,
  `exec_grid_other`).
- `Theory/Run/Halt.lean`: halting characterization and determinism. A run
  halts exactly when it reaches the `@` cell outside string mode
  (`halts_iff_at`); once halted it stays halted (`run_none_stays_none`), so a
  run reaches at most one halting configuration at one step count
  (`halt_unique`). Hence a halting run has a unique final state
  (`halts_unique_final`) and a unique output (`halt_output_unique`): for a
  fixed program and input the output is determined.
- `Theory/Run/String.lean`: string-mode block semantics and precedence.
  `run_string` pushes each traversed character's code and `run_string_block`
  composes the opening quote, the run, and the closing quote; `run_print` and
  `run_string_block_print` show the pushed codes print back out. String mode
  also takes precedence over the instruction set: `step_string_mode` and
  `run_string_mode` prove that while it is on, the interpreter never halts,
  writes the playfield, consumes input, produces output, or turns — the cells
  are data, not code. String mode is exactly a parity: `run_stringMode_parity`
  shows the mode after a run is the initial mode toggled once per executed
  `"`, counting cells the pointer executes rather than cells it crosses, so a
  quote skipped by `#` is correctly never counted.
- `Theory/Run/Divergence.lean`: divergence. A run on an all-space playfield
  never halts (`run_space_some`), and every successor state keeps the all-space
  playfield and stays out of string mode (`run_space_step`). This generalizes
  to any straight line of safe cells (`SafeLine`) — cells that neither halt,
  turn, write the playfield, nor toggle string mode: the pointer keeps its
  direction and stays on the line forever, so the program diverges
  (`not_halts_safe_line`), in all four directions. Excluding `p` is necessary
  because a write could place an `@` further along the line.
- `Theory/Run/Nondeterminism.lean`: the run-level laws for the transition
  relation. `stepRel_fields` splits a relational step into the deterministic
  step or a `?` redirect that changes only the direction and the pointer, so
  string-mode precedence, quote parity, and the I/O prefixes lift to `runRel`.
  The write trace and the straight-line divergence do not lift: the former is
  path-dependent, the latter is about travel in a fixed direction.
- `Theory/Run/Relational.lean`: multi-step relational semantics. `runRel`
  lifts `stepRel` to finite runs, including halt propagation; deterministic
  runs refine it, one-step relational runs coincide with `stepRel`, and both
  deterministic and relational runs compose across continuations.
- `Theory/Termination.lean`: termination analysis. `decreasing_machine_terminates`
  covers single counters, and `rankedMachine_terminates` generalizes it to any
  state type with a strictly decreasing ranking function, instantiated by the
  two-counter machine.
- `Theory/Completeness/`: Turing-completeness groundwork. `TwoCounter.lean`
  formalizes a Minsky two-counter machine (`inc`, `decz`, `halt`) with total,
  deterministic `step`/`run` semantics. `PairEncoding.lean` proves the
  arithmetic of the counter-pair encoding `2^c1 * 3^c2` used to carry both
  counters in a single stack value: increment is multiplication by `2`/`3`,
  decrement is division by `2`/`3`, and the zero tests are `value % 2 = 0`
  (counter 1 positive, even) and `value % 3 = 0` (counter 2 positive,
  divisible by 3). Both the `ℕ`-level identities and their `Int`-level
  counterparts (via `Int.natCast_ediv`/`natCast_emod`) are proven.
  `Routing.lean` proves the run-level geometry of the corridors: `run_spaces`
  moves the pointer through a run of spaces via `runPos` without touching the
  stack, the grid, the direction, string mode, the output, or the input, and
  `run_spaces_turn` (with `run_spaces_v` as a special case) composes a run of
  spaces with a turn cell of any direction, the general corridor pattern.
  `Layout.lean` begins the generic simulation: it defines the block geometry
  (entry columns chain by the block widths, block rows by the heights, both
  strictly increasing) and a `playfieldOf` generator that places every
  instruction's block cells.
  The generic cell lookup is proven by `LayoutCells.lean`: the
  playfield readback equals a last-cell lookup over the flattened placed
  cells, each block's body cells sit in its own row range and its corridor on
  its header row, and therefore any cell within a block's row range reads
  back exactly the block's body cell (`playfield_block_get`), for arbitrary
  programs. `LayoutBlock.lean` proves the generic block executions: an `inc`
  block multiplies the stack top by its counter digit and exits down its
  fall-through column, a `decz` block tests the remainder at the branch cell
  and either divides the value and falls through (counter positive) or sends
  the pointer up its corridor column (counter zero), a `jump` block sends the
  pointer up its corridor column, and `halt` prints the result and stops the
  machine.
  `LayoutRouting.lean` proves the generic fall-through drop: the bottom-right
  corner of a block's body is a space, and one step down from a block's
  bottom row lands the pointer on the next block's entry, the block lookup at
  any column, and the header-row lookup (a header cell is the corridor's turn
  or drop); it also holds the corridor drop foundations (a run down through
  spaces and exit `v`s) and the block-row lemma. The jump corridor's routing
  is then composed in `LayoutCorridor.lean`: the up segment's cells are
  spaces, the along row's cells other than the turn and drop are spaces, the
  drop column's cells are spaces or `v`s, and `corridor_run` composes the
  up-turn, along-drop, and down runs for arbitrary well-formed jump targets.
  The simulation (`LayoutSimulation.lean`) composes the
  block and routing runs into a step-for-step simulation of the two-counter
  machine: `sim_run` shows that for a well-placed program the playfield run
  reaches the successor block with the encoding of the successor state, or
  stops when the machine stops. The normalization
  (`LayoutSimulationNormalize.lean`) shows every two-counter machine is
  equivalent to a well-placed one (clamp the
  targets, append a `halt`), so `universal_simulation` provides a simulating
  playfield for every machine: its run matches the machine's encoded run and it
  halts exactly when the machine does (`simulation_halts_iff`; the converse
  direction rests on `sim_step` taking at least one playfield step per machine
  step, so the playfield step count grows with the machine's).
  The undecidability reduction sits on top of that. Its statement cannot
  quantify over interpreter states: `Grid` stores its cells as a *function*
  `ℕ → ℕ → Char`, which is not `Primcodable`, so the domain has to be program
  *text*. `LayoutRows.lean` supplies it — `playfieldRowsOf` emits the generated
  playfield as a `List (List Char)` and `ofRows_playfieldRowsOf` proves the two
  agree *as grids*, so the simulation theorems transport by rewriting rather
  than through a bisimulation layer. `LayoutBoot.lean` closes the remaining
  gap between `State.init` (origin, facing right, empty stack) and
  `playfieldStart` (a block entry, facing down, carrying the encoded state):
  `entryColumn` is re-based to leave column zero free for a boot program. The
  shortest is a `1`, which pushes `encodeState (startCM 0 0)`. A `v` beside it
  turns the pointer down
  into the shared descent, so `boot_run` lands exactly on `playfieldStart` and
  `boot_halts_iff` follows. `Encodable.lean` gives the `Primcodable` instances
  the domain needs, including one for `Char`, which mathlib lacks.
  `PrimrecLayout.lean` proves the compiler primitive recursive, and
  `Undecidable.lean` assembles the reduction from two-counter halting.
  Two-counter halting is itself handled by three modules: `LoopProgram.lean`
  writes a structured loop program for every primitive recursive function,
  `LoopCompile.lean` compiles loop programs to two counters by keeping the
  registers as exponents of primes, and `Minsky.lean` searches for a halting
  time with one such machine, giving `twoCounter_halting_hard`. Together they
  prove `befunge_halting_hard` and `befunge_undecidable` with nothing assumed.
  `ColumnRun.lean` handles programs that fit in one column, and runs the one that
  decodes a result; `ColumnInput.lean` runs the one that encodes an input, and
  `LayoutInput.lean` puts it in column zero. `Universal.lean` then gets a single
  playfield whose halting on its input is undecidable, and shows that every
  partial recursive function has a playfield that reads and prints plain
  decimals (`exists_befunge_program`). `PrimrecData.lean` and
  `PrimrecStep.lean` prove a step of the interpreter primitive recursive, and
  `Enumerable.lean` concludes that halting is recursively enumerable, so
  complete — see `UNDECIDABILITY.md`.

## Verified Example Programs

`LeanFunge/Examples` runs small programs through `run` and asserts their
behavior with the kernel `decide` tactic. Because everything in `Core` is
computable, each `run n state` call is evaluated and checked by Lean itself —
no external interpreter is trusted.

| Program | Playfield | Verified behavior |
| :--- | :--- | :--- |
| `HelloWorld` | `"!dlroW olleH",,,,,,,,,,,,@` (27×1) | output `Hello World!`, halts after 27 steps |
| `Arithmetic` | `23+.@` (5×1) | stack top `5`, output `5`, halts |
| `Trampoline` | `12#3+@` (6×1) | `#` skips the `3`; final stack `[3]` |
| `PutGet` | `521p21g.@` over a blank row (9×2) | `p` stores `5`, `g` retrieves it, output `5` |
| `Countdown` | 26×4 loop with cell counter | output `321`, halts after 133 steps |
| `Factorial` | 26×4 loop with cell counter | computes `3!`, final stack `[6]`, halts |
| `FactorialInput` | two loops on the stack (80×25) | for *every* natural number `n`, reads `n`, prints `n!`, and halts after `18 * n + 16` steps |
| `PrintDecimal` | two loops on the stack (80×25) | for *every* natural number `n`, reads `n`, prints its digits with `,`, and halts after `40 * k - 9` steps, where `k` is the number of digits |
| `Input` | `&2+.@`, `&.@`, `&@` (5×1, 3×1, 2×1) | reads `5`→prints `7`, reads `12`→prints `12`, reads `-3` onto the stack |
| `DecimalOutput` | 48×10 extraction/print loops | reads `0`, `5`, `123`, `12345` and prints each back as characters; the printed output re-parses to the original number. Not correct for every number: `55296` prints `0` |
| `SelfMod` | `>88*80p  `, `>77*70p  @` (10×1) | writes its own `@` and halts; writes a `1` and executes it |
| `Quine` | `01->1# +# :# 0# g# ,# :# 5# 8# *# 4# +# -# _@` (45×1) | reads each playfield cell with `g` and prints it with `,`; after 2407 steps the output is exactly its own source, halting one step later |
| `Echo` | `~,@` (3×1) | reads a character with `~` and prints it back with `,`; output `x`, halts after 3 steps |
| `Wrap` | `88*00p` (6×1) | computes `64`, writes `@` into its own first cell with `p`, then wraps off the right edge to column 0 and executes the `@`, halting after 7 steps |
| `Random` | `?@@`, `@`, `@` (3×3) | the only nondeterministic example: a `?` at the origin with an `@` at each of its four toroidal neighbours, verified against `stepRel`/`runRel` to halt in two steps whichever direction the `?` chooses, and (conversely) that *every* two-step relational run halts |

`SelfMod` showcases Befunge's self-modifying playfield: both programs compute
a character code, store it into an empty cell with `p`, and then let the
instruction pointer reach and execute the written instruction. `Theory/Memory.lean`
lifts these kernel computations to theorems about the whole playfield (see
below).

`FactorialInput` and `PrintDecimal` are proved for all inputs rather than run on
fixed ones. In `FactorialInput`, `countDown_step` and `multiply_step` describe one pass of each loop,
`countDown_run` and `multiply_run` extend them to whole loops by induction, and
`run_append` joins the pieces. It keeps its values on the stack because a cell
holds a character, so a counter stored with `p` could not grow without bound.

`DecimalOutput` is the first verified "library" program: a reusable routine
that reads a non-negative integer with `&` and prints it back as characters.
The running value lives in `(0, 0)` and the digit count in `(1, 0)`; an
extraction loop divides by 10 (`55+/`), stores each remainder digit in a cell
of column 0, and stores the quotient back, while a print loop fetches the
digits in reverse order, adds 48, and prints with `,`. The theorem
`decimal_roundtrip` re-parses each printed output with `parseInt`,
reconstructing the original number — the dual of the `&` parser. It does not hold
for every number: a cell cannot hold a value that is not a character code, so
`55296` prints `0` (`large_output`). `PrintDecimal` does the same job on the
stack and is correct for every number.

The two looping programs use a common structure: the counter lives in the cell
`(0, 0)`, the loop check is `00g!|` (fetch, logical-not, vertical branch), and
the `|` exits upward to `@` when the counter reaches zero while the loop body
runs downward, multiplies/prints, decrements, and stores the counter back.

Because `run n` evaluations can be deep (130+ steps), the project raises
`maxRecDepth` to `20000` in `lakefile.toml` so the kernel `decide` tactic can
verify the loop programs without hitting the default recursion limit.

## Project Structure

- `LeanFunge/Core`: Definitions (Direction, Stack, Grid, Instruction, State,
  Semantics, Parser).
- `LeanFunge/Theory`: Theorems (Stack, Grid, Direction, Step, StepOps,
  Invariance, Random, Parser, Output, Run, Termination, Completeness,
  Undecidable).
- `LeanFunge/Examples`: Verified example programs.
- `LeanFunge/Cli.lean`, `Main.lean`: The `befunge` executable. It performs
  input and output around `stepChoice`, drawing a random direction at each `?` and
  fetching input one line at a time when a step needs it.
- `conformance`: Compares the `befunge` executable with `bef`, the reference
  interpreter. Documented differences are pinned on both sides.
- `Tests`: Executable `example` statements that re-assert the theorems.
- `scripts`: Repository guard checks (naming, imports, copyright, formatting).

## Build Notes

The project requires Mathlib pinned at `v4.37.1` (see `lakefile.toml`). The
playfield and position arithmetic rely on the `ℕ` notation from
`Mathlib.Data.Nat.Notation`; `Core` files import it directly. Since Lean 4.28
`List.get?` no longer exists, so `Grid.ofRows` uses `List.getD`.

Every file is a Lean module: `module` on its own line, `public import`s, and an
`@[expose] public section` around the declarations. Exposing the definitions is
what lets `decide` and `rfl` run programs from another file. Core does not expose
its decimal printer, so files that unfold it add `import all Init.Data.Repr`.
`Tests/Cli.lean` runs compiled code while it builds, so it is a `meta section`.

### Two traps in the layout proofs

**Rewrite the instruction and unfold the cell builders in the *same* `simp`.**
`corridorCells` computes the branch column from `blockWidth (prog.getD i .halt)`
internally. Rewriting with a `hget : prog.getD j .halt = ...` *first* and
unfolding `corridorCells` *second* materializes fresh `blockWidth (prog.getD j
.halt)` terms that the rewrite never saw, and the resulting goals do not match
any hypothesis about the block's width. Put `hget` in the simp set alongside
`blockCellList`, `corridorCells`, and `blockWidth` so the unfolding runs to a
fixpoint:

```lean
simp only [blockCellList, hget, corridorCells, blockWidth, ...] at hc
```

**State `Primrec` facts uncurried, with `list_foldl`'s implicit types given.**
The curried `Primrec₂` form leaves the fold's accumulator type a metavariable,
and instance resolution then fails with `Primcodable ?m` — an error that points
at the instance rather than at the missing type annotation. `PrimrecLayout`
states every fact as `Primrec (fun p : A × B => ...)` and passes `(β := _)`
and `(σ := _)` explicitly.
