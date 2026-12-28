# LeanFunge

**Formal Verification of the Befunge Esolang in Lean 4.**

[![CI](https://github.com/bangyen/leanfunge/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/bangyen/leanfunge/actions/workflows/lean_action_ci.yml)
[![Lean 4 Version](https://img.shields.io/badge/Lean-4.37.1-blue.svg)](https://leanprover.github.io/)
[![Mathlib4](https://img.shields.io/badge/Mathlib-4-brightgreen.svg)](https://github.com/leanprover-community/mathlib4)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-yellow.svg)](LICENSE)

LeanFunge constructs a fully machine-checked, executable formalization of the
[Befunge-93](https://en.wikipedia.org/wiki/Befunge) esolang in the
[Lean 4](https://leanprover.github.io/) interactive theorem prover, and proves
properties about the language. Esolangs like Befunge are defined by loose,
human-readable specifications that leave many details ambiguous (stack
underflow, `p`/`g` coordinate order, wrapping behavior, input at end-of-file).
LeanFunge pins down one precise, total, deterministic formalization — every
transition of the interpreter is a pure Lean function — and then proves
theorems about it.

> [!NOTE]
> The playfield size is a parameter, not the standard 80×25, and stack cells
> are unbounded integers. The Turing-completeness and undecidability results
> rely on both. They say nothing about a fixed 80×25 playfield or machine-word
> cells.

## Try a tiny verified program

The Befunge row `23+.@` pushes 2 and 3, adds them, prints `5`, and halts.
After [installation](#installation--building), run this from the repository root:

```bash
lake build LeanFunge.Examples.Arithmetic
cat > /tmp/leanfunge-arithmetic.lean <<'LEAN'
import LeanFunge.Examples.Arithmetic
open LeanFunge LeanFunge.Examples
#eval (run 4 arithmeticState).map (fun s => s.output)
#eval (run 5 arithmeticState).isNone
LEAN
lake env lean /tmp/leanfunge-arithmetic.lean
```

Output:

```text
some "5"
true
```

The kernel-checked [`arithmetic_output`](LeanFunge/Examples/Arithmetic.lean)
proves `(run 4 arithmeticState).map (fun s => s.output) = some "5"`;
`arithmetic_halts` proves `run 5 arithmeticState = none`. These statements
apply to this concrete five-cell playfield and initial state under LeanFunge's
semantics. `run` returns `none` on halting, so the output is inspected after
four steps, before `@` executes.

## Run a Befunge program

`lake exe befunge` runs a program file, using the same semantics that the
theorems are about:

```bash
echo '"!dlroW olleH",,,,,,,,,,,,@' > /tmp/hello.bf
lake exe befunge /tmp/hello.bf
```

Input comes from stdin. The run stops after 100,000,000 steps unless
`--max-steps N` sets another limit. The exit code is 0 if the program halted, 1
for an error, and 2 if it reached the limit. The playfield is 80×25, or larger
if the program needs it.

Each `?` picks a direction at random; `--seed N` repeats the same choices.
[`stepRel_iff_stepChoice`](LeanFunge/Theory/Random.lean) proves that whichever
direction is picked, the step is one the semantics allows. That the four are
equally likely is tested, not proved.

CI runs fixed and randomly generated programs through both this interpreter and
[`bef`](https://github.com/catseye/Befunge-93), the reference implementation,
and checks that they agree. They differ in these cases, where LeanFunge follows
its [design choices](#scope--limitations):

| Case | LeanFunge | `bef` 2.25 |
| :--- | :--- | :--- |
| `.` | prints the integer | adds a space after it |
| `-7 / 2` and `-7 % 2` | `-4` and `1` | `-3` and `-1` |
| `7 / 0` | `0` | asks the user for a value |
| `7 % 0` | `7` | undefined in C |
| `g` outside the playfield | wraps around | pushes `0` |
| `p` outside the playfield | wraps around | does nothing |
| `&` at end of input, or not at a number | pushes `0` | pushes `-1` |
| `~` at end of input | pushes `0` | pushes `-1` |
| Large integers | unbounded | limited to a C `long` |
| Lines over 80 characters | widen the playfield | are cut off |

Programs that read until `~` gives `-1` therefore do not stop here; test for `0`
instead. To run the comparison yourself (it downloads and compiles `bef`):

```bash
lake build befunge
conformance/fetch_bef.sh /tmp/bef
conformance/compare.py --bef /tmp/bef/bef
```

The playfield is held in an array for speed.
[`stepChoice_grid_ofArray`](LeanFunge/Theory/ArrayGrid.lean) proves that this array
always equals the playfield the semantics produces. The surrounding input and
output code ([`Cli.lean`](LeanFunge/Cli.lean)) is tested rather than proved.

## Architecture

For a detailed overview of the project's design and the full list of verified
theorems and example programs, see [ARCHITECTURE.md](ARCHITECTURE.md).

The implementation is organized into `Core` (definitions), `Theory`
(verified theorems), `Examples` (verified example programs), and `Tests`
(kernel re-assertions of the theorems and examples).

## Results

- **Total, deterministic interpreter** (`Core.Semantics`): `step`/`run` execute
  any Befunge-93 playfield as a pure Lean function, with `@` the sole halting
  instruction.
- **Stack algebra** (`Theory.Stack`): push/pop round-trip, swap involution,
  duplication, and binary-op consumption.
- **Playfield algebra** (`Theory.Grid`): the toroidal playfield, `get`/`put`
  round-trips, and the `p`/`g` write-then-read round-trip at wrapped
  coordinates.
- **Toroidal wrapping** (`Theory.Direction`): single-step and iterated wrapping
  in all four directions.
- **Complete single-step semantics** (`Theory.Step`, `Theory.StepOps`): a
  theorem for every instruction, including `#` skipping across the wrap.
- **Nondeterminism** (`Theory.Random`): `?` as a transition relation, with the
  deterministic interpreter a sound refinement.
- **I/O semantics** (`Theory.Parser`, `Theory.Output`): `&` parses a signed
  decimal integer and `.` prints through a redefinable encoding that round-trips
  with the parser.
- **Invariance, termination, divergence** (`Theory.Invariance`, `Theory.Run`,
  `Theory.Termination`): only `p` writes the playfield, the playfield at any
  step is the initial playfield plus the run's accumulated `p` writes (so a
  cell never written keeps its value), ranked machines terminate, and
  all-space runs never halt.
- **Memory model of the examples** (`Theory.Memory`): a program whose
  playfield holds no `p` cannot modify itself at any number of steps — proved
  for the quine — and the self-modifying programs' playfields are pinned down
  in full as the initial playfield plus their single write.
- **Turing completeness** (`Theory.Completeness`): a verified construction
  compiling an arbitrary two-counter machine into a Befunge playfield that
  simulates it step for step. The Minsky machine semantics, the `2^c1 * 3^c2`
  counter-pair encoding, and a `playfieldOf` generator laying each instruction
  as a block with its own jump corridor are formalized and proved well formed;
  `universal_simulation` then gives *every* machine a playfield whose run
  matches the machine's encoded run and which halts exactly when it does. Every
  partial recursive function is computed by such a playfield, from its input to
  its printed value (`exists_befunge_program`). The
  construction, its five proof layers, and the capstone theorem are walked
  through in [`COMPLETENESS.md`](COMPLETENESS.md).
- **Undecidability** (`Theory.Completeness.Undecidable`): Befunge-93 halting is
  undecidable (`befunge_undecidable`), and every recursively enumerable
  predicate reduces to it (`befunge_halting_hard`). Nothing is assumed: the
  universality of two-counter machines, Minsky's theorem, is proved here from
  mathlib's partial recursive functions (`twoCounter_halting_hard`). One fixed
  program that reads a number is enough (`exists_universal_program`). Halting is
  also recursively enumerable, so it is complete: the enumerable predicates are
  exactly those that reduce to it (`rePred_iff_befungeHalts`). The
  statements are phrased over program *text*, since `Grid` holds a function and
  so no state-based domain is `Primcodable`; see
  [`UNDECIDABILITY.md`](UNDECIDABILITY.md).
- **Verified example programs** (`LeanFunge.Examples`): kernel-checked
  `HelloWorld`, `Arithmetic`, `Trampoline`, `PutGet`, `Countdown`, `Factorial`,
  `Input`, `DecimalOutput`, `SelfMod`, `Quine`, `Echo`, `Wrap`, and the
  nondeterministic `Random`.
- **Programs proved for every input**: `Examples.FactorialInput` reads `n` and
  prints `n!`, and `Examples.PrintDecimal` reads `n` and prints its digits one
  character at a time. Both are two lines long. Their output and exact running
  time are proved for all natural numbers `n`, by induction over their loops.

## Scope & Limitations

**Scope.** LeanFunge has two halves.

The first is the language itself: Befunge-93's semantics and properties of
them — stack algebra, toroidal wrapping, the self-modifying playfield, string
mode, and the single-step semantics of the instruction set — together with
verified example programs.

The second is a *construction* rather than a property, and is now the larger
half by volume: `Theory.Completeness` compiles an arbitrary two-counter
machine into a Befunge playfield that simulates it step for step
(`universal_simulation`), and on top of that reduces every recursively
enumerable predicate to Befunge halting (`befunge_halting_hard`). This reaches outside
Befunge — the counter machines, their encoding, and the computability
plumbing are not facts about the language — but it is what makes the
Turing-completeness and undecidability claims machine-checked rather than
asserted. See [`COMPLETENESS.md`](COMPLETENESS.md) and
[`UNDECIDABILITY.md`](UNDECIDABILITY.md).

Out of scope: verified program transformations or optimizations (spacing,
rotation, dead no-op elimination, constant folding); the program-equivalence
framework that supported them was removed. A Befunge-98 fingerprint and
self-interpreters (programs that interpret Befunge, verified to match direct
execution) are also out, as their correctness proofs are program-equivalence
reasoning rather than properties of the language.

**Design choices.** Befunge's specification leaves several behaviors
unspecified; LeanFunge makes the following choices, all documented in
`ARCHITECTURE.md`:

- **Toroidal playfield**: coordinates are reduced modulo the playfield size on
  every access, so the playfield is a torus. The pointer is likewise reduced on
  every move, so it never leaves the grid. Negative `p`/`g` coordinates wrap
  too: `-1` is the last column or row. The specification calls the playfield a
  torus but does not say what an out-of-range `p` or `g` does.
- **Stack underflow**: popping an empty stack yields `0`, and a binary
  operation on a short stack fills its missing operands with `0`.
- **Division by zero**: `/` by zero pushes `0`, while `%` by zero pushes the
  dividend unchanged, inheriting Lean's `Int` conventions.
- **Negative division**: `/` and `%` are Euclidean, so the remainder is never
  negative: `-7 / 2` is `-4` and `-7 % 2` is `1`. The C reference interpreter
  truncates instead, giving `-3` and `-1`.
- **`.` output**: `.` prints only the digits (and a leading `-`), without the
  trailing space that the C reference interpreter adds.
- **`p`/`g` argument order**: coordinates are popped as `y` then `x`, then the
  value, matching the Funge-98 convention.
- **Input**: `~` consumes from an explicit input stream (pushing `0` at EOF);
  `&` parses a decimal integer from the stream (skipping leading whitespace,
  including line breaks, and handling an optional `-` sign), leaving the
  remaining input for later.
- **`?` (random)**: the deterministic `step` fixes `?` to "keep the current
  direction", which is one of the possible outcomes of the nondeterministic
  instruction. The full nondeterminism is captured by the transition relation
  `stepRel`, and `Theory.Random` proves `step` is a sound refinement of it
  and that `?` may choose any of the four directions. The `befunge` command uses
  `stepChoice`, which takes the direction as an argument.

**Limitations.**

- The `DecimalOutput` program's round-trip (`decimal_roundtrip`) is verified
  for concrete inputs only, and does not hold for every number. The program
  keeps its value in a playfield cell, which holds a character, so numbers that
  are not character codes are read as `0`: `55296` prints `0` (`large_output`).
  `PrintDecimal` does the same job for every number by staying on the stack. The `.` output encoding's
  round-trip (`parseInt_formatInt`) is fully generic.
- Every verified example *except* `Random` is deterministic; the
  nondeterminism of `?` is captured by the transition relation rather than by
  the deterministic `step`. `Random` is verified against that relation, halting
  along every direction the `?` may choose and, conversely, along every
  relational run there is (`coin_halts_only`). The direction-independent
  run-level laws are lifted to the relation in `Theory.Run.Nondeterminism`;
  the write trace and the straight-line divergence are direction- or
  path-dependent and hold for `run` only.
- The completeness development (`Theory.Completeness`) is complete for
  Befunge-93's side: `universal_simulation` gives *every* two-counter machine
  a playfield that simulates it, and `twoCounter_halting_hard` shows such
  machines are universal. `exists_befunge_program` puts the
  two together: every partial recursive function has a program that reads `n`,
  halts exactly where the function is defined, and prints the value, with both
  numbers written as `2 ^ 3 ^ n`. The
  construction does not require changing the fixed-grid semantics: unbounded
  memory comes from the unbounded stack, and the finite playfield supplies
  only finite control.

## Installation & Building

Make sure you have [elan](https://github.com/leanprover/elan) installed for
Lean 4 version management.

```bash
git clone --recurse-submodules https://github.com/bangyen/leanfunge.git
cd leanfunge
lake exe cache get  # Downloads the pre-compiled Mathlib libraries
lake build
```

Then run the verification:

```bash
lake test           # Builds the test suite
lake lint           # Runs the linter
./scripts/check_all.sh  # Runs the repository guard checks
```

## Contributing

This repo uses standard Mathlib naming conventions and the shared guard scripts
from [lean-guards](https://github.com/bangyen/lean-guards), vendored as a
submodule at `scripts/`. If you are interested in extending the formalization —
for example, another verified example program — feel free to open a pull
request.

## Citation

If you use this work in your research, please cite:

```bibtex
@misc{pham_leanfunge_2026,
  author = {Pham, Bangyen},
  title = {LeanFunge: Formal Verification of the Befunge Esolang in Lean 4},
  year = {2026},
  url = {https://github.com/bangyen/leanfunge}
}
```
