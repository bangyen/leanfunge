# Undecidability of Befunge-93 Halting

This document explains the undecidability results in
`LeanFunge.Theory.Completeness.Undecidable` and `Universal`, and why the proof
is shaped the way it is. The simulation it builds on is described in
[`COMPLETENESS.md`](COMPLETENESS.md).

## 1. The result

```lean
theorem befunge_undecidable : ¬ ComputablePred befungeHalts

theorem befunge_halting_hard {P : α → Prop} (hP : REPred P) : P ≤₀ befungeHalts
```

`befungeHalts (w, h, rows)` says that the Befunge-93 program with that width,
height, and rows of text halts. The first theorem says no algorithm decides it.
The second says it is as hard as any recursively enumerable predicate: each one
reduces to it by a computable map. Neither has any hypotheses beyond the ones
shown, and the proofs use only the three standard axioms.

`LeanFunge.Theory.Completeness.Universal` goes further. Undecidability does not
depend on ranging over programs, because one program is enough:

```lean
theorem exists_universal_program :
    ∃ p, ∀ {α} [Primcodable α] {P : α → Prop}, REPred P → P ≤₀ befungeHaltsOn p

theorem exists_undecidable_program : ∃ p, ¬ ComputablePred (befungeHaltsOn p)
```

`befungeHaltsOn p n` says that `p` halts when its input is the decimal number
`n`. See section 6.

`LeanFunge.Theory.Completeness.Enumerable` shows these results are the best
possible. Halting is itself recursively enumerable, so it is complete:

```lean
theorem rePred_iff_befungeHalts : REPred P ↔ P ≤₀ befungeHalts

theorem not_halting_not_re : ¬ REPred fun p => ¬ befungeHalts p
```

See section 7.

**What is covered.** The playfield size is part of the input and stack cells are
unbounded integers. The theorem says nothing about a fixed 80×25 playfield or
machine-word cells.

## 2. Why the statement is about program text

`ComputablePred p` needs the domain of `p` to be `Primcodable`, meaning
encodable as a natural number. `Grid` stores its cells as a function
`ℕ → ℕ → Char`, so neither it nor `State` can be encoded. The theorem therefore
ranges over `ℕ × ℕ × List (List Char)`: the dimensions and the rows.

The dimensions are separate because `Grid.ofRows` takes them as arguments.
Deriving them from the rows would mean handling ragged rows and empty lists.

## 3. The reduction

`compile` turns a two-counter program into Befunge text. A decider for Befunge
halting, composed with `compile`, would decide two-counter halting. That needs
two facts: `compile` preserves halting, and `compile` is computable.

`compile_halts_iff` proves the first by chaining three bridges:

| Bridge | Module | What it connects |
| :--- | :--- | :--- |
| `ofRows_playfieldRowsOf` | `LayoutRows` | the emitted text and the generated playfield |
| `boot_halts_iff` | `LayoutBoot` | `State.init` and the machine's start state |
| `normalize_halts_iff` | `LayoutSimulationNormalize` | an arbitrary program and its well-placed form |

`compile` normalizes its input first. Normalizing always appends a `halt`, so
the result is never empty and is always well placed. The theorem therefore
covers every two-counter program, with no side conditions.

`computable_compile` proves the second fact, using `PrimrecLayout`.

## 4. Design notes

### Text and playfield agree as grids

`ofRows_playfieldRowsOf` proves an equality of grids, not just that every `get`
agrees. The simulation theorems then transfer by rewriting, with no need for
lemmas about runs on equivalent grids.

It requires a nonempty program. `Grid.get` reduces coordinates modulo the size
while `Grid.ofRows` indexes raw coordinates, and the two disagree when a
dimension is zero, because `n % 0 = n`.

### The boot prelude

`State.init` starts at the origin, facing right, with an empty stack. The
simulation starts at a block entry, facing down, with the encoded counters on
the stack. Two cells on row 0 bridge the gap: `1` at `(0, 0)` pushes
`encodeState (startCM 0 0) = 1`, and `v` at `(1, 0)` turns the pointer down into
block 0's entry column. `boot_run` proves the descent from there.

The prelude is part of the layout because the simulation theorems are stated
for `playfieldOf prog` itself. Column 0 is reserved for it, so block 0 begins at
column 1.

`playfield_column_zero` needs `wellPlaced`, not just `wellFormed`. Without a
trailing `halt`, the last block's exit `v` falls one column past the right edge,
wraps to column 0, and overwrites the prelude there.

### Encoding `Char`

Mathlib has no `Primcodable Char` instance. `Char.ofNat` maps invalid code
points to `'\0'`, so it is not an inverse of `Char.toNat` on all of `ℕ`.
`charEquivSubtype` instead uses the subtype of valid code points, where both
inverse laws hold by `rfl`. `Primcodable.subtype` is a `def` rather than an
instance, so it has to be supplied with `letI`.

### Computability of the compiler

`PrimrecLayout` works with `Primrec` throughout, whose lemma library is richer,
and `computable_compile` converts once at the end with `Primrec.to_comp`.

- Block positions use the closed forms `entryColumn_foldl` and `blockRow_foldl`,
  because a `Primrec` proof cannot follow the original recursion on the index.
- Matches on instructions are split into `Bool` tests (`isInc`, `isDecz`,
  `isJump`) and total accessors (`target`, `counter`).
- Facts are stated uncurried, for the reason given in the build notes of
  [`ARCHITECTURE.md`](ARCHITECTURE.md).

## 5. Two-counter machines are universal

Mathlib has no counter-machine model, so this is proved here, starting from its
partial recursive functions. Two choices keep it short.

**Only total functions are compiled.** A partial recursive `f` is defined at `n`
exactly when some `k` makes a primitive recursive `e k n` zero, where `e` asks
whether `f` has finished within `k` rounds (mathlib's `evaln`). So the compiler
only has to handle primitive recursion, and a single outer loop tries
`k = 0, 1, …`.

**The compiler need not be computable.** The machine is the same for every
input, apart from a loader at the end that puts `n` into a register. The map
from `n` to the machine is therefore a fixed list followed by a computable one,
whatever went into the fixed part (`primrec_searchMachine`).

The steps are:

| Module | What it proves |
| :--- | :--- |
| `LoopProgram` | every primitive recursive function has a loop program (`computes_of_primrec'`) |
| `LoopCompile` | loop programs run correctly on two counters (`reaches_loopCode`) |
| `Minsky` | the search halts exactly when a zero exists (`eval_searchProgram`, `searchCode_not_halts`), hence `twoCounter_halting_hard` |

`LoopProgram` uses mathlib's `Nat.Primrec'`, whose functions take vectors, so no
pairing function has to be computed. Each program leaves its inputs alone and
uses only registers above a given one, which is what lets the induction compose
them.

`LoopCompile` keeps register `r` as the exponent of the `r`-th prime in the first
counter. Incrementing multiplies by that prime. A loop divides by it, and if it
does not divide, the remainder is added back and the loop ends.

## 6. One universal program

`exists_befunge_program` gives every partial recursive function a Befunge
program that halts exactly where the function is defined, and prints its value.
Applied to mathlib's
universal function `Code.eval`, it gives a universal program.

Two pieces already described are reused. The search code of section 5 works
wherever it is placed, so the loader is dropped and the machine starts with its
input in the first counter (`exists_fixed_twoCounter`). Column 0 of the layout is
a parameter, so it can hold a longer program than the single cell `1`
(`input_halts_iff`).

For the value, a second loop program computes it once the search has succeeded,
and clears the other registers (`eval_outputProgram`).

The machine holds a number `n` as `2 ^ 3 ^ n`: a register is an exponent of its
prime, and a counter is an exponent on the stack. Two programs translate to and
from decimal. Each fits in a single column, where `|` and `v` make a loop, and
`#` lets the pointer pass back up without running the loop body again:

- `inputColumn`, in column 0, reads `n` and computes `2 ^ 3 ^ n`
  (`inputColumn_reach`). Its last step changes its own first cell from `v` to
  `>`, so that when the pointer wraps round to the top it leaves the column.
- `haltColumn`, in the `halt` block, takes a base-2 and then a base-3 logarithm
  by repeated division, and prints the result (`haltColumn_reach`).

`colStep` runs such a program on its own, and `run_column` carries the run over
to the playfield. The programs from `exists_befunge_program` are shown to exist
and are not printed out. They could be, but the counters would grow far too fast
for running them to be practical.

## 7. Halting is recursively enumerable

To enumerate the programs that halt, run them. Making that formal needs the
interpreter to be computable in mathlib's sense, and `State` is no help because
its playfield is a function.

`PrimrecStep` uses configurations instead: the program text plus a list of the
writes made so far, with the stack, input, position, direction, and string mode.
The output is left out, since no step reads it. `represents_step` proves that a
configuration step and a real `step` always agree, and `primrec_stepConf` proves
the configuration step primitive recursive.

`PrimrecData` supplies what mathlib does not have: primitive recursive integer
arithmetic, characters, and the parser behind `&`.

The same argument covers the universal program, so one playfield is already
complete (`exists_complete_program`).
