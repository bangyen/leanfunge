# Undecidability of Befunge-93 Halting

This document explains the undecidability result in
`LeanFunge.Theory.Completeness.Undecidable`, what it assumes, and why the proof
is shaped the way it is. The simulation it builds on is described in
[`COMPLETENESS.md`](COMPLETENESS.md).

## 1. The result

```lean
theorem befunge_undecidable_of_twoCounter
    (h2cm : ¬ ComputablePred
      (fun prog : CMProgram => CMInstr.halts prog (CMInstr.startCM 0 0))) :
    ¬ ComputablePred (fun p : ℕ × ℕ × List (List Char) =>
        halts (State.init (Grid.ofRows p.1 p.2.1 p.2.2)))
```

If two-counter machine halting is undecidable, then so is the halting of
Befunge-93 programs, given as a width, a height, and rows of text. The proof has
no `sorry` and uses only the three standard axioms.

**What is assumed.** `h2cm` is a classical result (Minsky), but mathlib has no
counter-machine model, so it appears here as an explicit hypothesis. Section 5
describes what proving it would take.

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
block 0's entry column. `boot_run` shows this takes `prog.length + 1` steps.

The prelude is part of the layout because the simulation theorems are stated
for `playfieldOf prog` itself. Column 0 is reserved for it, so block 0 begins at
column 1.

`playfield_boot_push` needs `wellPlaced`, not just `wellFormed`. Without a
trailing `halt`, the last block's exit `v` falls one column past the right edge,
wraps to column 0, and overwrites the push.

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

## 5. What would make it unconditional

Only `h2cm` is missing. The narrowest route is a reduction to two-counter
machines from `Turing.ToPartrec.Code`, a small language of list functions in
mathlib's `Mathlib/Computability/TMConfig.lean`. Mathlib already proves that
every partial recursive function has such a code.

The work is in encoding a list machine's state into two counters and proving
each of the seven constructors correct, including the unbounded `fix`. That is a
substantial project of general computability theory, and it belongs in mathlib
rather than here. Once it exists, supplying it for `h2cm` makes the theorem
unconditional with no other changes.
