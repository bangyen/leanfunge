/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Theory.Completeness.Layout
public import LeanFunge.Theory.Completeness.Routing
public import LeanFunge.Theory.Grid
public import LeanFunge.Theory.Run.Relational
public import LeanFunge.Theory.Step
public import Mathlib.Tactic
/-!
# The Generated Playfield Cell Lookup

The generated playfield places exactly the block bodies and the jump corridors. This
module defines the placed cells and the last-cell lookup over them: a run of puts reads
back the last placed cell, and the playfield readback equals the lookup over the
flattened placed cells.

Every placed cell sits in a predictable row: a block's body cells lie within its own
row range, its corridor cells lie on its header row, and the block row ranges are
strictly increasing. These lemmas bound the rows of every cell and are the separation
facts behind the cell lookup.

Putting the row-range separation together with the last-cell lookup, any cell within a
block's row range reads back exactly the block's body cell: earlier blocks, later
blocks, and the header corridors all miss the position.

## Definitions

* `blockBodyCells`: The cells of a block's body, positioned.

* `blockBodyAt`: The block body cell at an offset, or a space.

* `blockCorridorCells`: The corridor cells of a block's jump edge, or none.

* `playfieldCells`: The flattened list of all placed cells, in fold order.

* `lastCellAt`: The value of the last placed cell at a position, or the initial value.

* (none)

## Theorems

* `blockCellList_eq`: The block cell list splits into the body and the corridor.

* `put_get`: A put reads back its cell and leaves other cells unchanged.

* `foldl_bind_put`: Folding the blocks one at a time equals folding the flattened cells.

* `foldl_put_get`: A run of puts reads back the last placed cell.

* `playfieldOf_get_eq_lastCellAt`: The playfield readback equals the last cell lookup
  over the flattened cells.

* `lastCellAt_skip_row`: A run of cells whose rows miss the lookup row does not change the lookup.

* `lastCellAt_append`: The lookup over a concatenation composes the accumulators.

* `flatMap_range_succ`: A flat map over a successor range splits off the last block.

* `blockBodyCells_row_range`: The body cells of a block sit in its row range.

* `corridorCells_row_lt`: The corridor cells of a block sit on its header row.

* `blockRow_ge_length`: Every block row is at or below the header.

* `blockRow_range_le`: The end of a block's row range is at or below a later block's row.

* `getD_option`: The option read reads the same value as the list read.

* `blockCorridorCells_mem`: A corridor cell of a block lies in that block's jump corridor.

* `blockCellList_row_before`: Every cell of a preceding block sits strictly above the block's row.

* `lastCellAt_body`: The body of a block reads back its cell at an offset, within the playfield.

* `lastCellAt_block_after`: A later block does not touch a cell in the block's row range.

* `lastCellAt_flatMap_before`: An earlier block does not touch a cell in the block's row range.

* `lastCellAt_block_i`: The block reads back its body cell at an offset.

* `playfield_block_get`: A cell within a block's row range is the block's body cell.
* `blockCell_ne_zero`: No block cell is ever placed in column zero: every
  block cell's column is at or beyond its entry column, and those start at
  one.
* `columnCells_cons`: A one-column program is its first cell above the rest.
* `columnCells_mem`: Where the cells of a one-column program are.
* `haltColumn_length`: The column of a `halt` block fits in it.
* `bootCells_mem`: The boot prelude occupies only column zero, except for its
  turn.
* `lastCellAt_const`: A lookup whose every matching cell carries the same
  character, over that same initial value, yields it.
* `lastCellAt_skip`: Cells that all miss the lookup position do not change it.
* `lastCellAt_column`: The lookup in a one-column program.
* `lastCellAt_skip_boot`: The boot prelude occupies only column zero and one cell
  of column one on row zero, so a lookup anywhere else skips it.
* `lastCellAt_skip_col`: A cell whose column misses the lookup column does
  not change the lookup.
* `lastCellAt_skip_col_mod`: A lookup at column zero skips every cell whose
  column is nonzero modulo the width.
-/

@[expose] public section
namespace LeanFunge

namespace Completeness

variable {boot : List Char}

/-- The cells of a block's body, positioned by the entry column and row. -/
def blockBodyCells (instr : CMInstr) (D y : ℕ) : List ((ℕ × ℕ) × Char) :=
  match instr with
  | .inc c => [((D, y), '>'), ((D + 1, y), counterDigit c), ((D + 2, y), '*'), ((D + 3, y), 'v')]
  | .decz c _ => [((D, y), '>'), ((D + 1, y), ':'), ((D + 2, y), counterDigit c), ((D + 3, y), '%'),
                 ((D + 4, y), '|'), ((D + 4, y + 1), counterDigit c), ((D + 4, y + 2), '/'),
                 ((D + 4, y + 3), '>'), ((D + 5, y + 3), 'v')]
  | .jump _ => [((D, y), '>'), ((D + 1, y), '^')]
  | .halt => columnCells D y haltColumn

/-- The block body cell at an offset, or a space. -/
def blockBodyAt (instr : CMInstr) (dx dy : ℕ) : Char :=
  match instr with
  | .inc c =>
      if dx = 0 ∧ dy = 0 then '>' else
      if dx = 1 ∧ dy = 0 then counterDigit c else
      if dx = 2 ∧ dy = 0 then '*' else
      if dx = 3 ∧ dy = 0 then 'v' else ' '
  | .decz c _ =>
      if dx = 0 ∧ dy = 0 then '>' else
      if dx = 1 ∧ dy = 0 then ':' else
      if dx = 2 ∧ dy = 0 then counterDigit c else
      if dx = 3 ∧ dy = 0 then '%' else
      if dx = 4 ∧ dy = 0 then '|' else
      if dx = 4 ∧ dy = 1 then counterDigit c else
      if dx = 4 ∧ dy = 2 then '/' else
      if dx = 4 ∧ dy = 3 then '>' else
      if dx = 5 ∧ dy = 3 then 'v' else ' '
  | .jump _ =>
      if dx = 0 ∧ dy = 0 then '>' else
      if dx = 1 ∧ dy = 0 then '^' else ' '
  | .halt =>
      if dx = 0 then haltColumn.getD dy ' ' else ' '

/-- The corridor cells of block `i`'s jump edge, or none. -/
def blockCorridorCells (prog : CMProgram) (i : ℕ) (instr : CMInstr) : List ((ℕ × ℕ) × Char) :=
  match instr with
  | .decz _ k => corridorCells prog i k
  | .jump k => corridorCells prog i k
  | _ => []

/-- `blockCellList` splits into the body and the corridor. -/
theorem blockCellList_eq (prog : CMProgram) (i : ℕ) :
    blockCellList prog i
      = blockBodyCells (prog.getD i .halt) (entryColumn prog i) (blockRow prog i)
        ++ blockCorridorCells prog i (prog.getD i .halt) := by
  unfold blockCellList
  cases prog.getD i .halt <;> rfl

/-- The flattened list of all placed cells, in fold order. -/
def playfieldCells (boot : List Char) (prog : CMProgram) : List ((ℕ × ℕ) × Char) :=
  bootCells boot prog ++ List.flatMap (fun i => blockCellList prog i) (List.range prog.length)

/-- A one-column program is its first cell above the rest. -/
theorem columnCells_cons (D y : ℕ) (c : Char) (cells : List Char) :
    columnCells D y (c :: cells) = ((D, y), c) :: columnCells D (y + 1) cells := by
  unfold columnCells
  rw [List.zipIdx_cons, List.map_cons, List.zipIdx_succ, List.map_map]
  refine congrArg _ (List.map_congr_left fun p _ => ?_)
  change ((D, y + (p.2 + 1)), p.1) = ((D, y + 1 + p.2), p.1)
  rw [show y + (p.2 + 1) = y + 1 + p.2 by omega]

/-- Where the cells of a one-column program are. -/
theorem columnCells_mem {D y : ℕ} {cells : List Char} {c : (ℕ × ℕ) × Char}
    (hc : c ∈ columnCells D y cells) :
    c.1.1 = D ∧ y ≤ c.1.2 ∧ c.1.2 < y + cells.length := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  have hlt := (List.mem_zipIdx hp).2.1
  exact ⟨rfl, Nat.le_add_right _ _, by dsimp only; omega⟩

/-- The column of a `halt` block fits in it. -/
theorem haltColumn_length : haltColumn.length = 58 := by
  decide

/-- The boot prelude occupies only column zero, except for its turn. -/
theorem bootCells_mem (prog : CMProgram) (c : (ℕ × ℕ) × Char)
    (hc : c ∈ bootCells boot prog) : c.1.1 = 0 ∨ c.1.1 = 1 ∧ c.1.2 = 0 := by
  rcases List.mem_append.mp hc with h | h
  · exact Or.inl (columnCells_mem h).1
  · rw [List.mem_singleton] at h
    subst h
    exact Or.inr ⟨rfl, rfl⟩

/-- The value of the last placed cell at a position, or the initial value. -/
def lastCellAt (w h : ℕ) (init : Char) (cells : List ((ℕ × ℕ) × Char)) (x y : ℕ) : Char :=
  cells.foldl
    (fun acc cell => if cell.1.1 % w = x % w ∧ cell.1.2 % h = y % h then cell.2 else acc)
    init

/-- A put reads back its cell and leaves other cells unchanged.

    The `if`-form the fold lemmas below rewrite with; the two branches are
    `Grid.put_get_wrapped` and `Grid.get_put_other` from the playfield algebra. -/
theorem put_get (g : Grid w h) (px py x y : ℕ) (c : Char) :
    (Grid.put g px py c).get x y = if px % w = x % w ∧ py % h = y % h then c else g.get x y := by
  by_cases h : px % w = x % w ∧ py % h = y % h
  · rw [ite_eq_left h, get_eq_get_mod, ← h.1, ← h.2, Grid.put_get_wrapped]
  · rw [ite_eq_right h]
    exact Grid.get_put_other g x y px py c (by tauto)

/-- Folding the blocks one at a time, over the boot prelude, equals folding the
    flattened cells. -/
theorem foldl_bind_put (prog : CMProgram)
    (g0 : Grid (playfieldWidth prog) (playfieldHeight prog)) :
    (List.range prog.length).foldl
        (fun g i =>
          (blockCellList prog i).foldl (fun g cell => Grid.put g cell.1.1 cell.1.2 cell.2) g)
        ((bootCells boot prog).foldl (fun g cell => Grid.put g cell.1.1 cell.1.2 cell.2) g0)
      = (playfieldCells boot prog).foldl
        (fun g cell => Grid.put g cell.1.1 cell.1.2 cell.2) g0 := by
  unfold playfieldCells
  rw [List.foldl_append]
  generalize (bootCells boot prog).foldl (fun g cell => Grid.put g cell.1.1 cell.1.2 cell.2) g0 = gb
  induction List.range prog.length generalizing gb with
  | nil => rfl
  | cons x xs ih =>
      rw [List.foldl_cons]
      rw [List.flatMap_cons, List.foldl_append]
      exact ih ((blockCellList prog x).foldl (fun g cell => Grid.put g cell.1.1 cell.1.2 cell.2) gb)

/-- A run of puts reads back the last placed cell. -/
theorem foldl_put_get (g : Grid w h) (cells : List ((ℕ × ℕ) × Char)) (x y : ℕ) :
    (cells.foldl (fun g cell => Grid.put g cell.1.1 cell.1.2 cell.2) g).get x y
      = lastCellAt w h (g.get x y) cells x y := by
  induction cells generalizing g with
  | nil => rfl
  | cons cell cells ih =>
      rw [List.foldl_cons]
      rw [ih]
      unfold lastCellAt
      rw [List.foldl_cons]
      congr
      rw [put_get]

/-- No block cell is ever placed in column zero: every block cell's column is
    at or beyond its entry column, and those start at one. -/
theorem blockCell_ne_zero (prog : CMProgram) (j : ℕ) (c : (ℕ × ℕ) × Char)
    (hc : c ∈ blockCellList prog j) : c.1.1 ≠ 0 := by
  have hep := entryColumn_pos prog j
  cases hget : prog.getD j .halt with
  | inc cc =>
      simp only [blockCellList, hget, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h | h | h <;> subst h <;> simp only [ne_eq] <;> omega
  | halt =>
      simp only [blockCellList, hget] at hc
      have := (columnCells_mem hc).1
      omega
  | jump k =>
      simp only [blockCellList, hget, corridorCells, blockWidth, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      have hek := entryColumn_pos prog k
      rcases hc with h | h | h | h <;> subst h <;> simp only [ne_eq] <;> omega
  | decz cc k =>
      simp only [blockCellList, hget, corridorCells, blockWidth, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      have hek := entryColumn_pos prog k
      rcases hc with h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> simp only [ne_eq] <;> omega

/-- The playfield readback equals the last-cell lookup over the flattened
    cells. -/
theorem playfieldOf_get_eq_lastCellAt (prog : CMProgram) (x y : ℕ) :
    (playfieldOf boot prog).get x y
      = lastCellAt (playfieldWidth prog) (playfieldHeight prog) ' '
          (playfieldCells boot prog) x y := by
  rw [show playfieldOf boot prog
      = (playfieldCells boot prog).foldl (fun g cell => Grid.put g cell.1.1 cell.1.2 cell.2)
          (Grid.space (playfieldWidth prog) (playfieldHeight prog)) by
        unfold playfieldOf
        exact foldl_bind_put prog (Grid.space (playfieldWidth prog) (playfieldHeight prog))]
  rw [foldl_put_get]
  rfl

/-- A cell whose row misses the lookup row does not change the lookup. -/
theorem lastCellAt_skip_row (w h : ℕ) (init : Char) (cells : List ((ℕ × ℕ) × Char))
    (x y : ℕ) (hy : y < h)
    (hrow : ∀ c : (ℕ × ℕ) × Char, c ∈ cells → c.1.2 < h)
    (hdiff : ∀ c : (ℕ × ℕ) × Char, c ∈ cells → c.1.2 ≠ y) :
    lastCellAt w h init cells x y = init := by
  induction cells generalizing init with
  | nil => rfl
  | cons cell cells ih =>
      unfold lastCellAt
      rw [List.foldl_cons]
      have hnot : ¬(cell.1.1 % w = x % w ∧ cell.1.2 % h = y % h) := by
        intro hm
        have hy' : cell.1.2 % h = y % h := hm.2
        have hrowc : cell.1.2 < h := hrow cell (by exact List.mem_cons_self)
        have hmod : cell.1.2 % h = cell.1.2 := Nat.mod_eq_of_lt hrowc
        rw [hmod] at hy'
        rw [Nat.mod_eq_of_lt hy] at hy'
        exact hdiff cell (by exact List.mem_cons_self) hy'
      simp only [hnot, ite_false]
      exact ih init (by intro c hc; exact hrow c (by exact List.mem_cons.mpr (Or.inr hc)))
                     (by intro c hc; exact hdiff c (by exact List.mem_cons.mpr (Or.inr hc)))

/-- Cells that all miss the lookup position do not change it. -/
theorem lastCellAt_skip (w h : ℕ) (init : Char) (cells : List ((ℕ × ℕ) × Char)) (x y : ℕ)
    (hmiss : ∀ c : (ℕ × ℕ) × Char, c ∈ cells → ¬ (c.1.1 % w = x % w ∧ c.1.2 % h = y % h)) :
    lastCellAt w h init cells x y = init := by
  induction cells with
  | nil => rfl
  | cons cell cells ih =>
      unfold lastCellAt
      rw [List.foldl_cons, ite_eq_right (hmiss cell List.mem_cons_self)]
      exact ih fun c hc => hmiss c (List.mem_cons_of_mem _ hc)

/-- The lookup in a one-column program. -/
theorem lastCellAt_column {w h : ℕ} (init : Char) (cells : List Char) (D y x r : ℕ)
    (hD : D < w) (hx : x < w) (hh : y + cells.length ≤ h) (hr : r < h) :
    lastCellAt w h init (columnCells D y cells) x r =
      if x = D ∧ y ≤ r then cells.getD (r - y) init else init := by
  induction cells generalizing y init with
  | nil => split <;> rfl
  | cons c cells ih =>
      rw [List.length_cons] at hh
      rw [columnCells_cons]
      unfold lastCellAt
      rw [List.foldl_cons]
      refine (ih _ (y + 1) (by omega)).trans ?_
      dsimp only
      rw [Nat.mod_eq_of_lt hD, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : y < h),
        Nat.mod_eq_of_lt hr]
      by_cases hxD : x = D
      · subst hxD
        rcases Nat.lt_trichotomy y r with hlt | rfl | hgt
        · rw [ite_eq_right (show ¬ (x = x ∧ y = r) by omega), ite_eq_left ⟨rfl, hlt⟩,
            ite_eq_left ⟨rfl, hlt.le⟩, show r - y = r - (y + 1) + 1 by omega,
            List.getD_cons_succ]
        · rw [ite_eq_left (show x = x ∧ y = y from ⟨rfl, rfl⟩),
            ite_eq_right (show ¬ (x = x ∧ y + 1 ≤ y) by omega), ite_eq_left ⟨rfl, le_rfl⟩,
            Nat.sub_self, List.getD_cons_zero]
        · rw [ite_eq_right (show ¬ (x = x ∧ y = r) by omega),
            ite_eq_right (show ¬ (x = x ∧ y + 1 ≤ r) by omega),
            ite_eq_right (show ¬ (x = x ∧ y ≤ r) by omega)]
      · rw [ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto)]

theorem lastCellAt_append (w h : ℕ) (init : Char) (l1 l2 : List ((ℕ × ℕ) × Char)) (x y : ℕ) :
    lastCellAt w h init (l1 ++ l2) x y = lastCellAt w h (lastCellAt w h init l1 x y) l2 x y := by
  simp only [lastCellAt, List.foldl_append]

/-- A cell whose column misses the lookup column does not change the lookup. -/
theorem lastCellAt_skip_col (w h : ℕ) (init : Char) (cells : List ((ℕ × ℕ) × Char))
    (x y : ℕ) (hx : x < w)
    (hcol : ∀ c : (ℕ × ℕ) × Char, c ∈ cells → c.1.1 < w)
    (hdiff : ∀ c : (ℕ × ℕ) × Char, c ∈ cells → c.1.1 ≠ x) :
    lastCellAt w h init cells x y = init := by
  induction cells generalizing init with
  | nil => rfl
  | cons cell cells ih =>
      unfold lastCellAt
      rw [List.foldl_cons]
      have hnot : ¬(cell.1.1 % w = x % w ∧ cell.1.2 % h = y % h) := by
        intro hm
        have hx' : cell.1.1 % w = x % w := hm.1
        have hcolc : cell.1.1 < w := hcol cell (by exact List.mem_cons_self)
        rw [Nat.mod_eq_of_lt hcolc, Nat.mod_eq_of_lt hx] at hx'
        exact hdiff cell (by exact List.mem_cons_self) hx'
      rw [ite_eq_right hnot]
      exact ih init (fun c hc => hcol c (List.mem_cons_of_mem _ hc))
        (fun c hc => hdiff c (List.mem_cons_of_mem _ hc))

/-- A lookup at column zero skips every cell whose column is nonzero modulo the
    width. -/
theorem lastCellAt_skip_col_mod (w h : ℕ) (init : Char) (cells : List ((ℕ × ℕ) × Char))
    (y : ℕ)
    (hdiff : ∀ c : (ℕ × ℕ) × Char, c ∈ cells → c.1.1 % w ≠ 0 % w) :
    lastCellAt w h init cells 0 y = init := by
  induction cells generalizing init with
  | nil => rfl
  | cons cell cells ih =>
      unfold lastCellAt
      rw [List.foldl_cons]
      have hc := hdiff cell (by exact List.mem_cons_self)
      rw [ite_eq_right (by rintro ⟨h1, -⟩; exact hc h1)]
      exact ih init (fun c hcm => hdiff c (List.mem_cons_of_mem _ hcm))

/-- The boot prelude occupies only column zero and one cell of column one on row
    zero, so a lookup anywhere else skips it. -/
theorem lastCellAt_skip_boot (prog : CMProgram) (cells : List ((ℕ × ℕ) × Char))
    (x y : ℕ) (hy : y < playfieldHeight prog) (hxw : x < playfieldWidth prog)
    (hx : 1 ≤ x) (hb : y = 0 → 2 ≤ x) :
    lastCellAt (playfieldWidth prog) (playfieldHeight prog) ' '
        (bootCells boot prog ++ cells) x y
      = lastCellAt (playfieldWidth prog) (playfieldHeight prog) ' ' cells x y := by
  rw [lastCellAt_append]
  congr 1
  refine lastCellAt_skip _ _ _ _ _ _ fun c hc hm => ?_
  obtain ⟨hmx, hmy⟩ := hm
  rw [Nat.mod_eq_of_lt hxw] at hmx
  rw [Nat.mod_eq_of_lt hy] at hmy
  rcases bootCells_mem prog c hc with h | ⟨h1, h2⟩
  · rw [h, Nat.zero_mod] at hmx
    omega
  · rw [h1, Nat.mod_eq_of_lt (by omega)] at hmx
    rw [h2, Nat.zero_mod] at hmy
    have := hb hmy.symm
    omega

/-- `flatMap` over a successor range splits off the last block. -/
theorem flatMap_range_succ {β : Type} (f : ℕ → List β) (k : ℕ) :
    List.flatMap f (List.range (k + 1)) = List.flatMap f (List.range k) ++ f k := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem blockBodyCells_row_range (instr : CMInstr) (D y : ℕ)
    (c : (ℕ × ℕ) × Char) (hc : c ∈ blockBodyCells instr D y) :
    y ≤ c.1.2 ∧ c.1.2 < y + blockHeight instr := by
  cases instr with
  | inc _ =>
      simp only [blockBodyCells, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hc | hc | hc | hc <;> subst c <;> simp only [blockHeight] <;> omega
  | decz _ _ =>
      simp only [blockBodyCells, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc <;> subst c <;>
        simp only [blockHeight] <;> omega
  | jump _ =>
      simp only [blockBodyCells, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hc | hc <;> subst c <;> simp only [blockHeight] <;> omega
  | halt =>
      have hrow := columnCells_mem hc
      rw [haltColumn_length] at hrow
      rw [blockHeight]
      omega

/-- The corridor cells of a block sit on its header row. -/
theorem corridorCells_row_lt (prog : CMProgram) (i k : ℕ) (hi : i < prog.length)
    (c : (ℕ × ℕ) × Char) (hc : c ∈ corridorCells prog i k) :
    c.1.2 < prog.length := by
  simp only [corridorCells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with hc | hc <;> subst c <;> exact hi

/-- Every block row is at or below the header. -/
theorem blockRow_ge_length (prog : CMProgram) (i : ℕ) :
    prog.length ≤ blockRow prog i := by
  by_cases hi : 0 < i
  · exact le_of_lt (blockRow_strict_mono prog hi)
  · have : i = 0 := by omega
    subst i
    rfl

/-- The end of a block's row range is at or below a later block's row. -/
theorem blockRow_range_le (prog : CMProgram) (i j : ℕ) (hij : i < j) :
    blockRow prog i + blockHeight (prog.getD i .halt) ≤ blockRow prog j := by
  have hmono : blockRow prog (i + 1) ≤ blockRow prog j := by
    by_cases h : i + 1 < j
    · exact le_of_lt (blockRow_strict_mono prog h)
    · have h : i + 1 = j := by omega
      rw [h]
  rwa [blockRow_succ] at hmono

/-- The option `getD` reads the same value as `List.getD`. -/
theorem getD_option {α : Type} (l : List α) (i : ℕ) (d : α) :
    (l[i]?).getD d = l.getD i d := by
  rfl

/-- A corridor cell of a block lies in that block's jump corridor. -/
theorem blockCorridorCells_mem (prog : CMProgram) (i : ℕ) (instr : CMInstr)
    (c : (ℕ × ℕ) × Char) (hc : c ∈ blockCorridorCells prog i instr) :
    ∃ k : ℕ, (instr = .decz 0 k ∨ instr = .decz 1 k ∨ instr = .jump k) ∧
      c ∈ corridorCells prog i k := by
  unfold blockCorridorCells at hc
  cases instr with
  | inc _ => cases hc
  | decz c0 k =>
      fin_cases c0
      · exact ⟨k, Or.inl rfl, hc⟩
      · exact ⟨k, Or.inr (Or.inl rfl), hc⟩
  | jump k => exact ⟨k, Or.inr (Or.inr rfl), hc⟩
  | halt => cases hc

/-- Every cell of block `j` sits strictly above block `i`'s row when `j < i`. -/
theorem blockCellList_row_before (prog : CMProgram) (i j : ℕ) (hji : j < i)
    (hi : i < prog.length)
    (c : (ℕ × ℕ) × Char) (hc : c ∈ blockCellList prog j) :
    c.1.2 < blockRow prog i := by
  rw [blockCellList_eq] at hc
  simp only [List.mem_append] at hc
  rcases hc with hc | hc
  · have hrange := blockBodyCells_row_range (prog.getD j .halt) (entryColumn prog j)
      (blockRow prog j) c hc
    have hle := blockRow_range_le prog j i hji
    omega
  · have hm := blockCorridorCells_mem prog j (prog.getD j .halt) c hc
    rcases hm with ⟨k, hk, hck⟩
    have hcorr := corridorCells_row_lt prog j k (by omega) c hck
    have h0 : prog.length ≤ blockRow prog j := blockRow_ge_length prog j
    have hj : blockRow prog j < blockRow prog i := blockRow_strict_mono prog hji
    omega

theorem lastCellAt_body {w h : ℕ} (instr : CMInstr) (D y dx dy : ℕ)
    (hdx : dx ≤ blockWidth instr) (hdy : dy < blockHeight instr)
    (hW : D + blockWidth instr < w) (hH : y + blockHeight instr < h) :
    lastCellAt w h ' ' (blockBodyCells instr D y) (D + dx) (y + dy) = blockBodyAt instr dx dy := by
  have hmodx : ∀ i : ℕ, i ≤ blockWidth instr → (D + i) % w = D + i := by
    intro i hi
    rw [Nat.mod_eq_of_lt]
    omega
  have hmody : ∀ i : ℕ, i < blockHeight instr → (y + i) % h = y + i := by
    intro i hi
    rw [Nat.mod_eq_of_lt]
    omega
  have hdxm : (D + dx) % w = D + dx := by
    rw [Nat.mod_eq_of_lt]
    omega
  have hdym : (y + dy) % h = y + dy := by
    rw [Nat.mod_eq_of_lt]
    omega
  have h0y : y % h = y := by
    rw [Nat.mod_eq_of_lt]
    omega
  have hD : D % w = D := by
    rw [Nat.mod_eq_of_lt]
    omega
  cases instr with
  | inc c0 =>
      fin_cases c0
      · simp only [blockWidth, blockHeight] at hdx hdy hmodx hmody
        interval_cases dx <;> interval_cases dy <;>
          simp only [
            blockBodyCells, blockBodyAt, lastCellAt, hmodx, hmody, h0y, hD,
            add_zero, ↓Char.isValue, Fin.zero_eta, Fin.isValue, List.foldl_cons, and_self,
            ↓reduceIte, Nat.one_le_ofNat, Nat.add_eq_left, one_ne_zero, and_true, Nat.reduceLeDiff,
            OfNat.ofNat_ne_zero, le_refl, List.foldl_nil, Nat.one_lt_ofNat, Nat.left_eq_add,
            and_false, zero_ne_one, OfNat.zero_ne_ofNat, Nat.add_left_cancel_iff,
            OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, Nat.succ_ne_self, Nat.reduceEqDiff]
      · simp only [blockWidth, blockHeight] at hdx hdy hmodx hmody
        interval_cases dx <;> interval_cases dy <;>
          simp only [
            blockBodyCells, blockBodyAt, lastCellAt, hmodx, hmody, h0y, hD,
            add_zero, ↓Char.isValue, Fin.mk_one, Fin.isValue, List.foldl_cons, and_self, ↓reduceIte,
            Nat.one_le_ofNat, Nat.add_eq_left, one_ne_zero, and_true, Nat.reduceLeDiff,
            OfNat.ofNat_ne_zero, le_refl, List.foldl_nil, Nat.one_lt_ofNat, Nat.left_eq_add,
            and_false, zero_ne_one, OfNat.zero_ne_ofNat, Nat.add_left_cancel_iff,
            OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, Nat.succ_ne_self, Nat.reduceEqDiff]
  | decz c0 _ =>
      fin_cases c0
      · simp only [blockWidth, blockHeight] at hdx hdy hmodx hmody
        interval_cases dx <;> interval_cases dy <;>
          simp only [
            blockBodyCells, blockBodyAt, lastCellAt, hmodx, hmody, h0y, hD,
            add_zero, ↓Char.isValue, Fin.zero_eta, Fin.isValue, List.foldl_cons, and_self,
            ↓reduceIte, Nat.one_le_ofNat, Nat.add_eq_left, one_ne_zero, and_true, Nat.reduceLeDiff,
            OfNat.ofNat_ne_zero, Nat.one_lt_ofNat, Nat.reduceLT, le_refl, List.foldl_nil,
            Nat.left_eq_add, and_false, Nat.add_left_cancel_iff, OfNat.ofNat_ne_one, zero_ne_one,
            OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.succ_ne_self, Nat.reduceEqDiff,
            Nat.lt_add_one]
      · simp only [blockWidth, blockHeight] at hdx hdy hmodx hmody
        interval_cases dx <;> interval_cases dy <;>
          simp only [
            blockBodyCells, blockBodyAt, lastCellAt, hmodx, hmody, h0y, hD,
            add_zero, ↓Char.isValue, Fin.mk_one, Fin.isValue, List.foldl_cons, and_self, ↓reduceIte,
            Nat.one_le_ofNat, Nat.add_eq_left, one_ne_zero, and_true, Nat.reduceLeDiff,
            OfNat.ofNat_ne_zero, Nat.one_lt_ofNat, Nat.reduceLT, le_refl, List.foldl_nil,
            Nat.left_eq_add, and_false, Nat.add_left_cancel_iff, OfNat.ofNat_ne_one, zero_ne_one,
            OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.succ_ne_self, Nat.reduceEqDiff,
            Nat.lt_add_one]
  | jump _ =>
      simp only [blockWidth, blockHeight] at hdx hdy hmodx hmody
      interval_cases dx <;> interval_cases dy <;>
        simp only [
          blockBodyCells, blockBodyAt, lastCellAt, hmodx, hmody, h0y, hD,
          add_zero, ↓Char.isValue, List.foldl_cons, and_self, ↓reduceIte, Nat.one_le_ofNat,
          Nat.add_eq_left, one_ne_zero, and_true, List.foldl_nil, Nat.one_lt_ofNat, Nat.left_eq_add,
          and_false, zero_ne_one, Nat.add_left_cancel_iff, le_refl, OfNat.ofNat_ne_zero,
          OfNat.one_ne_ofNat, OfNat.ofNat_ne_one]
  | halt =>
      rw [blockWidth] at hdx hW
      rw [blockHeight] at hdy hH
      rw [blockBodyCells, lastCellAt_column _ _ _ _ _ _ (by omega) (by omega)
        (by rw [haltColumn_length]; omega) (by omega), blockBodyAt, Nat.add_sub_cancel_left]
      exact ite_congr (propext ⟨fun h => by omega, fun h => ⟨by omega, by omega⟩⟩)
        (fun _ => rfl) fun _ => rfl

/-- A block after `i` does not touch a cell in block `i`'s row range. -/
theorem lastCellAt_block_after (prog : CMProgram) (i j dx dy : ℕ) (hij : i < j)
    (hj : j < prog.length) (hdy : dy < blockHeight (prog.getD i .halt))
    (hH : blockRow prog i + dy < playfieldHeight prog) (init : Char) :
    lastCellAt (playfieldWidth prog) (playfieldHeight prog) init (blockCellList prog j)
      (entryColumn prog i + dx) (blockRow prog i + dy) = init := by
  apply lastCellAt_skip_row (w := playfieldWidth prog) (h := playfieldHeight prog) init
    (blockCellList prog j) (entryColumn prog i + dx) (blockRow prog i + dy) hH
  · intro c hc
    rw [blockCellList_eq] at hc
    simp only [List.mem_append] at hc
    rcases hc with hc | hc
    · have hrange := blockBodyCells_row_range (prog.getD j .halt) (entryColumn prog j)
        (blockRow prog j) c hc
      have hle : blockRow prog j + blockHeight (prog.getD j .halt) ≤ playfieldHeight prog := by
        rw [playfieldHeight]
        exact blockRow_range_le prog j prog.length hj
      omega
    · rcases blockCorridorCells_mem prog j (prog.getD j .halt) c hc with ⟨k, hk, hck⟩
      have hcorr := corridorCells_row_lt prog j k (by omega) c hck
      have hn : prog.length ≤ playfieldHeight prog := by
        rw [playfieldHeight]
        exact blockRow_ge_length prog prog.length
      omega
  · intro c hc
    rw [blockCellList_eq] at hc
    simp only [List.mem_append] at hc
    rcases hc with hc | hc
    · have hrange := blockBodyCells_row_range (prog.getD j .halt) (entryColumn prog j)
        (blockRow prog j) c hc
      have hle := blockRow_range_le prog i j hij
      omega
    · rcases blockCorridorCells_mem prog j (prog.getD j .halt) c hc with ⟨k, hk, hck⟩
      have hcorr := corridorCells_row_lt prog j k (by omega) c hck
      have hge := blockRow_ge_length prog i
      omega

/-- A block before `i` does not touch a cell in block `i`'s row range. -/
theorem lastCellAt_flatMap_before (prog : CMProgram) (i : ℕ) (hi : i < prog.length)
    (dx dy : ℕ) (hH : blockRow prog i + dy < playfieldHeight prog) :
    lastCellAt (playfieldWidth prog) (playfieldHeight prog) ' '
      (List.flatMap (fun j => blockCellList prog j) (List.range i))
      (entryColumn prog i + dx) (blockRow prog i + dy) = ' ' := by
  apply lastCellAt_skip_row (w := playfieldWidth prog) (h := playfieldHeight prog) ' '
    (List.flatMap (fun j => blockCellList prog j) (List.range i))
    (entryColumn prog i + dx) (blockRow prog i + dy) hH
  · intro c hc
    rcases (List.mem_flatMap.mp hc) with ⟨j, hj, hcj⟩
    have hjlt : j < i := List.mem_range.mp hj
    have hb := blockCellList_row_before prog i j hjlt hi c hcj
    have hyl : blockRow prog i < playfieldHeight prog := by
      rw [playfieldHeight]
      exact blockRow_strict_mono prog hi
    omega
  · intro c hc
    rcases (List.mem_flatMap.mp hc) with ⟨j, hj, hcj⟩
    have hjlt : j < i := List.mem_range.mp hj
    have hb := blockCellList_row_before prog i j hjlt hi c hcj
    omega

/-- Block `i` reads back its body cell at an offset. -/
theorem lastCellAt_block_i (prog : CMProgram) (i : ℕ) (hi : i < prog.length)
    (dx dy : ℕ) (hdx : dx ≤ blockWidth (prog.getD i .halt))
    (hdy : dy < blockHeight (prog.getD i .halt))
    (hW : entryColumn prog i + blockWidth (prog.getD i .halt) < playfieldWidth prog)
    (hH0 : blockRow prog i + blockHeight (prog.getD i .halt) < playfieldHeight prog)
    (hH : blockRow prog i + dy < playfieldHeight prog) :
    lastCellAt (playfieldWidth prog) (playfieldHeight prog) ' ' (blockCellList prog i)
      (entryColumn prog i + dx) (blockRow prog i + dy)
      = blockBodyAt (prog.getD i .halt) dx dy := by
  rw [blockCellList_eq]
  rw [lastCellAt_append]
  rw [lastCellAt_body (prog.getD i .halt) (entryColumn prog i) (blockRow prog i) dx dy hdx hdy
    hW hH0]
  have hskip : lastCellAt (playfieldWidth prog) (playfieldHeight prog)
      (blockBodyAt (prog.getD i .halt) dx dy) (blockCorridorCells prog i (prog.getD i .halt))
      (entryColumn prog i + dx) (blockRow prog i + dy)
      = blockBodyAt (prog.getD i .halt) dx dy := by
    apply lastCellAt_skip_row (w := playfieldWidth prog) (h := playfieldHeight prog)
      (blockBodyAt (prog.getD i .halt) dx dy) (blockCorridorCells prog i (prog.getD i .halt))
      (entryColumn prog i + dx) (blockRow prog i + dy) hH
    · intro c hc
      rcases blockCorridorCells_mem prog i (prog.getD i .halt) c hc with ⟨k, hk, hck⟩
      have hcorr := corridorCells_row_lt prog i k hi c hck
      have hn : prog.length ≤ playfieldHeight prog := by
        rw [playfieldHeight]
        exact blockRow_ge_length prog prog.length
      omega
    · intro c hc
      rcases blockCorridorCells_mem prog i (prog.getD i .halt) c hc with ⟨k, hk, hck⟩
      have hcorr := corridorCells_row_lt prog i k hi c hck
      have hge : prog.length ≤ blockRow prog i := blockRow_ge_length prog i
      omega
  rw [hskip]

/-- A cell within a block's row range is the block's body cell. -/
theorem playfield_block_get (prog : CMProgram) (i : ℕ) (hi1 : i + 1 < prog.length)
    (dx dy : ℕ) (hdx : dx ≤ blockWidth (prog.getD i .halt))
    (hdy : dy < blockHeight (prog.getD i .halt)) :
    (playfieldOf boot prog).get (entryColumn prog i + dx) (blockRow prog i + dy)
      = blockBodyAt (prog.getD i .halt) dx dy := by
  let pw := playfieldWidth prog
  let ph := playfieldHeight prog
  have hW : entryColumn prog i + blockWidth (prog.getD i .halt) < playfieldWidth prog := by
    rw [playfieldWidth]
    rw [← entryColumn_succ]
    exact entryColumn_strict_mono prog hi1
  have hx : entryColumn prog i + dx < playfieldWidth prog := by
    omega
  have hH0 : blockRow prog i + blockHeight (prog.getD i .halt) < playfieldHeight prog := by
    rw [playfieldHeight]
    rw [← blockRow_succ]
    exact blockRow_strict_mono prog hi1
  have hH : blockRow prog i + dy < playfieldHeight prog := by
    omega
  rw [playfieldOf_get_eq_lastCellAt]
  unfold playfieldCells
  -- the boot prelude sits on row 0, below every block row, so it never wins
  have hpos := entryColumn_pos prog i
  rw [lastCellAt_skip_boot prog _ _ _ hH hx (by omega) (by
    have hge : prog.length ≤ blockRow prog i := blockRow_ge_length prog i
    omega)]
  have hmain : ∀ k : ℕ, i < k → k ≤ prog.length →
      lastCellAt pw ph ' ' (List.flatMap (fun j => blockCellList prog j) (List.range k))
        (entryColumn prog i + dx) (blockRow prog i + dy)
        = blockBodyAt (prog.getD i .halt) dx dy := by
    intro k hik hkn
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases hik' : i < k
        · have hprev := ih hik' (by omega)
          rw [flatMap_range_succ, lastCellAt_append, hprev]
          exact lastCellAt_block_after prog i k dx dy (by omega) (by omega) hdy hH
              (blockBodyAt (prog.getD i .halt) dx dy)
        · have heq : i = k := by omega
          subst i
          rw [flatMap_range_succ, lastCellAt_append]
          rw [lastCellAt_flatMap_before prog k (by omega) dx dy hH]
          exact lastCellAt_block_i prog k (by omega) dx dy hdx hdy hW hH0 hH
  have hres := hmain prog.length (by omega) (by rfl)
  rw [hres]

/-- A lookup whose every matching cell carries `ch`, over an initial value of
    `ch`, yields `ch`. Used where two writes coincide at one position: the boot
    prelude's turn and a corridor drop into block zero are both `v`, so which
    one wins does not matter. -/
theorem lastCellAt_const (w h : ℕ) (ch : Char) (cells : List ((ℕ × ℕ) × Char))
    (x y : ℕ)
    (hall : ∀ c : (ℕ × ℕ) × Char, c ∈ cells →
      (c.1.1 % w = x % w ∧ c.1.2 % h = y % h) → c.2 = ch) :
    lastCellAt w h ch cells x y = ch := by
  induction cells generalizing ch with
  | nil => rfl
  | cons cell cells ih =>
      unfold lastCellAt
      rw [List.foldl_cons]
      by_cases hm : cell.1.1 % w = x % w ∧ cell.1.2 % h = y % h
      · rw [ite_eq_left hm, hall cell (by exact List.mem_cons_self) hm]
        exact ih ch (fun c hc => hall c (List.mem_cons_of_mem _ hc))
      · rw [ite_eq_right hm]
        exact ih ch (fun c hc => hall c (List.mem_cons_of_mem _ hc))

end Completeness

end LeanFunge
