/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import LeanFunge.Core.Semantics
public import LeanFunge.Theory.Completeness.PrimrecData
public import LeanFunge.Theory.Run.Halt

/-!
# The Interpreter Is Primitive Recursive

One step of the interpreter, on a program given as text, is primitive recursive.
`State` cannot be used directly, because its playfield is a function. A
configuration replaces it with a list of the writes made so far, on top of the
program text, and leaves out the output, which no step ever reads.

## Main definitions

* `ProgText`: A program as a width, a height, and rows of text.
* `Conf`: A configuration: writes, stack, input, position, direction, and
  string mode.
* `cellOf`: A cell of the playfield, after some writes.
* `Conf.char`: The cell under the pointer.
* `nextWrites`: The writes after an instruction.
* `nextStack`: The stack after an instruction.
* `nextInput`: The input after an instruction.
* `nextDir`: The direction after an instruction.
* `nextPos`: The position after an instruction.
* `nextMode`: The string mode after an instruction.
* `stepInstr`: The step for a decoded instruction.
* `stepConf`: One step of the interpreter.
* `runConf`: Finitely many steps.
* `Represents`: A configuration stands for an interpreter state.

## Theorems

* `represents_stepInstr`: `stepInstr` agrees with `stepState`.
* `represents_step`: `stepConf` agrees with `step`.
* `represents_run`: `runConf` agrees with `run`.
* `halts_iff_runConf`: Halting, in terms of configurations.
* `primrec_stepPos`: Moving the pointer is primitive recursive.
* `primrec_top`: So is reading the top of the stack.
* `primrec_drop`: So is dropping it.
* `primrec_applyBinary`: So is applying a binary operation.
* `primrec_wrapCoord`: So is wrapping a coordinate.
* `primrec_cellOf`: So is reading a cell.
* `primrec_nextWrites`: So are the writes after an instruction.
* `primrec_nextStack`: So is the stack after an instruction.
* `primrec_nextInput`: So is the input after an instruction.
* `primrec_nextDir`: So is the direction after an instruction.
* `primrec_nextPos`: So is the position after an instruction.
* `primrec_stepInstr`: So is the step for a fixed instruction.
* `primrec_stepDecoded`: So is the step for the decoded instruction.
* `primrec_stepConf`: One step is primitive recursive.
* `primrec_runConf`: So are finitely many steps.

## Instances

* `Primcodable Direction`.
-/

@[expose] public section

namespace LeanFunge

namespace Completeness

/-! ### Configurations -/

/-- The directions as four numbers. -/
def directionEquiv : Direction ≃ Fin 4 where
  toFun
    | .up => 0
    | .down => 1
    | .left => 2
    | .right => 3
  invFun
    | 0 => .up
    | 1 => .down
    | 2 => .left
    | 3 => .right
  left_inv := by intro d; cases d <;> rfl
  right_inv := by decide

instance instPrimcodableDirection : Primcodable Direction :=
  Primcodable.ofEquiv _ directionEquiv

instance instFiniteDirection : Finite Direction :=
  Finite.of_equiv _ directionEquiv.symm

/-- A program as text: a width, a height, and rows. -/
abbrev ProgText := ℕ × ℕ × List (List Char)

/-- A configuration of the interpreter: the writes made so far (latest first),
    the stack, the input, the position, the direction, and string mode. -/
abbrev Conf := List ((ℕ × ℕ) × Char) × List ℤ × List Char × (ℕ × ℕ) × Direction × Bool

/-- The cell at column `x` of row `y` after some writes to a program. -/
def cellOf (rows : List (List Char)) (writes : List ((ℕ × ℕ) × Char)) (x y : ℕ) : Char :=
  writes.foldr (fun e r => if e.1 = (x, y) then e.2 else r) ((rows.getD y []).getD x ' ')

/-- The cell under the pointer. -/
def Conf.char (q : ProgText × Conf) : Char :=
  cellOf q.1.2.2 q.2.1 (q.2.2.2.2.1.1 % q.1.1) (q.2.2.2.2.1.2 % q.1.2.1)

/-- The writes after an instruction. -/
def nextWrites (instr : Instruction) (q : ProgText × Conf) : List ((ℕ × ℕ) × Char) :=
  let s := q.2.2.1
  if instr = .put then
    ((Grid.wrapCoord q.1.1 (Stack.top (Stack.drop s)) % q.1.1,
      Grid.wrapCoord q.1.2.1 (Stack.top s) % q.1.2.1),
      Char.ofNat (Stack.top (Stack.drop (Stack.drop s))).toNat) :: q.2.1
  else q.2.1

/-- The stack after an instruction. -/
def nextStack (instr : Instruction) (q : ProgText × Conf) : List ℤ :=
  let s := q.2.2.1
  match instr with
  | .push n => n :: s
  | .add => Stack.applyBinary (· + ·) s
  | .sub => Stack.applyBinary (· - ·) s
  | .mul => Stack.applyBinary (· * ·) s
  | .div => Stack.applyBinary (· / ·) s
  | .mod => Stack.applyBinary (· % ·) s
  | .not => (if Stack.top s = 0 then 1 else 0) :: Stack.drop s
  | .greater =>
      (if Stack.top s < Stack.top (Stack.drop s) then 1 else 0) :: Stack.drop (Stack.drop s)
  | .chooseH | .chooseV | .drop | .printInt | .printChar => Stack.drop s
  | .dup => Stack.dup s
  | .swap => Stack.swap s
  | .put => Stack.drop (Stack.drop (Stack.drop s))
  | .get =>
      Int.ofNat (cellOf q.1.2.2 q.2.1
        (Grid.wrapCoord q.1.1 (Stack.top (Stack.drop s)) % q.1.1)
        (Grid.wrapCoord q.1.2.1 (Stack.top s) % q.1.2.1)).toNat :: Stack.drop (Stack.drop s)
  | .inputInt => (parseInt q.2.2.2.1).2 :: s
  | .inputChar => Int.ofNat ((q.2.2.2.1.head?.map Char.toNat).getD 0) :: s
  | _ => s

/-- The input after an instruction. -/
def nextInput (instr : Instruction) (q : ProgText × Conf) : List Char :=
  match instr with
  | .inputInt => (parseInt q.2.2.2.1).1
  | .inputChar => q.2.2.2.1.tail
  | _ => q.2.2.2.1

/-- The direction after an instruction. -/
def nextDir (instr : Instruction) (q : ProgText × Conf) : Direction :=
  match instr with
  | .right => .right
  | .left => .left
  | .up => .up
  | .down => .down
  | .chooseH => Direction.chooseH (Stack.top q.2.2.1)
  | .chooseV => Direction.chooseV (Stack.top q.2.2.1)
  | _ => q.2.2.2.2.2.1

/-- The position after an instruction. -/
def nextPos (instr : Instruction) (q : ProgText × Conf) : ℕ × ℕ :=
  let pos := stepPos q.1.1 q.1.2.1 (nextDir instr q) q.2.2.2.2.1
  if instr = .trampoline then stepPos q.1.1 q.1.2.1 (nextDir instr q) pos else pos

/-- The string mode after an instruction. -/
def nextMode (instr : Instruction) (q : ProgText × Conf) : Bool :=
  if instr = .stringMode then true else q.2.2.2.2.2.2

/-- The step for a decoded instruction other than `@`. -/
def stepInstr (instr : Instruction) (q : ProgText × Conf) : Conf :=
  (nextWrites instr q, nextStack instr q, nextInput instr q, nextPos instr q, nextDir instr q,
    nextMode instr q)

/-- One step of the interpreter, on configurations. -/
def stepConf (q : ProgText × Conf) : Option Conf :=
  if q.2.2.2.2.2.2 = true then
    some (q.2.1,
      if Conf.char q = '"' then q.2.2.1 else Int.ofNat (Conf.char q).toNat :: q.2.2.1,
      q.2.2.2.1, stepPos q.1.1 q.1.2.1 q.2.2.2.2.2.1 q.2.2.2.2.1, q.2.2.2.2.2.1,
      !decide (Conf.char q = '"'))
  else if Conf.char q = '@' then none
  else some (stepInstr (decodeChar (Conf.char q)) q)

/-- Finitely many steps, on configurations. -/
def runConf (p : ProgText) (c : Conf) (n : ℕ) : Option Conf :=
  Nat.rec (some c) (fun _ o => o.bind fun c' => stepConf (p, c')) n

/-! ### Agreement with the interpreter -/

/-- A configuration stands for an interpreter state: they agree on everything
    except the output. -/
def Represents (p : ProgText) (c : Conf) (s : State p.1 p.2.1) : Prop :=
  (∀ y x, s.grid.cells y x = cellOf p.2.2 c.1 x y) ∧
    c.2 = (s.stack, s.input, s.pc, s.dir, s.stringMode)

/-- `stepInstr` agrees with `stepState`. -/
theorem represents_stepInstr {p : ProgText} {c : Conf} {s : State p.1 p.2.1}
    (h : Represents p c s) {instr : Instruction} (hhalt : instr ≠ .halt) :
    Represents p (stepInstr instr (p, c)) (stepState s instr) := by
  obtain ⟨ws, c⟩ := c
  obtain ⟨hcells, rfl⟩ := h
  have hget (x y : ℕ) : s.grid.get x y = cellOf p.2.2 ws (x % p.1) (y % p.2.1) := hcells _ _
  have hpop (t : Stack) : (Stack.pop t).1 = Stack.drop t := by cases t <;> rfl
  cases instr with
  | halt => exact absurd rfl hhalt
  | put =>
      simp only [stepState, hpop]
      refine ⟨fun y x => ?_, rfl⟩
      change (if x = _ ∧ y = _ then _ else s.grid.cells y x) = cellOf p.2.2 (_ :: ws) x y
      rw [hcells]
      change _ = if (_, _) = (x, y) then _ else _
      refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      rw [Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  | get =>
      refine ⟨hcells, ?_⟩
      simp only [stepState, hget, hpop]
      rfl
  | inputChar =>
      cases hinput : s.input <;> simp only [stepState, hinput] <;>
        exact ⟨hcells, by rw [stepInstr]; rfl⟩
  | _ => exact ⟨hcells, rfl⟩

/-- `stepConf` agrees with `step`: both stop, or both carry on and still agree. -/
theorem represents_step {p : ProgText} {c : Conf} {s : State p.1 p.2.1}
    (h : Represents p c s) :
    Option.Rel (Represents p) (stepConf (p, c)) (step s) := by
  have hchar : Conf.char (p, c) = s.grid.get s.pc.1 s.pc.2 := by
    obtain ⟨ws, c⟩ := c
    obtain ⟨hcells, rfl⟩ := h
    exact (hcells _ _).symm
  have hmode : c.2.2.2.2.2 = s.stringMode := by rw [h.2]
  unfold stepConf step
  rw [hchar]
  generalize s.grid.get s.pc.1 s.pc.2 = ch
  cases hs : s.stringMode with
  | true =>
      rw [ite_eq_left (hmode.trans hs)]
      refine .some ?_
      obtain ⟨ws, c⟩ := c
      obtain ⟨hcells, rfl⟩ := h
      unfold stepString
      by_cases hq : ch = '"'
      · subst hq
        exact ⟨hcells, rfl⟩
      · have hne : (ch.toNat == '"'.toNat) = false := by
          rw [beq_eq_false_iff_ne]
          exact fun h => hq (Char.toNat_inj.mp h)
        simp only [hne, hq]
        exact ⟨hcells, by rw [hs]; rfl⟩
  | false =>
      rw [ite_eq_right (by rw [hmode, hs]; exact Bool.false_ne_true)]
      by_cases hat : ch = '@'
      · subst hat
        exact .none
      · have hhalt : decodeChar ch ≠ .halt := fun h => hat ((decodeChar_halt_iff ch).mp h)
        rw [ite_eq_right hat]
        dsimp only
        have hstep := represents_stepInstr h hhalt
        generalize decodeChar ch = instr at hhalt hstep
        cases instr <;> first | exact absurd rfl hhalt | exact .some hstep

/-- `runConf` agrees with `run`. -/
theorem represents_run {p : ProgText} {c : Conf} {s : State p.1 p.2.1}
    (h : Represents p c s) (n : ℕ) :
    Option.Rel (Represents p) (runConf p c n) (run n s) := by
  induction n with
  | zero => exact .some h
  | succ n ih =>
      change Option.Rel _ ((runConf p c n).bind _) ((run n s).bind step)
      generalize runConf p c n = o at ih ⊢
      generalize run n s = o' at ih ⊢
      cases ih with
      | none => exact .none
      | some h' => exact represents_step h'

/-- A program halts exactly when its configurations stop. -/
theorem halts_iff_runConf (p : ProgText) (input : List Char) :
    halts { State.init (Grid.ofRows p.1 p.2.1 p.2.2) with input := input } ↔
      ∃ n, (runConf p ([], [], input, (0, 0), .right, false) n).isNone = true := by
  have hinit : Represents p ([], [], input, (0, 0), .right, false)
      { State.init (Grid.ofRows p.1 p.2.1 p.2.2) with input := input } := ⟨fun _ _ => rfl, rfl⟩
  refine exists_congr fun n => ?_
  have hrun := represents_run hinit n
  generalize runConf p _ n = o at hrun ⊢
  generalize run n _ = o' at hrun ⊢
  cases hrun with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some _ => exact ⟨fun h => (Option.some_ne_none _ h).elim, fun h => (Bool.false_ne_true h).elim⟩

/-! ### Primitive recursiveness -/

/-- Moving the pointer is primitive recursive. -/
theorem primrec_stepPos :
    Primrec fun q : (ℕ × ℕ) × Direction × (ℕ × ℕ) => stepPos q.1.1 q.1.2 q.2.1 q.2.2 := by
  have hw : Primrec fun q : (ℕ × ℕ) × Direction × (ℕ × ℕ) => q.1.1 := Primrec.fst.comp .fst
  have hh : Primrec fun q : (ℕ × ℕ) × Direction × (ℕ × ℕ) => q.1.2 := Primrec.snd.comp .fst
  have hd : Primrec fun q : (ℕ × ℕ) × Direction × (ℕ × ℕ) => q.2.1 := Primrec.fst.comp .snd
  have hx : Primrec fun q : (ℕ × ℕ) × Direction × (ℕ × ℕ) => q.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  have hy : Primrec fun q : (ℕ × ℕ) × Direction × (ℕ × ℕ) => q.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp .snd)
  have hx0 := Primrec.nat_mod.comp hx hw
  have hy0 := Primrec.nat_mod.comp hy hh
  have hback {a b : (ℕ × ℕ) × Direction × (ℕ × ℕ) → ℕ} (ha : Primrec a) (hb : Primrec b) :
      Primrec fun q => (a q + b q - 1) % b q :=
    Primrec.nat_mod.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp ha hb) (.const 1)) hb
  have hnext {a b : (ℕ × ℕ) × Direction × (ℕ × ℕ) → ℕ} (ha : Primrec a) (hb : Primrec b) :
      Primrec fun q => (a q + 1) % b q :=
    Primrec.nat_mod.comp (Primrec.nat_add.comp ha (.const 1)) hb
  refine (Primrec.ite (Primrec.eq.comp hd (.const .up)) (hx0.pair (hback hy hh))
    (Primrec.ite (Primrec.eq.comp hd (.const .down)) (hx0.pair (hnext hy hh))
      (Primrec.ite (Primrec.eq.comp hd (.const .left)) ((hback hx hw).pair hy0)
        ((hnext hx hw).pair hy0)))).of_eq fun q => ?_
  obtain ⟨_, d, _⟩ := q
  cases d <;> rfl

/-- Reading the top of the stack is primitive recursive. -/
theorem primrec_top : Primrec Stack.top :=
  (Primrec.option_getD.comp Primrec.list_head? (.const 0)).of_eq fun s => by cases s <;> rfl

/-- Dropping the top of the stack is primitive recursive. -/
theorem primrec_drop : Primrec Stack.drop :=
  Primrec.list_tail.of_eq fun s => by cases s <;> rfl

/-- Applying a binary operation to the stack is primitive recursive. -/
theorem primrec_applyBinary {op : ℤ → ℤ → ℤ} (hop : Primrec₂ op) :
    Primrec (Stack.applyBinary op) := by
  refine (Primrec.list_cons.comp (hop.comp (primrec_top.comp primrec_drop) primrec_top)
    (primrec_drop.comp primrec_drop)).of_eq fun s => ?_
  match s with
  | [] | [_] | _ :: _ :: _ => rfl

/-- Wrapping a coordinate is primitive recursive. -/
theorem primrec_wrapCoord : Primrec₂ Grid.wrapCoord :=
  primrec_toNat.comp (primrec_int_mod.comp .snd (primrec_ofNat.comp .fst))

/-- Reading a cell is primitive recursive. -/
theorem primrec_cellOf {α : Type*} [Primcodable α] {rows : α → List (List Char)}
    {writes : α → List ((ℕ × ℕ) × Char)} {x y : α → ℕ} (hrows : Primrec rows)
    (hwrites : Primrec writes) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => cellOf (rows a) (writes a) (x a) (y a) := by
  have hbase : Primrec fun a => ((rows a).getD (y a) []).getD (x a) ' ' :=
    (Primrec.list_getD ' ').comp ((Primrec.list_getD []).comp hrows hy) hx
  exact Primrec.list_foldr hwrites hbase
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp .snd))
        ((hx.comp .fst).pair (hy.comp .fst)))
      (Primrec.snd.comp (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)).to₂

section Fields

/-- The dimensions of the program. -/
private theorem primrec_dims : Primrec fun q : ProgText × Conf => (q.1.1, q.1.2.1) :=
  (Primrec.fst.comp .fst).pair (Primrec.fst.comp (Primrec.snd.comp .fst))

/-- The width of the program. -/
private theorem primrec_width : Primrec fun q : ProgText × Conf => q.1.1 :=
  Primrec.fst.comp .fst

/-- The height of the program. -/
private theorem primrec_height : Primrec fun q : ProgText × Conf => q.1.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp .fst)

/-- The rows of the program. -/
private theorem primrec_rows : Primrec fun q : ProgText × Conf => q.1.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp .fst)

/-- The writes of a configuration. -/
private theorem primrec_writes : Primrec fun q : ProgText × Conf => q.2.1 :=
  Primrec.fst.comp .snd

/-- The stack of a configuration. -/
private theorem primrec_stack : Primrec fun q : ProgText × Conf => q.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp .snd)

/-- The input of a configuration. -/
private theorem primrec_input : Primrec fun q : ProgText × Conf => q.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))

/-- The position of a configuration. -/
private theorem primrec_pos : Primrec fun q : ProgText × Conf => q.2.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))

/-- The direction of a configuration. -/
private theorem primrec_dir : Primrec fun q : ProgText × Conf => q.2.2.2.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp .snd))))

/-- The string mode of a configuration. -/
private theorem primrec_mode : Primrec fun q : ProgText × Conf => q.2.2.2.2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp .snd))))

/-- The top of the stack. -/
private theorem primrec_top1 : Primrec fun q : ProgText × Conf => Stack.top q.2.2.1 :=
  primrec_top.comp primrec_stack

/-- The stack without its top. -/
private theorem primrec_drop1 : Primrec fun q : ProgText × Conf => Stack.drop q.2.2.1 :=
  primrec_drop.comp primrec_stack

/-- The stack without its top two values. -/
private theorem primrec_drop2 :
    Primrec fun q : ProgText × Conf => Stack.drop (Stack.drop q.2.2.1) :=
  primrec_drop.comp primrec_drop1

/-- The wrapped column that `p` and `g` address. -/
private theorem primrec_addrX : Primrec fun q : ProgText × Conf =>
    Grid.wrapCoord q.1.1 (Stack.top (Stack.drop q.2.2.1)) % q.1.1 :=
  Primrec.nat_mod.comp (primrec_wrapCoord.comp primrec_width
    (primrec_top.comp primrec_drop1)) primrec_width

/-- The wrapped row that `p` and `g` address. -/
private theorem primrec_addrY : Primrec fun q : ProgText × Conf =>
    Grid.wrapCoord q.1.2.1 (Stack.top q.2.2.1) % q.1.2.1 :=
  Primrec.nat_mod.comp (primrec_wrapCoord.comp primrec_height primrec_top1)
    primrec_height

/-- The cell under the pointer. -/
private theorem primrec_char : Primrec Conf.char :=
  primrec_cellOf primrec_rows primrec_writes
    (Primrec.nat_mod.comp (Primrec.fst.comp primrec_pos) primrec_width)
    (Primrec.nat_mod.comp (Primrec.snd.comp primrec_pos) primrec_height)

/-- The writes after an instruction are primitive recursive. -/
theorem primrec_nextWrites (instr : Instruction) : Primrec (nextWrites instr) := by
  by_cases h : instr = .put
  · refine (Primrec.list_cons.comp ((primrec_addrX.pair primrec_addrY).pair
      (primrec_char_ofNat.comp (primrec_toNat.comp (primrec_top.comp primrec_drop2))))
      primrec_writes).of_eq fun q => ?_
    rw [nextWrites, ite_eq_left h]
  · exact primrec_writes.of_eq fun q => by rw [nextWrites, ite_eq_right h]

/-- The stack after an instruction is primitive recursive. -/
theorem primrec_nextStack (instr : Instruction) : Primrec (nextStack instr) := by
  cases instr with
  | push n => exact Primrec.list_cons.comp (.const n) primrec_stack
  | add => exact (primrec_applyBinary primrec_int_add).comp primrec_stack
  | sub => exact (primrec_applyBinary primrec_int_sub).comp primrec_stack
  | mul => exact (primrec_applyBinary primrec_int_mul).comp primrec_stack
  | div => exact (primrec_applyBinary primrec_int_div).comp primrec_stack
  | mod => exact (primrec_applyBinary primrec_int_mod).comp primrec_stack
  | not =>
      exact Primrec.list_cons.comp (Primrec.ite (Primrec.eq.comp primrec_top1 (.const 0))
        (.const 1) (.const 0)) primrec_drop1
  | greater =>
      exact Primrec.list_cons.comp (Primrec.ite (primrecRel_int_lt.comp primrec_top1
        (primrec_top.comp primrec_drop1)) (.const 1) (.const 0)) primrec_drop2
  | chooseH | chooseV | drop | printInt | printChar => exact primrec_drop1
  | dup =>
      refine (Primrec.ite (Primrec.eq.comp primrec_stack (.const [])) (.const [0])
        (Primrec.list_cons.comp primrec_top1 primrec_stack)).of_eq fun q => ?_
      change _ = Stack.dup q.2.2.1
      cases q.2.2.1 <;> rfl
  | swap =>
      refine (Primrec.ite (Primrec.eq.comp primrec_stack (.const [])) (.const [0])
        (Primrec.list_cons.comp (primrec_top.comp primrec_drop1)
          (Primrec.list_cons.comp primrec_top1 primrec_drop2))).of_eq fun q => ?_
      change _ = Stack.swap q.2.2.1
      match q.2.2.1 with
      | [] | [_] | _ :: _ :: _ => rfl
  | put => exact primrec_drop.comp primrec_drop2
  | get =>
      exact Primrec.list_cons.comp (primrec_ofNat.comp (primrec_char_toNat.comp
        (primrec_cellOf primrec_rows primrec_writes primrec_addrX primrec_addrY))) primrec_drop2
  | inputInt =>
      exact Primrec.list_cons.comp (Primrec.snd.comp (primrec_parseInt.comp primrec_input))
        primrec_stack
  | inputChar =>
      exact Primrec.list_cons.comp (primrec_ofNat.comp (Primrec.option_getD.comp
        (Primrec.option_map (Primrec.list_head?.comp primrec_input)
          (primrec_char_toNat.comp .snd).to₂) (.const 0))) primrec_stack
  | right | left | up | down | random | stringMode | trampoline | halt | nop =>
      exact primrec_stack

/-- The input after an instruction is primitive recursive. -/
theorem primrec_nextInput (instr : Instruction) : Primrec (nextInput instr) := by
  cases instr with
  | inputInt => exact Primrec.fst.comp (primrec_parseInt.comp primrec_input)
  | inputChar => exact Primrec.list_tail.comp primrec_input
  | _ => exact primrec_input

/-- The direction after an instruction is primitive recursive. -/
theorem primrec_nextDir (instr : Instruction) : Primrec (nextDir instr) := by
  cases instr with
  | right | left | up | down => exact .const _
  | chooseH | chooseV =>
      exact Primrec.ite (Primrec.eq.comp primrec_top1 (.const 0)) (.const _) (.const _)
  | _ => exact primrec_dir

/-- The position after an instruction is primitive recursive. -/
theorem primrec_nextPos (instr : Instruction) : Primrec (nextPos instr) := by
  have hpos := primrec_stepPos.comp
    (primrec_dims.pair ((primrec_nextDir instr).pair primrec_pos))
  by_cases h : instr = .trampoline
  · exact (primrec_stepPos.comp (primrec_dims.pair ((primrec_nextDir instr).pair hpos))).of_eq
      fun q => by rw [nextPos, ite_eq_left h]
  · exact hpos.of_eq fun q => by rw [nextPos, ite_eq_right h]

/-- The step for a fixed instruction is primitive recursive. -/
theorem primrec_stepInstr (instr : Instruction) : Primrec (stepInstr instr) := by
  have hmode : Primrec (nextMode instr) := by
    by_cases h : instr = .stringMode
    · exact (Primrec.const true).of_eq fun q => by rw [nextMode, ite_eq_left h]
    · exact primrec_mode.of_eq fun q => by rw [nextMode, ite_eq_right h]
  exact (primrec_nextWrites instr).pair ((primrec_nextStack instr).pair
    ((primrec_nextInput instr).pair ((primrec_nextPos instr).pair
      ((primrec_nextDir instr).pair hmode))))

/-- The step for the instruction that a character decodes to is primitive
    recursive, in the character too: only finitely many characters are
    instructions. -/
theorem primrec_stepDecoded : Primrec₂ fun ch q => stepInstr (decodeChar ch) q := by
  refine primrec_char_table (D := stepInstr .nop) (fun c => primrec_stepInstr _)
    (primrec_stepInstr _) 127 fun c hc => ?_
  have hnop : decodeChar c = .nop := by
    unfold decodeChar
    split <;> first | rfl | exact absurd hc (by decide)
  rw [hnop]

/-- One step of the interpreter is primitive recursive. -/
theorem primrec_stepConf : Primrec stepConf := by
  have hquote : PrimrecPred fun q : ProgText × Conf => Conf.char q = '"' :=
    Primrec.eq.comp primrec_char (.const '"')
  refine Primrec.ite (Primrec.eq.comp primrec_mode (.const true))
    (Primrec.option_some.comp (primrec_writes.pair ((Primrec.ite hquote primrec_stack
      (Primrec.list_cons.comp (primrec_ofNat.comp (primrec_char_toNat.comp primrec_char))
        primrec_stack)).pair (primrec_input.pair ((primrec_stepPos.comp
          (primrec_dims.pair (primrec_dir.pair primrec_pos))).pair
            (primrec_dir.pair (Primrec.not.comp hquote.decide)))))))
    (Primrec.ite (Primrec.eq.comp primrec_char (.const '@')) (.const none)
      (Primrec.option_some.comp (primrec_stepDecoded.comp primrec_char .id)))

/-- Finitely many steps of the interpreter are primitive recursive. -/
theorem primrec_runConf :
    Primrec₂ fun (q : ProgText × Conf) (n : ℕ) => runConf q.1 q.2 n :=
  Primrec.nat_rec (Primrec.option_some.comp .snd)
    (Primrec.option_bind (Primrec.snd.comp .snd)
      (primrec_stepConf.comp ((Primrec.fst.comp (Primrec.fst.comp .fst)).pair .snd)).to₂).to₂

end Fields

end Completeness

end LeanFunge
