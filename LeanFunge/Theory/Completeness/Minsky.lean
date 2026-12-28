/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanFunge.Theory.Completeness.Encodable
import LeanFunge.Theory.Completeness.LoopCompile
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import Mathlib.Data.Nat.Prime.Nth

/-!
# Two-Counter Machines Are Universal

Minsky's theorem, in the form the undecidability result needs: every
recursively enumerable predicate reduces to the halting of two-counter machines
started with both counters at zero. In particular that halting is undecidable.

A partial recursive function `f` is defined at `n` exactly when some `k` makes a
certain primitive recursive `e k n` zero: "`f` has not finished on `n` within
`k` rounds". A loop program computes `e`, and one outer loop tries `k = 0, 1, …`.
The machine is the same for every `n`, apart from a loader at the end that puts
`n` into its register, so the map from `n` to the machine is primitive
recursive whatever the compiler does.

## Main definitions

* `searchStore`: The registers at the start of round `k`.
* `searchBody`: One round of the search, after the first.
* `searchProgram`: The whole search, as a loop program.
* `searchMachine`: The search as a two-counter machine, with its loader.

## Theorems

* `exists_search`: Being defined is the existence of a zero.
* `halts_iff`: A state halts if and only if one it leads to does.
* `not_halts_of_reachesPos`: A run that keeps going never halts.
* `eval_searchBody`: What one round does.
* `primrec_pow`: Raising a fixed number to a power is primitive recursive.
* `primrec_searchMachine`: Building the machine is primitive recursive.
* `searchMachine_placed`: The parts of the machine sit where they should.
* `encodeStore_searchStore`: The encoded registers for round `0`.
* `searchCode_halts_iff`: The search halts exactly when there is a zero.
* `searchMachine_load`: The loader sets up the registers.
* `exists_searchProgram`: Every partial recursive function has a search.
* `exists_twoCounter`: A two-counter machine halts exactly where a given partial
  recursive function is defined.
* `exists_fixed_twoCounter`: The same with one machine and the input in a counter.
* `twoCounter_halting_hard`: Every recursively enumerable predicate reduces to
  two-counter halting.
* `twoCounter_undecidable`: Two-counter halting is undecidable.
-/

namespace LeanFunge

namespace Completeness

open CMInstr Function

/-- A partial recursive function is defined at `n` exactly when some `k` makes a
    primitive recursive function of `k` and `n` zero. -/
theorem exists_search {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ e : List.Vector ℕ 2 → ℕ, Nat.Primrec' e ∧
      ∀ n, (f n).Dom ↔ ∃ k, e (k ::ᵥ n ::ᵥ List.Vector.nil) = 0 := by
  obtain ⟨c, rfl⟩ := Nat.Partrec.Code.exists_code.mp hf
  refine ⟨fun v => bif (Nat.Partrec.Code.evaln (v.get 0) c (v.get 1)).isSome then 0 else 1,
    Nat.Primrec'.of_prim ?_, fun n => ?_⟩
  · have hget (i : Fin 2) : Primrec fun v : List.Vector ℕ 2 => v.get i :=
      Primrec.vector_get.comp .id (.const i)
    exact Primrec.cond (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((hget 0).pair (.const c)).pair (hget 1)))) (.const 0) (.const 1)
  · rw [Part.dom_iff_mem]
    have hzero (k : ℕ) : (bif (Nat.Partrec.Code.evaln k c n).isSome then 0 else 1) = 0 ↔
        ∃ x, x ∈ Nat.Partrec.Code.evaln k c n := by
      cases Nat.Partrec.Code.evaln k c n with
      | none => exact ⟨fun h => absurd h Nat.one_ne_zero, fun ⟨_, h⟩ => by cases h⟩
      | some x => exact ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hx
      exact ⟨k, (hzero k).mpr ⟨x, hk⟩⟩
    · rintro ⟨k, hk⟩
      obtain ⟨x, hx⟩ := (hzero k).mp hk
      exact ⟨x, Nat.Partrec.Code.evaln_complete.mpr ⟨k, hx⟩⟩

/-! ### Halting along a run -/

/-- A state halts if and only if one that it leads to does. -/
theorem CMInstr.Reaches.halts_iff {prog : CMProgram} {a b : CMState} (h : Reaches prog a b) :
    CMInstr.halts prog a ↔ CMInstr.halts prog b := by
  obtain ⟨n, hn⟩ := h
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hrun := run_halts_mono prog a (m := n) hm
    rwa [Nat.add_comm, run_add, hn, Option.bind_some] at hrun
  · rintro ⟨m, hm⟩
    exact ⟨n + m, by rw [run_add, hn, Option.bind_some, hm]⟩

/-- A run that passes through an endless sequence of states never halts. -/
theorem not_halts_of_reachesPos {prog : CMProgram} (A : ℕ → CMState)
    (h : ∀ k, ReachesPos prog (A k) (A (k + 1))) : ¬ CMInstr.halts prog (A 0) := by
  have hrun : ∀ N k, CMInstr.run prog N (A k) ≠ none := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
        intro k hk
        obtain ⟨n, hn⟩ := h k
        by_cases hle : N ≤ n + 1
        · have hnone := run_halts_mono prog (A k) (m := n + 1 - N) hk
          rw [show N + (n + 1 - N) = n + 1 by omega, hn] at hnone
          cases hnone
        · rw [show N = n + 1 + (N - (n + 1)) by omega, run_add, hn, Option.bind_some] at hk
          exact ih _ (by omega) _ hk
  exact fun ⟨N, hN⟩ => hrun N 0 hN

/-! ### The search -/

/-- The registers at the start of round `k`: the round in register `0` and the
    input in register `1`. -/
def searchStore (k n : ℕ) : Store := update (update (fun _ => 0) 1 n) 0 k

/-- One round of the search, after the first: clear the last answer, move on to
    the next `k`, and compute the new answer. -/
def searchBody (p : LoopProg) : LoopProg := .seq (.clear 2) (.seq (.inc 0) p)

/-- The whole search: compute the answer, and repeat until it is zero. -/
def searchProgram (p : LoopProg) : LoopProg := .seq p (.loop 2 (searchBody p))

/-- The search as a two-counter machine. It starts by jumping to a loader at the
    end, which puts the encoded input into the first counter. -/
noncomputable def searchMachine (p : LoopProg) (n : ℕ) : CMProgram :=
  (.jump (loopSize (searchProgram p) + 2) :: (loopCode (searchProgram p) 1 ++ [.halt])) ++
    (List.replicate (regPrime 1 ^ n) (.inc 0) ++ [.jump 1])

/-- What one round does to the registers, with the last answer already lowered
    to `m` by the loop. -/
theorem eval_searchBody {p : LoopProg} {e : ℕ → ℕ → ℕ}
    (hp : ∀ k n, LoopProg.Eval p (searchStore k n) (update (searchStore k n) 2 (e k n)))
    (k n v m : ℕ) :
    LoopProg.Eval (searchBody p) (update (update (searchStore k n) 2 v) 2 m)
      (update (searchStore (k + 1) n) 2 (e (k + 1) n)) := by
  have hstart : update (update (update (update (searchStore k n) 2 v) 2 m) 2 0) 0
      (update (update (update (searchStore k n) 2 v) 2 m) 2 0 0 + 1) = searchStore (k + 1) n := by
    funext j
    simp only [searchStore, update_apply]
    grind
  exact .seq (eval_clear _ _) (.seq ((LoopProg.Eval.inc _ _).cast hstart) (hp _ _))

/-- Raising a fixed number to a power is primitive recursive. -/
theorem primrec_pow (b : ℕ) : Primrec fun n : ℕ => b ^ n :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp .snd (.const b)).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg (· * b) ih).trans (Nat.pow_succ ..).symm

/-- Building the machine from the input is primitive recursive. -/
theorem primrec_searchMachine (p : LoopProg) : Primrec (searchMachine p) := by
  have hrep : Primrec fun n : ℕ => List.replicate (regPrime 1 ^ n) (CMInstr.inc 0) :=
    (Primrec.list_map (Primrec.list_range.comp (primrec_pow _))
      (Primrec.const (CMInstr.inc 0)).to₂).of_eq
      fun n => by rw [List.map_const', List.length_range]
  exact Primrec.list_append.comp (.const _) (Primrec.list_append.comp hrep (.const _))

/-- The parts of the machine sit where they should. -/
theorem searchMachine_placed (p : LoopProg) (n : ℕ) :
    instrAt (searchMachine p n) 0 = .jump (loopSize (searchProgram p) + 2) ∧
    Placed (searchMachine p n) 1 (loopCode (searchProgram p) 1) ∧
    instrAt (searchMachine p n) (1 + loopSize (searchProgram p)) = .halt ∧
    Placed (searchMachine p n) (loopSize (searchProgram p) + 2)
      (List.replicate (regPrime 1 ^ n) (.inc 0)) ∧
    instrAt (searchMachine p n) (loopSize (searchProgram p) + 2 + regPrime 1 ^ n) = .jump 1 := by
  have h := placed_self [] (searchMachine p n) []
  rw [List.append_nil] at h
  obtain ⟨hmain, hload⟩ := placed_append.mp h
  obtain ⟨hcode, hhalt⟩ := placed_append.mp hmain.2
  rw [loopCode_length] at hhalt
  rw [List.length_cons, List.length_append, loopCode_length, List.length_singleton,
    List.length_nil, Nat.zero_add] at hload
  obtain ⟨hincs, hjump⟩ := placed_append.mp hload
  rw [List.length_replicate] at hjump
  exact ⟨hmain.1, hcode, hhalt.1, hincs, hjump.1⟩

/-- The encoded registers for round `0` are a power of the prime of register `1`. -/
theorem encodeStore_searchStore (n : ℕ) {R : ℕ} (hR : 2 ≤ R) :
    encodeStore R (searchStore 0 n) = regPrime 1 ^ n := by
  have hstore : searchStore 0 n = update (fun _ => 0) 1 n := by
    funext j
    simp only [searchStore, update_apply]
    grind
  rw [hstore, encodeStore_update (by omega)]
  exact (congrArg _ (Finset.prod_eq_one fun i _ => Nat.pow_zero _)).trans (Nat.mul_one _)

/-- The search code, followed by a `halt`, halts exactly when the search
    succeeds. It may sit anywhere in a program. -/
theorem searchCode_halts_iff {p : LoopProg} {e : ℕ → ℕ → ℕ}
    (hp : ∀ k n, LoopProg.Eval p (searchStore k n) (update (searchStore k n) 2 (e k n)))
    {prog : CMProgram} {b : ℕ} (hcode : Placed prog b (loopCode (searchProgram p) b))
    (hhalt : instrAt prog (b + loopSize (searchProgram p)) = .halt) (n : ℕ) :
    CMInstr.halts prog (cm b (regPrime 1 ^ n) 0) ↔ ∃ k, e k n = 0 := by
  let R := (searchProgram p).bound
  let T : ℕ → Store := fun k => update (searchStore k n) 2 (e k n)
  let A : ℕ → CMState := fun k => cm (b + loopSize p) (encodeStore R (T k)) 0
  obtain ⟨hfirst, hloop⟩ := placed_append.mp hcode
  rw [loopCode_length] at hloop
  have hboundp : p.bound ≤ R := le_max_left _ _
  have hboundl : (LoopProg.loop 2 (searchBody p)).bound ≤ R := le_max_right _ _
  have h2 : 2 < R := (le_max_left _ _).trans hboundl
  have hboundb : (searchBody p).bound ≤ R := (le_max_right _ _).trans hboundl
  have hbegin : Reaches prog (cm b (encodeStore R (searchStore 0 n)) 0) (A 0) :=
    reaches_loopCode (hp 0 n) hboundp b hfirst
  rw [encodeStore_searchStore n h2.le] at hbegin
  have hround : ∀ k, e k n ≠ 0 → ReachesPos prog (A k) (A (k + 1)) := by
    intro k hk
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk
    exact reaches_loop_head h2 hloop ((update_self ..).trans hm) fun c hc =>
      reaches_loopCode (eval_searchBody hp k n (e k n) m) hboundb c hc
  rw [hbegin.halts_iff]
  constructor
  · intro h
    by_contra hnone
    exact not_halts_of_reachesPos A (fun k => hround k fun h0 => hnone ⟨k, h0⟩) h
  · intro hex
    classical
    have hreach : ∀ k ≤ Nat.find hex, Reaches prog (A 0) (A k) := by
      intro k
      induction k with
      | zero => exact fun _ => .refl _ _
      | succ k ih =>
          exact fun hk => (ih (by omega)).trans
            (hround k (Nat.find_min hex (by omega))).reaches
    have hexit := reaches_loop_exit (R := R) (s := T (Nat.find hex)) h2 hloop
      ((update_self ..).trans (Nat.find_spec hex))
    rw [((hreach _ le_rfl).trans hexit).halts_iff]
    refine ⟨1, step_halt _ _ ?_⟩
    rw [Nat.add_assoc]
    exact hhalt

/-- The loader sets up the registers for round `0`. -/
theorem searchMachine_load (p : LoopProg) (n : ℕ) :
    Reaches (searchMachine p n) (startCM 0 0) (cm 1 (regPrime 1 ^ n) 0) := by
  obtain ⟨hstart, -, -, hincs, hjump⟩ := searchMachine_placed p n
  have hrun := (reaches_incs (regPrime 1 ^ n) (x := 0) (y := 0)).1 hincs
  rw [Nat.zero_add] at hrun
  exact .head (step_jump _ _ _ hstart) (hrun.trans ⟨1, step_jump _ _ _ hjump⟩)

/-- Every partial recursive function has a loop program whose search succeeds
    exactly where the function is defined. -/
theorem exists_searchProgram {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ (p : LoopProg) (e : ℕ → ℕ → ℕ),
      (∀ k n, LoopProg.Eval p (searchStore k n) (update (searchStore k n) 2 (e k n))) ∧
      ∀ n, (f n).Dom ↔ ∃ k, e k n = 0 := by
  obtain ⟨e, he, hdom⟩ := exists_search hf
  obtain ⟨p, hp⟩ := computes_of_primrec' he (fun i => i) 2 (fun i => i.isLt)
  refine ⟨p, fun k n => e (k ::ᵥ n ::ᵥ List.Vector.nil), fun k n => ?_, hdom⟩
  exact hp (searchStore k n) fun j hj => by
    simp only [searchStore, update_apply]
    grind

/-- For every partial recursive function there is a primitive recursive map from
    inputs to two-counter machines that halt exactly where it is defined. -/
theorem exists_twoCounter {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ g : ℕ → CMProgram, Primrec g ∧
      ∀ n, CMInstr.halts (g n) (startCM 0 0) ↔ (f n).Dom := by
  obtain ⟨p, e, hp, hdom⟩ := exists_searchProgram hf
  refine ⟨searchMachine p, primrec_searchMachine p, fun n => ?_⟩
  obtain ⟨-, hcode, hhalt, -, -⟩ := searchMachine_placed p n
  rw [hdom n, (searchMachine_load p n).halts_iff]
  exact searchCode_halts_iff hp hcode hhalt n

/-- For every partial recursive function there is a single two-counter machine
    that takes the input as a power of three in its first counter, and halts
    exactly where the function is defined. -/
theorem exists_fixed_twoCounter {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ prog : CMProgram, ∀ n, CMInstr.halts prog (startCM (3 ^ n) 0) ↔ (f n).Dom := by
  obtain ⟨p, e, hp, hdom⟩ := exists_searchProgram hf
  refine ⟨loopCode (searchProgram p) 0 ++ [.halt], fun n => ?_⟩
  have h := placed_self [] (loopCode (searchProgram p) 0 ++ [.halt]) []
  rw [List.append_nil] at h
  obtain ⟨hcode, hhalt⟩ := placed_append.mp h
  rw [loopCode_length] at hhalt
  rw [hdom n, ← Nat.nth_prime_one_eq_three]
  exact searchCode_halts_iff hp hcode hhalt.1 n

/-! ### Consequences -/

/-- **Minsky's theorem**: every recursively enumerable predicate reduces to the
    halting of two-counter machines started with both counters at zero. -/
theorem twoCounter_halting_hard {α : Type*} [Primcodable α] {P : α → Prop} (hP : REPred P) :
    P ≤₀ fun prog : CMProgram => CMInstr.halts prog (startCM 0 0) := by
  obtain ⟨g, hg, hhalts⟩ := exists_twoCounter hP
  refine ⟨fun a => g (Encodable.encode a), hg.to_comp.comp Computable.encode, fun a => ?_⟩
  beta_reduce
  rw [hhalts, Encodable.encodek]
  exact ⟨fun h => ⟨trivial, h, trivial⟩, fun ⟨_, h, _⟩ => h⟩

/-- Two-counter halting is undecidable, even from zero counters. -/
theorem twoCounter_undecidable :
    ¬ ComputablePred fun prog : CMProgram => CMInstr.halts prog (startCM 0 0) := fun h =>
  ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible
    (twoCounter_halting_hard (ComputablePred.halting_problem_re 0)) h)

end Completeness

end LeanFunge
