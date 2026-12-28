/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import all Init.Data.Repr
public import LeanFunge.Theory.Completeness.Encodable
public import LeanFunge.Theory.Output
public import Mathlib.Tactic.Ring

/-!
# Primitive Recursive Integers, Characters, and Parsing

The interpreter works on integers, characters, and input streams. This module
shows that the operations it performs on them are primitive recursive, which
mathlib provides for natural numbers but not for these types.

An integer is handled through its positive and negative parts, two natural
numbers whose difference it is.

## Theorems

* `primrec_ofNat`: Casting to an integer is primitive recursive.
* `primrec_negSucc`: So is `Int.negSucc`.
* `primrec_int_cases`: Definition by cases on the sign.
* `primrec_toNat`: The positive part.
* `primrec_toNat_neg`: The negative part.
* `primrec_int_natSub`: The difference of two natural numbers.
* `primrec_int_add`: Addition.
* `primrec_int_sub`: Subtraction.
* `primrec_int_mul`: Multiplication.
* `primrec_int_div`: Euclidean division.
* `primrec_int_mod`: The Euclidean remainder.
* `primrecRel_int_lt`: The order.
* `primrec_nat_table`: A function with finitely many exceptional arguments.
* `primrec_char_toNat`: The code point of a character.
* `primrec_char_ofNat`: The character of a code point.
* `primrec_char_table`: A function of a character that is constant above some
  code point.
* `primrec_skipSpaces`: Dropping leading whitespace.
* `primrec_takeDigits`: Splitting off the leading digits.
* `primrec_digitsValue`: The value of a digit run.
* `primrec_parseInt`: Reading an integer.
* `primrec_natDigits`: The decimal digits of a number.
* `primrec_toString`: The decimal text of a number.
-/

@[expose] public section

namespace LeanFunge

namespace Completeness

variable {α : Type*} {σ : Type*} [Primcodable α] [Primcodable σ]

/-! ### Integers -/

/-- Casting a natural number to an integer. -/
theorem primrec_ofNat : Primrec Int.ofNat :=
  ((Primrec.ofNat ℤ).comp (Primrec.nat_mul.comp (.const 2) .id)).of_eq fun n =>
    Denumerable.ofNat_encode (Int.ofNat n)

/-- The integer `-(n + 1)`. -/
theorem primrec_negSucc : Primrec Int.negSucc :=
  ((Primrec.ofNat ℤ).comp (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id))).of_eq
    fun n => Denumerable.ofNat_encode (Int.negSucc n)

/-- Definition by cases on the sign of an integer. -/
theorem primrec_int_cases {z : α → ℤ} {f g : α → ℕ → σ} (hz : Primrec z) (hf : Primrec₂ f)
    (hg : Primrec₂ g) :
    Primrec fun a => (Int.casesOn (z a) (f a) (g a) : σ) := by
  have hcode : Primrec fun a => Encodable.encode (z a) := Primrec.encode.comp hz
  have hhalf : Primrec fun a => Encodable.encode (z a) / 2 := Primrec.nat_div.comp hcode (.const 2)
  refine (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hcode (.const 2)) (.const 0))
    (hf.comp .id hhalf) (hg.comp .id hhalf)).of_eq fun a => ?_
  cases z a with
  | ofNat n =>
      rw [show Encodable.encode (Int.ofNat n) = 2 * n from rfl]
      rw [ite_eq_left (by omega), show 2 * n / 2 = n by omega]
      rfl
  | negSucc n =>
      rw [show Encodable.encode (Int.negSucc n) = 2 * n + 1 from rfl]
      rw [ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]
      rfl

/-- The positive part of an integer. -/
theorem primrec_toNat : Primrec Int.toNat :=
  (primrec_int_cases .id Primrec.snd.to₂ (Primrec.const 0).to₂).of_eq fun z => by
    cases z <;> rfl

/-- The negative part of an integer. -/
theorem primrec_toNat_neg : Primrec fun z : ℤ => (-z).toNat :=
  (primrec_int_cases .id (Primrec.const 0).to₂ (Primrec.succ.comp Primrec.snd).to₂).of_eq
    fun z => by
      cases z with
      | ofNat n =>
          change 0 = (-(n : ℤ)).toNat
          omega
      | negSucc n => rfl

/-- The difference of two natural numbers, as an integer. -/
theorem primrec_int_natSub : Primrec₂ fun a b : ℕ => (a : ℤ) - b :=
  (Primrec.ite (Primrec.nat_le.comp .snd .fst) (primrec_ofNat.comp Primrec.nat_sub)
    (primrec_negSucc.comp (Primrec.pred.comp (Primrec.nat_sub.comp .snd .fst)))).of_eq
    fun p => by
      beta_reduce
      split
      · rw [Int.ofNat_eq_natCast]
        omega
      · rw [Int.negSucc_eq, Nat.pred_eq_sub_one]
        omega

/-- Integer addition. -/
theorem primrec_int_add : Primrec₂ fun x y : ℤ => x + y :=
  (primrec_int_natSub.comp
    (Primrec.nat_add.comp (primrec_toNat.comp .fst) (primrec_toNat.comp .snd))
    (Primrec.nat_add.comp (primrec_toNat_neg.comp .fst) (primrec_toNat_neg.comp .snd))).of_eq
    fun p => by push_cast; omega

/-- Integer subtraction. -/
theorem primrec_int_sub : Primrec₂ fun x y : ℤ => x - y :=
  (primrec_int_natSub.comp
    (Primrec.nat_add.comp (primrec_toNat.comp .fst) (primrec_toNat_neg.comp .snd))
    (Primrec.nat_add.comp (primrec_toNat_neg.comp .fst) (primrec_toNat.comp .snd))).of_eq
    fun p => by push_cast; omega

/-- Integer multiplication. -/
theorem primrec_int_mul : Primrec₂ fun x y : ℤ => x * y := by
  have hp1 := primrec_toNat.comp (Primrec.fst (α := ℤ) (β := ℤ))
  have hp2 := primrec_toNat.comp (Primrec.snd (α := ℤ) (β := ℤ))
  have hn1 := primrec_toNat_neg.comp (Primrec.fst (α := ℤ) (β := ℤ))
  have hn2 := primrec_toNat_neg.comp (Primrec.snd (α := ℤ) (β := ℤ))
  refine (primrec_int_natSub.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hp1 hp2) (Primrec.nat_mul.comp hn1 hn2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hp1 hn2) (Primrec.nat_mul.comp hn1 hp2))).of_eq
    fun p => ?_
  have h1 : p.1 = (p.1.toNat : ℤ) - (-p.1).toNat := by omega
  have h2 : p.2 = (p.2.toNat : ℤ) - (-p.2).toNat := by omega
  conv_rhs => rw [h1, h2]
  push_cast
  ring

/-- Euclidean division of integers. -/
theorem primrec_int_div : Primrec₂ fun x y : ℤ => x / y := by
  -- division by a natural number, by the sign of the dividend
  have hnat : Primrec₂ fun (x : ℤ) (m : ℕ) => x / (m : ℤ) := by
    refine (primrec_int_cases Primrec.fst
      (primrec_ofNat.comp (Primrec.nat_div.comp .snd (Primrec.snd.comp .fst))).to₂
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp .fst) (.const 0)) (.const 0)
        (primrec_negSucc.comp (Primrec.nat_div.comp .snd (Primrec.snd.comp .fst)))).to₂).of_eq
      fun p => ?_
    obtain ⟨x, m⟩ := p
    cases x with
    | ofNat n => rfl
    | negSucc n =>
        cases m with
        | zero => exact (Int.ediv_zero _).symm
        | succ m => rfl
  refine (primrec_int_cases (f := fun p n => p.1 / (n : ℤ))
    (g := fun p n => 0 - p.1 / ((n + 1 : ℕ) : ℤ)) Primrec.snd
    (hnat.comp (Primrec.fst.comp .fst) .snd).to₂
    (primrec_int_sub.comp (.const 0)
      (hnat.comp (Primrec.fst.comp .fst) (Primrec.succ.comp .snd))).to₂).of_eq fun p => ?_
  obtain ⟨x, y⟩ := p
  cases y with
  | ofNat n => rfl
  | negSucc n =>
      change 0 - x / ((n + 1 : ℕ) : ℤ) = x / Int.negSucc n
      rw [Int.negSucc_eq, Int.ediv_neg, Int.zero_sub, Nat.cast_succ]

/-- The Euclidean remainder of integers. -/
theorem primrec_int_mod : Primrec₂ fun x y : ℤ => x % y :=
  (primrec_int_sub.comp .fst (primrec_int_mul.comp .snd primrec_int_div)).of_eq fun p =>
    (Int.emod_def p.1 p.2).symm

/-- The order on integers. -/
theorem primrecRel_int_lt : PrimrecRel fun x y : ℤ => x < y :=
  (Primrec.nat_lt.comp (.const 0)
    (primrec_toNat.comp (primrec_int_sub.comp .snd .fst))).of_eq fun p => by omega

/-! ### Finite tables -/

/-- A function of a number and a parameter is primitive recursive if it is so
    for each number, and stops depending on the number from some point on. -/
theorem primrec_nat_table {F : ℕ → α → σ} {D : α → σ} (hF : ∀ n, Primrec (F n))
    (hD : Primrec D) (N : ℕ) (hN : ∀ n, N ≤ n → F n = D) : Primrec₂ F := by
  induction N generalizing F with
  | zero => exact (hD.comp Primrec.snd).of_eq fun p => by rw [hN p.1 (Nat.zero_le _)]
  | succ N ih =>
      have hrest : Primrec₂ fun n => if n = N then D else F n := by
        refine ih (fun n => ?_) fun n hn => ?_
        · split
          · exact hD
          · exact hF n
        · split
          · rfl
          · exact hN n (by omega)
      refine (Primrec.ite (Primrec.eq.comp Primrec.fst (.const N)) ((hF N).comp Primrec.snd)
        hrest).of_eq fun p => ?_
      split
      · rename_i h
        rw [h]
      · rename_i h
        beta_reduce
        rw [ite_eq_right h]

/-! ### Characters -/

/-- The code point of a character. -/
theorem primrec_char_toNat : Primrec Char.toNat :=
  Primrec.encode.of_eq fun _ => rfl

/-- The character of a code point, or `'\0'` if there is none. -/
theorem primrec_char_ofNat : Primrec Char.ofNat := by
  classical
  refine Primrec.encode_iff.mp
    ((Primrec.ite primrec_isValidChar .id (.const 0)).of_eq fun n => ?_)
  change _ = (Char.ofNat n).toNat
  by_cases h : n.isValidChar
  · rw [ite_eq_left h, Char.ofNat, dite_eq_left h]
    rfl
  · rw [ite_eq_right h, Char.ofNat, dite_eq_right h]
    rfl

/-- A function of a character and a parameter is primitive recursive if it is so
    for each character, and does not depend on the character from some code point
    on. -/
theorem primrec_char_table {F : Char → α → σ} {D : α → σ} (hF : ∀ c, Primrec (F c))
    (hD : Primrec D) (N : ℕ) (hN : ∀ c : Char, N ≤ c.toNat → F c = D) : Primrec₂ F := by
  have h : Primrec₂ fun n : ℕ => if N ≤ n then D else F (Char.ofNat n) := by
    refine primrec_nat_table (fun n => ?_) hD N fun n hn => ite_eq_left hn
    split
    · exact hD
    · exact hF _
  refine (h.comp (primrec_char_toNat.comp Primrec.fst) Primrec.snd).of_eq fun p => ?_
  split
  · rename_i hle
    rw [hN _ hle]
  · rw [Char.ofNat_toNat]

/-! ### Input and output -/

/-- Dropping leading whitespace. -/
theorem primrec_skipSpaces : Primrec skipSpaces := by
  have hspace : Primrec Char.isWhitespace :=
    ((primrec_char_table (F := fun c (_ : Unit) => c.isWhitespace) (D := fun _ => false)
      (fun c => .const _) (.const _) 33 fun c hc => by
        funext _
        simp only [Char.isWhitespace, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
          (rintro rfl; exact absurd hc (by decide))).comp .id (.const ())).of_eq fun _ => rfl
  refine (Primrec.list_rec (f := id) (g := fun _ => []) (h := fun _ p =>
    bif p.1.isWhitespace then p.2.2 else p.1 :: p.2.1) .id (.const [])
    (Primrec.cond (hspace.comp (Primrec.fst.comp .snd))
      (Primrec.snd.comp (Primrec.snd.comp .snd))
      (Primrec.list_cons.comp (Primrec.fst.comp .snd)
        (Primrec.fst.comp (Primrec.snd.comp .snd)))).to₂).of_eq fun l => ?_
  induction l with
  | nil => rfl
  | cons c l ih =>
      rw [skipSpaces]
      simp only [id_eq] at ih ⊢
      cases c.isWhitespace with
      | true => exact ih
      | false => rfl

/-- Splitting off the leading digits. -/
theorem primrec_takeDigits : Primrec takeDigits := by
  have hcode : Primrec fun p : List Char × Char × List Char × List Char × List Char =>
      p.2.1.toNat := primrec_char_toNat.comp (Primrec.fst.comp .snd)
  have hrest : Primrec fun p : List Char × Char × List Char × List Char × List Char =>
      p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp .snd)
  refine (Primrec.list_rec (f := id) (g := fun _ => ([], [])) (h := fun _ p =>
    if 48 ≤ p.1.toNat ∧ p.1.toNat ≤ 57 then (p.1 :: p.2.2.1, p.2.2.2) else ([], p.1 :: p.2.1))
    .id (.const _)
    (Primrec.ite (PrimrecPred.and (Primrec.nat_le.comp (.const 48) hcode)
        (Primrec.nat_le.comp hcode (.const 57)))
      (Primrec.pair (Primrec.list_cons.comp (Primrec.fst.comp .snd) (Primrec.fst.comp hrest))
        (Primrec.snd.comp hrest))
      (Primrec.pair (.const []) (Primrec.list_cons.comp (Primrec.fst.comp .snd)
        (Primrec.fst.comp (Primrec.snd.comp .snd))))).to₂).of_eq fun l => ?_
  induction l with
  | nil => rfl
  | cons c l ih =>
      rw [takeDigits, ← ih]
      rfl

/-- The value of a digit run. -/
theorem primrec_digitsValue : Primrec digitsValue := by
  have hdigit : Primrec digitValue :=
    Primrec.ite (PrimrecPred.and (Primrec.nat_le.comp (.const 48) primrec_char_toNat)
        (Primrec.nat_le.comp primrec_char_toNat (.const 57)))
      (Primrec.nat_sub.comp primrec_char_toNat (.const 48)) (.const 0)
  exact Primrec.list_foldl .id (.const 0)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp .snd) (.const 10))
      (hdigit.comp (Primrec.snd.comp .snd))).to₂

/-- Reading an integer from the input. -/
theorem primrec_parseInt : Primrec parseInt := by
  have hneg : Primrec fun n : ℕ => -Int.ofNat n :=
    (primrec_int_sub.comp (.const 0) primrec_ofNat).of_eq fun n => Int.zero_sub _
  have hval : Primrec fun p : List Char × List Char => (p.2, Int.ofNat (digitsValue p.1)) :=
    Primrec.pair .snd (primrec_ofNat.comp (primrec_digitsValue.comp .fst))
  -- the part after the whitespace
  have hbody : Primrec fun l : List Char =>
      if l.head? = some '-' then
        if (takeDigits l.tail).1 = [] then (l, (0 : ℤ))
        else ((takeDigits l.tail).2, -Int.ofNat (digitsValue (takeDigits l.tail).1))
      else ((takeDigits l).2, Int.ofNat (digitsValue (takeDigits l).1)) := by
    have htail := primrec_takeDigits.comp Primrec.list_tail
    exact Primrec.ite (Primrec.eq.comp Primrec.list_head? (.const _))
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp htail) (.const []))
        (Primrec.pair .id (.const 0))
        (Primrec.pair (Primrec.snd.comp htail)
          (hneg.comp (primrec_digitsValue.comp (Primrec.fst.comp htail)))))
      (hval.comp primrec_takeDigits)
  refine (hbody.comp primrec_skipSpaces).of_eq fun l => ?_
  unfold parseInt
  cases skipSpaces l with
  | nil => rfl
  | cons c rest =>
      by_cases hc : c = '-'
      · subst hc
        rfl
      · rw [ite_eq_right (by simpa only [List.head?_cons, Option.some.injEq] using hc)]
        dsimp only
        split
        · rename_i heq
          exact absurd (List.cons.inj heq).1 hc
        · rfl

/-- The decimal digits of a number. -/
theorem primrec_natDigits : Primrec natDigits := by
  have hlen : Primrec fun p : Unit × List (List ℕ) => p.2.length := Primrec.list_length.comp .snd
  have h : Primrec₂ fun (_ : Unit) (n : ℕ) => natDigits n := by
    refine Primrec.nat_strong_rec _ (g := fun _ l => if l.length < 10 then some [l.length]
      else l[l.length / 10]?.map fun ds => ds ++ [l.length % 10])
      (Primrec.ite (Primrec.nat_lt.comp hlen (.const 10))
        (Primrec.option_some.comp (Primrec.list_cons.comp hlen (.const [])))
        (Primrec.option_map
          (Primrec.list_getElem?.comp .snd (Primrec.nat_div.comp hlen (.const 10)))
          (Primrec.list_append.comp .snd (Primrec.list_cons.comp
            (Primrec.nat_mod.comp (hlen.comp .fst) (.const 10)) (.const []))).to₂)).to₂
      fun _ n => ?_
    rw [List.length_map, List.length_range]
    conv_rhs => rw [natDigits]
    split
    · rfl
    · rw [List.getElem?_map, List.getElem?_range (by omega)]
      rfl
  exact h.comp (.const ()) .id

/-- The decimal text of a number. -/
theorem primrec_toString : Primrec fun n : ℕ => (toString n).toList := by
  have hchar : Primrec digitChar :=
    primrec_char_ofNat.comp (Primrec.nat_add.comp .id (.const 48))
  refine (Primrec.list_map primrec_natDigits (hchar.comp .snd).to₂).of_eq fun n => ?_
  rw [← toDigits_natDigits n]
  exact String.toList_ofList.symm

end Completeness

end LeanFunge
