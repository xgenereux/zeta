/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Module
public import KernelReduce

/-!
# The signed rational `sfrac`

The signed rational `sfrac neg cn cd = ±cn/cd` (a ratio of naturals with the sign a separate
`Bool`), its recasting lemmas `<surface form> = sfrac neg num den` (the vocabulary of the rational
recogniser) and its positivity and comparison lemmas.

Depends only on Mathlib and `KernelReduce`. It is the base of the `Enclosure` namespace: the
interval-arithmetic layer (`Enclosure.*`) and the binary-split engine
(`Enclosure.BinarySplit.Basic`) build on it.
-/
@[expose] public section


namespace Enclosure

/-! ### The signed rational `sfrac` -/

/-- The real value of a sign-flagged natural fraction: `−cn/cd` when `neg`, else `cn/cd`. -/
noncomputable def sfrac (neg : Bool) (cn cd : ℕ) : ℝ := (if neg then -1 else 1) * ((cn : ℝ) / cd)

/-- Flipping the sign flag negates the signed fraction. -/
theorem sfrac_not (neg : Bool) (cn cd : ℕ) : sfrac (!neg) cn cd = - sfrac neg cn cd := by
  cases neg <;> simp [sfrac]

/-- A `false`-signed fraction is the bare quotient `↑cn/↑cd`. -/
theorem sfrac_false_div (cn cd : ℕ) : sfrac false cn cd = (cn : ℝ) / cd := by simp [sfrac]

/-- A `true`-signed fraction is the quotient `(-↑cn)/↑cd`. -/
theorem sfrac_true_div (cn cd : ℕ) : sfrac true cn cd = (-(cn : ℝ)) / cd := by simp [sfrac, neg_div]

/-- Decimal literal `OfScientific m true e` (`= m·10⁻ᵉ`) as the fraction `↑m/↑v` with `v = 10^e`. -/
theorem ofScientific_dyadic_arg (m e v : ℕ) (hv : 10 ^ e = v) :
    (OfScientific.ofScientific m true e : ℝ) = (m : ℝ) / (v : ℝ) := by
  subst hv
  rw [NNRatCast.ofScientific_eq_ite]
  simp

/-! ### Recasting lemmas (each proves `<surface> = sfrac neg num den`) -/

/-- An integer atom `↑n` as a signed fraction; it also matches numerals `≥ 2`, whose `OfNat` literal
is defeq to `↑n`. -/
@[kernel_reduce] theorem sfrac_natCast (n : ℕ) : (n : ℝ) = sfrac false n 1 := by simp [sfrac]

/-- The literal `0`, in the goal's `OfNat` form. -/
@[kernel_reduce] theorem sfrac_zero_eq : (0 : ℝ) = sfrac false 0 1 := by simp [sfrac]

/-- The literal `1`, in the goal's `OfNat` form. -/
@[kernel_reduce] theorem sfrac_one_eq : (1 : ℝ) = sfrac false 1 1 := by simp [sfrac]

/-- Negation flips the sign flag. -/
theorem sfrac_neg_eq (x : ℝ) (neg : Bool) (num den : ℕ) (h : x = sfrac neg num den) :
    -x = sfrac (!neg) num den := by rw [h, sfrac_not]

/-- A quotient of two signed integers `±an / ±bn` is the signed fraction with `xor`-ed sign. -/
@[kernel_reduce] theorem sfrac_div_eq (na nb : ℝ) (an bn : ℕ) (aneg bneg : Bool)
    (hn : na = sfrac aneg an 1) (hd : nb = sfrac bneg bn 1) :
    na / nb = sfrac (aneg != bneg) an bn := by
  rw [hn, hd]
  cases aneg <;> cases bneg <;> simp [sfrac] <;> ring

/-- A decimal literal `OfScientific m true e` (`= m·10⁻ᵉ`, `v = 10^e`) as `sfrac false m v`. -/
@[kernel_reduce] theorem sfrac_ofScientific_eq (m e v : ℕ) (hv : 10 ^ e = v) :
    (OfScientific.ofScientific m true e : ℝ) = sfrac false m v := by
  rw [ofScientific_dyadic_arg m e v hv]; simp [sfrac]

/-- `0 < n` (in `ℕ`) from a `Nat.ble 1 n` side condition (stated with `ble`, the unfolding of
`Nat.blt 0 n`, to save the kernel one unfold). -/
theorem pos_of_ble {n : ℕ} (h : Nat.ble 1 n = true) : 0 < n :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_of_ble_eq_true h)

/-- Strict comparison of two nonnegative rational-literal reals through their `sfrac` forms, by one
cross-multiplied comparison. -/
theorem dec_lt_dec {a b : ℝ} (an av bn bv : ℕ)
    (ha : a = sfrac false an av) (hb : b = sfrac false bn bv)
    (hav : 1 ≤ av) (hbv : 1 ≤ bv)
    (h : an * bv < bn * av) : a < b := by
  subst ha hb
  rw [sfrac_false_div, sfrac_false_div,
    div_lt_div_iff₀ (Nat.cast_pos.mpr hav) (Nat.cast_pos.mpr hbv)]
  exact_mod_cast h

/-- The `≤` twin of `dec_lt_dec`: one cross-multiplied comparison. -/
@[kernel_reduce] theorem dec_le_dec {a b : ℝ} (an av bn bv : ℕ)
    (ha : a = sfrac false an av) (hb : b = sfrac false bn bv)
    (hav : 1 ≤ av) (hbv : 1 ≤ bv)
    (h : an * bv ≤ bn * av) : a ≤ b := by
  subst ha hb
  rw [sfrac_false_div, sfrac_false_div,
    div_le_div_iff₀ (Nat.cast_pos.mpr hav) (Nat.cast_pos.mpr hbv)]
  exact_mod_cast h

/-- A real equal to a `false`-signed `sfrac` literal is nonnegative. -/
theorem dec_nonneg {a : ℝ} (an av : ℕ) (ha : a = sfrac false an av) : 0 ≤ a := by
  subst ha
  rw [sfrac_false_div]
  exact div_nonneg (Nat.cast_nonneg an) (Nat.cast_nonneg av)

/-- The real cast of a positive dyadic `ℚ` value `↑p/↑Q` (the `mkNatDyadic` shape) as
`sfrac false p Q`. -/
theorem sfrac_ratCast_natDiv (p Q : ℕ) : (((p : ℚ) / (Q : ℚ) : ℚ) : ℝ) = sfrac false p Q := by
  rw [sfrac_false_div]; push_cast; ring

/-- The real cast of a signed dyadic `ℚ` value `(↑mp − ↑mn)/↑Q` (the `mkSignedDyadic` shape) when
`mp ≥ mn`: sign `false`, magnitude `mp − mn`. -/
@[kernel_reduce] theorem sfrac_ratCast_intSub_nonneg (mp mn Q : ℕ) (hge : mn ≤ mp) :
    (((((mp : ℤ) - (mn : ℤ) : ℤ) : ℚ) / (Q : ℚ) : ℚ) : ℝ) = sfrac false (mp - mn) Q := by
  rw [sfrac_false_div]; push_cast [Nat.cast_sub hge]; ring

/-- The real cast of a signed dyadic `ℚ` value `(↑mp − ↑mn)/↑Q` when `mp ≤ mn`: sign `true`,
magnitude `mn − mp`. -/
@[kernel_reduce] theorem sfrac_ratCast_intSub_neg (mp mn Q : ℕ) (hle : mp ≤ mn) :
    (((((mp : ℤ) - (mn : ℤ) : ℤ) : ℚ) / (Q : ℚ) : ℚ) : ℝ) = sfrac true (mn - mp) Q := by
  rw [sfrac_true_div]; push_cast [Nat.cast_sub hle]; ring

/-- The real cast of a negated `ℚ` value flips the sign flag of its recognised `sfrac` form. -/
theorem sfrac_ratCast_neg (q : ℚ) (neg : Bool) (num den : ℕ)
    (h : ((q : ℚ) : ℝ) = sfrac neg num den) : ((-q : ℚ) : ℝ) = sfrac (!neg) num den := by
  rw [sfrac_not, ← h]; push_cast; ring

/-- Natural power of a recognised rational: `x ^ n = sfrac neg' (u^n) (v^n)` with sign
`neg' = neg && n odd`, with no side condition on `u`, `v` or `n`. -/
@[kernel_reduce] theorem sfrac_pow_eq (x : ℝ) (neg neg' : Bool) (u v n un vn : ℕ)
    (hx : x = sfrac neg u v)
    (hs : !(neg' ^^ (neg && n % 2 == 1)))
    (hun : un = u ^ n) (hvn : vn = v ^ n) :
    x ^ n = sfrac neg' un vn := by
  subst hun hvn hx
  have hdiv : ((u : ℝ) / v) ^ n = ((u ^ n : ℕ) : ℝ) / ((v ^ n : ℕ) : ℝ) := by
    push_cast
    rw [div_pow]
  cases neg with
  | false =>
    obtain rfl : neg' = false := by simpa using hs
    rw [sfrac_false_div, sfrac_false_div, hdiv]
  | true =>
    cases neg' with
    | true =>
      have hodd : Odd n := by
        have h1 : n % 2 = 1 := by simpa using hs
        exact Nat.odd_iff.2 h1
      rw [sfrac_true_div, sfrac_true_div, neg_div, neg_div, hodd.neg_pow, hdiv]
    | false =>
      have heven : Even n := by
        have h2 : n % 2 ≠ 1 := by simpa using hs
        exact Nat.even_iff.2 (by omega)
      rw [sfrac_true_div, sfrac_false_div, neg_div, heven.neg_pow, hdiv]

end Enclosure
