/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Enclosure
public import Enclosure.BinarySplit.Taylor

/-!
# The cosine Taylor sum as a single fraction with literal coefficients

`cos_poly_sum` rewrites the degree-18 partial sum of `cos (u/v)` as `(P - N) / (v^18 · 18!)`, with
`P` and `N` the even- and odd-indexed terms, each a sum of five products of a literal coefficient
`18!/(2i)!` with `u^{2i} v^{18-2i}`.

Unlike the binary-split form, which carries the split's own denominators and a `binarySplit`
certificate chain, this is a fixed polynomial in `u` and `v` with numeral coefficients.
-/

@[expose] public section

namespace BSN

open Enclosure Finset

/-- The degree-18 Taylor partial sum of `cos (u/v)` as one fraction over `v^18 · 18!`, term `i`
becoming `(-1)^i · (18!/(2i)!) · u^{2i} v^{18-2i}`. -/
theorem cos_poly_sum (u v : ℕ) (hv : v ≠ 0) :
    ∑ i ∈ range 10, (-1 : ℚ) ^ i * ((u : ℚ) / v) ^ (2 * i) / (2 * i).factorial
      = ((6402373705728000 * (v : ℚ) ^ 18
            + 266765571072000 * (u : ℚ) ^ 4 * (v : ℚ) ^ 14
            + 158789030400 * (u : ℚ) ^ 8 * (v : ℚ) ^ 10
            + 13366080 * (u : ℚ) ^ 12 * (v : ℚ) ^ 6
            + 306 * (u : ℚ) ^ 16 * (v : ℚ) ^ 2)
          - (3201186852864000 * (u : ℚ) ^ 2 * (v : ℚ) ^ 16
            + 8892185702400 * (u : ℚ) ^ 6 * (v : ℚ) ^ 12
            + 1764322560 * (u : ℚ) ^ 10 * (v : ℚ) ^ 8
            + 73440 * (u : ℚ) ^ 14 * (v : ℚ) ^ 4
            + (u : ℚ) ^ 18))
        / ((v : ℚ) ^ 18 * 6402373705728000) := by
  have hvq : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv
  simp only [sum_range_succ, sum_range_zero, zero_add]
  norm_num [Nat.factorial]
  field_simp
  ring

/-- The eight numeral conditions of `cos_poly_bound` as a single `Bool`, with the two polynomial
sums bound once by `let`. -/
@[kernel_reduce] def cosPolyOk (u v Q D cn : ℕ) : Bool :=
  let N : ℕ := 3201186852864000 * (u ^ 2 * v ^ 16) + 8892185702400 * (u ^ 6 * v ^ 12)
    + 1764322560 * (u ^ 10 * v ^ 8) + 73440 * (u ^ 14 * v ^ 4) + u ^ 18
  let P : ℕ := 6402373705728000 * v ^ 18 + 266765571072000 * (u ^ 4 * v ^ 14)
    + 158789030400 * (u ^ 8 * v ^ 10) + 13366080 * (u ^ 12 * v ^ 6) + 306 * (u ^ 16 * v ^ 2)
  1 ≤ v && 1 ≤ D && u < 21 * v && 2 * u ^ 2 ≤ 441 * v ^ 2 &&
    2 * u ^ 20 * (2 * D) ≤ v ^ 20 * 2432902008176640000 &&
    cn * (v ^ 18 * 6402373705728000) + N * Q ≤ P * Q &&
    P * Q < (cn + 1) * (v ^ 18 * 6402373705728000) + N * Q &&
    2 * D ≤ Q

/-- `cos (u/v)` to `1/D`, from the degree-18 Taylor polynomial with literal coefficients, for a
nonnegative centre. The conditions are plain `Nat` comparisons: `hu`/`hu2` bound the argument for
the remainder estimate, `htail` bounds the remainder by `1/(2D)` through `20!`, and `hr1`/`hr2`
make `cn/Q` the floor of the polynomial value. -/
theorem cos_poly_bound (u v Q D cn : ℕ)
    (hv : 1 ≤ v) (hD : 1 ≤ D) (hu : u < 21 * v) (hu2 : 2 * u ^ 2 ≤ 441 * v ^ 2)
    (htail : 2 * u ^ 20 * (2 * D) ≤ v ^ 20 * 2432902008176640000)
    (hr1 : cn * (v ^ 18 * 6402373705728000)
        + (3201186852864000 * (u ^ 2 * v ^ 16) + 8892185702400 * (u ^ 6 * v ^ 12)
          + 1764322560 * (u ^ 10 * v ^ 8) + 73440 * (u ^ 14 * v ^ 4) + u ^ 18) * Q
      ≤ (6402373705728000 * v ^ 18 + 266765571072000 * (u ^ 4 * v ^ 14)
          + 158789030400 * (u ^ 8 * v ^ 10) + 13366080 * (u ^ 12 * v ^ 6)
          + 306 * (u ^ 16 * v ^ 2)) * Q)
    (hr2 : (6402373705728000 * v ^ 18 + 266765571072000 * (u ^ 4 * v ^ 14)
          + 158789030400 * (u ^ 8 * v ^ 10) + 13366080 * (u ^ 12 * v ^ 6)
          + 306 * (u ^ 16 * v ^ 2)) * Q
      < (cn + 1) * (v ^ 18 * 6402373705728000)
        + (3201186852864000 * (u ^ 2 * v ^ 16) + 8892185702400 * (u ^ 6 * v ^ 12)
          + 1764322560 * (u ^ 10 * v ^ 8) + 73440 * (u ^ 14 * v ^ 4) + u ^ 18) * Q)
    (hQ : 2 * D ≤ Q) :
    Real.IsNear (Real.cos ((u : ℝ) / v)) false cn Q 1 D := by
  have hvN : 0 < v := hv
  have hDN : 0 < D := hD
  have hvne : v ≠ 0 := hvN.ne'
  have hvr : (0 : ℝ) < v := by exact_mod_cast hvN
  have hDr : (0 : ℝ) < D := by exact_mod_cast hDN
  have hQ0 : 0 < Q := by lia
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  -- the polynomial value, as the two sums the statement's conditions use
  set P : ℕ := 6402373705728000 * v ^ 18 + 266765571072000 * (u ^ 4 * v ^ 14)
    + 158789030400 * (u ^ 8 * v ^ 10) + 13366080 * (u ^ 12 * v ^ 6) + 306 * (u ^ 16 * v ^ 2)
    with hP
  set N : ℕ := 3201186852864000 * (u ^ 2 * v ^ 16) + 8892185702400 * (u ^ 6 * v ^ 12)
    + 1764322560 * (u ^ 10 * v ^ 8) + 73440 * (u ^ 14 * v ^ 4) + u ^ 18 with hN
  set Den : ℕ := v ^ 18 * 6402373705728000 with hDen
  have hDenr : (0 : ℝ) < Den := by rw [hDen]; positivity
  -- the value is the degree-18 partial sum, by `cos_poly_sum`
  have hvalR : ((P : ℝ) / Den - (N : ℝ) / Den)
      = ∑ i ∈ range 10, (-1 : ℝ) ^ i * ((u : ℝ) / v) ^ (2 * i) / (2 * i).factorial := by
    have hq := congrArg (fun r : ℚ ↦ (r : ℝ)) (cos_poly_sum u v hvne)
    push_cast at hq
    rw [hP, hN, hDen]
    push_cast
    rw [div_sub_div_same] at *
    convert hq.symm using 2
    ring
  have hxnn : (0 : ℝ) ≤ (u : ℝ) / v := by positivity
  have hxlt : (u : ℝ) / v < 2 * ((10 : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hvr]; push_cast; exact_mod_cast hu
  have hcos := cos_sub_sum_le ((u : ℝ) / v) 10 hxnn hxlt
  rw [← hvalR] at hcos
  have hcos' : |Real.cos ((u : ℝ) / v) - ((P : ℝ) / Den - (N : ℝ) / Den)| ≤ 1 / (2 * D) := by
    refine hcos.trans ?_
    have hA2 : ((u : ℝ) / v) ^ (2 * 10) / (2 * 10).factorial * 2 ≤ 1 / (2 * D) := by
      rw [div_pow, div_div, div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have e : (u : ℝ) ^ (2 * 10) * 2 * (2 * D) = 2 * (u : ℝ) ^ 20 * (2 * D) := by
        ring
      rw [e]
      have htR : 2 * (u : ℝ) ^ 20 * (2 * D) ≤ (v : ℝ) ^ 20 * 2432902008176640000 := by
        exact_mod_cast htail
      refine htR.trans (le_of_eq ?_)
      norm_num [Nat.factorial]
    refine le_trans ?_ hA2
    gcongr
    exact geo_factor_le _ _ (by positivity) (by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      push_cast
      exact_mod_cast hu2)
  have hr1' : (cn : ℝ) * Den + (N : ℝ) * Q ≤ (P : ℝ) * Q := by exact_mod_cast hr1
  have hr2' : (P : ℝ) * Q < ((cn : ℝ) + 1) * Den + (N : ℝ) * Q := by exact_mod_cast hr2
  rw [Real.IsNear, Nat.cast_one, sfrac_false_div]
  exact grid_round _ ((P : ℝ) - N) Den cn Q D (by rwa [div_sub_div_same] at hcos') (by linarith)
    (by linarith) hDenr hDr hQr hQ

/-- `cos_poly_bound` from the packed condition `cosPolyOk`, checked by one reflection proof. -/
@[kernel_reduce] theorem cos_poly_bound_packed (u v Q D cn : ℕ) (h : cosPolyOk u v Q D cn = true) :
    Real.IsNear (Real.cos ((u : ℝ) / v)) false cn Q 1 D := by
  simp only [cosPolyOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact cos_poly_bound u v Q D cn h.1.1.1.1.1.1.1 h.1.1.1.1.1.1.2 h.1.1.1.1.1.2 h.1.1.1.1.2
    h.1.1.1.2 h.1.1.2 h.1.2 h.2

/-! ### Thirteen terms

`cos_poly_bound`'s tail condition `htail` holds for every argument below `π/2` only while the grid
`v = 2D` is at most 2⁴⁷. With three more terms it holds up to `2⁷⁰`. The main-sum loop
(`Zeta.Certificate.MainSumLoop`) uses this polynomial for the terms the ten-term one cannot take. -/

/-- The thirteen-term Taylor partial sum of `cos (u/v)` as one fraction over `v^24 · 24!`. -/
theorem cos_poly13_sum (u v : ℕ) (hv : v ≠ 0) :
    ∑ i ∈ range 13, (-1 : ℚ) ^ i * ((u : ℚ) / v) ^ (2 * i) / (2 * i).factorial
      = ((620448401733239439360000 * (v : ℚ) ^ 24
            + 25852016738884976640000 * (u : ℚ) ^ 4 * (v : ℚ) ^ 20
            + 15388105201717248000 * (u : ℚ) ^ 8 * (v : ℚ) ^ 16
            + 1295295050649600 * (u : ℚ) ^ 12 * (v : ℚ) ^ 12
            + 29654190720 * (u : ℚ) ^ 16 * (v : ℚ) ^ 8
            + 255024 * (u : ℚ) ^ 20 * (v : ℚ) ^ 4
            + (u : ℚ) ^ 24)
          - (310224200866619719680000 * (u : ℚ) ^ 2 * (v : ℚ) ^ 22
            + 861733891296165888000 * (u : ℚ) ^ 6 * (v : ℚ) ^ 18
            + 170978946685747200 * (u : ℚ) ^ 10 * (v : ℚ) ^ 14
            + 7117005772800 * (u : ℚ) ^ 14 * (v : ℚ) ^ 10
            + 96909120 * (u : ℚ) ^ 18 * (v : ℚ) ^ 6
            + 552 * (u : ℚ) ^ 22 * (v : ℚ) ^ 2))
        / ((v : ℚ) ^ 24 * 620448401733239439360000) := by
  have hvq : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv
  simp only [sum_range_succ, sum_range_zero, zero_add]
  norm_num [Nat.factorial]
  field_simp
  ring

/-- `cos (u/v)` to `1/D` from the thirteen-term Taylor polynomial: `cos_poly_bound` with three more
terms, `27` as the argument radius and `26!` in the tail. -/
theorem cos_poly13_bound (u v Q D cn : ℕ)
    (hv : 1 ≤ v) (hD : 1 ≤ D) (hu : u < 27 * v) (hu2 : 2 * u ^ 2 ≤ 729 * v ^ 2)
    (htail : 2 * u ^ 26 * (2 * D) ≤ v ^ 26 * 403291461126605635584000000)
    (hr1 : cn * (v ^ 24 * 620448401733239439360000)
        + (310224200866619719680000 * (u ^ 2 * v ^ 22) + 861733891296165888000 * (u ^ 6 * v ^ 18)
          + 170978946685747200 * (u ^ 10 * v ^ 14) + 7117005772800 * (u ^ 14 * v ^ 10)
          + 96909120 * (u ^ 18 * v ^ 6) + 552 * (u ^ 22 * v ^ 2)) * Q
      ≤ (620448401733239439360000 * v ^ 24 + 25852016738884976640000 * (u ^ 4 * v ^ 20)
          + 15388105201717248000 * (u ^ 8 * v ^ 16) + 1295295050649600 * (u ^ 12 * v ^ 12)
          + 29654190720 * (u ^ 16 * v ^ 8) + 255024 * (u ^ 20 * v ^ 4) + u ^ 24) * Q)
    (hr2 : (620448401733239439360000 * v ^ 24 + 25852016738884976640000 * (u ^ 4 * v ^ 20)
          + 15388105201717248000 * (u ^ 8 * v ^ 16) + 1295295050649600 * (u ^ 12 * v ^ 12)
          + 29654190720 * (u ^ 16 * v ^ 8) + 255024 * (u ^ 20 * v ^ 4) + u ^ 24) * Q
      < (cn + 1) * (v ^ 24 * 620448401733239439360000)
        + (310224200866619719680000 * (u ^ 2 * v ^ 22) + 861733891296165888000 * (u ^ 6 * v ^ 18)
          + 170978946685747200 * (u ^ 10 * v ^ 14) + 7117005772800 * (u ^ 14 * v ^ 10)
          + 96909120 * (u ^ 18 * v ^ 6) + 552 * (u ^ 22 * v ^ 2)) * Q)
    (hQ : 2 * D ≤ Q) :
    Real.IsNear (Real.cos ((u : ℝ) / v)) false cn Q 1 D := by
  have hvN : 0 < v := hv
  have hDN : 0 < D := hD
  have hvne : v ≠ 0 := hvN.ne'
  have hvr : (0 : ℝ) < v := by exact_mod_cast hvN
  have hDr : (0 : ℝ) < D := by exact_mod_cast hDN
  have hQ0 : 0 < Q := by lia
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  set P : ℕ := 620448401733239439360000 * v ^ 24 + 25852016738884976640000 * (u ^ 4 * v ^ 20)
    + 15388105201717248000 * (u ^ 8 * v ^ 16) + 1295295050649600 * (u ^ 12 * v ^ 12)
    + 29654190720 * (u ^ 16 * v ^ 8) + 255024 * (u ^ 20 * v ^ 4) + u ^ 24
    with hP
  set N : ℕ := 310224200866619719680000 * (u ^ 2 * v ^ 22)
    + 861733891296165888000 * (u ^ 6 * v ^ 18)
    + 170978946685747200 * (u ^ 10 * v ^ 14) + 7117005772800 * (u ^ 14 * v ^ 10)
    + 96909120 * (u ^ 18 * v ^ 6) + 552 * (u ^ 22 * v ^ 2)
    with hN
  set Den : ℕ := v ^ 24 * 620448401733239439360000 with hDen
  have hDenr : (0 : ℝ) < Den := by rw [hDen]; positivity
  have hvalR : ((P : ℝ) / Den - (N : ℝ) / Den)
      = ∑ i ∈ range 13, (-1 : ℝ) ^ i * ((u : ℝ) / v) ^ (2 * i) / (2 * i).factorial := by
    have hq := congrArg (fun r : ℚ ↦ (r : ℝ)) (cos_poly13_sum u v hvne)
    push_cast at hq
    rw [hP, hN, hDen]
    push_cast
    rw [div_sub_div_same] at *
    convert hq.symm using 2
    ring
  have hxnn : (0 : ℝ) ≤ (u : ℝ) / v := by positivity
  have hxlt : (u : ℝ) / v < 2 * ((13 : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hvr]; push_cast; exact_mod_cast hu
  have hb := cos_sub_sum_le ((u : ℝ) / v) 13 hxnn hxlt
  rw [← hvalR] at hb
  have hb' : |Real.cos ((u : ℝ) / v) - ((P : ℝ) / Den - (N : ℝ) / Den)| ≤ 1 / (2 * D) := by
    refine hb.trans ?_
    have hA2 : ((u : ℝ) / v) ^ (2 * 13) / (2 * 13).factorial * 2 ≤ 1 / (2 * D) := by
      rw [div_pow, div_div, div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have e : (u : ℝ) ^ (2 * 13) * 2 * (2 * D) = 2 * (u : ℝ) ^ 26 * (2 * D) := by
        ring
      rw [e]
      have htR : 2 * (u : ℝ) ^ 26 * (2 * D) ≤ (v : ℝ) ^ 26 * 403291461126605635584000000 := by
        exact_mod_cast htail
      refine htR.trans (le_of_eq ?_)
      norm_num [Nat.factorial]
    refine le_trans ?_ hA2
    gcongr
    exact geo_factor_le _ _ (by positivity) (by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      push_cast
      exact_mod_cast hu2)
  have hr1' : (cn : ℝ) * Den + (N : ℝ) * Q ≤ (P : ℝ) * Q := by exact_mod_cast hr1
  have hr2' : (P : ℝ) * Q < ((cn : ℝ) + 1) * Den + (N : ℝ) * Q := by exact_mod_cast hr2
  rw [Real.IsNear, Nat.cast_one, sfrac_false_div]
  exact grid_round _ ((P : ℝ) - N) Den cn Q D (by rwa [div_sub_div_same] at hb') (by linarith)
    (by linarith) hDenr hDr hQr hQ

end BSN
