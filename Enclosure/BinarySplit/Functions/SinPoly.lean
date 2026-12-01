/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Enclosure
public import Enclosure.BinarySplit.Taylor

/-!
# The sine Taylor sum as a single fraction with literal coefficients

The sine counterpart of `CosPoly`: `sin_poly_sum` rewrites the ten-term partial sum of `sin (u/v)`
as `(P - N) / (v^19 · 19!)`, and `sin_poly_bound` turns that into an enclosure from plain `Nat`
conditions.
-/

@[expose] public section

namespace BSN

open Enclosure Finset

/-- The ten-term Taylor partial sum of `sin (u/v)` as one fraction over `v^19 · 19!`, term `k`
becoming `(-1)^k · (19!/(2k+1)!) · u^{2k+1} v^{18-2k}`. -/
theorem sin_poly_sum (u v : ℕ) (hv : v ≠ 0) :
    ∑ k ∈ range 10, (-1 : ℚ) ^ k * ((u : ℚ) / v) ^ (2 * k + 1) / (2 * k + 1).factorial
      = ((121645100408832000 * (u : ℚ) * (v : ℚ) ^ 18
            + 1013709170073600 * (u : ℚ) ^ 5 * (v : ℚ) ^ 14
            + 335221286400 * (u : ℚ) ^ 9 * (v : ℚ) ^ 10
            + 19535040 * (u : ℚ) ^ 13 * (v : ℚ) ^ 6
            + 342 * (u : ℚ) ^ 17 * (v : ℚ) ^ 2)
          - (20274183401472000 * (u : ℚ) ^ 3 * (v : ℚ) ^ 16
            + 24135932620800 * (u : ℚ) ^ 7 * (v : ℚ) ^ 12
            + 3047466240 * (u : ℚ) ^ 11 * (v : ℚ) ^ 8
            + 93024 * (u : ℚ) ^ 15 * (v : ℚ) ^ 4
            + (u : ℚ) ^ 19))
        / ((v : ℚ) ^ 19 * 121645100408832000) := by
  have hvq : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv
  simp only [sum_range_succ, sum_range_zero, zero_add]
  norm_num [Nat.factorial]
  field_simp
  ring

/-- The eight numeral conditions of `sin_poly_bound` as a single `Bool`, with the two polynomial
sums bound by `let`; the `sin` twin of `cosPolyOk`. -/
@[kernel_reduce] def sinPolyOk (u v Q D cn : ℕ) : Bool :=
  let N : ℕ := 20274183401472000 * (u ^ 3 * v ^ 16) + 24135932620800 * (u ^ 7 * v ^ 12)
    + 3047466240 * (u ^ 11 * v ^ 8) + 93024 * (u ^ 15 * v ^ 4) + u ^ 19
  let P : ℕ := 121645100408832000 * (u * v ^ 18) + 1013709170073600 * (u ^ 5 * v ^ 14)
    + 335221286400 * (u ^ 9 * v ^ 10) + 19535040 * (u ^ 13 * v ^ 6) + 342 * (u ^ 17 * v ^ 2)
  1 ≤ v && 1 ≤ D && u < 22 * v && 2 * u ^ 2 ≤ 484 * v ^ 2 &&
    2 * u ^ 21 * (2 * D) ≤ v ^ 21 * 51090942171709440000 &&
    cn * (v ^ 19 * 121645100408832000) + N * Q ≤ P * Q &&
    P * Q < (cn + 1) * (v ^ 19 * 121645100408832000) + N * Q &&
    2 * D ≤ Q

/-- `sin (u/v)` to `1/D`, from the ten-term Taylor polynomial with literal coefficients. The
conditions mirror `cos_poly_bound`, with `22` as the argument radius and `21!` in the tail. -/
theorem sin_poly_bound (u v Q D cn : ℕ)
    (hv : 1 ≤ v) (hD : 1 ≤ D) (hu : u < 22 * v) (hu2 : 2 * u ^ 2 ≤ 484 * v ^ 2)
    (htail : 2 * u ^ 21 * (2 * D) ≤ v ^ 21 * 51090942171709440000)
    (hr1 : cn * (v ^ 19 * 121645100408832000)
        + (20274183401472000 * (u ^ 3 * v ^ 16) + 24135932620800 * (u ^ 7 * v ^ 12)
          + 3047466240 * (u ^ 11 * v ^ 8) + 93024 * (u ^ 15 * v ^ 4) + u ^ 19) * Q
      ≤ (121645100408832000 * (u * v ^ 18) + 1013709170073600 * (u ^ 5 * v ^ 14)
          + 335221286400 * (u ^ 9 * v ^ 10) + 19535040 * (u ^ 13 * v ^ 6)
          + 342 * (u ^ 17 * v ^ 2)) * Q)
    (hr2 : (121645100408832000 * (u * v ^ 18) + 1013709170073600 * (u ^ 5 * v ^ 14)
          + 335221286400 * (u ^ 9 * v ^ 10) + 19535040 * (u ^ 13 * v ^ 6)
          + 342 * (u ^ 17 * v ^ 2)) * Q
      < (cn + 1) * (v ^ 19 * 121645100408832000)
        + (20274183401472000 * (u ^ 3 * v ^ 16) + 24135932620800 * (u ^ 7 * v ^ 12)
          + 3047466240 * (u ^ 11 * v ^ 8) + 93024 * (u ^ 15 * v ^ 4) + u ^ 19) * Q)
    (hQ : 2 * D ≤ Q) :
    Real.IsNear (Real.sin ((u : ℝ) / v)) false cn Q 1 D := by
  have hvN : 0 < v := hv
  have hDN : 0 < D := hD
  have hvne : v ≠ 0 := hvN.ne'
  have hvr : (0 : ℝ) < v := by exact_mod_cast hvN
  have hDr : (0 : ℝ) < D := by exact_mod_cast hDN
  have hQ0 : 0 < Q := by lia
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  set P : ℕ := 121645100408832000 * (u * v ^ 18) + 1013709170073600 * (u ^ 5 * v ^ 14)
    + 335221286400 * (u ^ 9 * v ^ 10) + 19535040 * (u ^ 13 * v ^ 6) + 342 * (u ^ 17 * v ^ 2)
    with hP
  set N : ℕ := 20274183401472000 * (u ^ 3 * v ^ 16) + 24135932620800 * (u ^ 7 * v ^ 12)
    + 3047466240 * (u ^ 11 * v ^ 8) + 93024 * (u ^ 15 * v ^ 4) + u ^ 19 with hN
  set Den : ℕ := v ^ 19 * 121645100408832000 with hDen
  have hDenr : (0 : ℝ) < Den := by rw [hDen]; positivity
  have hvalR : ((P : ℝ) / Den - (N : ℝ) / Den)
      = ∑ k ∈ range 10, (-1 : ℝ) ^ k * ((u : ℝ) / v) ^ (2 * k + 1) / (2 * k + 1).factorial := by
    have hq := congrArg (fun r : ℚ ↦ (r : ℝ)) (sin_poly_sum u v hvne)
    push_cast at hq
    rw [hP, hN, hDen]
    push_cast
    rw [div_sub_div_same] at *
    convert hq.symm using 2
    ring
  have hxnn : (0 : ℝ) ≤ (u : ℝ) / v := by positivity
  have hxlt : (u : ℝ) / v < 2 * ((10 : ℕ) : ℝ) + 2 := by
    rw [div_lt_iff₀ hvr]; push_cast; exact_mod_cast hu
  have hsin := sin_sub_sum_le ((u : ℝ) / v) 10 hxnn hxlt
  rw [← hvalR] at hsin
  have hsin' : |Real.sin ((u : ℝ) / v) - ((P : ℝ) / Den - (N : ℝ) / Den)| ≤ 1 / (2 * D) := by
    refine hsin.trans ?_
    have hA2 : ((u : ℝ) / v) ^ (2 * 10 + 1) / (2 * 10 + 1).factorial * 2 ≤ 1 / (2 * D) := by
      rw [div_pow, div_div, div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have e : (u : ℝ) ^ (2 * 10 + 1) * 2 * (2 * D) = 2 * (u : ℝ) ^ 21 * (2 * D) := by ring
      rw [e]
      have htR : 2 * (u : ℝ) ^ 21 * (2 * D) ≤ (v : ℝ) ^ 21 * 51090942171709440000 := by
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
  exact grid_round _ ((P : ℝ) - N) Den cn Q D (by rwa [div_sub_div_same] at hsin') (by linarith)
    (by linarith) hDenr hDr hQr hQ

/-- `sin_poly_bound` behind the packed condition `sinPolyOk`, so the emitted certificate carries
one reflection proof for all eight conditions. -/
@[kernel_reduce] theorem sin_poly_bound_packed (u v Q D cn : ℕ) (h : sinPolyOk u v Q D cn = true) :
    Real.IsNear (Real.sin ((u : ℝ) / v)) false cn Q 1 D := by
  simp only [sinPolyOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact sin_poly_bound u v Q D cn h.1.1.1.1.1.1.1 h.1.1.1.1.1.1.2 h.1.1.1.1.1.2 h.1.1.1.1.2
    h.1.1.1.2 h.1.1.2 h.1.2 h.2

/-! ### Thirteen terms

`sin_poly_bound`'s tail condition `htail` holds for every argument below `π/2` only while the grid
`v = 2D` is at most 2⁵⁰. With three more terms it holds up to `2⁷⁴`. The main-sum loop
(`Zeta.Certificate.MainSumLoop`) uses this polynomial for the terms the ten-term one cannot take. -/

/-- The thirteen-term Taylor partial sum of `sin (u/v)` as one fraction over `v^25 · 25!`. -/
theorem sin_poly13_sum (u v : ℕ) (hv : v ≠ 0) :
    ∑ k ∈ range 13, (-1 : ℚ) ^ k * ((u : ℚ) / v) ^ (2 * k + 1) / (2 * k + 1).factorial
      = ((15511210043330985984000000 * (u : ℚ) * (v : ℚ) ^ 24
            + 129260083694424883200000 * (u : ℚ) ^ 5 * (v : ℚ) ^ 20
            + 42744736671436800000 * (u : ℚ) ^ 9 * (v : ℚ) ^ 16
            + 2490952020480000 * (u : ℚ) ^ 13 * (v : ℚ) ^ 12
            + 43609104000 * (u : ℚ) ^ 17 * (v : ℚ) ^ 8
            + 303600 * (u : ℚ) ^ 21 * (v : ℚ) ^ 4
            + (u : ℚ) ^ 25)
          - (2585201673888497664000000 * (u : ℚ) ^ 3 * (v : ℚ) ^ 22
            + 3077621040343449600000 * (u : ℚ) ^ 7 * (v : ℚ) ^ 18
            + 388588515194880000 * (u : ℚ) ^ 11 * (v : ℚ) ^ 14
            + 11861676288000 * (u : ℚ) ^ 15 * (v : ℚ) ^ 10
            + 127512000 * (u : ℚ) ^ 19 * (v : ℚ) ^ 6
            + 600 * (u : ℚ) ^ 23 * (v : ℚ) ^ 2))
        / ((v : ℚ) ^ 25 * 15511210043330985984000000) := by
  have hvq : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv
  simp only [sum_range_succ, sum_range_zero, zero_add]
  norm_num [Nat.factorial]
  field_simp
  ring

/-- `sin (u/v)` to `1/D` from the thirteen-term Taylor polynomial: `sin_poly_bound` with three more
terms, `28` as the argument radius and `27!` in the tail. -/
theorem sin_poly13_bound (u v Q D cn : ℕ)
    (hv : 1 ≤ v) (hD : 1 ≤ D) (hu : u < 28 * v) (hu2 : 2 * u ^ 2 ≤ 784 * v ^ 2)
    (htail : 2 * u ^ 27 * (2 * D) ≤ v ^ 27 * 10888869450418352160768000000)
    (hr1 : cn * (v ^ 25 * 15511210043330985984000000)
        + (2585201673888497664000000 * (u ^ 3 * v ^ 22) + 3077621040343449600000 * (u ^ 7 * v ^ 18)
          + 388588515194880000 * (u ^ 11 * v ^ 14) + 11861676288000 * (u ^ 15 * v ^ 10)
          + 127512000 * (u ^ 19 * v ^ 6) + 600 * (u ^ 23 * v ^ 2)) * Q
      ≤ (15511210043330985984000000 * (u * v ^ 24) + 129260083694424883200000 * (u ^ 5 * v ^ 20)
          + 42744736671436800000 * (u ^ 9 * v ^ 16) + 2490952020480000 * (u ^ 13 * v ^ 12)
          + 43609104000 * (u ^ 17 * v ^ 8) + 303600 * (u ^ 21 * v ^ 4) + u ^ 25) * Q)
    (hr2 : (15511210043330985984000000 * (u * v ^ 24) + 129260083694424883200000 * (u ^ 5 * v ^ 20)
          + 42744736671436800000 * (u ^ 9 * v ^ 16) + 2490952020480000 * (u ^ 13 * v ^ 12)
          + 43609104000 * (u ^ 17 * v ^ 8) + 303600 * (u ^ 21 * v ^ 4) + u ^ 25) * Q
      < (cn + 1) * (v ^ 25 * 15511210043330985984000000)
        + (2585201673888497664000000 * (u ^ 3 * v ^ 22) + 3077621040343449600000 * (u ^ 7 * v ^ 18)
          + 388588515194880000 * (u ^ 11 * v ^ 14) + 11861676288000 * (u ^ 15 * v ^ 10)
          + 127512000 * (u ^ 19 * v ^ 6) + 600 * (u ^ 23 * v ^ 2)) * Q)
    (hQ : 2 * D ≤ Q) :
    Real.IsNear (Real.sin ((u : ℝ) / v)) false cn Q 1 D := by
  have hvN : 0 < v := hv
  have hDN : 0 < D := hD
  have hvne : v ≠ 0 := hvN.ne'
  have hvr : (0 : ℝ) < v := by exact_mod_cast hvN
  have hDr : (0 : ℝ) < D := by exact_mod_cast hDN
  have hQ0 : 0 < Q := by lia
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  set P : ℕ := 15511210043330985984000000 * (u * v ^ 24)
    + 129260083694424883200000 * (u ^ 5 * v ^ 20)
    + 42744736671436800000 * (u ^ 9 * v ^ 16) + 2490952020480000 * (u ^ 13 * v ^ 12)
    + 43609104000 * (u ^ 17 * v ^ 8) + 303600 * (u ^ 21 * v ^ 4) + u ^ 25
    with hP
  set N : ℕ := 2585201673888497664000000 * (u ^ 3 * v ^ 22)
    + 3077621040343449600000 * (u ^ 7 * v ^ 18)
    + 388588515194880000 * (u ^ 11 * v ^ 14) + 11861676288000 * (u ^ 15 * v ^ 10)
    + 127512000 * (u ^ 19 * v ^ 6) + 600 * (u ^ 23 * v ^ 2)
    with hN
  set Den : ℕ := v ^ 25 * 15511210043330985984000000 with hDen
  have hDenr : (0 : ℝ) < Den := by rw [hDen]; positivity
  have hvalR : ((P : ℝ) / Den - (N : ℝ) / Den)
      = ∑ k ∈ range 13, (-1 : ℝ) ^ k * ((u : ℝ) / v) ^ (2 * k + 1) / (2 * k + 1).factorial := by
    have hq := congrArg (fun r : ℚ ↦ (r : ℝ)) (sin_poly13_sum u v hvne)
    push_cast at hq
    rw [hP, hN, hDen]
    push_cast
    rw [div_sub_div_same] at *
    convert hq.symm using 2
    ring
  have hxnn : (0 : ℝ) ≤ (u : ℝ) / v := by positivity
  have hxlt : (u : ℝ) / v < 2 * ((13 : ℕ) : ℝ) + 2 := by
    rw [div_lt_iff₀ hvr]; push_cast; exact_mod_cast hu
  have hb := sin_sub_sum_le ((u : ℝ) / v) 13 hxnn hxlt
  rw [← hvalR] at hb
  have hb' : |Real.sin ((u : ℝ) / v) - ((P : ℝ) / Den - (N : ℝ) / Den)| ≤ 1 / (2 * D) := by
    refine hb.trans ?_
    have hA2 : ((u : ℝ) / v) ^ (2 * 13 + 1) / (2 * 13 + 1).factorial * 2 ≤ 1 / (2 * D) := by
      rw [div_pow, div_div, div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have e : (u : ℝ) ^ (2 * 13 + 1) * 2 * (2 * D) = 2 * (u : ℝ) ^ 27 * (2 * D) := by
        ring
      rw [e]
      have htR : 2 * (u : ℝ) ^ 27 * (2 * D) ≤ (v : ℝ) ^ 27 * 10888869450418352160768000000 := by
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
