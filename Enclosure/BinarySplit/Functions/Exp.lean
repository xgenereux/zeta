/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Enclosure.BinarySplit.Basic
public import Enclosure
public import Enclosure.BinarySplit.Taylor

/-!
# `exp` on the ℕ binary-split engine

`exp(u/v) = ∑_i (u/v)^i/i!` is a positive series, computed as a single ℕ binary split
(`p = u`, `q = v·(j+1)`). Negatives go through `exp(-x) = 1/exp(x)`; large
arguments through the halving identity `exp(u) = (exp(u/2ᵏ))^(2ᵏ)`.
-/
@[expose] public section


namespace BSN
open Enclosure

open Finset

/-- `exp(u/v)`: `p = u`, `q = v·(j+1)`. -/
def expNatP (u : ℕ) : ℕ → ℕ := fun _ => u
@[kernel_reduce] def expNatQ (v : ℕ) : ℕ → ℕ := fun j => v * (j + 1)

/-- Reciprocal enclosure for `exp (-x)` (`x ≥ 0`) via `exp(-x) = 1/exp(x)`: from a positive inner
enclosure `hpos` of `exp x`, re-round the reciprocal to the dyadic `p'/Q'`. -/
theorem exp_neg_recip_bound (Q D0 Q' D p p' : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hp : 1 ≤ p) (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q')
    (hD : 1 ≤ D) (hD0 : 1 ≤ D0) (hQp : Q ≤ p)
    (hr1 : p' * p ≤ Q' * Q) (hr2 : Q' * Q < (p' + 1) * p)
    (hcomb : D * (Q' + D0) ≤ D0 * Q')
    (hpos : Real.IsNear (Real.exp x) false p Q 1 D0) :
    Real.IsNear (Real.exp (-x)) false p' Q' 1 D := by
  rw [Real.IsNear, sfrac_false_div, Nat.cast_one] at hpos ⊢
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hQR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hQ'R : (0 : ℝ) < Q' := Nat.cast_pos.mpr hQ'
  have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hD0R : (0 : ℝ) < D0 := Nat.cast_pos.mpr hD0
  set a : ℝ := Real.exp x with ha
  have ha1 : 1 ≤ a := by rw [ha]; exact Real.one_le_exp hx
  have ha0 : 0 < a := by linarith
  have hane : a ≠ 0 := ne_of_gt ha0
  set b : ℝ := (p : ℝ) / Q with hbdef
  have hb1 : 1 ≤ b := by rw [hbdef, le_div_iff₀ hQR, one_mul]; exact_mod_cast hQp
  have hb0 : 0 < b := by linarith
  have hbne : b ≠ 0 := ne_of_gt hb0
  have hexpneg : Real.exp (-x) = 1 / a := by rw [Real.exp_neg, one_div, ha]
  rw [hexpneg]
  have hab : |1 / a - 1 / b| ≤ 1 / D0 := by
    have heq : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < a * b),
      div_le_iff₀ (by positivity : (0 : ℝ) < a * b)]
    calc |b - a| = |a - b| := abs_sub_comm b a
      _ ≤ 1 / D0 := hpos
      _ ≤ 1 / D0 * (a * b) := le_mul_of_one_le_right (by positivity) (by nlinarith)
  have hterm2 : |1 / b - (p' : ℝ) / Q'| ≤ 1 / Q' := by
    have h1b : 1 / b = (Q : ℝ) / p := by rw [hbdef, one_div_div]
    rw [h1b]
    have e1 : (p' : ℝ) / Q' ≤ (Q : ℝ) / p := by
      rw [div_le_div_iff₀ hQ'R hpR, mul_comm (Q : ℝ)]; exact_mod_cast hr1
    have e2 : (Q : ℝ) / p < (p' : ℝ) / Q' + 1 / Q' := by
      rw [← add_div, div_lt_div_iff₀ hpR hQ'R, mul_comm (Q : ℝ)]; exact_mod_cast hr2
    rw [abs_of_nonneg (by linarith)]; linarith
  calc |1 / a - (p' : ℝ) / Q'|
      ≤ |1 / a - 1 / b| + |1 / b - (p' : ℝ) / Q'| := abs_sub_le _ _ _
    _ ≤ 1 / D0 + 1 / Q' := add_le_add hab hterm2
    _ ≤ 1 / D := by
        have hc : (D : ℝ) * (Q' + D0) ≤ D0 * Q' := by exact_mod_cast hcomb
        rw [div_add_div _ _ (ne_of_gt hD0R) (ne_of_gt hQ'R), one_mul, mul_one,
          div_le_div_iff₀ (by positivity) hDR, one_mul]
        nlinarith

/-- Enclosure for `exp` of a negative fraction `-u/v` (`v ≥ 1`): the fraction wrapper of
`exp_neg_recip_bound` with `x = u/v`. -/
@[kernel_reduce] theorem exp_neg_bound (u v Q D0 Q' D p p' : ℕ)
    (hp : 1 ≤ p) (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q')
    (hD : 1 ≤ D) (hD0 : 1 ≤ D0) (hQp : Q ≤ p)
    (hr1 : p' * p ≤ Q' * Q) (hr2 : Q' * Q < (p' + 1) * p)
    (hcomb : D * (Q' + D0) ≤ D0 * Q')
    (hpos : Real.IsNear (Real.exp ((u : ℝ) / v)) false p Q 1 D0) :
    Real.IsNear (Real.exp ((-(u : ℝ)) / v)) false p' Q' 1 D := by
  rw [neg_div]
  exact exp_neg_recip_bound Q D0 Q' D p p' ((u : ℝ) / v) (by positivity)
    hp hQ hQ' hD hD0 hQp hr1 hr2 hcomb hpos

/-- Each running product of the split is an exp Taylor term:
`∏_{0≤j≤i}(u/(v·(j+1))) = (u/v)^(i+1)/(i+1)!`. -/
theorem exp_fold_term (u v i : ℕ) (hv : v ≠ 0) :
    ∏ j ∈ Finset.Ico 0 (i + 1), ((u : ℚ) / ((v * (j + 1) : ℕ) : ℚ))
      = ((u : ℚ) / v) ^ (i + 1) / ((i + 1).factorial : ℚ) := by
  rw [← Finset.range_eq_Ico]
  push_cast
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range]
  have hfac : ∏ j ∈ Finset.range (i + 1), ((j : ℚ) + 1) = ((i + 1).factorial : ℚ) := by
    rw [← Finset.prod_range_add_one_eq_factorial (i + 1)]; push_cast; ring
  rw [hfac, div_pow]
  have hvne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv
  have hfne : ((i + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- The value of the split. With `(T,Q,P) = binarySplit (fun _ => u) (fun j => v·(j+1)) 0 (N-1)`,
the exp Taylor partial sum `∑_{i<N} (u/v)^i/i!` equals `(Q+T)/Q`. -/
theorem exp_value (u v N T Q P : ℕ) (hv : v ≠ 0) (hN : 1 ≤ N)
    (h : (T, Q, P) = binarySplit (fun _ => u) (fun j => v * (j + 1)) 0 (N - 1)) :
    (((Q + T : ℕ) : ℚ) / (Q : ℚ))
      = ∑ i ∈ Finset.range N, ((u : ℚ) / v) ^ i / (i.factorial : ℚ) := by
  have hqne : ∀ i, (fun j ↦ v * (j + 1)) i ≠ 0 := by intro i; simp [hv]
  obtain ⟨hQ0, hspec⟩ := binarySplit_range_spec hqne h
  rw [Finset.sum_congr rfl (fun i _ ↦ by simpa using exp_fold_term u v i hv)] at hspec
  -- split off the i = 0 term of the range-N sum
  have hNeq : N = N - 1 + 1 := by lia
  rw [hNeq, Finset.sum_range_succ']
  rw [hspec]
  have hQ0' : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ0
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  push_cast
  field_simp
  ring

open Real in
/-- Enclosure for `exp(u/v)` via binary splitting. The certificate is a `binarySplit` returning
`(T, Qd, P)` with Taylor-sum value `(Qd+T)/Qd`, rounded to the dyadic `p/Q`. -/
@[kernel_reduce] theorem exp_dyadic_bound (u v N Nm Qd D T P Q p : ℕ)
    (hu : u < (N + 1) * v) (hQd : 1 ≤ Qd) (hD : 1 ≤ D) (hv : 1 ≤ v)
    (hN : 1 ≤ N) (hNm : Nm + 1 = N)
    (hsplit : binarySplit (expNatP u) (expNatQ v) 0 Nm = (T, Qd, P))
    -- the tail factor `v^N·N!` is expressed as `v·N·Qd`, where `Qd = v^(N-1)·(N-1)!` is the
    -- split's own denominator.
    (htail : u ^ N * (N + 1) * v * (2 * D) ≤ v * N * Qd * ((N + 1) * v - u))
    (hr1 : p * Qd ≤ (Qd + T) * Q) (hr2 : (Qd + T) * Q < (p + 1) * Qd)
    (hQ : 2 * D ≤ Q) :
    Real.IsNear (Real.exp ((u : ℝ) / v)) false p Q 1 D := by
  have hNm' : Nm = N - 1 := by lia
  subst hNm'
  -- `Qd = v^(N-1)·(N-1)!` from the split's product component, hence `v·N·Qd = v^N·N!`
  have hQdeq : Qd = v ^ (N - 1) * (N - 1).factorial := by
    have h := (binarySplit_PQ (p := expNatP u) (q := expNatQ v) (m := 0) (n := N - 1)).2
    rw [hsplit] at h
    have hQdraw : Qd = ∏ j ∈ Finset.Ico 0 (N - 1), expNatQ v j := h
    rw [hQdraw, ← Finset.range_eq_Ico]
    simp only [expNatQ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [Finset.prod_range_add_one_eq_factorial]
  have hbridge : v * N * Qd = v ^ N * N.factorial := by
    rw [hQdeq]
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by lia⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ, Nat.factorial_succ]; ring
  rw [Real.IsNear, sfrac_false_div, Nat.cast_one]
  rw [hbridge] at htail
  have hDN : 0 < D := hD
  have hqs' : (0 : ℝ) < Qd := Nat.cast_pos.mpr hQd
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hvr : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hvne : v ≠ 0 := Nat.ne_of_gt hv
  have hvR : (v : ℝ) ≠ 0 := ne_of_gt hvr
  have hQ0 : 0 < Q := by lia
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hx0 : 0 ≤ (u : ℝ) / v := by positivity
  have hxlt : (u : ℝ) / v < (N : ℝ) + 1 := by rw [div_lt_iff₀ hvr]; exact_mod_cast hu
  -- value link: the dyadic-free fraction (Qd+T)/Qd is the exp Taylor partial sum
  have hsum : ∑ k ∈ Finset.range N, ((u : ℝ) / v) ^ k / (k.factorial : ℝ)
      = ((Qd + T : ℕ) : ℝ) / (Qd : ℝ) := by
    have hq := exp_value u v N T Qd P hvne hN hsplit.symm
    have hr := congrArg (fun r : ℚ ↦ (r : ℝ)) hq
    push_cast at hr ⊢
    rw [← hr]
  have hexp : |Real.exp ((u : ℝ) / v) - ((Qd + T : ℕ) : ℝ) / (Qd : ℝ)|
      ≤ ((u : ℝ) / v) ^ N / N.factorial * (((N : ℝ) + 1) / ((N : ℝ) + 1 - (u : ℝ) / v)) := by
    rw [← hsum, abs_of_nonneg (exp_sub_sum_nonneg _ N hx0)]
    exact exp_sub_sum_le _ N hx0 hxlt
  have htail' : ((u : ℝ) / v) ^ N / N.factorial * (((N : ℝ) + 1) / ((N : ℝ) + 1 - (u : ℝ) / v))
      ≤ 1 / (2 * D) := by
    have hpos : (0 : ℝ) < (N : ℝ) + 1 - (u : ℝ) / v := by linarith
    have hsubpos : 0 < (N + 1) * v - u := by
      lia
    have hfacne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos N).ne'
    have hvpowne : (v : ℝ) ^ N ≠ 0 := pow_ne_zero N hvR
    have hc1 : ((N : ℝ) + 1 - (u : ℝ) / v) = (((N + 1) * v - u : ℕ) : ℝ) / v := by
      rw [Nat.cast_sub hu.le]; push_cast; field_simp
    have key : ((u : ℝ) / v) ^ N / N.factorial * (((N : ℝ) + 1) / ((N : ℝ) + 1 - (u : ℝ) / v))
        = ((u : ℝ) ^ N * ((N : ℝ) + 1) * v) /
          ((v : ℝ) ^ N * N.factorial * (((N + 1) * v - u : ℕ) : ℝ)) := by
      rw [hc1, div_pow]
      field_simp
    have hden : (0 : ℝ) < (v : ℝ) ^ N * N.factorial * (((N + 1) * v - u : ℕ) : ℝ) :=
      mul_pos (mul_pos (pow_pos hvr N) (by exact_mod_cast Nat.factorial_pos N))
        (by exact_mod_cast hsubpos)
    rw [key, div_le_div_iff₀ hden (mul_pos two_pos hDr), one_mul]
    exact_mod_cast htail
  exact grid_round _ _ _ _ Q D (hexp.trans htail') (by exact_mod_cast hr1) (by exact_mod_cast hr2)
    hqs' hDr hQr hQ

/-- Recast `exp (↑u/↑1)` as `exp ↑u` for the integer path (`↑u/↑1` is not defeq to `↑u`). -/
@[kernel_reduce] theorem exp_int_of_rat (u : ℕ) (neg : Bool) (cn cd rn rd : ℕ)
    (h : Real.IsNear (Real.exp ((u : ℝ) / ((1 : ℕ) : ℝ))) neg cn cd rn rd) :
    Real.IsNear (Real.exp ((u : ℕ) : ℝ)) neg cn cd rn rd := by
  rwa [Nat.cast_one, div_one] at h

end BSN
