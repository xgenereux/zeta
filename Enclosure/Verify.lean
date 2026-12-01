/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Enclosure.Core
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Real interval enclosures: the bound verifier and comparisons

The generic bound verifier `isNear_verify_le`, sign extraction (`pos_val`/`neg_val`), and the
certificate comparisons (`norm_gt_of_isNear`, `gt_of_isNear`).
-/
@[expose] public section


namespace Enclosure

/-! ### The generic bound verifier -/

/-- Generic bound verifier: `|X − q| ≤ eps` when an enclosure of `X` lies inside
`[q − eps, q + eps]` (`hlo`/`hhi`). -/
@[kernel_reduce]
theorem isNear_verify_le (X q eps : ℝ) (cneg qneg : Bool) (cn cd rn rd qn qd en ed : ℕ)
    (hcert : Real.IsNear X cneg cn cd rn rd)
    (hq : q = sfrac qneg qn qd) (heps : eps = sfrac false en ed)
    (hcd : 1 ≤ cd) (hrd : 1 ≤ rd) (hqd : 1 ≤ qd) (hed : 1 ≤ ed)
    (hlo : numPos qneg qn * (ed * cd * rd) + numNeg cneg cn * (qd * ed * rd)
        + rn * (cd * qd * ed)
      ≤ numPos cneg cn * (qd * ed * rd) + numNeg qneg qn * (ed * cd * rd)
        + en * (qd * cd * rd))
    (hhi : numPos cneg cn * (qd * ed * rd) + numNeg qneg qn * (ed * cd * rd)
        + rn * (cd * qd * ed)
      ≤ numPos qneg qn * (ed * cd * rd) + numNeg cneg cn * (qd * ed * rd)
        + en * (qd * cd * rd)) :
    |X - q| ≤ eps := by
  subst hq heps
  have hcdR : (0:ℝ) < cd := Nat.cast_pos.mpr hcd
  have hrdR : (0:ℝ) < rd := Nat.cast_pos.mpr hrd
  have hqdR : (0:ℝ) < qd := Nat.cast_pos.mpr hqd
  have hedR : (0:ℝ) < ed := Nat.cast_pos.mpr hed
  have heps : sfrac false en ed = (en : ℝ) / ed := by simp [sfrac]
  rw [Real.IsNear, abs_le] at hcert
  have hloR : sfrac qneg qn qd - (en : ℝ) / ed ≤ sfrac cneg cn cd - (rn : ℝ) / rd := by
    rw [sfrac_eq_parts qneg qn qd, sfrac_eq_parts cneg cn cd,
      div_sub_div _ _ hqdR.ne' hedR.ne', div_sub_div _ _ hcdR.ne' hrdR.ne',
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hc : ((numPos qneg qn * (ed * cd * rd) + numNeg cneg cn * (qd * ed * rd)
                + rn * (cd * qd * ed) : ℕ) : ℝ)
            ≤ ((numPos cneg cn * (qd * ed * rd) + numNeg qneg qn * (ed * cd * rd)
                + en * (qd * cd * rd) : ℕ) : ℝ) := by exact_mod_cast hlo
    push_cast at hc ⊢; nlinarith [hc]
  have hhiR : sfrac cneg cn cd + (rn : ℝ) / rd ≤ sfrac qneg qn qd + (en : ℝ) / ed := by
    rw [sfrac_eq_parts qneg qn qd, sfrac_eq_parts cneg cn cd,
      div_add_div _ _ hcdR.ne' hrdR.ne', div_add_div _ _ hqdR.ne' hedR.ne',
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hc : ((numPos cneg cn * (qd * ed * rd) + numNeg qneg qn * (ed * cd * rd)
                + rn * (cd * qd * ed) : ℕ) : ℝ)
            ≤ ((numPos qneg qn * (ed * cd * rd) + numNeg cneg cn * (qd * ed * rd)
                + en * (qd * cd * rd) : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at hc ⊢; nlinarith [hc]
  rw [heps, abs_le]
  exact ⟨by linarith [hcert.1, hloR], by linarith [hcert.2, hhiR]⟩

/-- Fast verifier when the goal's `q` equals the enclosure centre as a rational (same sign,
`qn·cd = cn·qd`): only that and `rn·ed ≤ en·rd` are checked, avoiding `isNear_verify_le`'s
four-denominator products. The centre is compared by cross-multiplication because `q` may be a
gcd-reduced literal. -/
@[kernel_reduce]
theorem isNear_verify_le_center (X q eps : ℝ) (neg : Bool) (cn cd rn rd qn qd en ed : ℕ)
    (hcert : Real.IsNear X neg cn cd rn rd)
    (hq : q = sfrac neg qn qd) (heps : eps = sfrac false en ed)
    (hcd : 1 ≤ cd) (hqd : 1 ≤ qd) (hrd : 1 ≤ rd) (hed : 1 ≤ ed)
    (hsame : qn * cd = cn * qd) (hle : rn * ed ≤ en * rd) :
    |X - q| ≤ eps := by
  subst hq heps
  have hcdR : (0:ℝ) < cd := Nat.cast_pos.mpr hcd
  have hqdR : (0:ℝ) < qd := Nat.cast_pos.mpr hqd
  have hrdR : (0:ℝ) < rd := Nat.cast_pos.mpr hrd
  have hedR : (0:ℝ) < ed := Nat.cast_pos.mpr hed
  have hqc : (qn : ℝ) / qd = (cn : ℝ) / cd := by
    rw [div_eq_div_iff hqdR.ne' hcdR.ne']; exact_mod_cast hsame
  have hqcenter : sfrac neg qn qd = sfrac neg cn cd := by unfold sfrac; rw [hqc]
  rw [hqcenter]
  have hcert' : |X - sfrac neg cn cd| ≤ (rn : ℝ) / rd := hcert
  refine hcert'.trans ?_
  rw [show sfrac false en ed = (en : ℝ) / ed from by simp [sfrac], div_le_div_iff₀ hrdR hedR]
  exact_mod_cast hle

/-! ### Sign and margin extraction (the certificate comparisons) -/

/-- A negatively-signed enclosure whose radius stays below its centre magnitude pins `x < 0`. -/
@[kernel_reduce] theorem Real.IsNear.neg_val {x : ℝ} {cn cd rn rd : ℕ}
    (h : Real.IsNear x true cn cd rn rd)
    (hcd : 1 ≤ cd) (hrd : 1 ≤ rd)
    (hlt : rn * cd < cn * rd) : x < 0 := by
  have hcdR : (0:ℝ) < cd := Nat.cast_pos.mpr hcd
  have hrdR : (0:ℝ) < rd := Nat.cast_pos.mpr hrd
  have hu := h.upper
  rw [sfrac_true_div, neg_div] at hu
  have hcross : (rn : ℝ) * cd < (cn : ℝ) * rd := by exact_mod_cast hlt
  have hlt' : (rn : ℝ) / rd < (cn : ℝ) / cd := by
    rw [div_lt_div_iff₀ hrdR hcdR]
    linarith
  linarith

/-- A positively-signed enclosure whose radius stays below its centre pins the sign: `0 < x`. -/
@[kernel_reduce] theorem Real.IsNear.pos_val {x : ℝ} {cn cd rn rd : ℕ}
    (h : Real.IsNear x false cn cd rn rd)
    (hcd : 1 ≤ cd) (hrd : 1 ≤ rd)
    (hlt : rn * cd < cn * rd) : 0 < x := by
  have hcdR : (0:ℝ) < cd := Nat.cast_pos.mpr hcd
  have hrdR : (0:ℝ) < rd := Nat.cast_pos.mpr hrd
  have hl := h.lower
  rw [sfrac_false_div] at hl
  have hcross : (rn : ℝ) * cd < (cn : ℝ) * rd := by exact_mod_cast hlt
  have hlt' : (rn : ℝ) / rd < (cn : ℝ) / cd := by
    rw [div_lt_div_iff₀ hrdR hcdR]
    linarith
  linarith

/-- `‖x‖ > e`: the magnitude lower bound of `x`'s enclosure exceeds the upper bound of `e`'s. -/
@[kernel_reduce]
theorem norm_gt_of_isNear {x e : ℝ} {nx ne' : Bool} {cnx cdx rnx rdx cne cde rne rde : ℕ}
    (hx : Real.IsNear x nx cnx cdx rnx rdx) (he : Real.IsNear e ne' cne cde rne rde)
    (hcdx : 1 ≤ cdx) (hrdx : 1 ≤ rdx) (hcde : 1 ≤ cde) (hrde : 1 ≤ rde)
    (h : numPos ne' cne * (rde * (cdx * rdx)) + rne * (cde * (cdx * rdx))
        + rnx * (cde * (rde * cdx))
      < cnx * (cde * (rde * rdx)) + numNeg ne' cne * (rde * (cdx * rdx))) :
    ‖x‖ > e := by
  have hcdxR : (0:ℝ) < cdx := Nat.cast_pos.mpr hcdx
  have hrdxR : (0:ℝ) < rdx := Nat.cast_pos.mpr hrdx
  have hcdeR : (0:ℝ) < cde := Nat.cast_pos.mpr hcde
  have hrdeR : (0:ℝ) < rde := Nat.cast_pos.mpr hrde
  -- |x| ≥ cnx/cdx − rnx/rdx
  have habs : (cnx : ℝ) / cdx - (rnx : ℝ) / rdx ≤ |x| := by
    have h1 : |sfrac nx cnx cdx| - |x - sfrac nx cnx cdx| ≤ |x| := by
      have := abs_sub_abs_le_abs_sub (sfrac nx cnx cdx) x
      have habs2 : |sfrac nx cnx cdx - x| = |x - sfrac nx cnx cdx| := abs_sub_comm _ _
      linarith [this, habs2 ▸ this]
    rw [abs_sfrac] at h1
    have h2 : |x - sfrac nx cnx cdx| ≤ (rnx : ℝ) / rdx := hx
    linarith
  -- e ≤ sfrac ne' cne cde + rne/rde
  have hup := he.upper
  -- cross-multiplied comparison
  have hcR : ((numPos ne' cne * (rde * (cdx * rdx)) + rne * (cde * (cdx * rdx))
        + rnx * (cde * (rde * cdx)) : ℕ) : ℝ)
      < ((cnx * (cde * (rde * rdx)) + numNeg ne' cne * (rde * (cdx * rdx)) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at hcR
  have hkey : sfrac ne' cne cde + (rne : ℝ) / rde < (cnx : ℝ) / cdx - (rnx : ℝ) / rdx := by
    rw [sfrac_eq_parts]
    rw [div_add_div _ _ hcdeR.ne' hrdeR.ne', div_sub_div _ _ hcdxR.ne' hrdxR.ne',
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hcR]
  rw [Real.norm_eq_abs, gt_iff_lt]
  linarith

/-- `x > e`: the lower bound of `x`'s enclosure exceeds the upper bound of `e`'s. -/
@[kernel_reduce]
theorem gt_of_isNear {x e : ℝ} {nx ne' : Bool} {cnx cdx rnx rdx cne cde rne rde : ℕ}
    (hx : Real.IsNear x nx cnx cdx rnx rdx) (he : Real.IsNear e ne' cne cde rne rde)
    (hcdx : 1 ≤ cdx) (hrdx : 1 ≤ rdx) (hcde : 1 ≤ cde) (hrde : 1 ≤ rde)
    (h : numPos ne' cne * (rde * (cdx * rdx)) + rne * (cde * (cdx * rdx))
        + (numNeg nx cnx * (rdx * (cde * rde)) + rnx * (cdx * (cde * rde)))
      < numPos nx cnx * (rdx * (cde * rde)) + numNeg ne' cne * (rde * (cdx * rdx))) :
    x > e := by
  have hcdxR : (0:ℝ) < cdx := Nat.cast_pos.mpr hcdx
  have hrdxR : (0:ℝ) < rdx := Nat.cast_pos.mpr hrdx
  have hcdeR : (0:ℝ) < cde := Nat.cast_pos.mpr hcde
  have hrdeR : (0:ℝ) < rde := Nat.cast_pos.mpr hrde
  have hlo : sfrac nx cnx cdx - (rnx : ℝ) / rdx ≤ x := by
    have h1 : |x - sfrac nx cnx cdx| ≤ (rnx : ℝ) / rdx := hx
    linarith [(abs_le.mp h1).1]
  have hup : e ≤ sfrac ne' cne cde + (rne : ℝ) / rde := he.upper
  have hcR : ((numPos ne' cne * (rde * (cdx * rdx)) + rne * (cde * (cdx * rdx))
        + (numNeg nx cnx * (rdx * (cde * rde)) + rnx * (cdx * (cde * rde))) : ℕ) : ℝ)
      < ((numPos nx cnx * (rdx * (cde * rde))
        + numNeg ne' cne * (rde * (cdx * rdx)) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at hcR
  have hkey : sfrac ne' cne cde + (rne : ℝ) / rde < sfrac nx cnx cdx - (rnx : ℝ) / rdx := by
    rw [sfrac_eq_parts, sfrac_eq_parts,
      div_add_div _ _ hcdeR.ne' hrdeR.ne', div_sub_div _ _ hcdxR.ne' hrdxR.ne',
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hcR]
  linarith

end Enclosure
