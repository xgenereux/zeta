/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Enclosure.Core

/-!
# Real interval enclosures: arithmetic combinators

Addition, negation, subtraction and multiplication of `Real.IsNear` enclosures, their
literal-output (`*Lit`) forms with the sign-specialized variants, and `recentre`.
-/
@[expose] public section


namespace Enclosure

/-! ### Addition of enclosures -/

/-- `x + y` is near `±cnR/(cdx·cdy)` with radius `(rnx·rdy + rny·rdx)/(rdx·rdy)`; the result
sign/magnitude is fixed by `hnum`. -/
theorem Real.IsNear.add {x y : ℝ} {nx ny nR : Bool} {cnx cdx rnx rdx cny cdy rny rdy cnR : ℕ}
    (hx : Real.IsNear x nx cnx cdx rnx rdx) (hy : Real.IsNear y ny cny cdy rny rdy)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hnum : numPos nR cnR + numNeg nx cnx * cdy + numNeg ny cny * cdx
      = numNeg nR cnR + numPos nx cnx * cdy + numPos ny cny * cdx) :
    Real.IsNear (x + y) nR cnR (cdx * cdy) (rnx * rdy + rny * rdx) (rdx * rdy) := by
  have hcdxR : (0:ℝ) < cdx := Nat.cast_pos.mpr hcdx
  have hcdyR : (0:ℝ) < cdy := Nat.cast_pos.mpr hcdy
  have hrdxR : (0:ℝ) < rdx := Nat.cast_pos.mpr hrdx
  have hrdyR : (0:ℝ) < rdy := Nat.cast_pos.mpr hrdy
  have eR : (numPos nR cnR : ℝ) + (numNeg nx cnx : ℝ) * cdy + (numNeg ny cny : ℝ) * cdx
          = (numNeg nR cnR : ℝ) + (numPos nx cnx : ℝ) * cdy + (numPos ny cny : ℝ) * cdx := by
    exact_mod_cast hnum
  have hc : sfrac nR cnR (cdx * cdy) = sfrac nx cnx cdx + sfrac ny cny cdy := by
    rw [sfrac_eq_parts nR cnR, sfrac_eq_parts nx cnx, sfrac_eq_parts ny cny,
      div_add_div _ _ (ne_of_gt hcdxR) (ne_of_gt hcdyR), Nat.cast_mul,
      div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (cdx : ℝ) * (cdy : ℝ) * eR
  have hrad : ((rnx * rdy + rny * rdx : ℕ) : ℝ) / ((rdx * rdy : ℕ) : ℝ)
            = (rnx : ℝ) / rdx + (rny : ℝ) / rdy := by
    rw [div_add_div _ _ (ne_of_gt hrdxR) (ne_of_gt hrdyR)]
    push_cast
    ring
  simp only [Real.IsNear] at hx hy ⊢
  rw [hc, hrad]
  calc |x + y - (sfrac nx cnx cdx + sfrac ny cny cdy)|
      = |(x - sfrac nx cnx cdx) + (y - sfrac ny cny cdy)| := by congr 1; ring
    _ ≤ |x - sfrac nx cnx cdx| + |y - sfrac ny cny cdy| := abs_add_le _ _
    _ ≤ (rnx : ℝ) / rdx + (rny : ℝ) / rdy := add_le_add hx hy

/-! ### Negation and subtraction -/

/-- Negation. `−x` is near the sign-flipped centre with the same magnitude and radius. -/
theorem Real.IsNear.neg {x : ℝ} {nx : Bool} {cnx cdx rnx rdx : ℕ}
    (hx : Real.IsNear x nx cnx cdx rnx rdx) : Real.IsNear (-x) (!nx) cnx cdx rnx rdx := by
  simp only [Real.IsNear, sfrac_not] at hx ⊢
  have : -x - -sfrac nx cnx cdx = -(x - sfrac nx cnx cdx) := by ring
  rwa [this, abs_neg]

/-- `x − y`: same shape as `add`, with `hnum` flipping `y`'s sign. -/
theorem Real.IsNear.sub {x y : ℝ} {nx ny nR : Bool} {cnx cdx rnx rdx cny cdy rny rdy cnR : ℕ}
    (hx : Real.IsNear x nx cnx cdx rnx rdx) (hy : Real.IsNear y ny cny cdy rny rdy)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hnum : numPos nR cnR + numNeg nx cnx * cdy + numNeg (!ny) cny * cdx
      = numNeg nR cnR + numPos nx cnx * cdy + numPos (!ny) cny * cdx) :
    Real.IsNear (x - y) nR cnR (cdx * cdy) (rnx * rdy + rny * rdx) (rdx * rdy) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg hcdx hcdy hrdx hrdy hnum

/-! ### Multiplication of enclosures -/

/-- The interval-multiplication error bound: `|xy − cx·cy| ≤ |cx|·ry + |cy|·rx + rx·ry`. -/
theorem abs_mul_sub {x y cx cy rx ry : ℝ} (hx : |x - cx| ≤ rx) (hy : |y - cy| ≤ ry) :
    |x * y - cx * cy| ≤ |cx| * ry + |cy| * rx + rx * ry := by
  have hrx : 0 ≤ rx := le_trans (abs_nonneg _) hx
  calc |x * y - cx * cy|
      = |cx * (y - cy) + cy * (x - cx) + (x - cx) * (y - cy)| := by congr 1; ring
    _ ≤ |cx * (y - cy) + cy * (x - cx)| + |(x - cx) * (y - cy)| := abs_add_le _ _
    _ ≤ (|cx * (y - cy)| + |cy * (x - cx)|) + |(x - cx) * (y - cy)| := by
        gcongr; exact abs_add_le _ _
    _ = |cx| * |y - cy| + |cy| * |x - cx| + |x - cx| * |y - cy| := by
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ |cx| * ry + |cy| * rx + rx * ry := by gcongr

/-- `x · y` is near `±(cnx·cny)/(cdx·cdy)` with the interval-product radius; the sign is `xor`. -/
theorem Real.IsNear.mul {x y : ℝ} {nx ny : Bool} {cnx cdx rnx rdx cny cdy rny rdy : ℕ}
    (hx : Real.IsNear x nx cnx cdx rnx rdx) (hy : Real.IsNear y ny cny cdy rny rdy)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy) :
    Real.IsNear (x * y) (Bool.xor nx ny) (cnx * cny) (cdx * cdy)
      (cnx * rny * cdy * rdx + cny * rnx * cdx * rdy + rnx * rny * cdx * cdy)
      (cdx * cdy * rdx * rdy) := by
  have hcdxR : (0:ℝ) < cdx := Nat.cast_pos.mpr hcdx
  have hcdyR : (0:ℝ) < cdy := Nat.cast_pos.mpr hcdy
  have hrdxR : (0:ℝ) < rdx := Nat.cast_pos.mpr hrdx
  have hrdyR : (0:ℝ) < rdy := Nat.cast_pos.mpr hrdy
  have hcdxN : 0 < cdx := hcdx
  have hcdyN : 0 < cdy := hcdy
  have hrdxN : 0 < rdx := hrdx
  have hrdyN : 0 < rdy := hrdy
  have hrad : (cnx : ℝ) / cdx * ((rny : ℝ) / rdy) + (cny : ℝ) / cdy * ((rnx : ℝ) / rdx)
              + (rnx : ℝ) / rdx * ((rny : ℝ) / rdy)
            = ((cnx * rny * cdy * rdx + cny * rnx * cdx * rdy + rnx * rny * cdx * cdy : ℕ) : ℝ)
              / ((cdx * cdy * rdx * rdy : ℕ) : ℝ) := by
    rw [eq_div_iff (by positivity)]
    push_cast
    field_simp
  simp only [Real.IsNear] at hx hy ⊢
  rw [← sfrac_mul]
  refine le_trans (abs_mul_sub hx hy) ?_
  rw [abs_sfrac, abs_sfrac, hrad]

/-! ### Combinators with literal outputs

Each `*Lit` combinator states its result centre/radius as single numeral literals, tied to the
symbolic result by an equation (centre) and an inequality (radius), both cross-multiplied. -/

/-- Re-represent an enclosure's centre exactly (`cn/D = cn'/cd'`, cross-multiplied by `hc`) and
widen its radius (`Rn/Rd ≤ rn'/rd'`, by `hr`). -/
theorem Real.IsNear.reprLit {x : ℝ} {n : Bool} {cn D Rn Rd cn' cd' rn' rd' : ℕ}
    (h : Real.IsNear x n cn D Rn Rd)
    (hD : 1 ≤ D) (hRd : 1 ≤ Rd) (hcd' : 1 ≤ cd') (hrd' : 1 ≤ rd')
    (hc : cn * cd' = cn' * D)
    (hr : Rn * rd' ≤ rn' * Rd) :
    Real.IsNear x n cn' cd' rn' rd' := by
  have hDr : (0:ℝ) < D := Nat.cast_pos.mpr hD
  have hRdr : (0:ℝ) < Rd := Nat.cast_pos.mpr hRd
  have hcd'r : (0:ℝ) < cd' := Nat.cast_pos.mpr hcd'
  have hrd'r : (0:ℝ) < rd' := Nat.cast_pos.mpr hrd'
  have hceq : (cn : ℝ) / D = (cn' : ℝ) / cd' := by
    rw [div_eq_div_iff hDr.ne' hcd'r.ne']; exact_mod_cast hc
  have hsfrac : sfrac n cn D = sfrac n cn' cd' := by simp only [sfrac, hceq]
  have hrle : (Rn : ℝ) / Rd ≤ (rn' : ℝ) / rd' := by
    rw [div_le_div_iff₀ hRdr hrd'r]; exact_mod_cast hr
  simp only [Real.IsNear] at h ⊢
  rw [← hsfrac]
  exact le_trans h hrle

/-- `add` with literal outputs: centre `cnR'/cdR'` equal to the signed sum, radius `rnR'/rdR'`. -/
@[kernel_reduce] theorem Real.IsNear.addLit {x y : ℝ} {nx ny nR : Bool}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cnR' cdR' rnR' rdR' : ℕ}
    (hx : Real.IsNear x nx cnx cdx rnx rdx) (hy : Real.IsNear y ny cny cdy rny rdy)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hnum : numPos nR cnR + numNeg nx cnx * cdy + numNeg ny cny * cdx
      = numNeg nR cnR + numPos nx cnx * cdy + numPos ny cny * cdx)
    (hcdR' : 1 ≤ cdR') (hrdR' : 1 ≤ rdR')
    (hc : cnR * cdR' = cnR' * (cdx * cdy))
    (hr : (rnx * rdy + rny * rdx) * rdR' ≤ rnR' * (rdx * rdy)) :
    Real.IsNear (x + y) nR cnR' cdR' rnR' rdR' :=
  (hx.add hy hcdx hcdy hrdx hrdy hnum).reprLit
    (Nat.mul_pos hcdx hcdy) (Nat.mul_pos hrdx hrdy) hcdR' hrdR' hc hr

/-- Subtraction with literal outputs (the mirror of `addLit`; `hnum` flips `y`'s sign). -/
@[kernel_reduce] theorem Real.IsNear.subLit {x y : ℝ} {nx ny nR : Bool}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cnR' cdR' rnR' rdR' : ℕ}
    (hx : Real.IsNear x nx cnx cdx rnx rdx) (hy : Real.IsNear y ny cny cdy rny rdy)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hnum : numPos nR cnR + numNeg nx cnx * cdy + numNeg (!ny) cny * cdx
      = numNeg nR cnR + numPos nx cnx * cdy + numPos (!ny) cny * cdx)
    (hcdR' : 1 ≤ cdR') (hrdR' : 1 ≤ rdR')
    (hc : cnR * cdR' = cnR' * (cdx * cdy))
    (hr : (rnx * rdy + rny * rdx) * rdR' ≤ rnR' * (rdx * rdy)) :
    Real.IsNear (x - y) nR cnR' cdR' rnR' rdR' :=
  (hx.sub hy hcdx hcdy hrdx hrdy hnum).reprLit
    (Nat.mul_pos hcdx hcdy) (Nat.mul_pos hrdx hrdy) hcdR' hrdR' hc hr

/-! ### Sign-specialized `addLit`/`subLit` variants

One variant per input sign pair, baking the signs in so `hnum` is a plain equation on products. -/

/-- `x ≥ 0, y ≥ 0` (result sign `+`): `cnR = cnx·cdy + cny·cdx`. -/
@[kernel_reduce pack] theorem Real.IsNear.addLit_ff {x y : ℝ}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cnR' cdR' rnR' rdR' : ℕ}
    (hx : Real.IsNear x false cnx cdx rnx rdx) (hy : Real.IsNear y false cny cdy rny rdy)
    (hnum : cnR = cnx * cdy + cny * cdx)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR' : 1 ≤ cdR') (hrdR' : 1 ≤ rdR')
    (hc : cnR * cdR' = cnR' * (cdx * cdy))
    (hr : (rnx * rdy + rny * rdx) * rdR' ≤ rnR' * (rdx * rdy)) :
    Real.IsNear (x + y) false cnR' cdR' rnR' rdR' :=
  Real.IsNear.addLit hx hy hcdx hcdy hrdx hrdy (by simp [numPos, numNeg, hnum])
    hcdR' hrdR' hc hr

/-- `x ≤ 0, y ≤ 0` (result sign `−`): `cnx·cdy + cny·cdx = cnR`. -/
@[kernel_reduce pack] theorem Real.IsNear.addLit_tt {x y : ℝ}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cnR' cdR' rnR' rdR' : ℕ}
    (hx : Real.IsNear x true cnx cdx rnx rdx) (hy : Real.IsNear y true cny cdy rny rdy)
    (hnum : cnR = cnx * cdy + cny * cdx)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR' : 1 ≤ cdR') (hrdR' : 1 ≤ rdR')
    (hc : cnR * cdR' = cnR' * (cdx * cdy))
    (hr : (rnx * rdy + rny * rdx) * rdR' ≤ rnR' * (rdx * rdy)) :
    Real.IsNear (x + y) true cnR' cdR' rnR' rdR' :=
  Real.IsNear.addLit hx hy hcdx hcdy hrdx hrdy (by simp [numPos, numNeg, hnum])
    hcdR' hrdR' hc hr

/-- `x ≥ 0, y ≤ 0`, result `+`: `cnR + cny·cdx = cnx·cdy`. -/
@[kernel_reduce pack] theorem Real.IsNear.addLit_ft_p {x y : ℝ}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cnR' cdR' rnR' rdR' : ℕ}
    (hx : Real.IsNear x false cnx cdx rnx rdx) (hy : Real.IsNear y true cny cdy rny rdy)
    (hnum : cnR + cny * cdx = cnx * cdy)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR' : 1 ≤ cdR') (hrdR' : 1 ≤ rdR')
    (hc : cnR * cdR' = cnR' * (cdx * cdy))
    (hr : (rnx * rdy + rny * rdx) * rdR' ≤ rnR' * (rdx * rdy)) :
    Real.IsNear (x + y) false cnR' cdR' rnR' rdR' :=
  Real.IsNear.addLit hx hy hcdx hcdy hrdx hrdy (by simp [numPos, numNeg]; omega)
    hcdR' hrdR' hc hr

/-- `x ≥ 0, y ≤ 0`, result `−`: `cny·cdx = cnR + cnx·cdy`. -/
@[kernel_reduce pack] theorem Real.IsNear.addLit_ft_n {x y : ℝ}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cnR' cdR' rnR' rdR' : ℕ}
    (hx : Real.IsNear x false cnx cdx rnx rdx) (hy : Real.IsNear y true cny cdy rny rdy)
    (hnum : cny * cdx = cnR + cnx * cdy)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR' : 1 ≤ cdR') (hrdR' : 1 ≤ rdR')
    (hc : cnR * cdR' = cnR' * (cdx * cdy))
    (hr : (rnx * rdy + rny * rdx) * rdR' ≤ rnR' * (rdx * rdy)) :
    Real.IsNear (x + y) true cnR' cdR' rnR' rdR' :=
  Real.IsNear.addLit hx hy hcdx hcdy hrdx hrdy (by simp [numPos, numNeg]; omega)
    hcdR' hrdR' hc hr

/-- `x ≤ 0, y ≥ 0`, result `+`: `cnR + cnx·cdy = cny·cdx`. -/
@[kernel_reduce pack] theorem Real.IsNear.addLit_tf_p {x y : ℝ}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cnR' cdR' rnR' rdR' : ℕ}
    (hx : Real.IsNear x true cnx cdx rnx rdx) (hy : Real.IsNear y false cny cdy rny rdy)
    (hnum : cnR + cnx * cdy = cny * cdx)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR' : 1 ≤ cdR') (hrdR' : 1 ≤ rdR')
    (hc : cnR * cdR' = cnR' * (cdx * cdy))
    (hr : (rnx * rdy + rny * rdx) * rdR' ≤ rnR' * (rdx * rdy)) :
    Real.IsNear (x + y) false cnR' cdR' rnR' rdR' :=
  Real.IsNear.addLit hx hy hcdx hcdy hrdx hrdy (by simp [numPos, numNeg]; omega)
    hcdR' hrdR' hc hr

/-- `x ≤ 0, y ≥ 0`, result `−`: `cnx·cdy = cnR + cny·cdx`. -/
@[kernel_reduce pack] theorem Real.IsNear.addLit_tf_n {x y : ℝ}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cnR' cdR' rnR' rdR' : ℕ}
    (hx : Real.IsNear x true cnx cdx rnx rdx) (hy : Real.IsNear y false cny cdy rny rdy)
    (hnum : cnx * cdy = cnR + cny * cdx)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR' : 1 ≤ cdR') (hrdR' : 1 ≤ rdR')
    (hc : cnR * cdR' = cnR' * (cdx * cdy))
    (hr : (rnx * rdy + rny * rdx) * rdR' ≤ rnR' * (rdx * rdy)) :
    Real.IsNear (x + y) true cnR' cdR' rnR' rdR' :=
  Real.IsNear.addLit hx hy hcdx hcdy hrdx hrdy (by simp [numPos, numNeg]; omega)
    hcdR' hrdR' hc hr

/-- `x ≥ 0, y ≥ 0`, difference `+`: `cnR + cny·cdx = cnx·cdy`. -/
@[kernel_reduce pack] theorem Real.IsNear.subLit_ff_p {x y : ℝ}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cnR' cdR' rnR' rdR' : ℕ}
    (hx : Real.IsNear x false cnx cdx rnx rdx) (hy : Real.IsNear y false cny cdy rny rdy)
    (hnum : cnR + cny * cdx = cnx * cdy)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR' : 1 ≤ cdR') (hrdR' : 1 ≤ rdR')
    (hc : cnR * cdR' = cnR' * (cdx * cdy))
    (hr : (rnx * rdy + rny * rdx) * rdR' ≤ rnR' * (rdx * rdy)) :
    Real.IsNear (x - y) false cnR' cdR' rnR' rdR' :=
  Real.IsNear.subLit hx hy hcdx hcdy hrdx hrdy (by simp [numPos, numNeg]; omega)
    hcdR' hrdR' hc hr

/-- `x ≥ 0, y ≥ 0`, difference `−`: `cny·cdx = cnR + cnx·cdy`. -/
@[kernel_reduce pack] theorem Real.IsNear.subLit_ff_n {x y : ℝ}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cnR' cdR' rnR' rdR' : ℕ}
    (hx : Real.IsNear x false cnx cdx rnx rdx) (hy : Real.IsNear y false cny cdy rny rdy)
    (hnum : cny * cdx = cnR + cnx * cdy)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR' : 1 ≤ cdR') (hrdR' : 1 ≤ rdR')
    (hc : cnR * cdR' = cnR' * (cdx * cdy))
    (hr : (rnx * rdy + rny * rdx) * rdR' ≤ rnR' * (rdx * rdy)) :
    Real.IsNear (x - y) true cnR' cdR' rnR' rdR' :=
  Real.IsNear.subLit hx hy hcdx hcdy hrdx hrdy (by simp [numPos, numNeg]; omega)
    hcdR' hrdR' hc hr

/-- `x ≥ 0, y ≤ 0` (so `x − y = x + |y|`, result `+`): `cnR = cnx·cdy + cny·cdx`. -/
@[kernel_reduce pack] theorem Real.IsNear.subLit_ft {x y : ℝ}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cnR' cdR' rnR' rdR' : ℕ}
    (hx : Real.IsNear x false cnx cdx rnx rdx) (hy : Real.IsNear y true cny cdy rny rdy)
    (hnum : cnR = cnx * cdy + cny * cdx)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR' : 1 ≤ cdR') (hrdR' : 1 ≤ rdR')
    (hc : cnR * cdR' = cnR' * (cdx * cdy))
    (hr : (rnx * rdy + rny * rdx) * rdR' ≤ rnR' * (rdx * rdy)) :
    Real.IsNear (x - y) false cnR' cdR' rnR' rdR' :=
  Real.IsNear.subLit hx hy hcdx hcdy hrdx hrdy (by simp [numPos, numNeg, hnum])
    hcdR' hrdR' hc hr

/-- `x ≤ 0, y ≥ 0` (so `x − y = −(|x| + y)`, result `−`): `cnx·cdy + cny·cdx = cnR`. -/
@[kernel_reduce pack] theorem Real.IsNear.subLit_tf {x y : ℝ}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cnR' cdR' rnR' rdR' : ℕ}
    (hx : Real.IsNear x true cnx cdx rnx rdx) (hy : Real.IsNear y false cny cdy rny rdy)
    (hnum : cnR = cnx * cdy + cny * cdx)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR' : 1 ≤ cdR') (hrdR' : 1 ≤ rdR')
    (hc : cnR * cdR' = cnR' * (cdx * cdy))
    (hr : (rnx * rdy + rny * rdx) * rdR' ≤ rnR' * (rdx * rdy)) :
    Real.IsNear (x - y) true cnR' cdR' rnR' rdR' :=
  Real.IsNear.subLit hx hy hcdx hcdy hrdx hrdy (by simp [numPos, numNeg, hnum])
    hcdR' hrdR' hc hr

/-- `x ≤ 0, y ≤ 0`, difference `+` (`|y| ≥ |x|`): `cnR + cnx·cdy = cny·cdx`. -/
@[kernel_reduce pack] theorem Real.IsNear.subLit_tt_p {x y : ℝ}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cnR' cdR' rnR' rdR' : ℕ}
    (hx : Real.IsNear x true cnx cdx rnx rdx) (hy : Real.IsNear y true cny cdy rny rdy)
    (hnum : cnR + cnx * cdy = cny * cdx)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR' : 1 ≤ cdR') (hrdR' : 1 ≤ rdR')
    (hc : cnR * cdR' = cnR' * (cdx * cdy))
    (hr : (rnx * rdy + rny * rdx) * rdR' ≤ rnR' * (rdx * rdy)) :
    Real.IsNear (x - y) false cnR' cdR' rnR' rdR' :=
  Real.IsNear.subLit hx hy hcdx hcdy hrdx hrdy (by simp [numPos, numNeg]; omega)
    hcdR' hrdR' hc hr

/-- `x ≤ 0, y ≤ 0`, difference `−` (`|x| ≥ |y|`): `cnx·cdy = cnR + cny·cdx`. -/
@[kernel_reduce pack] theorem Real.IsNear.subLit_tt_n {x y : ℝ}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cnR' cdR' rnR' rdR' : ℕ}
    (hx : Real.IsNear x true cnx cdx rnx rdx) (hy : Real.IsNear y true cny cdy rny rdy)
    (hnum : cnx * cdy = cnR + cny * cdx)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR' : 1 ≤ cdR') (hrdR' : 1 ≤ rdR')
    (hc : cnR * cdR' = cnR' * (cdx * cdy))
    (hr : (rnx * rdy + rny * rdx) * rdR' ≤ rnR' * (rdx * rdy)) :
    Real.IsNear (x - y) true cnR' cdR' rnR' rdR' :=
  Real.IsNear.subLit hx hy hcdx hcdy hrdx hrdy (by simp [numPos, numNeg]; omega)
    hcdR' hrdR' hc hr

/-- `mul` with literal outputs: centre `cnR/cdR` equal to the exact product (sign `xor`), radius
`rnR/rdR`. -/
theorem Real.IsNear.mulLit {x y : ℝ} {nx ny : Bool}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cdR rnR rdR : ℕ}
    (hx : Real.IsNear x nx cnx cdx rnx rdx) (hy : Real.IsNear y ny cny cdy rny rdy)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR : 1 ≤ cdR) (hrdR : 1 ≤ rdR)
    (hc : cnx * cny * cdR = cnR * (cdx * cdy))
    (hr : (cnx * rny * cdy * rdx + cny * rnx * cdx * rdy + rnx * rny * cdx * cdy) * rdR
      ≤ rnR * (cdx * cdy * rdx * rdy)) :
    Real.IsNear (x * y) (Bool.xor nx ny) cnR cdR rnR rdR :=
  (hx.mul hy hcdx hcdy hrdx hrdy).reprLit (Nat.mul_pos hcdx hcdy)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hcdx hcdy) hrdx) hrdy) hcdR hrdR hc hr

/-! ### Sign-specialized `mulLit` variants

Four variants (one per input sign pair) baking the result sign in as a literal. -/

/-- `x ≥ 0, y ≥ 0`: result sign `+`. -/
@[kernel_reduce pack] theorem Real.IsNear.mulLit_ff {x y : ℝ}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cdR rnR rdR : ℕ}
    (hx : Real.IsNear x false cnx cdx rnx rdx) (hy : Real.IsNear y false cny cdy rny rdy)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR : 1 ≤ cdR) (hrdR : 1 ≤ rdR)
    (hc : cnx * cny * cdR = cnR * (cdx * cdy))
    (hr : (cnx * rny * cdy * rdx + cny * rnx * cdx * rdy + rnx * rny * cdx * cdy) * rdR
      ≤ rnR * (cdx * cdy * rdx * rdy)) :
    Real.IsNear (x * y) false cnR cdR rnR rdR :=
  Real.IsNear.mulLit hx hy hcdx hcdy hrdx hrdy hcdR hrdR hc hr

/-- `x ≥ 0, y ≤ 0`: result sign `−`. -/
@[kernel_reduce pack] theorem Real.IsNear.mulLit_ft {x y : ℝ}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cdR rnR rdR : ℕ}
    (hx : Real.IsNear x false cnx cdx rnx rdx) (hy : Real.IsNear y true cny cdy rny rdy)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR : 1 ≤ cdR) (hrdR : 1 ≤ rdR)
    (hc : cnx * cny * cdR = cnR * (cdx * cdy))
    (hr : (cnx * rny * cdy * rdx + cny * rnx * cdx * rdy + rnx * rny * cdx * cdy) * rdR
      ≤ rnR * (cdx * cdy * rdx * rdy)) :
    Real.IsNear (x * y) true cnR cdR rnR rdR :=
  Real.IsNear.mulLit hx hy hcdx hcdy hrdx hrdy hcdR hrdR hc hr

/-- `x ≤ 0, y ≥ 0`: result sign `−`. -/
@[kernel_reduce pack] theorem Real.IsNear.mulLit_tf {x y : ℝ}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cdR rnR rdR : ℕ}
    (hx : Real.IsNear x true cnx cdx rnx rdx) (hy : Real.IsNear y false cny cdy rny rdy)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR : 1 ≤ cdR) (hrdR : 1 ≤ rdR)
    (hc : cnx * cny * cdR = cnR * (cdx * cdy))
    (hr : (cnx * rny * cdy * rdx + cny * rnx * cdx * rdy + rnx * rny * cdx * cdy) * rdR
      ≤ rnR * (cdx * cdy * rdx * rdy)) :
    Real.IsNear (x * y) true cnR cdR rnR rdR :=
  Real.IsNear.mulLit hx hy hcdx hcdy hrdx hrdy hcdR hrdR hc hr

/-- `x ≤ 0, y ≤ 0`: result sign `+`. -/
@[kernel_reduce pack] theorem Real.IsNear.mulLit_tt {x y : ℝ}
    {cnx cdx rnx rdx cny cdy rny rdy cnR cdR rnR rdR : ℕ}
    (hx : Real.IsNear x true cnx cdx rnx rdx) (hy : Real.IsNear y true cny cdy rny rdy)
    (hcdx : 1 ≤ cdx) (hcdy : 1 ≤ cdy) (hrdx : 1 ≤ rdx) (hrdy : 1 ≤ rdy)
    (hcdR : 1 ≤ cdR) (hrdR : 1 ≤ rdR)
    (hc : cnx * cny * cdR = cnR * (cdx * cdy))
    (hr : (cnx * rny * cdy * rdx + cny * rnx * cdx * rdy + rnx * rny * cdx * cdy) * rdR
      ≤ rnR * (cdx * cdy * rdx * rdy)) :
    Real.IsNear (x * y) false cnR cdR rnR rdR :=
  Real.IsNear.mulLit hx hy hcdx hcdy hrdx hrdy hcdR hrdR hc hr

/-- Round an enclosure's centre down to a coarser dyadic `cn'/cd' ≤ cn/cd` and inflate the radius by
the drop `δ = cn/cd − cn'/cd'`. -/
@[kernel_reduce pack]
theorem Real.IsNear.recentre {x : ℝ} {n : Bool} {cn cd rn rd cn' cd' rn' rd' : ℕ}
    (h : Real.IsNear x n cn cd rn rd)
    (hcd : 1 ≤ cd) (hcd' : 1 ≤ cd') (hrd : 1 ≤ rd) (hrd' : 1 ≤ rd')
    (hfloor : cn' * cd ≤ cn * cd')
    (hrad : (rn * (cd * cd') + (cn * cd' - cn' * cd) * rd) * rd' ≤ rn' * (rd * (cd * cd'))) :
    Real.IsNear x n cn' cd' rn' rd' := by
  have hcdR : (0:ℝ) < cd := Nat.cast_pos.mpr hcd
  have hcd'R : (0:ℝ) < cd' := Nat.cast_pos.mpr hcd'
  have hrdR : (0:ℝ) < rd := Nat.cast_pos.mpr hrd
  have hrd'R : (0:ℝ) < rd' := Nat.cast_pos.mpr hrd'
  have hnn : (0:ℝ) ≤ (cn : ℝ) / cd - (cn' : ℝ) / cd' := by
    have : (cn' : ℝ) / cd' ≤ (cn : ℝ) / cd := by
      rw [div_le_div_iff₀ hcd'R hcdR]; exact_mod_cast hfloor
    linarith
  have hmagdiff : |sfrac n cn cd - sfrac n cn' cd'| = (cn : ℝ) / cd - (cn' : ℝ) / cd' := by
    have hsdiff : sfrac n cn cd - sfrac n cn' cd'
        = (if n then -1 else 1) * ((cn : ℝ) / cd - (cn' : ℝ) / cd') := by
      simp only [sfrac]; ring
    rw [hsdiff, abs_mul]; cases n <;> simp [abs_of_nonneg hnn]
  have hkey : (rn : ℝ) / rd + ((cn : ℝ) / cd - (cn' : ℝ) / cd') ≤ (rn' : ℝ) / rd' := by
    rw [div_sub_div _ _ (ne_of_gt hcdR) (ne_of_gt hcd'R),
      div_add_div _ _ (ne_of_gt hrdR) (by positivity), div_le_div_iff₀ (by positivity) hrd'R]
    have hcast : ((cn : ℝ) * cd' - cd * cn') = ((cn * cd' - cn' * cd : ℕ) : ℝ) := by
      rw [Nat.cast_sub hfloor]; push_cast; ring
    rw [hcast]
    have h2 : (((rn * (cd * cd') + (cn * cd' - cn' * cd) * rd) * rd' : ℕ) : ℝ)
            ≤ ((rn' * (rd * (cd * cd')) : ℕ) : ℝ) := by exact_mod_cast hrad
    push_cast at h2 ⊢
    nlinarith [h2]
  simp only [Real.IsNear] at h ⊢
  calc |x - sfrac n cn' cd'|
      ≤ |x - sfrac n cn cd| + |sfrac n cn cd - sfrac n cn' cd'| := abs_sub_le _ _ _
    _ ≤ (rn : ℝ) / rd + ((cn : ℝ) / cd - (cn' : ℝ) / cd') := by
      rw [hmagdiff]; exact add_le_add h le_rfl
    _ ≤ (rn' : ℝ) / rd' := hkey

/-- `Real.IsNear.recentre` with its six side conditions packed into `recentreOk` by hand; the
compiled `Native` checker evaluates `recentreOk`. The kernel-checked builder cites
`Real.IsNear.recentre.raw`, whose generated check `Real.IsNear.recentre.ok` is the same term. -/
theorem Real.IsNear.recentre' {x : ℝ} {n : Bool} {cn cd rn rd cn' cd' rn' rd' : ℕ}
    (h : Real.IsNear x n cn cd rn rd)
    (hs : recentreOk cn cd rn rd cn' cd' rn' rd' = true) :
    Real.IsNear x n cn' cd' rn' rd' := by
  simp only [recentreOk, beq_iff_eq] at hs
  obtain ⟨z1, hs⟩ := Nat.add_eq_zero_iff.mp hs
  obtain ⟨z2, hs⟩ := Nat.add_eq_zero_iff.mp hs
  obtain ⟨z3, hs⟩ := Nat.add_eq_zero_iff.mp hs
  obtain ⟨z4, hs⟩ := Nat.add_eq_zero_iff.mp hs
  obtain ⟨z5, z6⟩ := Nat.add_eq_zero_iff.mp hs
  exact Real.IsNear.recentre h (Nat.le_of_sub_eq_zero z1) (Nat.le_of_sub_eq_zero z2)
    (Nat.le_of_sub_eq_zero z3) (Nat.le_of_sub_eq_zero z4) (Nat.le_of_sub_eq_zero z5)
    (Nat.le_of_sub_eq_zero z6)

end Enclosure
