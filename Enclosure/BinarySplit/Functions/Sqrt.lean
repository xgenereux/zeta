/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Enclosure
public import Mathlib.Analysis.Real.Sqrt

/-!
# Certified `IsNear` enclosure for `√(N/M)` by squaring (everything as `ℕ`)

A dyadic enclosure `[a/Q, b/Q]` of `√(N/M)` is certified by squaring: `a²·M ≤ N·Q²` and
`N·Q² ≤ b²·M` are pure-`ℕ` comparisons.
-/
@[expose] public section


namespace BSN
open Enclosure

/-- `IsNear` enclosure of `√(N/M)` from the squaring conditions `a²·M ≤ N·Q²` and `N·Q² ≤ b²·M`:
centre `(a+b)/(2Q)`, radius `(b−a)/(2Q)`. -/
@[kernel_reduce] theorem sqrt_enclosure (N M a b Q : ℕ)
    (hM : 1 ≤ M) (hQ : 1 ≤ Q) (hab : a ≤ b)
    (hlo : a ^ 2 * M ≤ N * Q ^ 2) (hhi : N * Q ^ 2 ≤ b ^ 2 * M) :
    Real.IsNear (Real.sqrt ((N : ℝ) / M)) false (a + b) (2 * Q) (b - a) (2 * Q) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hQ2 : (0 : ℝ) < (Q : ℝ) ^ 2 := pow_pos hQr 2
  have hlo' : ((a : ℝ) / Q) ^ 2 ≤ (N : ℝ) / M := by
    rw [div_pow, div_le_div_iff₀ hQ2 hMr]; exact_mod_cast hlo
  have hhi' : (N : ℝ) / M ≤ ((b : ℝ) / Q) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hMr hQ2]; exact_mod_cast hhi
  have h1 : (a : ℝ) / Q ≤ Real.sqrt ((N : ℝ) / M) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (a : ℝ) / Q)]
    exact Real.sqrt_le_sqrt hlo'
  have h2 : Real.sqrt ((N : ℝ) / M) ≤ (b : ℝ) / Q := by
    calc Real.sqrt ((N : ℝ) / M)
        ≤ Real.sqrt (((b : ℝ) / Q) ^ 2) := Real.sqrt_le_sqrt hhi'
      _ = (b : ℝ) / Q := Real.sqrt_sq (by positivity)
  have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := Nat.cast_sub hab
  have hc1 : ((a : ℝ) + b) / (2 * Q) - ((b : ℝ) - a) / (2 * Q) = (a : ℝ) / Q := by field_simp; ring
  have hc2 : ((a : ℝ) + b) / (2 * Q) + ((b : ℝ) - a) / (2 * Q) = (b : ℝ) / Q := by field_simp; ring
  rw [Real.IsNear, sfrac_false_div, abs_le]
  push_cast [hcast]
  exact ⟨by linarith [h1, hc1], by linarith [h2, hc2]⟩

end BSN
