/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Enclosure.BinarySplit.Basic
public import Enclosure.BinarySplit.Reduce.Sin
public import Enclosure.Complex
public import Zeta.Zeros.HardyZ
public import Zeta.Gram.Block
public import Zeta.EulerMaclaurin.ErrorBound
public import Zeta.RiemannSiegel.FirstOrder
public import Zeta.Analysis.Complex.Arg
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The Euler–Maclaurin Hardy `Z` approximants, and the identities the enclosures certify

Identities connecting the Euler–Maclaurin and Riemann–Siegel Hardy `Z` approximants and their
error bounds to the shapes the enclosure builders assemble: the folding identity for the zeta
approximant, the real-part expansion behind the Hardy `Z` value, named partial sums with their
peel steps, the one-step main-sum lemmas, and the Riemann–Siegel correction and error-bound
renames.

Everything here is `∀`-quantified mathematics; the per-instance work (rectangles, radii, kernel
checks) lives in the metaprogram layer.
-/
@[expose] public section


open scoped Nat

namespace Enclosure

/-- Rectangle identity for `(n:ℂ)^s` (`n > 0`, `s = σ + i·t`):
`(↑n)^s = ⟨exp(σ·log n)·cos(t·log n), exp(σ·log n)·sin(t·log n)⟩`. -/
theorem natCast_cpow_eq (n : ℕ) (hn : 0 < n) (σ t : ℝ) :
    ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) =
      ⟨Real.exp (σ * Real.log n) * Real.cos (t * Real.log n),
       Real.exp (σ * Real.log n) * Real.sin (t * Real.log n)⟩ := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log (by positivity)]
  have hstd : ((Real.log n : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)
            = ((Real.log n * σ : ℝ) : ℂ) + ((Real.log n * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [Complex.cpow_def_of_ne_zero hn0, hlog, hstd]
  apply Complex.ext
  · rw [Complex.exp_re]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      add_zero, mul_one]
    congr 1 <;> congr 1 <;> ring
  · rw [Complex.exp_im]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      add_zero, mul_one]
    congr 1 <;> congr 1 <;> ring

/-- Boolean check, cleared of denominators, that `|(XP − XN)/Xd − (YP − YN)/Yd| ≤ δn/δd`. The
kernel evaluates `natAbsSubLe.raw`, spelled with `Nat.mul`/`Nat.add`/`Nat.ble` so that a
`reflBoolTrue` check never unfolds an arithmetic instance. -/
@[kernel_reduce] def natAbsSubLe (XP XN Xd YP YN Yd δn δd : ℕ) : Bool :=
  (XP * Yd + YN * Xd) * δd ≤ δn * (Xd * Yd) + (XN * Yd + YP * Xd) * δd &&
    (YP * Xd + XN * Yd) * δd ≤ δn * (Xd * Yd) + (YN * Xd + XP * Yd) * δd

/-- The real inequality a `natAbsSubLe` check certifies. -/
theorem abs_sub_le_of_natAbsSubLe {XP XN Xd YP YN Yd δn δd : ℕ}
    (hXd : 0 < Xd) (hYd : 0 < Yd) (hδd : 0 < δd)
    (h : natAbsSubLe XP XN Xd YP YN Yd δn δd = true) :
    |((XP : ℝ) - XN) / Xd - ((YP : ℝ) - YN) / Yd| ≤ (δn : ℝ) / δd := by
  simp only [natAbsSubLe, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hX : (0 : ℝ) < Xd := by exact_mod_cast hXd
  have hY : (0 : ℝ) < Yd := by exact_mod_cast hYd
  have hδ : (0 : ℝ) < δd := by exact_mod_cast hδd
  have h1' : ((XP : ℝ) * Yd + YN * Xd) * δd ≤ δn * (Xd * Yd) + (XN * Yd + YP * Xd) * δd := by
    exact_mod_cast h1
  have h2' : ((YP : ℝ) * Xd + XN * Yd) * δd ≤ δn * (Xd * Yd) + (YN * Xd + XP * Yd) * δd := by
    exact_mod_cast h2
  have e : ((XP : ℝ) - XN) / Xd - ((YP : ℝ) - YN) / Yd
      = ((XP : ℝ) * Yd + YN * Xd - (XN * Yd + YP * Xd)) / (Xd * Yd) := by
    field_simp
    ring
  have hXY : (0 : ℝ) < Xd * Yd := mul_pos hX hY
  rw [e, abs_div, abs_of_pos hXY, div_le_div_iff₀ hXY hδ]
  rcases abs_cases ((XP : ℝ) * Yd + YN * Xd - (XN * Yd + YP * Xd)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [h] <;> nlinarith

end Enclosure

namespace BSN
open Enclosure

open Complex

/-- The strengthened Hardy `Z` error bound: the theta Stirling error times the approximant
modulus, plus `zetaRemainderBound`. It dominates `hardyZErrorBoundEM`. -/
noncomputable abbrev hardyZErrorBoundStrong (M N : ℕ) (t : ℝ) : ℝ :=
  riemannSiegelThetaStirlingErrorBound M (thetaShift M)
      * ‖zetaApproximant (1 / 2 + Complex.I * t) M N‖
    + zetaRemainderBound (1 / 2 + Complex.I * t) M N

/-- `hardyZErrorBoundStrong` dominates `hardyZErrorBoundEM`; in the generated `.raw`, `1 ≤ N` is a
`Nat.ble` check so the kernel decides it. -/
@[kernel_reduce] theorem hardyZErrorBoundEM_le_strong (M N : ℕ) (t : ℝ) (hN : 1 ≤ N) :
    hardyZErrorBoundEM M N t ≤ hardyZErrorBoundStrong M N t := by
  have hs : -(2 * M + 1 : ℝ) < (1 / 2 + Complex.I * (t : ℂ)).re := by
    have hre : (1 / 2 + Complex.I * (t : ℂ)).re = 1 / 2 := by simp
    rw [hre]
    have : (0 : ℝ) ≤ 2 * M + 1 := by positivity
    linarith
  exact add_le_add le_rfl (norm_zetaRemainder_le _ M N hN hs)

/-- `lt_of_le_of_lt` with every argument explicit. -/
theorem gt_trans_le (x s b : ℝ) (hle : b ≤ s) (h : x > s) : x > b := lt_of_le_of_lt hle h

/-! ### The identities the builders certify against -/

/-- `Re(e^{iθ}·ζ) = cos θ·Re ζ − sin θ·Im ζ`, the quantity the Hardy `Z` assembly encloses. -/
theorem re_exp_mul (θ : ℝ) (ζ : ℂ) :
    (Complex.exp (Complex.I * (θ : ℂ)) * ζ).re = Real.cos θ * ζ.re - Real.sin θ * ζ.im := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_im]

/-- The folding identity: `ζ̃` is the head sum plus `N^{-s}` times a single multiplier (rational
when `s` is), the shape `mkZetaApproxCNear` assembles. -/
theorem zetaApproximant_eq_folded (s : ℂ) (M N : ℕ) (hN : 0 < N) :
    zetaApproximant s M N
      = (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s))
        + (N : ℂ) ^ (-s) * ((N : ℂ) / (s - 1) + 1 / 2
            + ∑ k ∈ Finset.Icc 1 M,
                ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
                  * (ascPochhammer ℂ (2 * k - 1)).eval s * ((N : ℂ) ^ (2 * k - 1))⁻¹) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1s : (N : ℂ) ^ (1 - s) = (N : ℂ) * (N : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hN0, Complex.cpow_one]
  have hks : ∀ k : ℕ, (N : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ))
      = (N : ℂ) ^ (-s) * ((N : ℂ) ^ (2 * k - 1))⁻¹ := fun k => by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hN0]
    congr 1
    rw [Complex.cpow_neg, Complex.cpow_natCast]
  have hsum : (∑ k ∈ Finset.Icc 1 M,
        ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
          * (ascPochhammer ℂ (2 * k - 1)).eval s * (N : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ)))
      = (N : ℂ) ^ (-s) * ∑ k ∈ Finset.Icc 1 M,
          ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
            * (ascPochhammer ℂ (2 * k - 1)).eval s * ((N : ℂ) ^ (2 * k - 1))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hks k]
    ring
  rw [zetaApproximant, h1s, hsum]
  ring

/-! ### Leaf values in rectangle form

Each exact complex leaf of the approximants (`s`, `s + n`, `w + j`, plain constants) equals an
explicit `⟨sfrac, sfrac⟩` pair, so a radius-zero constant rectangle names it through
`Complex.IsNear.of_eq`. The component numerators stay symbolic ℕ arithmetic, which the kernel
evaluates at literal instantiations. -/

/-- The critical-line point `s = ½ + i·t` in rectangle form, for a recognised rational `t`. -/
@[kernel_reduce] theorem s_crit_mk (t : ℝ) (tneg : Bool) (tn td : ℕ) (ht : t = sfrac tneg tn td) :
    (1 / 2 + Complex.I * (t : ℂ)) = ⟨sfrac false 1 2, sfrac tneg tn td⟩ := by
  subst ht
  apply Complex.ext <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, sfrac_false_div]

/-- The shifted critical-line point `s + n = (1+2n)/2 + i·t` in rectangle form. -/
@[kernel_reduce]
theorem s_add_nat_mk (t : ℝ) (tneg : Bool) (tn td n : ℕ) (ht : t = sfrac tneg tn td) :
    (1 / 2 + Complex.I * (t : ℂ)) + (n : ℂ)
      = ⟨sfrac false (1 + 2 * n) 2, sfrac tneg tn td⟩ := by
  subst ht
  apply Complex.ext <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, sfrac_false_div]
  ring

/-- The shifted Stirling point `w + j = ¼ + i·t/2 + j = ((1+4j)·td)/(4·td) + i·(tn/(2·td))` in
rectangle form (`td > 0`), over the denominators the `cLogNear` call uses. -/
@[kernel_reduce] theorem w_shift_mk (t : ℝ) (tneg : Bool) (tn td j : ℕ) (ht : t = sfrac tneg tn td)
    (htd : 1 ≤ td) :
    1 / 4 + Complex.I * ((t : ℂ) / 2) + (j : ℂ)
      = ⟨sfrac false ((1 + 4 * j) * td) (4 * td), sfrac tneg (2 * tn) (4 * td)⟩ := by
  subst ht
  have htdR : (0 : ℝ) < td := Nat.cast_pos.mpr htd
  apply Complex.ext
  · simp [Complex.add_re, Complex.mul_re, sfrac_false_div]
    field_simp
  · cases tneg <;> simp [Complex.add_im, Complex.mul_im, sfrac] <;> field_simp <;> ring

/-- Base of the Pochhammer chain stepped by `ascPochhammer_succ_eval_c`. In the generated
`.raw` the index is a raw literal, matching the step lemma, so the renames stay syntactic. -/
@[kernel_reduce] theorem ascPochhammer_one_eval (s : ℂ) : (ascPochhammer ℂ 1).eval s = s := by
  rw [ascPochhammer_one, Polynomial.eval_X]

/-- `ascPochhammer_succ_eval` over `ℂ` at a literal successor index `b` (tied by a `Nat.beq` check
in `.raw`, not `n + 1`), so the next step's `of_eq` compares syntactically instead of unfolding the
numeral into the ℂ multiplication instances. -/
@[kernel_reduce] theorem ascPochhammer_succ_eval_c (n b : ℕ) (s : ℂ) (hb : b = n + 1) :
    (ascPochhammer ℂ b).eval s = (ascPochhammer ℂ n).eval s * (s + n) := by
  subst hb
  exact ascPochhammer_succ_eval n s

/-- `0 : ℂ` in rectangle form (the empty-sum base of a named complex sum). -/
theorem complex_zero_mk : (0 : ℂ)
    = ⟨sfrac false 0 1, sfrac false 0 1⟩ := by
  apply Complex.ext <;> simp [sfrac]

/-! ### Naming the zeta approximant

The folded form is assembled leaf-by-leaf: `n^{-s}` rectangles renamed through `cpow_neg_s_mk`
(whose right side is the exact expression the cpow builder produces), the two sums unfolded
term-at-a-time through the `*_base`/`*_succ` lemmas (which carry the summand lambdas, so the
metaprogram never constructs one), and the exact leaves (`N/(s-1)`, `1/2`, the Bernoulli
coefficients, the integer-power reciprocals) in rectangle form. -/

/-- `n^{-s}` at `s = ½ + i·t` in the exact rectangle shape the cpow builder assembles:
magnitude `√(1/n)`, `cos` of the positive phase `t·log(n/1)`, `sin` negated. -/
@[kernel_reduce] theorem cpow_neg_s_mk (t : ℝ) (tn td n : ℕ) (ht : t = sfrac false tn td)
    (hn : 1 ≤ n) :
    (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ)))
      = ⟨(Real.sqrt (n : ℝ))⁻¹
            * Real.cos (sfrac false tn td * Real.log (sfrac false n 1)),
         (Real.sqrt (n : ℝ))⁻¹
            * -Real.sin (sfrac false tn td * Real.log (sfrac false n 1))⟩ := by
  have hn' : 0 < n := hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp : -(1 / 2 + Complex.I * (t : ℂ))
      = ((-(1/2) : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, natCast_cpow_eq n hn' (-(1/2)) (-t)]
  have hmag : Real.exp (-(1 / 2 * Real.log n)) = (Real.sqrt (n : ℝ))⁻¹ := by
    have h1 : ((1 : ℝ) / (n : ℝ)) = Real.exp (-Real.log n) := by
      rw [one_div, Real.exp_neg, Real.exp_log hnR]
    have h2 : Real.exp (-(1 / 2 * Real.log n)) = Real.sqrt (1 / (n : ℝ)) := by
      rw [h1, ← Real.exp_half]
      congr 1
      ring
    rw [h2, one_div, Real.sqrt_inv]
  have hlogsfrac : Real.log (sfrac false n 1) = Real.log n := by
    rw [sfrac_false_div]; simp
  subst ht
  apply Complex.ext <;>
    simp only [hlogsfrac, neg_mul, Real.cos_neg, Real.sin_neg, hmag]

/-- The empty head sum (`N = 1`), in rectangle form. -/
theorem head_sum_base (s : ℂ) :
    (∑ n ∈ Finset.Ico (1 : ℕ) 1, (n : ℂ) ^ (-s))
        = ⟨sfrac false 0 1, sfrac false 0 1⟩ := by
  rw [Finset.Ico_self, Finset.sum_empty]
  exact complex_zero_mk

/-- Peel the top term off the head sum: `∑_{Ico 1 (a+1)} = ∑_{Ico 1 a} + a^{-s}` (`1 ≤ a`). -/
theorem head_sum_succ (s : ℂ) (a b : ℕ) (hb : b = a + 1) (ha : 1 ≤ a) :
    (∑ n ∈ Finset.Ico 1 b, (n : ℂ) ^ (-s))
      = (∑ n ∈ Finset.Ico 1 a, (n : ℂ) ^ (-s)) + (a : ℂ) ^ (-s) := by
  subst hb
  exact Finset.sum_Ico_succ_top ha _

/-- The head partial sum as a named value, so the peel-step statements carry `headSumC s N`
rather than the `Finset.sum` tree, which the kernel then walks once (at `head_sum_c_eq`). -/
noncomputable def headSumC (s : ℂ) (N : ℕ) : ℂ := ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)

/-- `head_sum_base` over the named partial sum (in `.raw`: a raw-literal index, matching the peel
steps). -/
@[kernel_reduce] theorem head_sum_c_base (s : ℂ) :
    headSumC s 1 = ⟨sfrac false 0 1, sfrac false 0 1⟩ :=
  head_sum_base s

/-- `head_sum_succ` over the named partial sum. -/
@[kernel_reduce] theorem head_sum_c_succ (s : ℂ) (a b : ℕ) (hb : b = a + 1) (ha : 1 ≤ a) :
    headSumC s b = headSumC s a + (a : ℂ) ^ (-s) :=
  head_sum_succ s a b hb ha

/-- The head sum at `N = 2` is `1`, in rectangle form: the seed of the head accumulation. -/
@[kernel_reduce] theorem head_sum_c_two (s : ℂ) :
    headSumC s 2 = ⟨sfrac false 1 1, sfrac false 0 1⟩ := by
  rw [head_sum_c_succ s 1 2 rfl le_rfl, head_sum_c_base, Nat.cast_one, Complex.one_cpow]
  apply Complex.ext <;> simp [sfrac]

/-- `headSumC` as its `Finset.sum`. -/
@[kernel_reduce] theorem head_sum_c_eq (s : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) = headSumC s N := rfl

/-- The empty Bernoulli tail (`M = 0`), in rectangle form (in `.raw`: a raw-literal upper bound). -/
@[kernel_reduce] theorem bern_sum_base (s : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.Icc (1 : ℕ) 0,
        ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
          * (ascPochhammer ℂ (2 * k - 1)).eval s * ((N : ℂ) ^ (2 * k - 1))⁻¹)
      = ⟨sfrac false 0 1, sfrac false 0 1⟩ := by
  have hIcc : Finset.Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by omega)
  rw [hIcc, Finset.sum_empty]
  exact complex_zero_mk

/-- Peel the top term off the Bernoulli tail: `∑_{Icc 1 (m+1)} = ∑_{Icc 1 m} + F (m+1)`. The
exponent is a literal `e = 2b − 1` tied by a `Nat.beq` check in `.raw`, so the kernel does not
reduce `2b − 1` at every peel. -/
@[kernel_reduce] theorem bern_sum_succ (s : ℂ) (N m b e : ℕ) (hb : b = m + 1) (he : e + 1 = 2 * b) :
    (∑ k ∈ Finset.Icc 1 b,
        ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
          * (ascPochhammer ℂ (2 * k - 1)).eval s * ((N : ℂ) ^ (2 * k - 1))⁻¹)
      = (∑ k ∈ Finset.Icc 1 m,
          ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
            * (ascPochhammer ℂ (2 * k - 1)).eval s * ((N : ℂ) ^ (2 * k - 1))⁻¹)
        + ((bernoulli (2 * b) : ℝ) / ((2 * b)! : ℝ) : ℂ)
            * (ascPochhammer ℂ e).eval s * ((N : ℂ) ^ e)⁻¹ := by
  subst hb
  have he' : e = 2 * (m + 1) - 1 := by omega
  subst he'
  exact Finset.sum_Icc_succ_top (by omega) _

/-- `1/2 : ℂ` in rectangle form. -/
@[kernel_reduce] theorem half_c_mk : (1 / 2 : ℂ) = ⟨sfrac false 1 2, sfrac false 0 1⟩ := by
  apply Complex.ext
  · simp [sfrac]
  · simp [sfrac]

/-- `N/(s-1)` at `s = ½ + i·t` in rectangle form: both components negative for `t > 0`, over
the common denominator `td² + 4tn²`. -/
@[kernel_reduce] theorem N_div_s_sub_one_mk (t : ℝ) (tn td N : ℕ) (ht : t = sfrac false tn td)
    (htn : 1 ≤ tn) (htd : 1 ≤ td) :
    (N : ℂ) / ((1 / 2 + Complex.I * (t : ℂ)) - 1)
      = ⟨sfrac true (2 * N * (td * td)) (td * td + 4 * (tn * tn)),
         sfrac true (4 * N * (tn * td)) (td * td + 4 * (tn * tn))⟩ := by
  subst ht
  have h1 : (0 : ℝ) < tn := Nat.cast_pos.mpr htn
  have h2 : (0 : ℝ) < td := Nat.cast_pos.mpr htd
  have hw : ((1 / 2 + Complex.I * ((sfrac false tn td : ℝ) : ℂ)) - 1)
      = ⟨-(1/2), (tn : ℝ) / td⟩ := by
    apply Complex.ext
    · simp [sfrac_false_div]
      norm_num
    · simp [sfrac_false_div]
  rw [hw]
  have hns : Complex.normSq ⟨-(1/2), (tn : ℝ) / td⟩ = 1/4 + (tn : ℝ)^2 / (td : ℝ)^2 := by
    rw [Complex.normSq_mk]
    ring
  apply Complex.ext
  · rw [Complex.div_re, hns]
    simp [sfrac]
    field_simp
    ring
  · rw [Complex.div_im, hns]
    simp [sfrac]
    field_simp

/-- `((N:ℂ)^m)⁻¹` in rectangle form (`N > 0`), with the power `P = N^m` a literal field. The
builder evaluates `N^m` once, in a sealed `e = v` lemma, and passes that as `hP`, which `keep`
leaves an equation in the generated statement. -/
@[kernel_reduce keep hP] theorem natCast_pow_inv_mk (N m P : ℕ) (hP : N ^ m = P) (_hN : 1 ≤ N) :
    ((N : ℂ) ^ m)⁻¹ = ⟨sfrac false 1 P, sfrac false 0 1⟩ := by
  obtain rfl := hP
  have h : ((N : ℂ) ^ m)⁻¹ = (((N ^ m : ℕ) : ℝ) : ℂ)⁻¹ := by push_cast; ring
  rw [h, ← Complex.ofReal_inv]
  apply Complex.ext
  · rw [Complex.ofReal_re, sfrac_false_div, Nat.cast_one, one_div]
  · rw [Complex.ofReal_im]
    simp [sfrac]

/-- The factorial by structural recursion. The kernel evaluates the generated `factNat.raw`, a
direct `Nat.rec` over `Nat.mul`, so value checks stay on the `reduce_nat` fast path; `factNat_eq`
relates it to `Nat.factorial`. -/
@[kernel_reduce] def factNat : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * factNat k

theorem factNat_eq (n : ℕ) : factNat n = Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h : factNat (k + 1) = (k + 1) * factNat k := rfl
    rw [h, ih, Nat.factorial_succ]

/-- The Bernoulli coefficient `(bernoulli 2k)/(2k)!` as a real-cast rectangle, given the
Bernoulli value in `sfrac` form and the factorial as a literal (`hF`, like `hP` in
`natCast_pow_inv_mk`). -/
@[kernel_reduce keep hF] theorem bern_coeff_mk (k bn bd F : ℕ) (bneg : Bool)
    (hB : (bernoulli (2 * k) : ℝ) = sfrac bneg bn bd)
    (hF : factNat (2 * k) = F) (hbd : 1 ≤ bd) :
    ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ) = ⟨sfrac bneg bn (bd * F), sfrac false 0 1⟩ := by
  obtain rfl := hF
  simp only [factNat_eq]
  have hbdR : (0 : ℝ) < bd := Nat.cast_pos.mpr hbd
  have hFR : (0 : ℝ) < ((2 * k)! : ℝ) := by exact_mod_cast (2 * k).factorial_pos
  rw [← Complex.ofReal_div]
  apply Complex.ext
  · rw [Complex.ofReal_re, hB]
    simp only [sfrac]
    cases bneg <;> (simp; field_simp)
  · rw [Complex.ofReal_im]
    simp [sfrac]

/-- The folding identity as the builder cites it (`.raw`: a `Nat.ble` hypothesis, raw literals). -/
@[kernel_reduce] theorem zetaApproximant_eq_folded' (s : ℂ) (M N : ℕ) (hN : 1 ≤ N) :
    zetaApproximant s M N
      = (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s))
        + (N : ℂ) ^ (-s) * ((N : ℂ) / (s - 1) + 1 / 2
            + ∑ k ∈ Finset.Icc 1 M,
                ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
                  * (ascPochhammer ℂ (2 * k - 1)).eval s * ((N : ℂ) ^ (2 * k - 1))⁻¹) :=
  zetaApproximant_eq_folded s M N hN

/-! ### Naming the theta approximant

The Stirling value at `z = w + N`, the log sum over `w + j`, and the `(t/2)·log π` correction,
each in the shapes the builders assemble. The `w`-powers `z^{1−2k}` route through the named
inverse of the natural power. -/

/-- `w + 0 − ½` in rectangle form (`td > 0`): the `N = 0` case of `w_sub_half_mk`, whose
numerator `4N − 1` truncates in `ℕ`, so here the sign flag carries the minus. -/
@[kernel_reduce] theorem w_sub_half_zero_mk (t : ℝ) (tneg : Bool) (tn td : ℕ)
    (ht : t = sfrac tneg tn td) (htd : 1 ≤ td) :
    (1 / 4 + Complex.I * ((t : ℂ) / 2) + ((0 : ℕ) : ℂ)) - 1 / 2
      = ⟨sfrac true td (4 * td), sfrac tneg (2 * tn) (4 * td)⟩ := by
  rw [w_shift_mk t tneg tn td 0 ht htd]
  have htdR : (0 : ℝ) < td := Nat.cast_pos.mpr htd
  apply Complex.ext
  · simp only [mul_zero, add_zero, one_mul, sfrac_false_div, Nat.cast_mul, Nat.cast_ofNat, one_div,
      sub_re, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self', sfrac_true_div]
    all_goals (field_simp; try ring)
  · simp

/-- `w + N − ½` in rectangle form (`N ≥ 1`, `td > 0`). -/
@[kernel_reduce]
theorem w_sub_half_mk (t : ℝ) (tneg : Bool) (tn td N : ℕ) (ht : t = sfrac tneg tn td)
    (htd : 1 ≤ td) (hN : 1 ≤ N) :
    (1 / 4 + Complex.I * ((t : ℂ) / 2) + (N : ℂ)) - 1 / 2
      = ⟨sfrac false ((4 * N - 1) * td) (4 * td), sfrac tneg (2 * tn) (4 * td)⟩ := by
  have hN' : 0 < N := hN
  rw [w_shift_mk t tneg tn td N ht htd]
  have htdR : (0 : ℝ) < td := Nat.cast_pos.mpr htd
  apply Complex.ext
  · simp only [sfrac_false_div, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, one_div,
      sub_re, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self']
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * N)]
    push_cast
    field_simp
    ring
  · simp

/-- The `log(2π)` argument in the shape the enclosure carries (`2` as the constant `sfrac`). -/
@[kernel_reduce] theorem log_two_pi_eq : Real.log (2 * Real.pi)
    = Real.log (sfrac false 2 1 * Real.pi) := by
  norm_num [sfrac]

/-- `t/2` in the constant's `sfrac` shape. -/
@[kernel_reduce] theorem t_half_eq (t : ℝ) (tneg : Bool) (tn td : ℕ) (ht : t = sfrac tneg tn td) :
    t / 2 = sfrac tneg tn (2 * td) := by
  subst ht
  cases tneg <;> simp [sfrac] <;> ring

/-- The Stirling coefficient `bernoulli(2k)/(2k(2k−1))` in rectangle form (`k ≥ 1`). -/
@[kernel_reduce] theorem stirling_coeff_mk (k bn bd : ℕ) (bneg : Bool)
    (hB : (bernoulli (2 * k) : ℝ) = sfrac bneg bn bd)
    (hk : 1 ≤ k) (hbd : 1 ≤ bd) :
    (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1))
      = ⟨sfrac bneg bn (bd * (2 * k * (2 * k - 1))),
         sfrac false 0 1⟩ := by
  have hk' : 0 < k := hk
  have hbdR : (0 : ℝ) < bd := Nat.cast_pos.mpr hbd
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : (2 * (k : ℂ) * (2 * (k : ℂ) - 1)) = (((2 * k * (2 * k - 1) : ℕ) : ℝ) : ℂ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    ring
  have hn : (bernoulli (2 * k) : ℂ) = ((bernoulli (2 * k) : ℝ) : ℂ) := by
    push_cast
    ring
  have hdR : (0 : ℝ) < ((2 * k * (2 * k - 1) : ℕ) : ℝ) := by
    have h1 : 0 < 2 * k * (2 * k - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast h1
  rw [hn, hd, ← Complex.ofReal_div]
  apply Complex.ext
  · rw [Complex.ofReal_re, hB]
    simp only [sfrac]
    cases bneg <;> (simp; field_simp)
  · rw [Complex.ofReal_im]
    simp [sfrac]

/-- `w^(1−2k : ℤ)` as the inverse of the natural power (`k ≥ 1`). The exponent is a literal `e`
tied by a `Nat.beq` check in `.raw`, so the rename against the built power is syntactic rather than
unfolding `Complex.inv`. -/
@[kernel_reduce] theorem zpow_one_sub_two_mul (w : ℂ) (k e : ℕ) (hk : 1 ≤ k) (he : e + 1 = 2 * k) :
    w ^ (1 - 2 * (k : ℤ)) = (w ^ e)⁻¹ := by
  have hk' : 0 < k := hk
  have he' : e = 2 * k - 1 := by omega
  subst he'
  have h : (1 - 2 * (k : ℤ)) = -(((2 * k - 1 : ℕ) : ℤ)) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    ring
  rw [h, zpow_neg, zpow_natCast]

/-- `w^(m+1) = w^m · w`, with the exponent a literal. -/
@[kernel_reduce] theorem pow_succ_c (w : ℂ) (m b : ℕ) (hb : b = m + 1) :
    w ^ b = w ^ m * w := by
  subst hb
  exact pow_succ w m

/-- `w^1 = w`; in `.raw` at a raw-literal exponent, matching the `pow_succ_c` chain (an `OfNat`
exponent would make the first rename unfold `Monoid.npow`). -/
@[kernel_reduce] theorem pow_one_c (w : ℂ) : w ^ 1 = w := pow_one w

/-- The empty Stirling correction sum, in rectangle form (in `.raw`: a raw-literal upper bound). -/
@[kernel_reduce] theorem stirling_sum_base (w : ℂ) :
    (∑ k ∈ Finset.Icc (1 : ℕ) 0,
        (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1)) * w ^ (1 - 2 * (k : ℤ)))
      = ⟨sfrac false 0 1, sfrac false 0 1⟩ := by
  have hIcc : Finset.Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by omega)
  rw [hIcc, Finset.sum_empty]
  exact complex_zero_mk

/-- Peel the top term off the Stirling correction sum. -/
@[kernel_reduce] theorem stirling_sum_succ (w : ℂ) (m b : ℕ) (hb : b = m + 1) :
    (∑ k ∈ Finset.Icc (1 : ℕ) b,
        (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1)) * w ^ (1 - 2 * (k : ℤ)))
      = (∑ k ∈ Finset.Icc (1 : ℕ) m,
          (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1)) * w ^ (1 - 2 * (k : ℤ)))
        + (bernoulli (2 * b) : ℂ) / (2 * (b : ℂ) * (2 * (b : ℂ) - 1)) * w ^ (1 - 2 * (b : ℤ)) := by
  subst hb
  exact Finset.sum_Icc_succ_top (by omega) _

/-- The empty log sum, in rectangle form. -/
theorem log_sum_base (t : ℝ) :
    (∑ j ∈ Finset.range 0, Complex.log (1 / 4 + Complex.I * ((t : ℂ) / 2) + (j : ℂ)))
      = ⟨sfrac false 0 1, sfrac false 0 1⟩ := by
  rw [Finset.range_zero, Finset.sum_empty]
  exact complex_zero_mk

/-- Peel the top term off the log sum. -/
theorem log_sum_succ (t : ℝ) (m b : ℕ) (hb : b = m + 1) :
    (∑ j ∈ Finset.range b, Complex.log (1 / 4 + Complex.I * ((t : ℂ) / 2) + (j : ℂ)))
      = (∑ j ∈ Finset.range m, Complex.log (1 / 4 + Complex.I * ((t : ℂ) / 2) + (j : ℂ)))
        + Complex.log (1 / 4 + Complex.I * ((t : ℂ) / 2) + (m : ℂ)) := by
  subst hb
  exact Finset.sum_range_succ _ m

/-- The theta log partial sum as a named value (cf. `headSumC`). -/
noncomputable def logSumC (t : ℝ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.range N, Complex.log (1 / 4 + Complex.I * ((t : ℂ) / 2) + (j : ℂ))

/-- `log_sum_base` over the named partial sum (in `.raw`: a raw-literal index, matching the peel
steps). -/
@[kernel_reduce] theorem log_sum_c_base (t : ℝ) :
    logSumC t 0 = ⟨sfrac false 0 1, sfrac false 0 1⟩ :=
  log_sum_base t

/-- `log_sum_succ` over the named partial sum. -/
@[kernel_reduce] theorem log_sum_c_succ (t : ℝ) (m b : ℕ) (hb : b = m + 1) :
    logSumC t b = logSumC t m + Complex.log (1 / 4 + Complex.I * ((t : ℂ) / 2) + (m : ℂ)) :=
  log_sum_succ t m b hb

/-- `logSumC` as its `Finset.sum`. -/
@[kernel_reduce] theorem log_sum_c_eq (t : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, Complex.log (1 / 4 + Complex.I * ((t : ℂ) / 2) + (j : ℂ)))
      = logSumC t N := rfl

/-- `logGammaStirling M w` unfolded to the shape the Stirling builder assembles; renaming through
this equality avoids a `rfl` transport that delta-expands the gamma series. -/
@[kernel_reduce] theorem logGammaStirling_unfold (M : ℕ) (w : ℂ) :
    Complex.Stirling.logGammaStirling M w
      = (w - 1 / 2) * Complex.log w - w + (1 / 2 : ℂ) * (Real.log (2 * Real.pi) : ℂ)
        + ∑ k ∈ Finset.Icc 1 M,
            (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1)) * w ^ (1 - 2 * (k : ℤ)) :=
  rfl

/-- `riemannSiegelThetaApproximant M N t` unfolded to the shape `mkThetaNamed` assembles (the
Stirling value compact, the log sum as a `Finset.sum`). -/
@[kernel_reduce] theorem riemannSiegelThetaApproximant_named (M N : ℕ) (t : ℝ) :
    riemannSiegelThetaApproximant M N t
      = ((Complex.Stirling.logGammaStirling M (1 / 4 + Complex.I * (t / 2) + N)
            - ∑ j ∈ Finset.range N, Complex.log (1 / 4 + Complex.I * (t / 2) + j)).im
          - t / 2 * Real.log Real.pi) :=
  rfl

/-- **The order-2, shift-0 theta approximant in real closed form** (one real log, one arctan,
`log π` and rationals), for `t > 0`. -/
theorem riemannSiegelThetaApproximant_two_zero {t : ℝ} (ht : 0 < t) :
    riemannSiegelThetaApproximant 2 0 t
      = t / 4 * Real.log (1 / 16 + t ^ 2 / 4) - 1 / 4 * (Real.pi / 2 - Real.arctan (1 / (2 * t)))
        - t / 2 - t / 2 * Real.log Real.pi
        - (t / 2) / (12 * (1 / 16 + t ^ 2 / 4))
        + (3 * (1 / 16) * (t / 2) - (t / 2) ^ 3) / (360 * (1 / 16 + t ^ 2 / 4) ^ 3) := by
  set w : ℂ := 1 / 4 + Complex.I * (t / 2) with hw
  have hre : w.re = 1 / 4 := by simp [hw]
  have him : w.im = t / 2 := by simp [hw]
  have hnsq : Complex.normSq w = 1 / 16 + t ^ 2 / 4 := by
    rw [Complex.normSq_apply, hre, him]; ring
  have hnsq_pos : 0 < 1 / 16 + t ^ 2 / 4 := by positivity
  have harg : Complex.arg w = Real.pi / 2 - Real.arctan (1 / (2 * t)) := by
    rw [Complex.arg_eq_arctan (by rw [hre]; norm_num), hre, him]
    have h2t : 0 < 2 * t := by positivity
    rw [show t / 2 / (1 / 4) = 2 * t by ring, one_div, Real.arctan_inv_of_pos h2t]
    ring
  have hlog : Real.log ‖w‖ = 1 / 2 * Real.log (1 / 16 + t ^ 2 / 4) := by
    rw [Complex.norm_def, hnsq, Real.log_sqrt hnsq_pos.le]; ring
  have hw3im : (w ^ 3).im = 3 * (1 / 16) * (t / 2) - (t / 2) ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_im, Complex.mul_re, hre, him]; ring
  have hw3nsq : Complex.normSq (w ^ 3) = (1 / 16 + t ^ 2 / 4) ^ 3 := by
    rw [map_pow, hnsq]
  simp only [riemannSiegelThetaApproximant, Nat.cast_zero, add_zero, Finset.range_zero,
    Finset.sum_empty, sub_zero, Complex.Stirling.logGammaStirling_two]
  rw [← hw]
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.inv_im, Complex.log_re,
    Complex.log_im, Complex.sub_re, hre, him, harg, hlog, hw3im, hw3nsq, hnsq,
    Complex.ofReal_im, Complex.ofReal_re]
  norm_num
  field_simp
  ring

/-- `riemannSiegelThetaApproximant 2 0 t` at a rational `t = tn/td`, in the shape the builder
assembles: every constant a literal (checked against `tn`, `td` by `Nat.beq` in `.raw`), the two
transcendental pieces `log (S/Q) = log (1/16 + t²/4)` and `arctan (td/V) = arctan (1/(2t))`, the
sealed `log π`, and the exact rational tail `−Rn/Rd`. -/
@[kernel_reduce] theorem riemannSiegelThetaApproximant_two_zero_mk (t : ℝ)
    (tn td S Q V T4 T2 Rn Rd : ℕ)
    (ht : t = sfrac false tn td) (htn : 1 ≤ tn) (htd : 1 ≤ td)
    (hS : S = td * td + 4 * tn * tn) (hQ : Q = 16 * td * td) (hV : V = 2 * tn)
    (hT4 : T4 = 4 * td) (hT2 : T2 = 2 * td)
    (hRn : Rn + 48 * tn * td ^ 5 = 30 * tn * td * S ^ 2 + 64 * tn ^ 3 * td ^ 3)
    (hRd : Rd = 45 * S ^ 3) :
    riemannSiegelThetaApproximant 2 0 t
      = sfrac false tn T4 * Real.log (sfrac false S Q)
        - sfrac false 1 4 * (sfrac false 1 2 * Real.pi - Real.arctan ((td : ℝ) / (V : ℝ)))
        - sfrac false tn T2 - sfrac false tn T2 * Real.log Real.pi + sfrac true Rn Rd := by
  subst hS hQ hV hT4 hT2 hRd ht
  have hn : (0 : ℝ) < tn := Nat.cast_pos.mpr htn
  have hd : (0 : ℝ) < td := Nat.cast_pos.mpr htd
  have hRn' : (Rn : ℝ) = 30 * tn * td * ((td : ℝ) * td + 4 * tn * tn) ^ 2
      + 64 * (tn : ℝ) ^ 3 * td ^ 3 - 48 * tn * (td : ℝ) ^ 5 := by
    have := congrArg (fun n : ℕ ↦ (n : ℝ)) hRn
    push_cast at this
    linarith
  rw [riemannSiegelThetaApproximant_two_zero (by rw [sfrac_false_div]; positivity)]
  simp only [sfrac, ite_false, ite_true, one_mul, neg_one_mul, Bool.false_eq_true]
  have hlog : (1 / 16 + ((tn : ℝ) / td) ^ 2 / 4)
      = (((td * td + 4 * tn * tn : ℕ) : ℝ) / ((16 * td * td : ℕ) : ℝ)) := by
    push_cast; field_simp; ring
  have hatan : 1 / (2 * ((tn : ℝ) / td)) = (td : ℝ) / ((2 * tn : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [hlog, hatan, hRn']
  push_cast
  field_simp
  ring


/-! ### Naming the error bound

`riemannSiegelThetaStirlingErrorBound` restructured as an exact rational times the reciprocal
of the `(2π)`-power, the norms as square roots of componentwise products, and the
`zetaRemainderBound` prefactor's real denominator folded into an exact constant. -/

/-- The theta Stirling error bound as an exact rational times `((2π)^{2M})⁻¹` (the literals `A`,
`B` like `P` in `natCast_pow_inv_mk`). -/
@[kernel_reduce keep hA hB] theorem theta_err_eq (M N A B : ℕ)
    (hA : factNat (2 * M + 1) * 4 ^ (2 * M) = A)
    (hB : 2 * M * (4 * N + 1) ^ (2 * M) = B)
    (hM : 1 ≤ M) :
    riemannSiegelThetaStirlingErrorBound M N
      = sfrac false A B * ((2 * Real.pi) ^ (2 * M))⁻¹ := by
  obtain rfl := hA
  obtain rfl := hB
  simp only [factNat_eq]
  have hM' : 0 < M := hM
  have hMR : (0 : ℝ) < 2 * M := by
    have : (0 : ℕ) < 2 * M := by omega
    exact_mod_cast this
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ (2 * M) := by positivity
  have h4N : (0 : ℝ) < (4 * (N : ℝ) + 1) ^ (2 * M) := by positivity
  have hz : ((1 / 4 + N : ℝ)) ^ (-(2 * M : ℤ)) = ((1 / 4 + (N : ℝ)) ^ (2 * M))⁻¹ := by
    rw [show (-(2 * M : ℤ)) = -((2 * M : ℕ) : ℤ) from by push_cast; ring, zpow_neg,
      zpow_natCast]
  have hbase : (1 / 4 + (N : ℝ)) = (4 * (N : ℝ) + 1) / 4 := by ring
  rw [riemannSiegelThetaStirlingErrorBound, hz, hbase, div_pow, sfrac_false_div]
  push_cast
  field_simp

/-- The `‖w‖`-form theta Stirling error bound at the rational endpoint `t = tn/td` as an exact
rational times `((2π)^{2M})⁻¹`: the base is `(¼+N)² + t²/4 = ((4N+1)² td² + 4 tn²)/(16 td²)`. -/
@[kernel_reduce keep hA hB] theorem theta_err_eq' (t : ℝ) (tn td M N A B : ℕ)
    (ht : t = sfrac false tn td)
    (hA : factNat (2 * M + 1) * 2 ^ (2 * M + 1) * (16 * (td * td)) ^ M = A)
    (hB : 2 * M * ((4 * N + 1) * (4 * N + 1) * (td * td) + 4 * (tn * tn)) ^ M = B)
    (hM : 1 ≤ M) (htd : 1 ≤ td) :
    riemannSiegelThetaStirlingErrorBound' M N t
      = sfrac false A B * ((2 * Real.pi) ^ (2 * M))⁻¹ := by
  obtain rfl := hA
  obtain rfl := hB
  subst ht
  simp only [factNat_eq]
  have hd : (0 : ℝ) < td := Nat.cast_pos.mpr htd
  have hMR : (0 : ℝ) < 2 * M := by
    have : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    linarith
  have hz : ((1 / 4 + N : ℝ) ^ 2 + (sfrac false tn td / 2) ^ 2) ^ (-(M : ℤ))
      = ((((4 * N + 1) * (4 * N + 1) * (td * td) + 4 * (tn * tn) : ℝ) / (16 * (td * td)))
            ^ M)⁻¹ := by
    rw [zpow_neg, zpow_natCast, sfrac_false_div]
    congr 2
    field_simp
    ring
  rw [riemannSiegelThetaStirlingErrorBound', hz, div_pow, sfrac_false_div]
  push_cast
  field_simp

/-- `‖z‖` as the square root of the componentwise product sum. -/
theorem norm_eq_sqrt_mul_add (z : ℂ) : ‖z‖ = Real.sqrt (z.re * z.re + z.im * z.im) := by
  rw [Complex.norm_def, Complex.normSq_apply]

/-- `2π` with the constant in `sfrac` form (the base the power chain multiplies). -/
@[kernel_reduce] theorem two_pi_eq : (2 : ℝ) * Real.pi = sfrac false 2 1 * Real.pi := by
  norm_num [sfrac]

/-- `↑n · π` with the constant in `sfrac` form (the Gram-point target `idx · π`). -/
@[kernel_reduce] theorem natCast_mul_pi_eq (n : ℕ) :
    (n : ℝ) * Real.pi = sfrac false n 1 * Real.pi := by
  norm_num [sfrac]

/-- `x^(m+1) = x^m · x` over `ℝ`, with the exponent a literal. -/
@[kernel_reduce] theorem pow_succ_r (x : ℝ) (m b : ℕ) (hb : b = m + 1) :
    x ^ b = x ^ m * x := by
  subst hb
  exact pow_succ x m

/-- `x^1 = x` over `ℝ` (in `.raw`: a raw-literal exponent; see `pow_one_c`). -/
@[kernel_reduce] theorem pow_one_r (x : ℝ) : x ^ 1 = x := pow_one x

/-- The `zetaRemainderBound` prefactor with the denominator `s.re + m` at the critical-line
point folded into the constant `(1+2m)/2`. -/
@[kernel_reduce] theorem zrb_shape_eq (x c t : ℝ) (m : ℕ) :
    x / ((1 / 2 + Complex.I * (t : ℂ)).re + ((m : ℕ) : ℝ)) * c
      = x * sfrac false 2 (1 + 2 * m) * c := by
  have hre : (1 / 2 + Complex.I * (t : ℂ)).re + ((m : ℕ) : ℝ) = ((1 + 2 * m : ℕ) : ℝ) / 2 := by
    simp
    ring
  rw [hre, sfrac_false_div]
  have h0 : ((1 + 2 * m : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℕ) < 1 + 2 * m := by omega
    exact_mod_cast Nat.pos_iff_ne_zero.mp this
  field_simp
  ring

/-- `n^{-s-m}` at `s = ½ + i·t` in the cpow builder's rectangle shape: magnitude `(√P)⁻¹` with
`P = n^{1+2m}` a literal (like `P` in `natCast_pow_inv_mk`), phase argument `sfrac false n 1`. -/
@[kernel_reduce keep hP] theorem cpow_neg_s_sub_mk (t : ℝ) (tn td n m P : ℕ)
    (ht : t = sfrac false tn td)
    (hn : 1 ≤ n) (hP : n ^ (1 + 2 * m) = P) :
    (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ)) - ((m : ℕ) : ℂ))
      = ⟨(Real.sqrt (P : ℝ))⁻¹
            * Real.cos (sfrac false tn td * Real.log (sfrac false n 1)),
         (Real.sqrt (P : ℝ))⁻¹
            * -Real.sin (sfrac false tn td * Real.log (sfrac false n 1))⟩ := by
  obtain rfl := hP
  have hn' : 0 < n := hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp : -(1 / 2 + Complex.I * (t : ℂ)) - ((m : ℕ) : ℂ)
      = ((-(1 / 2) - m : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, natCast_cpow_eq n hn' (-(1 / 2) - m) (-t)]
  have hmag : Real.exp ((-(1 / 2) - m) * Real.log n)
      = (Real.sqrt ((n ^ (1 + 2 * m) : ℕ) : ℝ))⁻¹ := by
    have h1 : (((1 : ℕ) : ℝ) / ((n ^ (1 + 2 * m) : ℕ) : ℝ))
        = Real.exp (-(((1 + 2 * m : ℕ) : ℝ) * Real.log n)) := by
      rw [Nat.cast_one, one_div, Real.exp_neg]
      congr 1
      rw [← Real.log_pow, Real.exp_log (by positivity), Nat.cast_pow]
    have h2 : Real.exp ((-(1 / 2) - m) * Real.log n)
        = Real.sqrt (((1 : ℕ) : ℝ) / ((n ^ (1 + 2 * m) : ℕ) : ℝ)) := by
      rw [h1, ← Real.exp_half]
      congr 1
      push_cast
      ring
    rw [h2, Nat.cast_one, one_div, Real.sqrt_inv]
  have hlogsfrac : Real.log (sfrac false n 1) = Real.log n := by
    rw [sfrac_false_div]; simp
  subst ht
  apply Complex.ext <;>
    simp only [hlogsfrac, neg_mul, Real.cos_neg, Real.sin_neg, hmag]


/-! ### Naming the Riemann–Siegel main sum

The Riemann–Siegel main sum is real, so its peel apparatus is the `ℝ` analogue of `headSumC`:
`mainSumRS` names the partial sum, `main_sum_rs_base`/`main_sum_rs_succ` peel it a term at a
time at raw literal indices, `main_sum_rs_term_mk` puts the peeled summand in the shape the
builder assembles, and `main_sum_of_phase_eq` renames the finished value back onto
`mainSumOfPhase` (which is twice it).

The phase `θ` stays an opaque real throughout: unlike `t` it is not a rational, and the
metaprogram supplies its enclosure from the Stirling builder. Only `t` is destructured into
`sfrac tn td`. -/

/-- The main sum's summand at the index `n`, in the exact real shape the builder assembles:
reciprocal square root times a cosine of the named phase `θ` minus `t·log n`, with the same
magnitude and `log` conventions as `cpow_neg_s_mk`. -/
theorem main_sum_rs_term_mk (θ t : ℝ) (tn td n : ℕ) (ht : t = sfrac false tn td) :
    Real.cos (θ - t * Real.log n) / Real.sqrt n
      = (Real.sqrt (n : ℝ))⁻¹
          * Real.cos (θ - sfrac false tn td * Real.log (sfrac false n 1)) := by
  have hlogsfrac : Real.log (sfrac false n 1) = Real.log n := by
    rw [sfrac_false_div]; simp
  subst ht
  rw [hlogsfrac, div_eq_inv_mul]

/-- The Riemann–Siegel main partial sum as a named value (cf. `headSumC`); `mainSumOfPhase` is
twice it. -/
noncomputable def mainSumRS (θ t : ℝ) (ν : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ν, Real.cos (θ - t * Real.log n) / Real.sqrt n

/-- The empty main sum (`ν = 0`), as a signed fraction. -/
theorem main_sum_rs_base (θ t : ℝ) :
    mainSumRS θ t 0 = sfrac false 0 1 := by
  have hIcc : Finset.Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by omega)
  rw [mainSumRS, hIcc, Finset.sum_empty]
  simp [sfrac]

/-- Peel the top term off the main sum: `∑_{Icc 1 b} = ∑_{Icc 1 a} + f b`. In `.raw` the index is
the raw literal `b` (tied to `a + 1` by `Nat.beq`), so the next step compares syntactically. -/
@[kernel_reduce] theorem main_sum_rs_succ (θ t : ℝ) (a b : ℕ) (hb : b = a + 1) :
    mainSumRS θ t b
      = mainSumRS θ t a + Real.cos (θ - t * Real.log b) / Real.sqrt b := by
  subst hb
  exact Finset.sum_Icc_succ_top (Nat.le_add_left 1 a) _

/-- The main sum at `ν = 1`: the seed of the accumulation (cf. `head_sum_c_two`). -/
@[kernel_reduce] theorem main_sum_rs_one (θ t : ℝ) : mainSumRS θ t 1 = Real.cos θ := by
  rw [main_sum_rs_succ θ t 0 1 rfl, main_sum_rs_base]
  simp [sfrac]

/-- `mainSumOfPhase` as the doubled named sum. The doubling is `x + x`, not `2 * x`, to match the
builder's `addNear` syntactically. -/
theorem main_sum_of_phase_eq (θ t : ℝ) (ν : ℕ) :
    Zeta.RiemannSiegel.mainSumOfPhase θ t ν = mainSumRS θ t ν + mainSumRS θ t ν :=
  two_mul (mainSumRS θ t ν)

/-! ### One main-sum step as a single lemma

`mainSumRS_step` adds the term `b` to the named partial sum in one kernel step. The interval
arithmetic and the reduction of the phase by a multiple of `π/2` are folded into its proof, so
each use checks only a few numeral conditions over one shared denominator. -/

/-! The quadrant identities and signs `mainSumRS_step` takes: `cos (r + k·π/2) = ε·g r` for
`k mod 4 = 0, 1, 2, 3` with `(g, ε) = (cos, 1), (sin, −1), (cos, −1), (sin, 1)`. The signs are named
constants so the builder can cite them. -/

/-- The quadrant sign `+1`. -/
noncomputable def quadSignPos : ℝ := 1

/-- The quadrant sign `−1`. -/
noncomputable def quadSignNeg : ℝ := -1

theorem abs_quadSignPos : |quadSignPos| = 1 := by simp [quadSignPos]

theorem abs_quadSignNeg : |quadSignNeg| = 1 := by simp [quadSignNeg]

/-- An in-range centre kept as is, for the quadrants with `ε = 1`. -/
theorem sfrac_eq_quadSignPos_mul (n : Bool) (c q : ℕ) :
    sfrac n c q = quadSignPos * sfrac n c q := by
  simp [quadSignPos]

/-- An in-range centre with its sign flipped, for the quadrants with `ε = −1`. -/
theorem sfrac_not_eq_quadSignNeg_mul (n : Bool) (c q : ℕ) :
    sfrac (!n) c q = quadSignNeg * sfrac n c q := by
  rw [sfrac_not, quadSignNeg, neg_one_mul]

private theorem exists_eq_four_mul_add_of_mod (k j : ℕ) (hk : k % 4 = j) :
    ∃ q : ℕ, k = 4 * q + j :=
  ⟨k / 4, by have := Nat.div_add_mod k 4; omega⟩

/-- `cos (r + k·π/2) = cos r` for `k ≡ 0 (mod 4)`. -/
@[kernel_reduce] theorem cos_quad_nat0 (k : ℕ) (hk : k % 4 = 0) (r : ℝ) :
    Real.cos (r + (k : ℝ) * (Real.pi / 2)) = quadSignPos * Real.cos r := by
  obtain ⟨q, rfl⟩ := exists_eq_four_mul_add_of_mod k 0 hk
  rw [quadSignPos, one_mul, ← cos_quad0 r q]; push_cast; ring_nf

/-- `cos (r + k·π/2) = −sin r` for `k ≡ 1 (mod 4)`. -/
@[kernel_reduce] theorem cos_quad_nat1 (k : ℕ) (hk : k % 4 = 1) (r : ℝ) :
    Real.cos (r + (k : ℝ) * (Real.pi / 2)) = quadSignNeg * Real.sin r := by
  obtain ⟨q, rfl⟩ := exists_eq_four_mul_add_of_mod k 1 hk
  rw [quadSignNeg, neg_one_mul, ← cos_quad1 r q]; push_cast; ring_nf

/-- `cos (r + k·π/2) = −cos r` for `k ≡ 2 (mod 4)`. -/
@[kernel_reduce] theorem cos_quad_nat2 (k : ℕ) (hk : k % 4 = 2) (r : ℝ) :
    Real.cos (r + (k : ℝ) * (Real.pi / 2)) = quadSignNeg * Real.cos r := by
  obtain ⟨q, rfl⟩ := exists_eq_four_mul_add_of_mod k 2 hk
  rw [quadSignNeg, neg_one_mul, ← cos_quad2 r q]; push_cast; ring_nf

/-- `cos (r + k·π/2) = sin r` for `k ≡ 3 (mod 4)`. -/
@[kernel_reduce] theorem cos_quad_nat3 (k : ℕ) (hk : k % 4 = 3) (r : ℝ) :
    Real.cos (r + (k : ℝ) * (Real.pi / 2)) = quadSignPos * Real.sin r := by
  obtain ⟨q, rfl⟩ := exists_eq_four_mul_add_of_mod k 3 hk
  rw [quadSignPos, one_mul, ← cos_quad3 r q]; push_cast; ring_nf

/-- The enclosure `|A·cos φ − (Ac/B)·(Cc/B)| ≤ rA/B + (Ac/B)·ρ` of one main-sum term. -/
theorem mainSumTerm_bound (θ : ℝ) (g : ℝ → ℝ) (ε : ℝ) (b tn td k B DI M : ℕ)
    (nθ : Bool) (cθ rθ cL rL cA rA : ℕ) (nφ : Bool) (u Pc rπ : ℕ) (nI : Bool) (cI : ℕ) (nC : Bool)
    (hε : |ε| = 1) (hquad : ∀ r : ℝ, Real.cos (r + (k : ℝ) * (Real.pi / 2)) = ε * g r)
    (hsign : sfrac nC cI B = ε * sfrac nI cI B)
    (htd : td ≠ 0) (hB : B ≠ 0) (hM : M ≠ 0) (hDI' : (2 : ℝ) * DI = B)
    (hθ : Real.IsNear θ nθ cθ B rθ B)
    (hL : Real.IsNear (Real.log (sfrac false b 1)) false cL B rL B)
    (hA : Real.IsNear (Real.sqrt (b : ℝ))⁻¹ false cA B rA B)
    (hpi : Real.IsNear Real.pi false Pc M rπ M)
    (hI : Real.IsNear (g ((u : ℝ) / (B : ℝ))) nI cI B 1 DI)
    (hφ : natAbsSubLe (numPos nθ (td * cθ)) (numNeg nθ (td * cθ) + tn * cL)
      (td * B) (numPos nφ (2 * M * u + k * Pc * B))
      (numNeg nφ (2 * M * u + k * Pc * B)) (2 * M * B) 1 B = true) :
    |(Real.sqrt (b : ℝ))⁻¹ * Real.cos (θ - sfrac false tn td * Real.log (sfrac false b 1))
        - sfrac false cA B * sfrac nC cI B|
      ≤ (rA : ℝ) / B + sfrac false cA B
          * (((rθ : ℝ) + 3) / B + sfrac false tn td * ((rL : ℝ) / B) + (k : ℝ) * rπ / (2 * M)) := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
  have hMr : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hφ' := abs_sub_le_of_natAbsSubLe
    (Nat.pos_of_ne_zero (by simp [htd, hB]))
    (Nat.pos_of_ne_zero (by simp [hM, hB])) (Nat.pos_of_ne_zero hB) hφ
  have eφ : ((((numPos nθ (td * cθ) : ℕ) : ℝ)
      - ((numNeg nθ (td * cθ) + tn * cL : ℕ) : ℝ)) / ((td * B : ℕ) : ℝ))
      = sfrac nθ cθ B - sfrac false tn td * sfrac false cL B := by
    rw [sfrac_eq_parts, sfrac_false_div, sfrac_false_div]
    cases nθ <;> simp [numPos, numNeg] <;> field_simp
    all_goals ring
  set σ : ℝ := if nφ then -1 else 1 with hσdef
  set r : ℝ := (u : ℝ) / B
  set Pr : ℝ := sfrac false Pc M
  have eY : (((numPos nφ (2 * M * u + k * Pc * B) : ℕ) : ℝ)
      - ((numNeg nφ (2 * M * u + k * Pc * B) : ℕ) : ℝ)) / ((2 * M * B : ℕ) : ℝ)
      = σ * (r + (k : ℝ) * (Pr / 2)) := by
    rw [← sfrac_eq_parts, sfrac, show Pr = (Pc : ℝ) / M from sfrac_false_div Pc M, hσdef]
    simp only [r]
    push_cast
    field_simp
  rw [eφ, eY] at hφ'
  have hσ : |σ| = 1 := by rw [hσdef]; split <;> simp
  have hpi' : |Pr - Real.pi| ≤ (rπ : ℝ) / M := by
    have := hpi; rw [Real.IsNear, abs_sub_comm] at this; exact this
  set ψ : ℝ := σ * (r + (k : ℝ) * (Real.pi / 2))
  have hψ : |σ * (r + (k : ℝ) * (Pr / 2)) - ψ| ≤ (k : ℝ) * rπ / (2 * M) := by
    have e : σ * (r + (k : ℝ) * (Pr / 2)) - ψ = σ * ((k : ℝ) * ((Pr - Real.pi) / 2)) := by ring
    rw [e, abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_div, abs_two]
    calc (k : ℝ) * (|Pr - Real.pi| / 2) ≤ (k : ℝ) * (((rπ : ℝ) / M) / 2) := by gcongr
      _ = (k : ℝ) * rπ / (2 * M) := by field_simp
  have hcosψ : Real.cos ψ = ε * g r := by
    have : Real.cos ψ = Real.cos (r + (k : ℝ) * (Real.pi / 2)) := by
      simp only [ψ, σ]; split
      · rw [neg_one_mul, Real.cos_neg]
      · rw [one_mul]
    rw [this, hquad]
  simp only [Real.IsNear] at hθ hL hA hI
  rw [Nat.cast_one] at hI
  have hT : 0 ≤ sfrac false tn td := by rw [sfrac_false_div]; positivity
  have hAc : 0 ≤ sfrac false cA B := by rw [sfrac_false_div]; positivity
  set L := Real.log (sfrac false b 1)
  set A := (Real.sqrt (b : ℝ))⁻¹
  set T := sfrac false tn td with hTdef
  have hphase : |θ - T * L - ψ|
      ≤ (rθ : ℝ) / B + T * ((rL : ℝ) / B) + 1 / (B : ℝ) + (k : ℝ) * rπ / (2 * M) := by
    have : θ - T * L - ψ = (θ - sfrac nθ cθ B) - T * (L - sfrac false cL B)
        + (sfrac nθ cθ B - T * sfrac false cL B - σ * (r + (k : ℝ) * (Pr / 2)))
        + (σ * (r + (k : ℝ) * (Pr / 2)) - ψ) := by ring
    rw [this]
    calc _ ≤ |θ - sfrac nθ cθ B| + |T * (L - sfrac false cL B)|
          + |sfrac nθ cθ B - T * sfrac false cL B - σ * (r + (k : ℝ) * (Pr / 2))|
          + |σ * (r + (k : ℝ) * (Pr / 2)) - ψ| := by
            refine (abs_add_le _ _).trans ?_
            gcongr
            refine (abs_add_le _ _).trans ?_
            gcongr
            exact abs_sub _ _
      _ ≤ _ := by
            rw [abs_mul, abs_of_nonneg hT]
            gcongr
            simpa using hφ'
  -- `|cos φ − Cc| ≤ ρ` with `ρ = (rθ + 3)/B + T·rL/B + k·rπ/(2M)` (the cert's `1/DI = 2/B`)
  set ρ : ℝ := ((rθ : ℝ) + 3) / B + T * ((rL : ℝ) / B) + (k : ℝ) * rπ / (2 * M)
  have hcos : |Real.cos (θ - T * L) - sfrac nC cI B| ≤ ρ := by
    rw [hsign]
    calc _ ≤ |Real.cos (θ - T * L) - Real.cos ψ| + |Real.cos ψ - ε * sfrac nI cI B| :=
          abs_sub_le _ _ _
      _ ≤ ((rθ : ℝ) / B + T * ((rL : ℝ) / B) + 1 / (B : ℝ) + (k : ℝ) * rπ / (2 * M))
          + 1 / (DI : ℝ) := by
            gcongr
            · exact (Real.abs_cos_sub_cos_le _ _).trans hphase
            · rw [hcosψ, ← mul_sub, abs_mul, hε, one_mul]; exact hI
      _ = ρ := by
            have hDIr : (DI : ℝ) = B / 2 := by linarith
            rw [hDIr]; simp only [ρ]; field_simp; ring
  have hterm : |A * Real.cos (θ - T * L) - sfrac false cA B * sfrac nC cI B|
      ≤ (rA : ℝ) / B + sfrac false cA B * ρ := by
    have : A * Real.cos (θ - T * L) - sfrac false cA B * sfrac nC cI B
        = (A - sfrac false cA B) * Real.cos (θ - T * L)
          + sfrac false cA B * (Real.cos (θ - T * L) - sfrac nC cI B) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hAc]
    gcongr
    calc |A - sfrac false cA B| * |Real.cos (θ - T * L)| ≤ |A - sfrac false cA B| * 1 := by
          gcongr; exact Real.abs_cos_le_one _
      _ ≤ _ := by rw [mul_one]; exact hA
  exact hterm

/-- **One Riemann–Siegel main-sum step.** From enclosures of the named partial sum up to `a`, the
phase `θ`, `log b`, `(√b)⁻¹`, `π` and the in-range certificate of `g (u/B)`, encloses the named
partial sum up to `b = a + 1`, with the phase reduced by `k·π/2` (`hquad`, from
`cos_quad_nat0..3`). Every enclosure has denominator `B` (`M` for `π`, whose error is multiplied by
`k`). The numeral conditions: `hpos` and `hDI` (denominators positive, `2·DI = B`), `hφ` (the
phase centre within `1/B` of the reduced point), `hR` (`|Sc/B + (Ac/B)·(Cc/B) − R/B| ≤ 1/B`) and
`hrad` (the radius inequality cleared of denominators). -/
@[kernel_reduce] theorem mainSumRS_step (θ t : ℝ) (g : ℝ → ℝ) (ε : ℝ) (a b tn td k B DI M : ℕ)
    (nθ : Bool) (cθ rθ cL rL cA rA : ℕ) (nS : Bool) (cS rS : ℕ) (nφ : Bool) (u Pc rπ : ℕ)
    (nI : Bool) (cI : ℕ) (nC nR : Bool) (cR rR : ℕ)
    (hε : |ε| = 1) (hquad : ∀ r : ℝ, Real.cos (r + (k : ℝ) * (Real.pi / 2)) = ε * g r)
    (hsign : sfrac nC cI B = ε * sfrac nI cI B)
    (ht : t = sfrac false tn td) (hb : b = a + 1)
    (hS : Real.IsNear (mainSumRS θ t a) nS cS B rS B)
    (hθ : Real.IsNear θ nθ cθ B rθ B)
    (hL : Real.IsNear (Real.log (sfrac false b 1)) false cL B rL B)
    (hA : Real.IsNear (Real.sqrt (b : ℝ))⁻¹ false cA B rA B)
    (hpi : Real.IsNear Real.pi false Pc M rπ M)
    (hI : Real.IsNear (g ((u : ℝ) / (B : ℝ))) nI cI B 1 DI)
    (hpos : 1 ≤ td * B * M * DI)
    (hDI : 2 * DI = B)
    (hφ : natAbsSubLe (numPos nθ (td * cθ)) (numNeg nθ (td * cθ) + tn * cL)
      (td * B) (numPos nφ (2 * M * u + k * Pc * B))
      (numNeg nφ (2 * M * u + k * Pc * B)) (2 * M * B) 1 B = true)
    (hR : natAbsSubLe (numPos nS cS * B + cA * numPos nC cI)
      (numNeg nS cS * B + cA * numNeg nC cI) (B * B)
      (numPos nR cR) (numNeg nR cR) B 1 B = true)
    (hrad : (rS + rA + 1) * B * td * (2 * M)
        + cA * (2 * M * (td * (rθ + 3) + tn * rL) + k * rπ * (td * B))
      ≤ rR * B * td * (2 * M)) :
    Real.IsNear (mainSumRS θ t b) nR cR B rR B := by
  rw [main_sum_rs_succ θ t a b hb, main_sum_rs_term_mk θ t tn td b ht]
  have hp : td ≠ 0 ∧ B ≠ 0 ∧ M ≠ 0 ∧ DI ≠ 0 := by
    simpa [Nat.one_le_iff_ne_zero, Nat.mul_ne_zero_iff, and_assoc] using hpos
  obtain ⟨htd, hB, hM, hDI0⟩ := hp
  have hDI' : (2 : ℝ) * DI = B := by exact_mod_cast hDI
  have hBr : (0 : ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
  have hMr : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have htdr : (0 : ℝ) < td := by exact_mod_cast Nat.pos_of_ne_zero htd
  have hterm := mainSumTerm_bound θ g ε b tn td k B DI M nθ cθ rθ cL rL cA rA nφ u Pc rπ nI cI nC
    hε hquad hsign htd hB hM hDI' hθ hL hA hpi hI hφ
  simp only [Real.IsNear] at hS ⊢
  set T := sfrac false tn td with hTdef
  set L := Real.log (sfrac false b 1)
  set A := (Real.sqrt (b : ℝ))⁻¹
  set ρ : ℝ := ((rθ : ℝ) + 3) / B + T * ((rL : ℝ) / B) + (k : ℝ) * rπ / (2 * M)
  have hR' := abs_sub_le_of_natAbsSubLe
    (Nat.pos_of_ne_zero (by simp [hB])) (Nat.pos_of_ne_zero hB)
    (Nat.pos_of_ne_zero hB) hR
  have eR' : ((((numPos nS cS * B + cA * numPos nC cI : ℕ) : ℝ)
      - ((numNeg nS cS * B + cA * numNeg nC cI : ℕ) : ℝ)) / ((B * B : ℕ) : ℝ))
      = sfrac nS cS B + sfrac false cA B * sfrac nC cI B := by
    rw [sfrac_eq_parts nS, sfrac_eq_parts nC, sfrac_false_div]
    push_cast
    field_simp
    ring
  rw [eR', ← sfrac_eq_parts] at hR'
  have hsum : |mainSumRS θ t a + A * Real.cos (θ - T * L) - sfrac nR cR B|
      ≤ (rS : ℝ) / B + ((rA : ℝ) / B + sfrac false cA B * ρ) + 1 / B := by
    have : mainSumRS θ t a + A * Real.cos (θ - T * L) - sfrac nR cR B
        = (mainSumRS θ t a - sfrac nS cS B)
          + (A * Real.cos (θ - T * L) - sfrac false cA B * sfrac nC cI B)
          + (sfrac nS cS B + sfrac false cA B * sfrac nC cI B - sfrac nR cR B) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    gcongr
    · refine (abs_add_le _ _).trans ?_
      gcongr
    · simpa using hR'
  refine hsum.trans ?_
  have hrad' : (((rS + rA + 1) * B * td * (2 * M) + cA * (2 * M * (td * (rθ + 3) + tn * rL)
      + k * rπ * (td * B)) : ℕ) : ℝ) ≤ ((rR * B * td * (2 * M) : ℕ) : ℝ) := by exact_mod_cast hrad
  push_cast at hrad'
  have hden : (0 : ℝ) < (B : ℝ) * B * td * (2 * M) := by positivity
  have key : (rS : ℝ) / B + ((rA : ℝ) / B + sfrac false cA B * ρ) + 1 / B
      = (((rS : ℝ) + rA + 1) * B * td * (2 * M) + cA * (2 * M * (td * ((rθ : ℝ) + 3) + tn * rL)
          + k * rπ * (td * B))) / ((B : ℝ) * B * td * (2 * M)) := by
    simp only [ρ, hTdef, sfrac_false_div]
    field_simp
    ring
  have keyR : (rR : ℝ) / B = (rR : ℝ) * B * td * (2 * M) / ((B : ℝ) * B * td * (2 * M)) := by
    field_simp
  rw [key, keyR]
  exact div_le_div_of_nonneg_right hrad' hden.le

/-- Boolean check that `R/B ≤ X ≤ R/B + 1/B` for `X = (XP − XN)/B²` and `R = ±cR`, as one-sided
comparisons (the centre is floored). -/
@[kernel_reduce] def natFloorLe (XP XN : ℕ) (nR : Bool) (cR B : ℕ) : Bool :=
  numPos nR cR * B + XN ≤ XP + numNeg nR cR * B &&
    XP + numNeg nR cR * B ≤ numPos nR cR * B + XN + B

theorem abs_sub_le_of_natFloorLe {XP XN cR B : ℕ} {nR : Bool} (hB : 0 < B)
    (h : natFloorLe XP XN nR cR B = true) :
    |((XP : ℝ) - XN) / ((B * B : ℕ) : ℝ) - sfrac nR cR B| ≤ 1 / (B : ℝ) := by
  simp only [natFloorLe, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have h1' : ((numPos nR cR : ℝ) * B + XN) ≤ XP + (numNeg nR cR : ℝ) * B := by exact_mod_cast h1
  have h2' : ((XP : ℝ) + (numNeg nR cR : ℝ) * B) ≤ (numPos nR cR : ℝ) * B + XN + B := by
    exact_mod_cast h2
  rw [sfrac_eq_parts, abs_le]
  push_cast
  constructor
  · rw [show ((XP : ℝ) - XN) / (B * B) - (numPos nR cR - numNeg nR cR) / B
        = (XP - XN - (numPos nR cR - numNeg nR cR) * B) / (B * B) by field_simp]
    have : (0 : ℝ) ≤ (XP - XN - (numPos nR cR - numNeg nR cR) * B) / (B * B) := by
      apply div_nonneg _ (by positivity); linarith
    linarith [show (0 : ℝ) ≤ 1 / B by positivity]
  · rw [show ((XP : ℝ) - XN) / (B * B) - (numPos nR cR - numNeg nR cR) / B
        = (XP - XN - (numPos nR cR - numNeg nR cR) * B) / (B * B) by field_simp,
      div_le_div_iff₀ (by positivity) hBr]
    nlinarith

/-- **Two main-sum terms in one step.** As `mainSumRS_step`, adding `b₁ = a + 1` and `b₂ = a + 2`
with one floored centre (`hR`) and one radius check (`hrad`). Binders that change least between
steps come first, so the olean shares the prefixes of successive applications. -/
@[kernel_reduce pack] theorem mainSumRS_step2
    (td B DI M : ℕ) (nθ : Bool) (rL₁ rL₂ Pc rπ : ℕ) (nI₁ nI₂ : Bool)
    (hpi : Real.IsNear Real.pi false Pc M rπ M)
    (hpos : 1 ≤ td * B * M * DI)
    (hDI : 2 * DI = B) (g₁ g₂ : ℝ → ℝ) (ε₁ ε₂ : ℝ) (rA₁ rA₂ : ℕ)
    (nS nφ₁ nφ₂ nC₁ nC₂ nR : Bool) (hε₁ : |ε₁| = 1) (hε₂ : |ε₂| = 1) (a b₁ : ℕ)
    (hb₁ : b₁ = a + 1) (b₂ : ℕ) (hb₂ : b₂ = b₁ + 1)
    (cL₁ cA₁ cL₂ cA₂ : ℕ)
    (hL₁ : Real.IsNear (Real.log (sfrac false b₁ 1)) false cL₁ B rL₁ B)
    (hA₁ : Real.IsNear (Real.sqrt (b₁ : ℝ))⁻¹ false cA₁ B rA₁ B)
    (hL₂ : Real.IsNear (Real.log (sfrac false b₂ 1)) false cL₂ B rL₂ B)
    (hA₂ : Real.IsNear (Real.sqrt (b₂ : ℝ))⁻¹ false cA₂ B rA₂ B) (θ t : ℝ) (tn cθ rθ : ℕ)
    (ht : t = sfrac false tn td) (hθ : Real.IsNear θ nθ cθ B rθ B) (k₂ : ℕ)
    (hquad₂ : ∀ r : ℝ, Real.cos (r + (k₂ : ℝ) * (Real.pi / 2)) = ε₂ * g₂ r) (k₁ : ℕ)
    (hquad₁ : ∀ r : ℝ, Real.cos (r + (k₁ : ℝ) * (Real.pi / 2)) = ε₁ * g₁ r) (rS cS u₁ : ℕ)
    (hφ₁ : natAbsSubLe (numPos nθ (td * cθ)) (numNeg nθ (td * cθ) + tn * cL₁)
      (td * B) (numPos nφ₁ (2 * M * u₁ + k₁ * Pc * B))
      (numNeg nφ₁ (2 * M * u₁ + k₁ * Pc * B)) (2 * M * B) 1 B = true)
    (u₂ : ℕ)
    (hφ₂ : natAbsSubLe (numPos nθ (td * cθ)) (numNeg nθ (td * cθ) + tn * cL₂)
      (td * B) (numPos nφ₂ (2 * M * u₂ + k₂ * Pc * B))
      (numNeg nφ₂ (2 * M * u₂ + k₂ * Pc * B)) (2 * M * B) 1 B = true)
    (cI₁ cI₂ cR : ℕ)
    (hR : natFloorLe (numPos nS cS * B + cA₁ * numPos nC₁ cI₁ + cA₂ * numPos nC₂ cI₂)
      (numNeg nS cS * B + cA₁ * numNeg nC₁ cI₁ + cA₂ * numNeg nC₂ cI₂) nR cR B = true)
    (rR : ℕ)
    (hrad : (rS + rA₁ + rA₂ + 1) * B * td * (2 * M)
        + cA₁ * (2 * M * (td * (rθ + 3) + tn * rL₁) + k₁ * rπ * (td * B))
        + cA₂ * (2 * M * (td * (rθ + 3) + tn * rL₂) + k₂ * rπ * (td * B))
      ≤ rR * B * td * (2 * M))
    (hsign₁ : sfrac nC₁ cI₁ B = ε₁ * sfrac nI₁ cI₁ B)
    (hsign₂ : sfrac nC₂ cI₂ B = ε₂ * sfrac nI₂ cI₂ B)
    (hS : Real.IsNear (mainSumRS θ t a) nS cS B rS B)
    (hI₁ : Real.IsNear (g₁ ((u₁ : ℝ) / (B : ℝ))) nI₁ cI₁ B 1 DI)
    (hI₂ : Real.IsNear (g₂ ((u₂ : ℝ) / (B : ℝ))) nI₂ cI₂ B 1 DI) :
    Real.IsNear (mainSumRS θ t b₂) nR cR B rR B := by
  rw [main_sum_rs_succ θ t b₁ b₂ hb₂, main_sum_rs_succ θ t a b₁ hb₁,
    main_sum_rs_term_mk θ t tn td b₁ ht, main_sum_rs_term_mk θ t tn td b₂ ht]
  have hp : td ≠ 0 ∧ B ≠ 0 ∧ M ≠ 0 ∧ DI ≠ 0 := by
    simpa [Nat.one_le_iff_ne_zero, Nat.mul_ne_zero_iff, and_assoc] using hpos
  obtain ⟨htd, hB, hM, hDI0⟩ := hp
  have hDI' : (2 : ℝ) * DI = B := by exact_mod_cast hDI
  have hBr : (0 : ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
  have hMr : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have htdr : (0 : ℝ) < td := by exact_mod_cast Nat.pos_of_ne_zero htd
  have hT₁ := mainSumTerm_bound θ g₁ ε₁ b₁ tn td k₁ B DI M nθ cθ rθ cL₁ rL₁ cA₁ rA₁ nφ₁ u₁ Pc rπ
    nI₁ cI₁ nC₁ hε₁ hquad₁ hsign₁ htd hB hM hDI' hθ hL₁ hA₁ hpi hI₁ hφ₁
  have hT₂ := mainSumTerm_bound θ g₂ ε₂ b₂ tn td k₂ B DI M nθ cθ rθ cL₂ rL₂ cA₂ rA₂ nφ₂ u₂ Pc rπ
    nI₂ cI₂ nC₂ hε₂ hquad₂ hsign₂ htd hB hM hDI' hθ hL₂ hA₂ hpi hI₂ hφ₂
  have hR' := abs_sub_le_of_natFloorLe (Nat.pos_of_ne_zero hB) hR
  have eX : ((((numPos nS cS * B + cA₁ * numPos nC₁ cI₁ + cA₂ * numPos nC₂ cI₂ : ℕ) : ℝ)
      - ((numNeg nS cS * B + cA₁ * numNeg nC₁ cI₁ + cA₂ * numNeg nC₂ cI₂ : ℕ) : ℝ))
      / ((B * B : ℕ) : ℝ))
      = sfrac nS cS B + sfrac false cA₁ B * sfrac nC₁ cI₁ B
        + sfrac false cA₂ B * sfrac nC₂ cI₂ B := by
    rw [sfrac_eq_parts nS, sfrac_eq_parts nC₁, sfrac_eq_parts nC₂, sfrac_false_div,
      sfrac_false_div]
    push_cast
    field_simp
    ring
  rw [eX] at hR'
  simp only [Real.IsNear] at hS ⊢
  set T := sfrac false tn td with hTdef
  set X₁ := (Real.sqrt (b₁ : ℝ))⁻¹ * Real.cos (θ - T * Real.log (sfrac false b₁ 1))
  set X₂ := (Real.sqrt (b₂ : ℝ))⁻¹ * Real.cos (θ - T * Real.log (sfrac false b₂ 1))
  have hsum : |mainSumRS θ t a + X₁ + X₂ - sfrac nR cR B|
      ≤ (rS : ℝ) / B
        + ((rA₁ : ℝ) / B + sfrac false cA₁ B
            * (((rθ : ℝ) + 3) / B + T * ((rL₁ : ℝ) / B) + (k₁ : ℝ) * rπ / (2 * M)))
        + ((rA₂ : ℝ) / B + sfrac false cA₂ B
            * (((rθ : ℝ) + 3) / B + T * ((rL₂ : ℝ) / B) + (k₂ : ℝ) * rπ / (2 * M)))
        + 1 / B := by
    have : mainSumRS θ t a + X₁ + X₂ - sfrac nR cR B
        = (mainSumRS θ t a - sfrac nS cS B)
          + (X₁ - sfrac false cA₁ B * sfrac nC₁ cI₁ B)
          + (X₂ - sfrac false cA₂ B * sfrac nC₂ cI₂ B)
          + (sfrac nS cS B + sfrac false cA₁ B * sfrac nC₁ cI₁ B
              + sfrac false cA₂ B * sfrac nC₂ cI₂ B - sfrac nR cR B) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    gcongr
    · refine (abs_add_le _ _).trans ?_
      gcongr
      refine (abs_add_le _ _).trans ?_
      gcongr
  refine hsum.trans ?_
  have hrad' : (((rS + rA₁ + rA₂ + 1) * B * td * (2 * M)
      + cA₁ * (2 * M * (td * (rθ + 3) + tn * rL₁) + k₁ * rπ * (td * B))
      + cA₂ * (2 * M * (td * (rθ + 3) + tn * rL₂) + k₂ * rπ * (td * B)) : ℕ) : ℝ)
      ≤ ((rR * B * td * (2 * M) : ℕ) : ℝ) := by exact_mod_cast hrad
  push_cast at hrad'
  have hden : (0 : ℝ) < (B : ℝ) * B * td * (2 * M) := by positivity
  have key : (rS : ℝ) / B
        + ((rA₁ : ℝ) / B + sfrac false cA₁ B
            * (((rθ : ℝ) + 3) / B + T * ((rL₁ : ℝ) / B) + (k₁ : ℝ) * rπ / (2 * M)))
        + ((rA₂ : ℝ) / B + sfrac false cA₂ B
            * (((rθ : ℝ) + 3) / B + T * ((rL₂ : ℝ) / B) + (k₂ : ℝ) * rπ / (2 * M)))
        + 1 / B
      = (((rS : ℝ) + rA₁ + rA₂ + 1) * B * td * (2 * M)
          + cA₁ * (2 * M * (td * ((rθ : ℝ) + 3) + tn * rL₁) + k₁ * rπ * (td * B))
          + cA₂ * (2 * M * (td * ((rθ : ℝ) + 3) + tn * rL₂) + k₂ * rπ * (td * B)))
        / ((B : ℝ) * B * td * (2 * M)) := by
    simp only [hTdef, sfrac_false_div]
    field_simp
    ring
  have keyR : (rR : ℝ) / B = (rR : ℝ) * B * td * (2 * M) / ((B : ℝ) * B * td * (2 * M)) := by
    field_simp
  rw [key, keyR]
  exact div_le_div_of_nonneg_right hrad' hden.le

/-! ### The Riemann–Siegel correction factor

Renames for the three non-sum pieces of `hardyZApproximantRS`'s correction term
`(-1)^ν · T^{-1/4} · (Ψ(p) + C₁(p)/√T)` at `T = t/2π`: the sign, the normalised height, and the
quarter-power. `Ψ = correction` and `C₁ = correctionLinear` are renamed separately, by
`correction_mk` and the `Ψ`-derivative chain. -/

/-- `(-1)^n = 1` at an even literal exponent, in `sfrac` form. -/
@[kernel_reduce] theorem neg_one_pow_even_mk (n : ℕ) (h : n % 2 = 0) :
    (-1 : ℝ) ^ n = sfrac false 1 1 := by
  rw [(Nat.even_iff.2 h).neg_one_pow]
  norm_num [sfrac]

/-- `(-1)^n = -1` at an odd literal exponent, in `sfrac` form. -/
@[kernel_reduce] theorem neg_one_pow_odd_mk (n : ℕ) (h : n % 2 = 1) :
    (-1 : ℝ) ^ n = sfrac true 1 1 := by
  rw [(Nat.odd_iff.2 h).neg_one_pow]
  norm_num [sfrac]

/-- The normalised height `T = t/2π` in the shape the builder assembles: the endpoint's `sfrac`
times the reciprocal of `2·π`, with `2π` in `log_two_pi_eq`'s convention (`mkConstNear 2 1`
against `mkPiNear`). -/
@[kernel_reduce] theorem t_div_two_pi_mk (t : ℝ) (tn td : ℕ) (ht : t = sfrac false tn td) :
    t / (2 * Real.pi)
      = sfrac false tn td * (sfrac false 2 1 * Real.pi)⁻¹ := by
  have h2 : sfrac false 2 1 = (2 : ℝ) := by norm_num [sfrac]
  subst ht
  rw [h2, div_eq_mul_inv]

/-- `0 ≤ t/2π` for a nonnegative rational endpoint (the side condition of
`rpow_neg_quarter_mk`). -/
theorem sfrac_div_two_pi_nonneg (tn td : ℕ) : 0 ≤ sfrac false tn td / (2 * Real.pi) := by
  rw [sfrac_false_div]
  positivity

/-- `x^{-1/4} = (√(√x))⁻¹`: the quarter-power as two square roots and a reciprocal, since the
engine has no `rpow` builder. -/
@[kernel_reduce] theorem rpow_neg_quarter_mk (x : ℝ) (hx : 0 ≤ x) :
    x ^ (-(1 / 4) : ℝ) = (Real.sqrt (Real.sqrt x))⁻¹ := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx, Real.rpow_neg hx]
  norm_num

/-- **The Riemann–Siegel correction in the shape the builder assembles**: the quotient
`Ψ(p) = cos(2π(p² − p − 1/16)) / cos(2πp)`, with the reciprocal in front and every rational
constant in `sfrac` form. The side condition comes from `cos_two_pi_p_ne_zero_mk`. -/
@[kernel_reduce] theorem correction_mk (p : ℝ)
    (h : Real.cos (sfrac false 2 1 * Real.pi * p) ≠ 0) :
    Zeta.RiemannSiegel.correction p
      = (Real.cos (sfrac false 2 1 * Real.pi * p))⁻¹
        * Real.cos (sfrac false 2 1 * Real.pi
            * (p * p - p - sfrac false 1 16)) := by
  have h2 : sfrac false 2 1 = (2 : ℝ) := by norm_num [sfrac]
  have h16 : sfrac false 1 16 = (1 / 16 : ℝ) := by norm_num [sfrac]
  rw [h2] at h
  rw [h2, h16, eq_inv_mul_iff_mul_eq₀ h, Zeta.RiemannSiegel.cos_mul_correction p]
  ring_nf

/-- `cos(2πp) ≠ 0` at a certificate endpoint, in the surface form the correction builder produces
(`t = tn/td` a positive rational, cutoff `ν`): `correction_mk`'s side condition. The builder proves
`hν` by `floor_sqrt_eq_dec`, so `keep` leaves it an equation in the generated statement. -/
@[kernel_reduce keep hν] theorem cos_two_pi_p_ne_zero_mk (t : ℝ) (tn td ν : ℕ)
    (ht : t = sfrac false tn td)
    (htn : 1 ≤ tn) (htd : 1 ≤ td)
    (hν : ⌊Real.sqrt (t / (2 * Real.pi))⌋₊ = ν) :
    Real.cos (sfrac false 2 1 * Real.pi
        * (Real.sqrt (t / (2 * Real.pi)) - sfrac false ν 1)) ≠ 0 := by
  have h2 : sfrac false 2 1 = (2 : ℝ) := by norm_num [sfrac]
  have hν1 : sfrac false ν 1 = (ν : ℝ) := by norm_num [sfrac]
  have htnR : (0 : ℝ) < tn := Nat.cast_pos.mpr htn
  have htdR : (0 : ℝ) < td := Nat.cast_pos.mpr htd
  set q : ℚ := (tn : ℚ) / (td : ℚ) with hqdef
  have hq : 0 < q := by
    rw [hqdef]
    exact div_pos (by exact_mod_cast htnR) (by exact_mod_cast htdR)
  have hqt : ((q : ℚ) : ℝ) = t := by
    rw [ht, hqdef, sfrac_false_div]; push_cast; ring
  rw [h2, hν1, ← hν, ← hqt]
  exact Zeta.RiemannSiegel.cos_two_pi_fract_sqrt_ne_zero q hq

/-- **The `32π ≤ t` threshold** the first-order Riemann–Siegel bound needs
(`ZIntervalRS.Certificate.le_fst`), from one cross-multiplied comparison. -/
@[kernel_reduce] theorem thirtyTwoPi_le_dec {t : ℝ} (tn td : ℕ) (ht : t = sfrac false tn td)
    (htd : 1 ≤ td)
    (h : 504 * td ≤ 5 * tn) : 32 * Real.pi ≤ t := by
  subst ht
  have hd : (0 : ℝ) < td := Nat.cast_pos.mpr htd
  have h' : (504 : ℝ) * td ≤ 5 * tn := by exact_mod_cast h
  have hpi : Real.pi * td ≤ 3.15 * td := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hd.le
  rw [sfrac_false_div, le_div_iff₀ hd]
  linarith

/-- **The Riemann–Siegel cutoff at a rational endpoint**, `⌊√(t/2π)⌋₊ = ν`, from two
cross-multiplied ℕ side conditions encoding `2πν² ≤ t < 2π(ν+1)²`. -/
@[kernel_reduce] theorem floor_sqrt_eq_dec {t : ℝ} (tn td ν : ℕ) (ht : t = sfrac false tn td)
    (htd : 1 ≤ td)
    (hlo : 628318530717958647694 * (ν * ν) * td ≤ 100000000000000000000 * tn)
    (hhi : 100000000000000000000 * tn < 628318530717958647692 * ((ν + 1) * (ν + 1)) * td) :
    ⌊Real.sqrt (t / (2 * Real.pi))⌋₊ = ν := by
  subst ht
  have hd : (0 : ℝ) < td := Nat.cast_pos.mpr htd
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlo' : (628318530717958647694 : ℝ) * (ν * ν) * td ≤ 100000000000000000000 * tn := by
    exact_mod_cast hlo
  have hhi' : (100000000000000000000 : ℝ) * tn
      < 628318530717958647692 * ((ν + 1) * (ν + 1)) * td := by
    exact_mod_cast hhi
  have hsq : (0 : ℝ) ≤ (ν : ℝ) * ν := by positivity
  have hsq' : (0 : ℝ) ≤ ((ν : ℝ) + 1) * ((ν : ℝ) + 1) := by positivity
  have hpiu : (2 * Real.pi) * ((ν : ℝ) * ν) ≤ 6.28318530717958647694 * ((ν : ℝ) * ν) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d20]) hsq
  have hpil : (6.28318530717958647692 : ℝ) * (((ν : ℝ) + 1) * ((ν : ℝ) + 1))
      ≤ (2 * Real.pi) * (((ν : ℝ) + 1) * ((ν : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_d20]) hsq'
  rw [sfrac_false_div, Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  refine ⟨?_, ?_⟩
  · rw [Real.le_sqrt (Nat.cast_nonneg ν) (by positivity), le_div_iff₀ h2pi, sq]
    rw [le_div_iff₀ hd] at *
    nlinarith [hlo', hpiu, hd]
  · rw [Real.sqrt_lt' (by positivity), div_lt_iff₀ h2pi, div_lt_iff₀ hd, sq]
    nlinarith [hhi', hpil, hd]

/-- `0 < t/2π` for a positive rational endpoint, the side condition of the `rpow` renames of the
error bound (which invert, so `sfrac_div_two_pi_nonneg` is not enough). -/
theorem sfrac_div_two_pi_pos (tn td : ℕ) (htn : 1 ≤ tn)
    (htd : 1 ≤ td) : 0 < sfrac false tn td / (2 * Real.pi) := by
  have h1 : (0 : ℝ) < tn := Nat.cast_pos.mpr htn
  have h2 : (0 : ℝ) < td := Nat.cast_pos.mpr htd
  rw [sfrac_false_div]
  exact div_pos (div_pos h1 h2) (by positivity)

/-- `0 ≤ t/2π` at an endpoint in any surface form: `t` is whatever the row carries, and only
`ht` ties it to the `sfrac` form. -/
@[kernel_reduce] theorem t_div_two_pi_nonneg (t : ℝ) (tn td : ℕ) (ht : t = sfrac false tn td) :
    0 ≤ t / (2 * Real.pi) := by
  subst ht; exact sfrac_div_two_pi_nonneg tn td

/-- `√(√x) = x^{1/4}`: the bridge between the engine's two square-root images and the real
exponents the Riemann–Siegel error bound carries. -/
theorem sqrt_sqrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

/-- `x^{-3/4} = (√√x · √√x · √√x)⁻¹`, the discarded linear term's factor in
`hardyZErrorBoundRS₀`. -/
theorem rpow_neg_three_quarter_mk (x : ℝ) (hx : 0 < x) :
    x ^ (-(3 / 4) : ℝ)
      = (Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x))⁻¹ := by
  rw [sqrt_sqrt_eq_rpow hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_neg hx.le]
  norm_num

/-- `x^{-5/4} = (√√x · x)⁻¹`, the leading term of `hardyZErrorBoundRS`. -/
theorem rpow_neg_five_quarter_mk (x : ℝ) (hx : 0 < x) :
    x ^ (-(5 / 4) : ℝ) = (Real.sqrt (Real.sqrt x) * x)⁻¹ := by
  rw [sqrt_sqrt_eq_rpow hx.le, ← Real.rpow_add_one hx.ne', ← Real.rpow_neg hx.le]
  norm_num

/-- `x^{-15/4} = ((√√x · x) · (√√x · x) · (√√x · x))⁻¹`, the tail term of
`hardyZErrorBoundRS`. -/
theorem rpow_neg_fifteen_quarter_mk (x : ℝ) (hx : 0 < x) :
    x ^ (-(15 / 4) : ℝ)
      = (Real.sqrt (Real.sqrt x) * x * (Real.sqrt (Real.sqrt x) * x)
          * (Real.sqrt (Real.sqrt x) * x))⁻¹ := by
  rw [sqrt_sqrt_eq_rpow hx.le, ← Real.rpow_add_one hx.ne', ← Real.rpow_add hx,
    ← Real.rpow_add hx, ← Real.rpow_neg hx.le]
  norm_num

/-- **The linear-free Riemann–Siegel approximant at a literal cutoff `ν`**, since the floor
`⌊√(t/2π)⌋₊` never unfolds to a numeral; `hν` comes from `floor_sqrt_eq_dec`. -/
@[kernel_reduce keep hν] theorem hardyZApproximantRS₀_eq (t : ℝ) (ν : ℕ)
    (hν : ⌊Real.sqrt (t / (2 * Real.pi))⌋₊ = ν) :
    hardyZApproximantRS₀ t
      = Zeta.RiemannSiegel.mainSumOfPhase (riemannSiegelThetaApproximant 2 0 t) t ν
        - (-1) ^ ν * (t / (2 * Real.pi)) ^ (-(1 / 4) : ℝ)
            * Zeta.RiemannSiegel.correction
                (Real.sqrt (t / (2 * Real.pi)) - sfrac false ν 1) := by
  have hs : sfrac false ν 1 = (ν : ℝ) := by norm_num [sfrac]
  rw [hs]
  subst hν
  rfl

/-- The linear-free Riemann–Siegel error bound in the shape the builder assembles:
`25/4·T^{-5/4} + 1/32·T^{-15/4} + 13/10·T^{-3/4}` with every real exponent turned into products of
`q = √(√T)` and `T`, and every coefficient in `sfrac` form. A `rfl` would not do:
`sfrac false 25 4` is `1 * (25/4)`, and `one_mul` is not definitional. -/
@[kernel_reduce] theorem hardyZErrorBoundRS₀_mk (t : ℝ) (tn td : ℕ) (ht : t = sfrac false tn td)
    (htn : 1 ≤ tn) (htd : 1 ≤ td) :
    hardyZErrorBoundRS₀ t
      = sfrac false 25 4
          * (Real.sqrt (Real.sqrt (t / (2 * Real.pi))) * (t / (2 * Real.pi)))⁻¹
        + sfrac false 1 32
          * (Real.sqrt (Real.sqrt (t / (2 * Real.pi))) * (t / (2 * Real.pi))
              * (Real.sqrt (Real.sqrt (t / (2 * Real.pi))) * (t / (2 * Real.pi)))
              * (Real.sqrt (Real.sqrt (t / (2 * Real.pi))) * (t / (2 * Real.pi))))⁻¹
        + sfrac false 13 10
          * (Real.sqrt (Real.sqrt (t / (2 * Real.pi)))
              * Real.sqrt (Real.sqrt (t / (2 * Real.pi)))
              * Real.sqrt (Real.sqrt (t / (2 * Real.pi))))⁻¹ := by
  subst ht
  have hT : 0 < sfrac false tn td / (2 * Real.pi) := sfrac_div_two_pi_pos tn td htn htd
  have h25 : sfrac false 25 4 = (25 / 4 : ℝ) := by norm_num [sfrac]
  have h32 : sfrac false 1 32 = (1 / 32 : ℝ) := by norm_num [sfrac]
  have h13 : sfrac false 13 10 = (13 / 10 : ℝ) := by norm_num [sfrac]
  rw [h25, h32, h13, ← rpow_neg_five_quarter_mk _ hT, ← rpow_neg_fifteen_quarter_mk _ hT,
    ← rpow_neg_three_quarter_mk _ hT]

/-- **The first-order Riemann–Siegel approximant at a literal cutoff**, carrying
`Ψ(p) + C₁(p)/√T` (cf. `hardyZApproximantRS₀_eq`). The cutoff is stated as `sfrac false ν 1` to
match the builder's `p = √T − ν`. -/
@[kernel_reduce keep hν] theorem hardyZApproximantRS_eq (t : ℝ) (ν : ℕ)
    (hν : ⌊Real.sqrt (t / (2 * Real.pi))⌋₊ = ν) :
    hardyZApproximantRS t
      = Zeta.RiemannSiegel.mainSumOfPhase (riemannSiegelThetaApproximant 2 0 t) t ν
        - (-1) ^ ν * (t / (2 * Real.pi)) ^ (-(1 / 4) : ℝ)
            * (Zeta.RiemannSiegel.correction
                  (Real.sqrt (t / (2 * Real.pi)) - sfrac false ν 1)
                + Zeta.RiemannSiegel.correctionLinear
                    (Real.sqrt (t / (2 * Real.pi)) - sfrac false ν 1)
                  * (Real.sqrt (t / (2 * Real.pi)))⁻¹) := by
  have hs : sfrac false ν 1 = (ν : ℝ) := by norm_num [sfrac]
  rw [hs]
  subst hν
  rfl

/-- The first-order Riemann–Siegel error bound in the shape the builder assembles:
`25/4·T^{-5/4} + 1/32·T^{-15/4}`, the two-term companion of `hardyZErrorBoundRS₀_mk` (the full
approximant carries `C₁`, so the bound has no `T^{-3/4}` term). -/
@[kernel_reduce] theorem hardyZErrorBoundRS_mk (t : ℝ) (tn td : ℕ) (ht : t = sfrac false tn td)
    (htn : 1 ≤ tn) (htd : 1 ≤ td) :
    hardyZErrorBoundRS t
      = sfrac false 25 4
          * (Real.sqrt (Real.sqrt (t / (2 * Real.pi))) * (t / (2 * Real.pi)))⁻¹
        + sfrac false 1 32
          * (Real.sqrt (Real.sqrt (t / (2 * Real.pi))) * (t / (2 * Real.pi))
              * (Real.sqrt (Real.sqrt (t / (2 * Real.pi))) * (t / (2 * Real.pi)))
              * (Real.sqrt (Real.sqrt (t / (2 * Real.pi))) * (t / (2 * Real.pi))))⁻¹ := by
  subst ht
  have hT : 0 < sfrac false tn td / (2 * Real.pi) := sfrac_div_two_pi_pos tn td htn htd
  have h25 : sfrac false 25 4 = (25 / 4 : ℝ) := by norm_num [sfrac]
  have h32 : sfrac false 1 32 = (1 / 32 : ℝ) := by norm_num [sfrac]
  rw [h25, h32, ← rpow_neg_five_quarter_mk _ hT, ← rpow_neg_fifteen_quarter_mk _ hT]

/-! ### One error bound per batch

Both error bounds are sums of negative powers of `T = t/2π`, so they decrease in `t`. A batch
encloses the bound once, at its lowest endpoint `s`, and moves it to every endpoint `t ≥ s` of the
batch through one cross-multiplied `Nat.ble`. -/

/-- `hardyZErrorBoundRS` is antitone on `t > 0`. -/
theorem hardyZErrorBoundRS_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    hardyZErrorBoundRS t ≤ hardyZErrorBoundRS s := by
  have hT : 0 < s / (2 * Real.pi) := div_pos hs (by positivity)
  have hle : s / (2 * Real.pi) ≤ t / (2 * Real.pi) := by gcongr
  have h5 := Real.rpow_le_rpow_of_nonpos hT hle (by norm_num : -(5 / 4 : ℝ) ≤ 0)
  have h15 := Real.rpow_le_rpow_of_nonpos hT hle (by norm_num : -(15 / 4 : ℝ) ≤ 0)
  simp only [hardyZErrorBoundRS]
  linarith

/-- `hardyZErrorBoundRS₀` is antitone on `t > 0`. -/
theorem hardyZErrorBoundRS₀_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    hardyZErrorBoundRS₀ t ≤ hardyZErrorBoundRS₀ s := by
  have hT : 0 < s / (2 * Real.pi) := div_pos hs (by positivity)
  have hle : s / (2 * Real.pi) ≤ t / (2 * Real.pi) := by gcongr
  have h3 := Real.rpow_le_rpow_of_nonpos hT hle (by norm_num : -(3 / 4 : ℝ) ≤ 0)
  have h := hardyZErrorBoundRS_anti hs hst
  simp only [hardyZErrorBoundRS₀]
  linarith

/-- `‖x‖ > hardyZErrorBoundRS t` from the same inequality at a lower rational endpoint
`s = sn/sd ≤ t = tn/td`. -/
@[kernel_reduce] theorem norm_gt_hardyZErrorBoundRS_of_le (x s t : ℝ) (sn sd tn td : ℕ)
    (hs : s = sfrac false sn sd) (ht : t = sfrac false tn td) (hsn : 1 ≤ sn)
    (hsd : 1 ≤ sd) (htd : 1 ≤ td)
    (hst : sn * td ≤ tn * sd) (h : ‖x‖ > hardyZErrorBoundRS s) :
    ‖x‖ > hardyZErrorBoundRS t := by
  have hs0 : 0 < s := by
    rw [hs, sfrac_false_div]; exact div_pos (Nat.cast_pos.mpr hsn) (Nat.cast_pos.mpr hsd)
  exact lt_of_le_of_lt
    (hardyZErrorBoundRS_anti hs0 (dec_le_dec sn sd tn td hs ht hsd htd hst)) h

/-- `norm_gt_hardyZErrorBoundRS_of_le` for the linear-free bound. -/
@[kernel_reduce] theorem norm_gt_hardyZErrorBoundRS₀_of_le (x s t : ℝ) (sn sd tn td : ℕ)
    (hs : s = sfrac false sn sd) (ht : t = sfrac false tn td) (hsn : 1 ≤ sn)
    (hsd : 1 ≤ sd) (htd : 1 ≤ td)
    (hst : sn * td ≤ tn * sd) (h : ‖x‖ > hardyZErrorBoundRS₀ s) :
    ‖x‖ > hardyZErrorBoundRS₀ t := by
  have hs0 : 0 < s := by
    rw [hs, sfrac_false_div]; exact div_pos (Nat.cast_pos.mpr hsn) (Nat.cast_pos.mpr hsd)
  exact lt_of_le_of_lt
    (hardyZErrorBoundRS₀_anti hs0 (dec_le_dec sn sd tn td hs ht hsd htd hst)) h

/-! ### The `Ψ`-derivative chain in builder shape

`correction_mk`'s companions for `Ψ'`, `Ψ''`, `Ψ'''` and `C₁`, each the divided form of the
corresponding product identity in `Correction.lean`. Every one has the same shape: the reciprocal
of `C = cos 2πp` first, then a combination of the trig leaves and the *previously built* derivative
enclosures. The builder assembles them in this order, renaming after each. -/

/-- `Ψ' = C⁻¹·(R₁ − C'·Ψ)`. -/
@[kernel_reduce] theorem deriv_correction_mk (p : ℝ)
    (h : Real.cos (sfrac false 2 1 * Real.pi * p) ≠ 0) :
    iteratedDeriv 1 Zeta.RiemannSiegel.correction p
      = (Real.cos (sfrac false 2 1 * Real.pi * p))⁻¹
        * (-(sfrac false 2 1 * Real.pi
                    * (sfrac false 2 1 * p
                          - sfrac false 1 1)
                * Real.sin (sfrac false 2 1 * Real.pi
                  * (p * p - p - sfrac false 1 16)))
            - -(sfrac false 2 1 * Real.pi
                  * Real.sin (sfrac false 2 1 * Real.pi * p))
                * Zeta.RiemannSiegel.correction p) := by
  have h2 : sfrac false 2 1 = (2 : ℝ) := by norm_num [sfrac]
  have h16 : sfrac false 1 16 = (1 / 16 : ℝ) := by norm_num [sfrac]
  have h1 : sfrac false 1 1 = (1 : ℝ) := by norm_num [sfrac]
  have hsq : p * p = p ^ 2 := by ring
  rw [h2] at h
  rw [h2, h16, h1, hsq, eq_inv_mul_iff_mul_eq₀ h]
  linear_combination Zeta.RiemannSiegel.cos_mul_iteratedDeriv_one p

/-- `Ψ'' = C⁻¹·(R₂ − 2C'·Ψ' − C''·Ψ)`. -/
@[kernel_reduce] theorem iteratedDeriv_two_correction_mk (p : ℝ)
    (h : Real.cos (sfrac false 2 1 * Real.pi * p) ≠ 0) :
    iteratedDeriv 2 Zeta.RiemannSiegel.correction p
      = (Real.cos (sfrac false 2 1 * Real.pi * p))⁻¹
        * (-((sfrac false 2 1 * Real.pi
                  * (sfrac false 2 1 * p - sfrac false 1 1))
                * (sfrac false 2 1 * Real.pi
                  * (sfrac false 2 1 * p - sfrac false 1 1))
                * Real.cos (sfrac false 2 1 * Real.pi
                  * (p * p - p - sfrac false 1 16)))
            - sfrac false 4 1 * Real.pi
                * Real.sin (sfrac false 2 1 * Real.pi
                  * (p * p - p - sfrac false 1 16))
            - sfrac false 2 1
                * -(sfrac false 2 1 * Real.pi
                  * Real.sin (sfrac false 2 1 * Real.pi * p))
                * iteratedDeriv 1 Zeta.RiemannSiegel.correction p
            - -(sfrac false 4 1 * (Real.pi * Real.pi)
                  * Real.cos (sfrac false 2 1 * Real.pi * p))
                * Zeta.RiemannSiegel.correction p) := by
  have h2 : sfrac false 2 1 = (2 : ℝ) := by norm_num [sfrac]
  have h4 : sfrac false 4 1 = (4 : ℝ) := by norm_num [sfrac]
  have h16 : sfrac false 1 16 = (1 / 16 : ℝ) := by norm_num [sfrac]
  have h1 : sfrac false 1 1 = (1 : ℝ) := by norm_num [sfrac]
  have hsq : p * p = p ^ 2 := by ring
  simp only [h2] at h
  simp only [h2, h4, h16, h1, hsq]
  rw [eq_inv_mul_iff_mul_eq₀ h]
  linear_combination Zeta.RiemannSiegel.cos_mul_iteratedDeriv_two p

/-- `Ψ''' = C⁻¹·(R₃ − 3C'·Ψ'' − 3C''·Ψ' − C'''·Ψ)`, with
`R₃ = sinφ·(φ')³ − 3·cosφ·φ'·φ''`, `φ'' = 4π`. -/
@[kernel_reduce] theorem iteratedDeriv_three_correction_mk (p : ℝ)
    (h : Real.cos (sfrac false 2 1 * Real.pi * p) ≠ 0) :
    iteratedDeriv 3 Zeta.RiemannSiegel.correction p
      = (Real.cos (sfrac false 2 1 * Real.pi * p))⁻¹
        * ((sfrac false 2 1 * Real.pi
                * (sfrac false 2 1 * p - sfrac false 1 1))
              * (sfrac false 2 1 * Real.pi
                * (sfrac false 2 1 * p - sfrac false 1 1))
              * (sfrac false 2 1 * Real.pi
                * (sfrac false 2 1 * p - sfrac false 1 1))
              * Real.sin (sfrac false 2 1 * Real.pi
                * (p * p - p - sfrac false 1 16))
            - sfrac false 3 1
                * (sfrac false 2 1 * Real.pi
                  * (sfrac false 2 1 * p - sfrac false 1 1))
                * (sfrac false 4 1 * Real.pi)
                    * Real.cos (sfrac false 2 1 * Real.pi
                      * (p * p - p - sfrac false 1 16))
            - sfrac false 3 1
                * -(sfrac false 2 1 * Real.pi
                  * Real.sin (sfrac false 2 1 * Real.pi * p))
                * iteratedDeriv 2 Zeta.RiemannSiegel.correction p
            - sfrac false 3 1
                * -(sfrac false 4 1 * (Real.pi * Real.pi)
                  * Real.cos (sfrac false 2 1 * Real.pi * p))
                * iteratedDeriv 1 Zeta.RiemannSiegel.correction p
            - sfrac false 8 1 * (Real.pi * Real.pi * Real.pi)
                * Real.sin (sfrac false 2 1 * Real.pi * p)
                * Zeta.RiemannSiegel.correction p) := by
  have h2 : sfrac false 2 1 = (2 : ℝ) := by norm_num [sfrac]
  have h3 : sfrac false 3 1 = (3 : ℝ) := by norm_num [sfrac]
  have h4 : sfrac false 4 1 = (4 : ℝ) := by norm_num [sfrac]
  have h8 : sfrac false 8 1 = (8 : ℝ) := by norm_num [sfrac]
  have h16 : sfrac false 1 16 = (1 / 16 : ℝ) := by norm_num [sfrac]
  have h1 : sfrac false 1 1 = (1 : ℝ) := by norm_num [sfrac]
  have hsq : p * p = p ^ 2 := by ring
  simp only [h2] at h
  simp only [h2, h3, h4, h8, h16, h1, hsq]
  rw [eq_inv_mul_iff_mul_eq₀ h]
  linear_combination Zeta.RiemannSiegel.cos_mul_iteratedDeriv_three p

/-- `C₁ = −Ψ'''·(96π²)⁻¹`, the reciprocal on the right as the builder assembles it. -/
@[kernel_reduce] theorem correctionLinear_mk (p : ℝ) :
    Zeta.RiemannSiegel.correctionLinear p
      = -(iteratedDeriv 3 Zeta.RiemannSiegel.correction p
          * (sfrac false 96 1 * (Real.pi * Real.pi))⁻¹) := by
  have h96 : sfrac false 96 1 = (96 : ℝ) := by norm_num [sfrac]
  rw [h96, Zeta.RiemannSiegel.correctionLinear_eq, div_eq_mul_inv]
  ring

/-- Reciprocal through a negation, for inverting enclosures with a negative centre
(`mkInvImageNear` inverts only positive ones). -/
theorem inv_eq_neg_inv_neg (x : ℝ) : x⁻¹ = -(-x)⁻¹ := by
  rw [inv_neg, neg_neg]

/-- Instance-free sign combination for the certificate: negative times positive. -/
theorem mul_neg_of_neg_pos_r (x y : ℝ) (hx : x < 0) (hy : 0 < y) : x * y < 0 :=
  mul_neg_of_neg_of_pos hx hy

/-- Instance-free sign combination for the certificate: positive times negative. -/
theorem mul_neg_of_pos_neg_r (x y : ℝ) (hx : 0 < x) (hy : y < 0) : x * y < 0 :=
  mul_neg_of_pos_of_neg hx hy

end BSN

