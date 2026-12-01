/-
The Riemann–Siegel main sum checked by one kernel-evaluated loop per endpoint.
-/
module

public import Zeta.Certificate.HardyZDefs
public import Enclosure.BinarySplit.Functions.CosPoly
public import Enclosure.BinarySplit.Functions.SinPoly

/-!
# The main sum as a loop inside the kernel

`mainSumRS_step2` adds two terms of `mainSumRS θ t ν` per citation, so an endpoint is a chain of
`ν/2` citations, each instantiating a 62-binder statement. Here the whole chain is ONE citation of
`mainSumRS_loop`, whose single side condition `mainSumLoopOk … = true` folds over a list of
per-term witnesses in lockstep with a per-batch table of `log n`/`(√n)⁻¹` enclosures. This is the
path `build_batch_rs` takes (`mainSumLoopNear?` in `Zeta.Certificate.NamedRS`); the step lemmas
remain as the fallback and as `build_batch_rs_step`.

* `mainSumLoop` is the fold, in ordinary notation (pattern matching). `@[kernel_reduce]` generates
  its kernel twin `mainSumLoop.raw`: a direct `MainSumWit.rec` on the witnesses (no `brecOn`, no
  matcher) with a `MainSumTab.rec` to take the table entry. The work of one step is the
  non-recursive `mainSumStep`, so the body under the recursors' binders is a single application of
  `mainSumStep.raw` to variables: the kernel re-instantiates everything under a binder at each
  β-step, and the arithmetic lives in the definition it unfolds afterwards.
* No rounding inside the loop: the centre is carried as `(XP − XN)/B²`; the result is rounded onto
  `·/B` once, at the end.
* The radius is `rS/B + ∑ (rA/B + (cA/B)·((rθ+3)/B + (tn/td)·(rL/B) + k·rπ/(2M)))`. Three of its
  four sums (`∑ rA`, `∑ cA`, `∑ cA·rL`) do not depend on the endpoint, so the table carries them as
  running totals and the loop only accumulates `K = ∑ cA·k` (`mainSumRadTot`).
* The witnesses and the table are their own inductive types rather than lists of tuples: one
  ι-step then yields all the fields of an entry.
* `TabValid B n sA sC sCL tab` says the table's entries enclose `log m` and `(√m)⁻¹` for
  `m = n, n+1, …` and that their running totals continue `sA sC sCL`; the builder proves it once
  per batch.
-/

@[expose] public section

namespace BSN
open Enclosure

/-- The per-term witnesses of one endpoint: for each term `n = 2, 3, …`, the sign `nφ` of the phase
centre, the multiple `k` of `π/2` it is reduced by, the reduced argument `u/B`, and the centre
`cI/B` of the certificate of `cos (u/B)` or `sin (u/B)`. -/
inductive MainSumWit : Type
  | nil
  | cons (nφ : Bool) (k u cI : ℕ) (tl : MainSumWit)

/-- The per-batch table: for each `n = 2, 3, …`, the enclosures `cL/B ± rL/B` of `log n` and
`cA/B ± rA/B` of `(√n)⁻¹`, and the running totals `sA = ∑ rA`, `sC = ∑ cA`, `sCL = ∑ cA·rL` up to
and including this entry. -/
inductive MainSumTab : Type
  | nil
  | cons (cL rL cA rA sA sC sCL : ℕ) (tl : MainSumTab)

/-- The sign of the quadrant `k mod 4`: `cos (r + k·π/2) = ε·g r` has `ε = −1` for `k ≡ 1, 2`. -/
@[kernel_reduce] def quadFlip (k : ℕ) : Bool := k % 4 == 1 || k % 4 == 2

/-- The phase condition of one term, cleared of denominators: the centre
`(±td·cθ − tn·cL)/(td·B)` of `θ − t·log n` is within `1/B` of `±(2M·u + k·Pc·B)/(2M·B)`, the
reduced point `±(u/B + k·(Pc/M)/2)`. It is `natAbsSubLe` on these fractions with the common factor
`B²` removed (`natAbsSubLe_of_mainSumPhaseOk`). -/
@[kernel_reduce] def mainSumPhaseOk (td B M Pc tn : ℕ) (nθ : Bool) (cθ : ℕ) (nφ : Bool)
    (k u cL : ℕ) : Bool :=
  numPos nθ (td * cθ) * (2 * M) + numNeg nφ (2 * M * u + k * Pc * B) * td
      ≤ td * (2 * M)
        + ((numNeg nθ (td * cθ) + tn * cL) * (2 * M) + numPos nφ (2 * M * u + k * Pc * B) * td) &&
    (numNeg nθ (td * cθ) + tn * cL) * (2 * M) + numPos nφ (2 * M * u + k * Pc * B) * td
      ≤ td * (2 * M)
        + (numPos nθ (td * cθ) * (2 * M) + numNeg nφ (2 * M * u + k * Pc * B) * td)

/-- `cn/Q` is the floor of `(P − N)/Den`: the two rounding conditions of `cosPolyOk`/`sinPolyOk`. -/
@[kernel_reduce] def polyRoundOk (cn Q Den N P : ℕ) : Bool :=
  cn * Den + N * Q ≤ P * Q && P * Q < (cn + 1) * Den + N * Q

/-- The thirteen-term certificate of `cos (u/B)`: the tail condition and the rounding conditions
of `cos_poly13_bound`, in the Horner form of `cosCertOk₂`. A definition of its own, so that the
ten-term check, which takes almost every term, unfolds a body no larger than before. -/
@[kernel_reduce] def cosCertLong (u B DI cn w w2 : ℕ) : Bool :=
  2 * u ^ 26 * (2 * DI) ≤ B ^ 26 * 403291461126605635584000000 &&
    polyRoundOk cn B (B ^ 24 * 620448401733239439360000)
      (w * (310224200866619719680000 * B ^ 22 + w2 * (861733891296165888000 * B ^ 18
        + w2 * (170978946685747200 * B ^ 14 + w2 * (7117005772800 * B ^ 10
        + w2 * (96909120 * B ^ 6 + w2 * (552 * B ^ 2)))))))
      (620448401733239439360000 * B ^ 24 + w2 * (25852016738884976640000 * B ^ 20
        + w2 * (15388105201717248000 * B ^ 16 + w2 * (1295295050649600 * B ^ 12
        + w2 * (29654190720 * B ^ 8 + w2 * (255024 * B ^ 4 + w2))))))

/-- `cosCertOk` with `w = u²` and `w2 = u⁴` passed in. The sums `N` and `P` of `cosPolyOk` are in
Horner form in `u⁴`, with coefficients that depend on `B` only. Where the ten-term polynomial's
tail condition fails (`u/B` near `π/2` once `B ≥ 2⁴⁸`), the check is that of the thirteen-term
polynomial, `cosCertLong`; the builder chooses `cn` the same way (`loopCentre?`). -/
@[kernel_reduce] def cosCertOk₂ (u B DI cn w w2 : ℕ) : Bool :=
  u < 21 * B && 2 * w ≤ 441 * (B * B) &&
    (if 2 * u ^ 20 * (2 * DI) ≤ B ^ 20 * 2432902008176640000 then
      polyRoundOk cn B (B ^ 18 * 6402373705728000)
        (w * (3201186852864000 * B ^ 16 + w2 * (8892185702400 * B ^ 12
          + w2 * (1764322560 * B ^ 8 + w2 * (73440 * B ^ 4 + w2)))))
        (6402373705728000 * B ^ 18 + w2 * (266765571072000 * B ^ 14
          + w2 * (158789030400 * B ^ 10 + w2 * (13366080 * B ^ 6 + w2 * (306 * B ^ 2)))))
    else cosCertLong u B DI cn w w2)

/-- The certificate of `cos (u/B)` at `1/DI` for the loop: `cosPolyOk u B B DI cn` (or its
thirteen-term analogue) without the conditions on `B` and `DI` alone (the loop
checks those once), and with fewer arithmetic operations per use. There is no `let`: the kernel
would re-instantiate the whole body once per `let`. -/
@[kernel_reduce] def cosCertOk (u B DI cn : ℕ) : Bool :=
  cosCertOk₂ u B DI cn (u * u) (u * u * (u * u))

/-- The thirteen-term certificate of `sin (u/B)`; see `cosCertLong`. -/
@[kernel_reduce] def sinCertLong (u B DI cn w w2 : ℕ) : Bool :=
  2 * u ^ 27 * (2 * DI) ≤ B ^ 27 * 10888869450418352160768000000 &&
    polyRoundOk cn B (B ^ 25 * 15511210043330985984000000)
      (u * w * (2585201673888497664000000 * B ^ 22 + w2 * (3077621040343449600000 * B ^ 18
        + w2 * (388588515194880000 * B ^ 14 + w2 * (11861676288000 * B ^ 10
        + w2 * (127512000 * B ^ 6 + w2 * (600 * B ^ 2)))))))
      (u * (15511210043330985984000000 * B ^ 24 + w2 * (129260083694424883200000 * B ^ 20
        + w2 * (42744736671436800000 * B ^ 16 + w2 * (2490952020480000 * B ^ 12
        + w2 * (43609104000 * B ^ 8 + w2 * (303600 * B ^ 4 + w2)))))))

/-- `sinCertOk` with `w = u²` and `w2 = u⁴` passed in; see `cosCertOk₂` (the ten-term tail
condition of `sin` first fails at `B = 2⁵¹`). -/
@[kernel_reduce] def sinCertOk₂ (u B DI cn w w2 : ℕ) : Bool :=
  u < 22 * B && 2 * w ≤ 484 * (B * B) &&
    (if 2 * u ^ 21 * (2 * DI) ≤ B ^ 21 * 51090942171709440000 then
      polyRoundOk cn B (B ^ 19 * 121645100408832000)
        (u * w * (20274183401472000 * B ^ 16 + w2 * (24135932620800 * B ^ 12
          + w2 * (3047466240 * B ^ 8 + w2 * (93024 * B ^ 4 + w2)))))
        (u * (121645100408832000 * B ^ 18 + w2 * (1013709170073600 * B ^ 14
          + w2 * (335221286400 * B ^ 10 + w2 * (19535040 * B ^ 6 + w2 * (342 * B ^ 2))))))
    else sinCertLong u B DI cn w w2)

/-- The certificate of `sin (u/B)` at `1/DI` for the loop; see `cosCertOk`. -/
@[kernel_reduce] def sinCertOk (u B DI cn : ℕ) : Bool :=
  sinCertOk₂ u B DI cn (u * u) (u * u * (u * u))

/-- One step of the loop: the in-range polynomial certificate of `cos (u/B)` (`k` even) or
`sin (u/B)` (`k` odd) at `1/DI`, the phase condition, and then the rest of the loop `cont` on the
updated state. -/
@[kernel_reduce] def mainSumStep (td B DI M Pc tn : ℕ) (nθ : Bool) (cθ : ℕ) (nφ : Bool)
    (k u cI cL cA : ℕ) (cont : ℕ → ℕ → ℕ → ℕ → Bool) (a XP XN K : ℕ) : Bool :=
  (if k % 2 = 0 then cosCertOk u B DI cI else sinCertOk u B DI cI) &&
    mainSumPhaseOk td B M Pc tn nθ cθ nφ k u cL &&
    (if quadFlip k then cont (a + 1) XP (XN + cA * cI) (K + cA * k)
      else cont (a + 1) (XP + cA * cI) XN (K + cA * k))

/-- The radius numerator over `B·B·td·2M`, from the four sums. -/
@[kernel_reduce] def mainSumRadTot (td B M rπ tn rθ rS sA sC sCL K : ℕ) : ℕ :=
  (rS + sA) * (B * td * (2 * M)) + 2 * M * (td * (rθ + 3)) * sC + 2 * M * tn * sCL
    + rπ * (td * B) * K

/-- The checks at the end of the loop: all `ν` terms were added, and `±cR/B`, `rR/B` are the
accumulated centre floored and the accumulated radius plus `1/B`, rounded up. -/
@[kernel_reduce] def mainSumFinalOk (td B M rπ tn rθ rS : ℕ) (nR : Bool)
    (cR rR ν sA sC sCL a XP XN K : ℕ) : Bool :=
  a == ν && natFloorLe XP XN nR cR B &&
    mainSumRadTot td B M rπ tn rθ rS sA sC sCL K + B * td * (2 * M) ≤ rR * (B * td * (2 * M))

/-- The loop: one witness of `ws` and one entry of `tab` per term (`tab` may be longer). The state
is the table's running totals `sA sC sCL`, the number `a` of terms added so far, the centre
`(XP − XN)/B²` and `K = ∑ cA·k`. The accumulators are passed on unevaluated (the kernel is
call-by-name); each occurs once in the next state, so nothing large is duplicated. -/
@[kernel_reduce] def mainSumLoop (td B DI M Pc rπ tn : ℕ) (nθ : Bool) (cθ rθ rS : ℕ) (nR : Bool)
    (cR rR ν : ℕ) : MainSumWit → MainSumTab → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .nil, _, sA, sC, sCL, a, XP, XN, K =>
    mainSumFinalOk td B M rπ tn rθ rS nR cR rR ν sA sC sCL a XP XN K
  | .cons .., .nil, _, _, _, _, _, _, _ => false
  | .cons nφ k u cI ws, .cons cL _ cA _ sA sC sCL tab, _, _, _, a, XP, XN, K =>
    mainSumStep td B DI M Pc tn nθ cθ nφ k u cI cL cA
      (mainSumLoop td B DI M Pc rπ tn nθ cθ rθ rS nR cR rR ν ws tab sA sC sCL) a XP XN K

/-- Everything `mainSumRS_loop` asks the kernel to evaluate: the denominator conditions, and the
loop started from the enclosure `±cS/B`, `rS/B` of the first term. -/
@[kernel_reduce] def mainSumLoopOk (td B DI M Pc rπ tn : ℕ) (nθ : Bool) (cθ rθ : ℕ) (nS : Bool)
    (cS rS : ℕ) (nR : Bool) (cR rR ν : ℕ) (ws : MainSumWit) (tab : MainSumTab) : Bool :=
  1 ≤ td * B * M * DI && 2 * DI == B &&
    mainSumLoop td B DI M Pc rπ tn nθ cθ rθ rS nR cR rR ν ws tab 0 0 0 1
      (numPos nS cS * B) (numNeg nS cS * B) 0

/-! ### The table of `log n` and `(√n)⁻¹` -/

/-- `tab` lists enclosures `(cL, rL, cA, rA)`, on the denominator `B`, of `log m` and `(√m)⁻¹` for
`m = n, n + 1, …`, each with the running totals of `rA`, `cA` and `cA·rL` that continue
`sA sC sCL`. -/
def TabValid (B : ℕ) : ℕ → ℕ → ℕ → ℕ → MainSumTab → Prop
  | _, _, _, _, .nil => True
  | n, sA, sC, sCL, .cons cL rL cA rA sA' sC' sCL' tl =>
    Real.IsNear (Real.log (sfrac false n 1)) false cL B rL B ∧
      Real.IsNear (Real.sqrt (n : ℝ))⁻¹ false cA B rA B ∧
      sA' = sA + rA ∧ sC' = sC + cA ∧ sCL' = sCL + cA * rL ∧ TabValid B (n + 1) sA' sC' sCL' tl

theorem TabValid.nil (B n sA sC sCL : ℕ) : TabValid B n sA sC sCL .nil := trivial

/-- One more entry in front. In `.raw` the next index `n'` and the running totals are literals
tied to the entry by `Nat.beq` checks, and `hL`/`hA` are stated as the sealed enclosures are. -/
@[kernel_reduce] theorem TabValid.cons (B n n' cL rL cA rA sA sC sCL sA' sC' sCL' : ℕ)
    (tl : MainSumTab) (hn : n' = n + 1) (hsA : sA' = sA + rA) (hsC : sC' = sC + cA)
    (hsCL : sCL' = sCL + cA * rL)
    (hL : Real.IsNear (Real.log (sfrac false n 1)) false cL B rL B)
    (hA : Real.IsNear (Real.sqrt (n : ℝ))⁻¹ false cA B rA B)
    (h : TabValid B n' sA' sC' sCL' tl) :
    TabValid B n sA sC sCL (.cons cL rL cA rA sA' sC' sCL' tl) := by
  subst hn
  exact ⟨hL, hA, hsA, hsC, hsCL, h⟩

/-! ### Soundness -/

/-- The phase condition in the form `mainSumTerm_bound` takes. -/
theorem natAbsSubLe_of_mainSumPhaseOk (td B M Pc tn : ℕ) (nθ : Bool) (cθ : ℕ) (nφ : Bool)
    (k u cL : ℕ) (h : mainSumPhaseOk td B M Pc tn nθ cθ nφ k u cL = true) :
    natAbsSubLe (numPos nθ (td * cθ)) (numNeg nθ (td * cθ) + tn * cL) (td * B)
      (numPos nφ (2 * M * u + k * Pc * B)) (numNeg nφ (2 * M * u + k * Pc * B)) (2 * M * B) 1 B
      = true := by
  simp only [mainSumPhaseOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  simp only [natAbsSubLe, Bool.and_eq_true, decide_eq_true_eq]
  generalize numPos nθ (td * cθ) = XP at h1 h2 ⊢
  generalize numNeg nθ (td * cθ) + tn * cL = XN at h1 h2 ⊢
  generalize numPos nφ (2 * M * u + k * Pc * B) = YP at h1 h2 ⊢
  generalize numNeg nφ (2 * M * u + k * Pc * B) = YN at h1 h2 ⊢
  constructor
  · calc (XP * (2 * M * B) + YN * (td * B)) * B
        = (XP * (2 * M) + YN * td) * (B * B) := by ring
      _ ≤ (td * (2 * M) + (XN * (2 * M) + YP * td)) * (B * B) := Nat.mul_le_mul_right _ h1
      _ = 1 * (td * B * (2 * M * B)) + (XN * (2 * M * B) + YP * (td * B)) * B := by ring
  · calc (YP * (td * B) + XN * (2 * M * B)) * B
        = (XN * (2 * M) + YP * td) * (B * B) := by ring
      _ ≤ (td * (2 * M) + (XP * (2 * M) + YN * td)) * (B * B) := Nat.mul_le_mul_right _ h2
      _ = 1 * (td * B * (2 * M * B)) + (YN * (td * B) + XP * (2 * M * B)) * B := by ring

/-- What the loop's `cos` check certifies: the enclosure of `cos (u/B)`, from the ten-term or
the thirteen-term polynomial. -/
theorem cos_near_of_cosCertOk (u B DI cn : ℕ) (hB : 1 ≤ B) (hDI : 1 ≤ DI) (hQ : 2 * DI ≤ B)
    (h : cosCertOk u B DI cn = true) :
    Real.IsNear (Real.cos ((u : ℝ) / B)) false cn B 1 DI := by
  simp only [cosCertOk, cosCertOk₂, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split_ifs at h3 with ht
  · simp only [polyRoundOk, Bool.and_eq_true, decide_eq_true_eq] at h3
    obtain ⟨h4, h5⟩ := h3
    refine cos_poly_bound u B B DI cn hB hDI h1 ?_ ht ?_ ?_ hQ
    · convert h2 using 1 <;> ring
    · convert h4 using 1 <;> ring
    · convert h5 using 1 <;> ring
  · simp only [cosCertLong, polyRoundOk, Bool.and_eq_true, decide_eq_true_eq] at h3
    obtain ⟨ht', h4, h5⟩ := h3
    refine cos_poly13_bound u B B DI cn hB hDI (by lia) ?_ ht' ?_ ?_ hQ
    · nlinarith [h2, Nat.zero_le (B * B)]
    · convert h4 using 1 <;> ring
    · convert h5 using 1 <;> ring

/-- What the loop's `sin` check certifies; see `cos_near_of_cosCertOk`. -/
theorem sin_near_of_sinCertOk (u B DI cn : ℕ) (hB : 1 ≤ B) (hDI : 1 ≤ DI) (hQ : 2 * DI ≤ B)
    (h : sinCertOk u B DI cn = true) :
    Real.IsNear (Real.sin ((u : ℝ) / B)) false cn B 1 DI := by
  simp only [sinCertOk, sinCertOk₂, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split_ifs at h3 with ht
  · simp only [polyRoundOk, Bool.and_eq_true, decide_eq_true_eq] at h3
    obtain ⟨h4, h5⟩ := h3
    refine sin_poly_bound u B B DI cn hB hDI h1 ?_ ht ?_ ?_ hQ
    · convert h2 using 1 <;> ring
    · convert h4 using 1 <;> ring
    · convert h5 using 1 <;> ring
  · simp only [sinCertLong, polyRoundOk, Bool.and_eq_true, decide_eq_true_eq] at h3
    obtain ⟨ht', h4, h5⟩ := h3
    refine sin_poly13_bound u B B DI cn hB hDI (by lia) ?_ ht' ?_ ?_ hQ
    · nlinarith [h2, Nat.zero_le (B * B)]
    · convert h4 using 1 <;> ring
    · convert h5 using 1 <;> ring

/-- The four quadrants of `k mod 4`, from what the loop's certificate gives (`hc` for even `k`, `hs`
for odd `k`): `g = cos` or `sin`, its sign, and the enclosure of `g (u/B)`. -/
theorem quad_cases (k u B DI cI : ℕ)
    (hc : k % 2 = 0 → Real.IsNear (Real.cos ((u : ℝ) / (B : ℝ))) false cI B 1 DI)
    (hs : k % 2 = 1 → Real.IsNear (Real.sin ((u : ℝ) / (B : ℝ))) false cI B 1 DI) :
    ∃ (g : ℝ → ℝ) (ε : ℝ), |ε| = 1 ∧
      (∀ r : ℝ, Real.cos (r + (k : ℝ) * (Real.pi / 2)) = ε * g r) ∧
      sfrac (quadFlip k) cI B = ε * sfrac false cI B ∧
      Real.IsNear (g ((u : ℝ) / (B : ℝ))) false cI B 1 DI := by
  have hk : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h2 : k % 2 = (k % 4) % 2 := by omega
  rw [h2] at hc hs
  generalize hj : k % 4 = j at hc hs hk
  have hflip : quadFlip k = (j == 1 || j == 2) := by rw [quadFlip, hj]
  rw [hflip]
  interval_cases j
  · exact ⟨Real.cos, quadSignPos, abs_quadSignPos, cos_quad_nat0 k hj,
      sfrac_eq_quadSignPos_mul false cI B, hc rfl⟩
  · exact ⟨Real.sin, quadSignNeg, abs_quadSignNeg, cos_quad_nat1 k hj,
      sfrac_not_eq_quadSignNeg_mul false cI B, hs rfl⟩
  · exact ⟨Real.cos, quadSignNeg, abs_quadSignNeg, cos_quad_nat2 k hj,
      sfrac_not_eq_quadSignNeg_mul false cI B, hc rfl⟩
  · exact ⟨Real.sin, quadSignPos, abs_quadSignPos, cos_quad_nat3 k hj,
      sfrac_eq_quadSignPos_mul false cI B, hs rfl⟩

/-- The radius numerator over `B·B·td·2M` after one more term (the form the proof uses; the loop
evaluates `mainSumRadTot` once, at the end). -/
def mainSumRad (td B M rπ tn rθ k rL cA rA R : ℕ) : ℕ :=
  R + (rA * (B * td * (2 * M)) + cA * (2 * M * (td * (rθ + 3) + tn * rL) + k * rπ * (td * B)))

theorem mainSumRadTot_step (td B M rπ tn rθ rS sA sC sCL K k rL cA rA : ℕ) :
    mainSumRadTot td B M rπ tn rθ rS (sA + rA) (sC + cA) (sCL + cA * rL) (K + cA * k)
      = mainSumRad td B M rπ tn rθ k rL cA rA (mainSumRadTot td B M rπ tn rθ rS sA sC sCL K) := by
  simp only [mainSumRadTot, mainSumRad]
  ring

/-- One step of the loop keeps the invariant
`|mainSumRS θ t a − (XP − XN)/B²| ≤ R/(B²·td·2M)`. -/
theorem mainSumLoop_step_sound (θ t : ℝ) (td B DI M Pc rπ tn : ℕ) (nθ : Bool) (cθ rθ : ℕ)
    (htd : td ≠ 0) (hB : B ≠ 0) (hM : M ≠ 0) (hDI : (2 : ℝ) * DI = B)
    (hpi : Real.IsNear Real.pi false Pc M rπ M) (ht : t = sfrac false tn td)
    (hθ : Real.IsNear θ nθ cθ B rθ B)
    (a XP XN R : ℕ) (nφ : Bool) (k u cI cL rL cA rA : ℕ)
    (hL : Real.IsNear (Real.log (sfrac false (a + 1) 1)) false cL B rL B)
    (hA : Real.IsNear (Real.sqrt ((a + 1 : ℕ) : ℝ))⁻¹ false cA B rA B)
    (hc : k % 2 = 0 → Real.IsNear (Real.cos ((u : ℝ) / (B : ℝ))) false cI B 1 DI)
    (hs : k % 2 = 1 → Real.IsNear (Real.sin ((u : ℝ) / (B : ℝ))) false cI B 1 DI)
    (hφ : mainSumPhaseOk td B M Pc tn nθ cθ nφ k u cL = true)
    (hinv : |mainSumRS θ t a - ((XP : ℝ) - XN) / ((B : ℝ) * B)|
      ≤ (R : ℝ) / ((B : ℝ) * B * td * (2 * M))) :
    |mainSumRS θ t (a + 1)
        - (((XP + numPos (quadFlip k) (cA * cI) : ℕ) : ℝ)
            - ((XN + numNeg (quadFlip k) (cA * cI) : ℕ) : ℝ)) / ((B : ℝ) * B)|
      ≤ ((mainSumRad td B M rπ tn rθ k rL cA rA R : ℕ) : ℝ)
          / ((B : ℝ) * B * td * (2 * M)) := by
  obtain ⟨g, ε, hε, hquad, hsign, hI⟩ := quad_cases k u B DI cI hc hs
  have hterm := mainSumTerm_bound θ g ε (a + 1) tn td k B DI M nθ cθ rθ cL rL cA rA nφ u Pc rπ
    false cI (quadFlip k) hε hquad hsign htd hB hM hDI hθ hL hA hpi hI
    (natAbsSubLe_of_mainSumPhaseOk td B M Pc tn nθ cθ nφ k u cL hφ)
  rw [main_sum_rs_succ θ t a (a + 1) rfl, main_sum_rs_term_mk θ t tn td (a + 1) ht]
  have hBr : (0 : ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
  have hMr : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have htdr : (0 : ℝ) < td := by exact_mod_cast Nat.pos_of_ne_zero htd
  have eX : (((XP + numPos (quadFlip k) (cA * cI) : ℕ) : ℝ)
        - ((XN + numNeg (quadFlip k) (cA * cI) : ℕ) : ℝ)) / ((B : ℝ) * B)
      = ((XP : ℝ) - XN) / ((B : ℝ) * B) + sfrac false cA B * sfrac (quadFlip k) cI B := by
    rw [sfrac_eq_parts (quadFlip k), sfrac_false_div]
    cases quadFlip k <;> simp [numPos, numNeg] <;> field_simp <;> ring
  have eR : ((mainSumRad td B M rπ tn rθ k rL cA rA R : ℕ) : ℝ) / ((B : ℝ) * B * td * (2 * M))
      = (R : ℝ) / ((B : ℝ) * B * td * (2 * M)) + ((rA : ℝ) / B + sfrac false cA B
          * (((rθ : ℝ) + 3) / B + sfrac false tn td * ((rL : ℝ) / B)
            + (k : ℝ) * rπ / (2 * M))) := by
    simp only [mainSumRad, sfrac_false_div]
    push_cast
    field_simp
  rw [eX, eR]
  have : mainSumRS θ t a
        + (Real.sqrt ((a + 1 : ℕ) : ℝ))⁻¹
          * Real.cos (θ - sfrac false tn td * Real.log (sfrac false (a + 1) 1))
        - (((XP : ℝ) - XN) / ((B : ℝ) * B) + sfrac false cA B * sfrac (quadFlip k) cI B)
      = (mainSumRS θ t a - ((XP : ℝ) - XN) / ((B : ℝ) * B))
        + ((Real.sqrt ((a + 1 : ℕ) : ℝ))⁻¹
            * Real.cos (θ - sfrac false tn td * Real.log (sfrac false (a + 1) 1))
          - sfrac false cA B * sfrac (quadFlip k) cI B) := by ring
  rw [this]
  exact (abs_add_le _ _).trans (add_le_add hinv hterm)

/-- The loop is sound: from the invariant at `a` and a valid table from `a + 1` on, a successful
run encloses `mainSumRS θ t ν`. -/
theorem mainSumLoop_sound (θ t : ℝ) (td B DI M Pc rπ tn : ℕ) (nθ : Bool) (cθ rθ rS : ℕ)
    (nR : Bool) (cR rR ν : ℕ)
    (htd : td ≠ 0) (hB : B ≠ 0) (hM : M ≠ 0) (hDI0 : DI ≠ 0) (hDIB : 2 * DI = B)
    (hpi : Real.IsNear Real.pi false Pc M rπ M) (ht : t = sfrac false tn td)
    (hθ : Real.IsNear θ nθ cθ B rθ B) :
    ∀ (ws : MainSumWit) (tab : MainSumTab) (sA sC sCL a XP XN K : ℕ),
      TabValid B (a + 1) sA sC sCL tab →
      |mainSumRS θ t a - ((XP : ℝ) - XN) / ((B : ℝ) * B)|
        ≤ ((mainSumRadTot td B M rπ tn rθ rS sA sC sCL K : ℕ) : ℝ)
            / ((B : ℝ) * B * td * (2 * M)) →
      mainSumLoop td B DI M Pc rπ tn nθ cθ rθ rS nR cR rR ν ws tab sA sC sCL a XP XN K = true →
      Real.IsNear (mainSumRS θ t ν) nR cR B rR B := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
  have hMr : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have htdr : (0 : ℝ) < td := by exact_mod_cast Nat.pos_of_ne_zero htd
  have hDI : (2 : ℝ) * DI = B := by exact_mod_cast hDIB
  intro ws
  induction ws with
  | nil =>
    intro tab sA sC sCL a XP XN K _ hinv h
    simp only [mainSumLoop, mainSumFinalOk, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hfl⟩, hrad⟩ := h
    generalize mainSumRadTot td B M rπ tn rθ rS sA sC sCL K = R at hinv hrad
    have hfl' := abs_sub_le_of_natFloorLe (Nat.pos_of_ne_zero hB) hfl
    push_cast at hfl'
    have hrad' : (R : ℝ) + B * td * (2 * M) ≤ rR * ((B : ℝ) * td * (2 * M)) := by
      exact_mod_cast hrad
    have key : (R : ℝ) / ((B : ℝ) * B * td * (2 * M)) + 1 / B
        = ((R : ℝ) + B * td * (2 * M)) / ((B : ℝ) * B * td * (2 * M)) := by
      field_simp
    have keyR : (rR : ℝ) / B
        = (rR : ℝ) * ((B : ℝ) * td * (2 * M)) / ((B : ℝ) * B * td * (2 * M)) := by
      field_simp
    rw [Real.IsNear]
    calc |mainSumRS θ t a - sfrac nR cR B|
        ≤ |mainSumRS θ t a - ((XP : ℝ) - XN) / ((B : ℝ) * B)|
          + |((XP : ℝ) - XN) / ((B : ℝ) * B) - sfrac nR cR B| := abs_sub_le _ _ _
      _ ≤ (R : ℝ) / ((B : ℝ) * B * td * (2 * M)) + 1 / B := add_le_add hinv hfl'
      _ ≤ (rR : ℝ) / B := by
        rw [key, keyR]
        exact div_le_div_of_nonneg_right hrad' (by positivity)
  | cons nφ k u cI ws ih =>
    intro tab sA sC sCL a XP XN K htab hinv h
    cases tab with
    | nil => simp [mainSumLoop] at h
    | cons cL rL cA rA sA' sC' sCL' tl =>
      simp only [mainSumLoop, mainSumStep, Bool.and_eq_true] at h
      obtain ⟨⟨hcert, hφ⟩, hrest⟩ := h
      obtain ⟨hL, hA, rfl, rfl, rfl, htl⟩ := htab
      have hc : k % 2 = 0 → Real.IsNear (Real.cos ((u : ℝ) / (B : ℝ))) false cI B 1 DI := by
        intro hk
        rw [ite_eq_left hk] at hcert
        exact cos_near_of_cosCertOk u B DI cI (Nat.pos_of_ne_zero hB)
          (Nat.pos_of_ne_zero hDI0) hDIB.le hcert
      have hs : k % 2 = 1 → Real.IsNear (Real.sin ((u : ℝ) / (B : ℝ))) false cI B 1 DI := by
        intro hk
        rw [ite_eq_right (by lia)] at hcert
        exact sin_near_of_sinCertOk u B DI cI (Nat.pos_of_ne_zero hB)
          (Nat.pos_of_ne_zero hDI0) hDIB.le hcert
      have hrest' : mainSumLoop td B DI M Pc rπ tn nθ cθ rθ rS nR cR rR ν ws tl (sA + rA)
          (sC + cA) (sCL + cA * rL) (a + 1) (XP + numPos (quadFlip k) (cA * cI))
          (XN + numNeg (quadFlip k) (cA * cI)) (K + cA * k) = true := by
        cases hq : quadFlip k <;> rw [hq] at hrest <;> simpa [numPos, numNeg] using hrest
      refine ih tl _ _ _ (a + 1) _ _ _ htl ?_ hrest'
      rw [mainSumRadTot_step]
      exact mainSumLoop_step_sound θ t td B DI M Pc rπ tn nθ cθ rθ htd hB hM hDI hpi ht hθ
        a XP XN _ nφ k u cI cL rL cA rA hL hA hc hs hφ hinv

/-- **The whole main sum of one endpoint in one step.** From the enclosure `hS` of the first term
`mainSumRS θ t 1 = cos θ`, the phase `θ`, `π`, and a valid table `tab` of `log n`/`(√n)⁻¹`
enclosures from `n = 2` on, all on the denominator `B` (`π` on `M`): the enclosure of
`mainSumRS θ t ν` on `B`. The witnesses `ws` (one `(nφ, k, u, cI)` per term `2 … ν`) are checked by
the kernel-evaluated loop `mainSumLoopOk`, the only numeral condition. The arguments that are the
same for a whole batch come first. -/
@[kernel_reduce] theorem mainSumRS_loop (td B DI M Pc rπ : ℕ)
    (hpi : Real.IsNear Real.pi false Pc M rπ M) (tab : MainSumTab)
    (htab : TabValid B 2 0 0 0 tab) (θ t : ℝ) (tn : ℕ) (nθ : Bool) (cθ rθ : ℕ)
    (ht : t = sfrac false tn td) (hθ : Real.IsNear θ nθ cθ B rθ B)
    (ν : ℕ) (nS : Bool) (cS rS : ℕ)
    (hS : Real.IsNear (mainSumRS θ t 1) nS cS B rS B) (nR : Bool) (cR rR : ℕ)
    (ws : MainSumWit)
    (h : mainSumLoopOk td B DI M Pc rπ tn nθ cθ rθ nS cS rS nR cR rR ν ws tab = true) :
    Real.IsNear (mainSumRS θ t ν) nR cR B rR B := by
  simp only [mainSumLoopOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hpos, hDI⟩, hloop⟩ := h
  have hp : td ≠ 0 ∧ B ≠ 0 ∧ M ≠ 0 ∧ DI ≠ 0 := by
    simpa [Nat.one_le_iff_ne_zero, Nat.mul_ne_zero_iff, and_assoc] using hpos
  obtain ⟨htd, hB, hM, hDI0⟩ := hp
  have hBr : (0 : ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
  have hMr : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have htdr : (0 : ℝ) < td := by exact_mod_cast Nat.pos_of_ne_zero htd
  refine mainSumLoop_sound θ t td B DI M Pc rπ tn nθ cθ rθ rS nR cR rR ν htd hB hM hDI0 hDI
    hpi ht hθ ws tab 0 0 0 1 _ _ 0 htab ?_ hloop
  rw [Real.IsNear] at hS
  have e1 : (((numPos nS cS * B : ℕ) : ℝ) - ((numNeg nS cS * B : ℕ) : ℝ)) / ((B : ℝ) * B)
      = sfrac nS cS B := by
    rw [sfrac_eq_parts]; push_cast; field_simp
  have e2 : ((mainSumRadTot td B M rπ tn rθ rS 0 0 0 0 : ℕ) : ℝ) / ((B : ℝ) * B * td * (2 * M))
      = (rS : ℝ) / B := by
    simp only [mainSumRadTot]; push_cast; field_simp; ring
  rw [e1, e2]
  exact hS

end BSN

end
