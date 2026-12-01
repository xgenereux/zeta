/-
The points of a Riemann–Siegel batch checked by one kernel-evaluated loop.
-/
module

public import Zeta.Zeros.Certificates.Basic
public import Zeta.Certificate.HardyZDefs

/-!
# A batch as a table of points and one check

A Riemann–Siegel batch whose brackets tile an interval has `n + 1` points for `n` brackets. The
row-by-row path (`Zeta.Zeros.BuildCertsRS`) proves, for each bracket, a `ZIntervalRS.Certificate₀`
from six lemma applications, then a list of the brackets, a disjointness chain, and closes
`BatchSpec` by reflexivity on that list. Here the batch is

* a table `PointTab` with one entry per point: the endpoint `tn/td` and the enclosure
  `±cn/cd ± rn/rd` of Hardy's `Z` approximant there (`full` says which approximant:
  `hardyZApproximantRS₀`, or `hardyZApproximantRS` for the points where the linear-free one does
  not clear its error bound). Between two points the table may hold a `bound` entry: upper bounds
  `u₀n/u₀d`, `u₁n/u₁d` of the two error bounds at an anchor `sn/sd` at or below the previous
  point, which replace the current ones for the points that follow. The error bounds decrease
  with the height, so a long batch re-anchors them from time to time;
* `PointsValid tab`: every entry's enclosure or bound holds. The builder proves it by a chain of
  `PointsValid.cons₀`/`cons₁`/`bound` from the per-endpoint auxiliary theorems it already
  produces;
* one Boolean function `pointsOk`, which the kernel evaluates: at the first point `32π ≤ t`, and
  walking the table, at each point that the points increase, that the enclosure clears the
  current error bound (the condition of `norm_gt_of_isNear` against the upper bound `un/ud`,
  which is valid above its anchor by antitonicity) and that its sign differs from the previous
  point's; at the end the count and the last endpoint;
* `batchSpec_of_points`: these give `BatchSpec n an ad bn bd`.

A point whose enclosure clears the error bound fixes the sign of the true `Z` there
(`zSign_of_point`), whichever approximant was used, so a bracket only needs the signs at its two
ends to differ; the intermediate `ZIntervalRS.Certified` is not built.

`pointsLoop` and `pointsOk` are written with pattern matching; `@[kernel_reduce]` generates their
kernel twins `pointsLoop.raw` and `pointsOk.raw`, direct `PointTab.rec` terms, as for
`BSN.mainSumLoop`. The work of one step is `pointStep` (`boundStep` for a `bound` entry), so the
body under the recursor's binders is a single application of its twin to variables.
-/

@[expose] public section

namespace Zeta.Certificates
open Enclosure BSN

/-- The points of a batch, in increasing order. `cons`: a point, with its number `i` (the first
point is `0`), whether the full approximant is used (`full`), the endpoint `tn/td`, and the
enclosure `±cn/cd ± rn/rd` of the approximant there. `bound`: from here on the error bounds are
`u₀n/u₀d` (linear-free approximant) and `u₁n/u₁d` (full approximant), bounded at the anchor
`sn/sd`.

The point numbers are in the table, as literals, so that the loop's bracket count is a literal at
every step. With a counter `k + 1` passed along unevaluated, a term nested once per point, the
check became quadratic beyond about 35 000 points (probably because the 32-bit hashes of such a
chain, an iterated map, start to repeat and the kernel's caches then compare the chains
structurally). -/
inductive PointTab : Type
  | nil
  | cons (i : ℕ) (full : Bool) (tn td : ℕ) (neg : Bool) (cn cd rn rd : ℕ) (tl : PointTab)
  | bound (sn sd u₀n u₀d u₁n u₁d : ℕ) (tl : PointTab)

/-- The enclosure `cn/cd ± rn/rd` (in magnitude) clears the bound `un/ud`:
`un/ud + rn/rd < cn/cd`, cross-multiplied. With `un/ud = ce/cde + re/rde` this is the condition
of `norm_gt_of_isNear`. -/
@[kernel_reduce] def pointMarginOk (un ud cn cd rn rd : ℕ) : Bool :=
  1 ≤ cd && 1 ≤ rd && un * (cd * rd) + rn * (ud * cd) < cn * (ud * rd)

/-- One step of the loop, at the point number `i`, `tn/td`, after the point number `k`, `ptn/ptd`,
of sign `pneg`, with the current error bounds `u₀n/u₀d`, `u₁n/u₁d`: `i = k + 1`, the points are
in order, the signs differ, the enclosure clears the error bound of its approximant; then the
rest of the loop `cont`. -/
@[kernel_reduce] def pointStep (i : ℕ) (full : Bool) (tn td : ℕ) (neg : Bool) (cn cd rn rd : ℕ)
    (cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ → Bool) (u₀n u₀d u₁n u₁d ptn ptd : ℕ) (pneg : Bool)
    (k : ℕ) : Bool :=
  i == k + 1 && 1 ≤ td && ptn * td ≤ tn * ptd && (if pneg then !neg else neg) &&
    (if full then pointMarginOk u₁n u₁d cn cd rn rd else pointMarginOk u₀n u₀d cn cd rn rd) &&
    cont u₀n u₀d u₁n u₁d tn td neg i

/-- A `bound` entry after the point `ptn/ptd`: its anchor `sn/sd` is positive and at most
`ptn/ptd`; then the rest of the loop `cont` with the new bounds. -/
@[kernel_reduce] def boundStep (sn sd v₀n v₀d v₁n v₁d : ℕ)
    (cont : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ → Bool) (ptn ptd : ℕ) (pneg : Bool) (k : ℕ) :
    Bool :=
  1 ≤ sn && 1 ≤ sd && 1 ≤ v₀d && 1 ≤ v₁d && sn * ptd ≤ ptn * sd &&
    cont v₀n v₀d v₁n v₁d ptn ptd pneg k

/-- The checks at the end of the loop: the last point is number `n` and is `bn/bd`. -/
@[kernel_reduce] def pointsFinalOk (n bn bd ptn ptd k : ℕ) : Bool :=
  k == n && ptn == bn && ptd == bd

/-- The loop over the entries after the first point. The state is the current error bounds, the
previous point `ptn/ptd`, its sign and its number `k`, which is the number of brackets so far. -/
@[kernel_reduce] def pointsLoop (n bn bd : ℕ) :
    PointTab → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ → Bool
  | .nil, _, _, _, _, ptn, ptd, _, k => pointsFinalOk n bn bd ptn ptd k
  | .cons i full tn td neg cn cd rn rd tl, u₀n, u₀d, u₁n, u₁d, ptn, ptd, pneg, k =>
    pointStep i full tn td neg cn cd rn rd (pointsLoop n bn bd tl) u₀n u₀d u₁n u₁d ptn ptd pneg
      k
  | .bound sn sd v₀n v₀d v₁n v₁d tl, _, _, _, _, ptn, ptd, pneg, k =>
    boundStep sn sd v₀n v₀d v₁n v₁d (pointsLoop n bn bd tl) ptn ptd pneg k

/-- The checks at the first point `tn/td`, which carries the first error bounds: it is the stated
left end `an/ad`, `32π ≤ an/ad` (as `BSN.thirtyTwoPi_le_dec`), its enclosure clears the error
bound; then the loop `cont` over the other entries. -/
@[kernel_reduce]
def pointsHeadOk (u₀n u₀d u₁n u₁d n an ad : ℕ) (full : Bool) (tn td cn cd rn rd : ℕ)
    (cont : Bool) : Bool :=
  1 ≤ n && 1 ≤ u₀d && 1 ≤ u₁d && 1 ≤ ad && 504 * ad ≤ 5 * an && tn == an && td == ad &&
    (if full then pointMarginOk u₁n u₁d cn cd rn rd else pointMarginOk u₀n u₀d cn cd rn rd) &&
    cont

/-- Everything `batchSpec_of_points` asks the kernel to evaluate: the table `tab` of points gives
`n` brackets from `an/ad` to `bn/bd`, every point clears the current error bound, `u₀n/u₀d`
(linear-free approximant) or `u₁n/u₁d` (full approximant) until a `bound` entry replaces them,
and consecutive signs differ. -/
@[kernel_reduce] def pointsOk (u₀n u₀d u₁n u₁d n an ad bn bd : ℕ) : PointTab → Bool
  | .cons _ full tn td neg cn cd rn rd tl =>
    pointsHeadOk u₀n u₀d u₁n u₁d n an ad full tn td cn cd rn rd
      (pointsLoop n bn bd tl u₀n u₀d u₁n u₁d tn td neg 0)
  | _ => false

/-! ### The table's validity -/

/-- Every point entry of the table is an enclosure of the approximant it names at its endpoint,
and every `bound` entry bounds the two error bounds at its anchor. -/
def PointsValid : PointTab → Prop
  | .nil => True
  | .cons _ full tn td neg cn cd rn rd tl =>
    (if full then Real.IsNear (hardyZApproximantRS (sfrac false tn td)) neg cn cd rn rd
      else Real.IsNear (hardyZApproximantRS₀ (sfrac false tn td)) neg cn cd rn rd) ∧
    PointsValid tl
  | .bound sn sd u₀n u₀d u₁n u₁d tl =>
    hardyZErrorBoundRS₀ (sfrac false sn sd) ≤ sfrac false u₀n u₀d ∧
      hardyZErrorBoundRS (sfrac false sn sd) ≤ sfrac false u₁n u₁d ∧ PointsValid tl

theorem PointsValid.nil : PointsValid .nil := trivial

/-- One more point in front, enclosed with the linear-free approximant. -/
theorem PointsValid.cons₀ (i tn td : ℕ) (neg : Bool) (cn cd rn rd : ℕ) (tl : PointTab)
    (h : Real.IsNear (hardyZApproximantRS₀ (sfrac false tn td)) neg cn cd rn rd)
    (htl : PointsValid tl) : PointsValid (.cons i false tn td neg cn cd rn rd tl) :=
  ⟨h, htl⟩

/-- One more point in front, enclosed with the full approximant. -/
theorem PointsValid.cons₁ (i tn td : ℕ) (neg : Bool) (cn cd rn rd : ℕ) (tl : PointTab)
    (h : Real.IsNear (hardyZApproximantRS (sfrac false tn td)) neg cn cd rn rd)
    (htl : PointsValid tl) : PointsValid (.cons i true tn td neg cn cd rn rd tl) :=
  ⟨h, htl⟩

/-- New error bounds in front, anchored at `sn/sd`. -/
theorem PointsValid.bound (sn sd u₀n u₀d u₁n u₁d : ℕ) (tl : PointTab)
    (h₀ : hardyZErrorBoundRS₀ (sfrac false sn sd) ≤ sfrac false u₀n u₀d)
    (h₁ : hardyZErrorBoundRS (sfrac false sn sd) ≤ sfrac false u₁n u₁d)
    (htl : PointsValid tl) : PointsValid (.bound sn sd u₀n u₀d u₁n u₁d tl) :=
  ⟨h₀, h₁, htl⟩

/-! ### The error bound as an upper bound -/

/-- The upper end of a positive-centred enclosure, as one fraction (rounded up if the builder
wishes). -/
@[kernel_reduce] theorem le_sfrac_of_isNear (e : ℝ) (cn cd rn rd un ud : ℕ)
    (he : Real.IsNear e false cn cd rn rd) (hcd : 1 ≤ cd) (hrd : 1 ≤ rd) (hud : 1 ≤ ud)
    (h : (cn * rd + rn * cd) * ud ≤ un * (cd * rd)) : e ≤ sfrac false un ud := by
  have hcdR : (0 : ℝ) < cd := Nat.cast_pos.mpr hcd
  have hrdR : (0 : ℝ) < rd := Nat.cast_pos.mpr hrd
  have hudR : (0 : ℝ) < ud := Nat.cast_pos.mpr hud
  have hR : ((cn : ℝ) * rd + rn * cd) * ud ≤ un * ((cd : ℝ) * rd) := by exact_mod_cast h
  have hup := he.upper
  rw [sfrac_false_div] at hup ⊢
  refine hup.trans ?_
  rw [div_add_div _ _ hcdR.ne' hrdR.ne', div_le_div_iff₀ (by positivity) hudR]
  linarith

/-- The full approximant's error bound is the smaller one, so a bound for the linear-free one
serves where no separate bound was computed. -/
theorem hardyZErrorBoundRS_le_of_le₀ (sn sd un ud : ℕ)
    (h : hardyZErrorBoundRS₀ (sfrac false sn sd) ≤ sfrac false un ud) :
    hardyZErrorBoundRS (sfrac false sn sd) ≤ sfrac false un ud := by
  refine le_trans ?_ h
  have hs : (0 : ℝ) ≤ sfrac false sn sd := by
    rw [sfrac_false_div]
    positivity
  have := Real.rpow_nonneg (div_nonneg hs (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    (-(3 / 4) : ℝ)
  simp only [hardyZErrorBoundRS₀]
  linarith

/-! ### Soundness -/

/-- The sign of Hardy's `Z` at `t`: negative when `neg`, positive otherwise. -/
def ZSign (t : ℝ) (neg : Bool) : Prop := if neg then Zeta.hardyZ t < 0 else 0 < Zeta.hardyZ t

/-- An approximate value `v` of `Z t` with error at most `e ≤ un/ud`, enclosed by `±cn/cd ± rn/rd`
with `un/ud + rn/rd < cn/cd`: `Z t` has the sign of the enclosure's centre. -/
theorem zSign_of_margin {t v e : ℝ} {neg : Bool} {cn cd rn rd un ud : ℕ}
    (hv : |Zeta.hardyZ t - v| ≤ e) (he : e ≤ sfrac false un ud)
    (hx : Real.IsNear v neg cn cd rn rd) (hud : 1 ≤ ud)
    (h : pointMarginOk un ud cn cd rn rd = true) : ZSign t neg := by
  simp only [pointMarginOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hcd, hrd⟩, hm⟩ := h
  have hcdR : (0 : ℝ) < cd := Nat.cast_pos.mpr hcd
  have hrdR : (0 : ℝ) < rd := Nat.cast_pos.mpr hrd
  have hudR : (0 : ℝ) < ud := Nat.cast_pos.mpr hud
  have hmR : (un : ℝ) * (cd * rd) + rn * (ud * cd) < cn * ((ud : ℝ) * rd) := by exact_mod_cast hm
  have hkey : (un : ℝ) / ud + (rn : ℝ) / rd < (cn : ℝ) / cd := by
    rw [div_add_div _ _ hudR.ne' hrdR.ne', div_lt_div_iff₀ (by positivity) hcdR]
    linarith
  rw [sfrac_false_div] at he
  have hv' := abs_le.mp hv
  have hx' := abs_le.mp hx
  cases neg
  · rw [sfrac_false_div] at hx'
    simp only [ZSign, Bool.false_eq_true, ite_false]
    linarith [hx'.1, hv'.1]
  · rw [sfrac_true_div, neg_div] at hx'
    simp only [ZSign, ite_true]
    linarith [hx'.2, hv'.2]

/-- A table entry that passes the margin check fixes the sign of `Z` at its endpoint `t ≥ 32π`.
The error bounds are bounded at an anchor `0 < s ≤ t`, and are antitone. -/
theorem zSign_of_point {s t : ℝ} {u₀n u₀d u₁n u₁d : ℕ} (hs : 0 < s) (hst : s ≤ t)
    (ht : 32 * Real.pi ≤ t) (hU₀ : hardyZErrorBoundRS₀ s ≤ sfrac false u₀n u₀d)
    (hU₁ : hardyZErrorBoundRS s ≤ sfrac false u₁n u₁d) (hu₀d : 1 ≤ u₀d) (hu₁d : 1 ≤ u₁d)
    {full neg : Bool} {cn cd rn rd : ℕ}
    (hx : if full then Real.IsNear (hardyZApproximantRS t) neg cn cd rn rd
      else Real.IsNear (hardyZApproximantRS₀ t) neg cn cd rn rd)
    (h : (if full then pointMarginOk u₁n u₁d cn cd rn rd
      else pointMarginOk u₀n u₀d cn cd rn rd) = true) : ZSign t neg := by
  have h16 : 16 ≤ t / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  cases full
  · simp only [Bool.false_eq_true, ite_false] at hx h
    exact zSign_of_margin (abs_hardyZRemainderRS₀_le h16)
      ((hardyZErrorBoundRS₀_anti hs hst).trans hU₀) hx hu₀d h
  · simp only [ite_true] at hx h
    exact zSign_of_margin (abs_hardyZRemainderRS_le h16)
      ((hardyZErrorBoundRS_anti hs hst).trans hU₁) hx hu₁d h

/-- Two points where `Z` has opposite signs bracket a zero of `ζ` on the critical line. -/
theorem exists_zero_of_zSign {a b : ℝ} {na nb : Bool} (hab : a ≤ b) (ha : 0 ≤ a)
    (hna : ZSign a na) (hnb : ZSign b nb) (hne : (if na then !nb else nb) = true) :
    ∃ t ∈ Set.Ioo a b, riemannZeta (1 / 2 + Complex.I * t) = 0 := by
  have hsign : Zeta.hardyZ a * Zeta.hardyZ b < 0 := by
    cases na <;> cases nb <;> simp only [ZSign, Bool.false_eq_true, ite_false, ite_true,
      Bool.not_false, Bool.not_true] at hna hnb hne
    · exact mul_neg_of_pos_of_neg hna hnb
    · exact mul_neg_of_neg_of_pos hna hnb
  have hane : Zeta.hardyZ a ≠ 0 := left_ne_zero_of_mul hsign.ne
  have hbne : Zeta.hardyZ b ≠ 0 := right_ne_zero_of_mul hsign.ne
  exact riemannZeta.exists_zero_of_approx_sign_change hab ha hsign
    (by rw [sub_self, abs_zero]; exact abs_pos.mpr hane)
    (by rw [sub_self, abs_zero]; exact abs_pos.mpr hbne)

/-- The loop is sound: from a point `ptn/ptd ≥ 32π` where `Z` has the sign `pneg`, with error
bounds valid at an anchor `s` below it, a successful run over a valid table gives the brackets
between consecutive points, each with a zero, in order, `n - k` of them, starting at `ptn/ptd` and
ending at `bn/bd`. -/
theorem pointsLoop_sound (n bn bd : ℕ) :
    ∀ (tab : PointTab) (u₀n u₀d u₁n u₁d ptn ptd : ℕ) (pneg : Bool) (k : ℕ) (s : ℝ),
      PointsValid tab → 0 < s → s ≤ sfrac false ptn ptd →
      hardyZErrorBoundRS₀ s ≤ sfrac false u₀n u₀d → hardyZErrorBoundRS s ≤ sfrac false u₁n u₁d →
      1 ≤ u₀d → 1 ≤ u₁d → 1 ≤ ptd → 32 * Real.pi ≤ sfrac false ptn ptd →
      ZSign (sfrac false ptn ptd) pneg →
      pointsLoop n bn bd tab u₀n u₀d u₁n u₁d ptn ptd pneg k = true →
      ∃ l : List (NonemptyInterval ℝ),
        (∀ I ∈ l, 0 ≤ I.fst ∧
          ∃ t ∈ Set.Ioo I.fst I.snd, riemannZeta (1 / 2 + Complex.I * t) = 0) ∧
        l.IsChain (fun I J ↦ I.snd ≤ J.fst) ∧ k + l.length = n ∧
        (∀ I ∈ l.head?, I.fst = sfrac false ptn ptd) ∧
        (l.map (·.snd)).getLastD (sfrac false ptn ptd) = sfrac false bn bd := by
  intro tab
  induction tab with
  | nil =>
    intro u₀n u₀d u₁n u₁d ptn ptd pneg k s _ _ _ _ _ _ _ _ _ _ h
    simp only [pointsLoop, pointsFinalOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨[], by simp, List.IsChain.nil, by simp, by simp, rfl⟩
  | cons i full tn td neg cn cd rn rd tl ih =>
    intro u₀n u₀d u₁n u₁d ptn ptd pneg k s hval hs hle hU₀ hU₁ hu₀d hu₁d hptd h32 hsign h
    simp only [pointsLoop, pointStep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, htd⟩, hord⟩, hneg⟩, hmar⟩, hrest⟩ := h
    obtain ⟨hx, hvaltl⟩ := hval
    have hab : sfrac false ptn ptd ≤ sfrac false tn td :=
      dec_le_dec ptn ptd tn td rfl rfl hptd htd hord
    have hle' : s ≤ sfrac false tn td := hle.trans hab
    have h32' : 32 * Real.pi ≤ sfrac false tn td := h32.trans hab
    have h0 : (0 : ℝ) ≤ sfrac false ptn ptd := (by positivity : (0 : ℝ) ≤ 32 * Real.pi).trans h32
    have hsign' : ZSign (sfrac false tn td) neg :=
      zSign_of_point hs hle' h32' hU₀ hU₁ hu₀d hu₁d hx hmar
    obtain ⟨l, hl, hchain, hlen, hhead, hlast⟩ :=
      ih u₀n u₀d u₁n u₁d tn td neg (k + 1) s hvaltl hs hle' hU₀ hU₁ hu₀d hu₁d htd h32' hsign'
        hrest
    refine ⟨⟨(sfrac false ptn ptd, sfrac false tn td), hab⟩ :: l, ?_, ?_, ?_, ?_, ?_⟩
    · intro I hI
      rcases List.mem_cons.mp hI with rfl | hI
      · exact ⟨h0, exists_zero_of_zSign hab h0 hsign hsign' hneg⟩
      · exact hl I hI
    · exact List.isChain_cons.mpr ⟨fun J hJ ↦ (hhead J hJ).ge, hchain⟩
    · rw [List.length_cons]
      omega
    · intro I hI
      rw [List.head?_cons, Option.mem_some_iff] at hI
      rw [← hI]
    · rw [List.map_cons, List.getLastD_cons]
      exact hlast
  | bound sn sd v₀n v₀d v₁n v₁d tl ih =>
    intro u₀n u₀d u₁n u₁d ptn ptd pneg k s hval _ _ _ _ _ _ hptd h32 hsign h
    simp only [pointsLoop, boundStep, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hsn, hsd⟩, hv₀d⟩, hv₁d⟩, hord⟩, hrest⟩ := h
    obtain ⟨hV₀, hV₁, hvaltl⟩ := hval
    have hs' : (0 : ℝ) < sfrac false sn sd := by
      rw [sfrac_false_div]
      exact div_pos (Nat.cast_pos.mpr hsn) (Nat.cast_pos.mpr hsd)
    exact ih v₀n v₀d v₁n v₁d ptn ptd pneg k (sfrac false sn sd) hvaltl hs'
      (dec_le_dec sn sd ptn ptd rfl rfl hsd hptd hord) hV₀ hV₁ hv₀d hv₁d hptd h32 hsign hrest

/-- **A batch from its table of points.** `tab` lists the batch's points with an enclosure of
Hardy's `Z` approximant at each, and possibly new error bounds between them (`htab`); `u₀n/u₀d`
and `u₁n/u₁d` bound the error bounds of the linear-free and the full approximant at the first
point `an/ad`. The kernel-evaluated check `pointsOk` is the only numeral condition: the points
increase from `an/ad ≥ 32π` to `bn/bd`, they are numbered `0` to `n`, each enclosure clears its
error bound, and consecutive signs differ. Then the `n` brackets between consecutive points each
contain a zero of `ζ` on the critical line. -/
@[kernel_reduce] theorem batchSpec_of_points (n an ad bn bd u₀n u₀d u₁n u₁d : ℕ)
    (hU₀ : hardyZErrorBoundRS₀ (sfrac false an ad) ≤ sfrac false u₀n u₀d)
    (hU₁ : hardyZErrorBoundRS (sfrac false an ad) ≤ sfrac false u₁n u₁d)
    (tab : PointTab) (htab : PointsValid tab)
    (h : pointsOk u₀n u₀d u₁n u₁d n an ad bn bd tab = true) : BatchSpec n an ad bn bd := by
  cases tab with
  | nil => simp [pointsOk] at h
  | bound sn sd v₀n v₀d v₁n v₁d tl => simp [pointsOk] at h
  | cons i full tn td neg cn cd rn rd tl =>
    simp only [pointsOk, pointsHeadOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hu₀d⟩, hu₁d⟩, had⟩, h32⟩, rfl⟩, rfl⟩, hmar⟩, hloop⟩ := h
    obtain ⟨hx, hvaltl⟩ := htab
    have hs : 32 * Real.pi ≤ sfrac false tn td := thirtyTwoPi_le_dec tn td rfl had h32
    have hs0 : (0 : ℝ) < sfrac false tn td := lt_of_lt_of_le (by positivity) hs
    have hsign : ZSign (sfrac false tn td) neg :=
      zSign_of_point hs0 le_rfl hs hU₀ hU₁ hu₀d hu₁d hx hmar
    obtain ⟨l, hl, hchain, hlen, hhead, hlast⟩ :=
      pointsLoop_sound n bn bd tl u₀n u₀d u₁n u₁d tn td neg 0 _ hvaltl hs0 le_rfl hU₀ hU₁
        hu₀d hu₁d had hs hsign hloop
    have hne : l ≠ [] := by
      rintro rfl
      simp at hlen
      omega
    have hm : l.map (·.snd) ≠ [] := by simpa using hne
    refine ⟨⟨l, fun I hI ↦ (hl I hI).1, fun I hI ↦ (hl I hI).2, hchain⟩, by simpa using hlen,
      ?_, ?_⟩
    · obtain ⟨I, l', rfl⟩ := List.exists_cons_of_ne_nil hne
      rw [List.head?_cons, Option.map_some, hhead I (by simp)]
    · rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hm, Option.getD_some] at hlast
      rw [← List.getLast?_map, List.getLast?_eq_some_getLast hm, hlast]

end Zeta.Certificates

/-! ### Options of the builder (`Zeta.Zeros.BuildCertsRSPoints`) -/

/-- The number of entries per auxiliary declaration of the point table and of its validity chain
(`build_batch_rs_points`). The kernel reports deep recursion on a term nested about 16 000 levels
deep. -/
register_option zeta.pointsChunk : Nat := {
  defValue := 1000
  descr := "entries per auxiliary declaration of a batch's point table and validity chain"
}

/-- The number of rows per segment of a `build_batch_rs_points` batch. A segment is what a batch
is on the row-by-row path, without the module around it: its points are enclosed at the working
precision its rows need (`batchPrecRS`), and their error bounds are bounded once, at the segment's
first point (a `PointTab.bound` entry). So the cost and the margins of a point do not depend on
how many segments its batch has. -/
register_option zeta.pointsSegment : Nat := {
  defValue := 200
  descr := "rows per segment of a `build_batch_rs_points` batch: each segment has its own working \
    precision and its own error bounds, anchored at its first point"
}

/-- A test switch of `build_batch_rs_points`: with `k ≥ 1`, the points `tn/td` with `tn % k = 0`
are enclosed with the full approximant without trying the linear-free one. -/
register_option zeta.pointsFullEvery : Nat := {
  defValue := 0
  descr := "enclose the points `tn/td` with `tn % k = 0` of a `build_batch_rs_points` batch with \
    the full approximant (0: only where the linear-free one does not clear its error bound)"
}

end
