/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Enclosure.BinarySplit.Tactic.Enclosures
public import Zeta.Certificate.Cpow

/-!
# Process-level memo caches for the Hardy `Z` named builders

The memo refs behind the zeta and Hardy `Z` enclosure builders of `Zeta.Certificate.Named` and
`Zeta.Certificate.NamedRS`. They live in a separate module because an `initialize` declaration
cannot be evaluated in its own module. Values carry the requested surface `tE` as a guard alongside
the built enclosure data.
-/
@[expose] public section


namespace BSN
open Enclosure

open Lean Meta

/-- Memo for the named zeta approximant rectangle: value `(tE, z, proof, re, im)`, the fields of
`Named`'s `CNamed` plus the `tE` guard. -/
initialize zetaNamedCache :
    IO.Ref (Std.HashMap (ℕ × ℕ × ℕ × ℕ × ℕ) (Expr × Expr × Expr × RNear × RNear)) ←
  IO.mkRef ∅

/-- Memo for the cached `hardyZApproximantEM` enclosure: value is `(tE, r)`; `r.proof` is a
single aux-lemma constant, so a hit skips the whole MetaM rebuild. -/
initialize hardyZNamedCache : IO.Ref (Std.HashMap (ℕ × ℕ × ℕ × ℕ × ℕ) (Expr × RNear)) ←
  IO.mkRef ∅

/-- Memo for the cached first-order `hardyZApproximantRS` enclosure: key `(tn, td, D, step)`, with
`step` whether the main sum was asked on the step-by-step path (`zeta.mainSumStepEvery`), so an
enclosure built on one path is not returned for the other; value `(tE, r)`. (`mkAuxLemma` still
dedupes by statement: if both paths are asked for the same endpoint under one declaration prefix
and arrive at the same enclosure, the second cites the first's auxiliary lemma. To compare the
paths, build them in separate modules.) -/
initialize hardyZNamedCacheRS : IO.Ref (Std.HashMap (ℕ × ℕ × ℕ × Bool) (Expr × RNear)) ←
  IO.mkRef ∅

/-- Memo for the cached linear-free `hardyZApproximantRS₀` enclosure, keyed like
`hardyZNamedCacheRS`. -/
initialize hardyZNamedCacheRS₀ : IO.Ref (Std.HashMap (ℕ × ℕ × ℕ × Bool) (Expr × RNear)) ←
  IO.mkRef ∅

/-- Memo for the sealed `(√n)⁻¹` enclosures, keyed by `(n, D)`; see `mkInvSqrtNatSealed`. -/
initialize invSqrtNatCache : IO.Ref (Std.HashMap (ℕ × ℕ) RNear) ← IO.mkRef ∅

/-- Memo for the sealed enclosures of height-independent constants (`log π`, `(2π)⁻¹`, …), keyed
by a tag and the working precision; see `sealedConst`. -/
initialize sealedConstCache : IO.Ref (Std.HashMap (String × ℕ) RNear) ← IO.mkRef ∅

/-- Memo for the batch-shared error-bound enclosure: key `(sn, sd, D, withC₁)` of the batch's
lowest endpoint `sn/sd`; see `hardyErrOkSiteRS`. -/
initialize errBoundLoCacheRS : IO.Ref (Std.HashMap (ℕ × ℕ × ℕ × Bool) RNear) ← IO.mkRef ∅

/-- Memo for the main-sum table of the loop: key the shared denominator `B`, value `(ν, tab, htab)`
with `tab` the auxiliary definition listing the `log n`/`(√n)⁻¹` enclosures for `n = 2 … ν` and
`htab : TabValid B 2 0 0 0 tab` the auxiliary theorem; see `mainSumTable`. -/
initialize mainSumTabCache : IO.Ref (Std.HashMap ℕ (ℕ × Expr × Expr)) ← IO.mkRef ∅

end BSN

/-- Which path encloses the main sum of a Riemann–Siegel endpoint `tn/td` (`mkHardyZCachedRS`).
With `0`, the default, every endpoint goes through one `mainSumRS_loop` citation, whose side
condition the kernel evaluates as a loop. With `k ≥ 1` the endpoints with `tn % k = 0` go through
the chain of `mainSumRS_step2` citations instead: `1` is the step-by-step path throughout (the
tactic `build_batch_rs_step` sets it), a larger `k` mixes both paths in one batch, which is a test
of the fallback. An option rather than a global flag: it is scoped to the declaration being
elaborated, so theorems elaborated in parallel do not see each other's value. -/
register_option zeta.mainSumStepEvery : Nat := {
  defValue := 0
  descr := "enclose the main sum of a Riemann–Siegel endpoint `tn/td` by the step-by-step path \
    when `tn % k = 0` (0: never, the kernel-evaluated loop is used; 1: always)"
}
