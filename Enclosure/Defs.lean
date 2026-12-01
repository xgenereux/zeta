/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import KernelReduce

/-!
# Enclosure definitions over core Lean

The plain computable definitions the `Enclosure` certificate lemmas state their side conditions
with. They depend on core Lean alone, so compiled checkers (the `NativeCode` library) can use
exactly the same functions the lemmas mention.

* `numPos`/`numNeg`: the natural parts of a signed numerator `±cn`;
* `recentreOk`: the side conditions of `Real.IsNear.recentre'`, as one Boolean.
-/
@[expose] public section

namespace Enclosure

/-- The positive part of the signed numerator `±cn`: `cn` if nonnegative, else `0`. -/
@[kernel_reduce] def numPos (neg : Bool) (cn : Nat) : Nat := if neg then 0 else cn

/-- The negative part of the signed numerator `±cn`: `cn` if negative, else `0`. -/
@[kernel_reduce] def numNeg (neg : Bool) (cn : Nat) : Nat := if neg then cn else 0

/-- The six side conditions of `Real.IsNear.recentre'` as one Boolean: each `a ≤ b` becomes
`a - b` (truncated) and the sum of the six is compared with `0`. `recentreOk.raw` is the spelling
the kernel evaluates. -/
@[kernel_reduce] def recentreOk (cn cd rn rd cn' cd' rn' rd' : Nat) : Bool :=
  (1 - cd) + ((1 - cd') + ((1 - rd) + ((1 - rd') + ((cn' * cd - cn * cd')
    + ((rn * (cd * cd') + (cn * cd' - cn' * cd) * rd) * rd' - rn' * (rd * (cd * cd'))))))) == 0

end Enclosure
