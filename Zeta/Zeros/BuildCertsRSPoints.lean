/-
The builder for a Riemann–Siegel batch as a table of points and one kernel-evaluated check.
-/
module

public import Zeta.Zeros.BuildCertsRS
public import Zeta.Zeros.PointsLoop
public meta import Zeta.Certificate.NamedRS
public meta import Zeta.Zeros.PointsLoop

/-!
# Build a Riemann–Siegel batch from its table of points

`build_batch_rs_points lo hi` closes the same `BatchSpec` goal as `build_batch_rs lo hi`, from the
same rows of the store and the same per-endpoint enclosures (`BSN.mkHardyZCachedRS`), but through
`batchSpec_of_points` (`Zeta.Zeros.PointsLoop`): the batch is a `PointTab` literal with one entry
per point, a proof of `PointsValid` by a chain of `PointsValid.cons₀`/`cons₁`/`bound`, the upper
bounds of the error bounds at the batch's first point, and one `Eq.refl true` for `pointsOk.raw`.

* The rows must tile an interval (each row starts where the previous one ends); the store's rows
  do.
* The rows are cut into segments of `zeta.pointsSegment` rows (200, the batch size of the
  row-by-row layout). A segment's points are enclosed at the working precision its rows need
  (`batchPrecRS`) and checked against the error bounds at the segment's first point, which a
  `PointTab.bound` entry puts into the table. A batch of several segments therefore costs per
  point what separate batches cost, and the point shared by two segments is enclosed once.
* A point is enclosed with the linear-free approximant; if that does not clear the segment's
  error bound it is enclosed with the full approximant (`full := true` in its entry) and checked
  against the full error bound at the segment's first point. A point that fails both gets new
  error bounds, anchored at the point before it (another `PointTab.bound` entry; the row-by-row
  path uses the endpoint's own bound there), which then serve the rest of the segment; if it
  still fails it is retried at a higher working precision, as rows are on the row-by-row path.
* The table literal and the validity chain are cut into auxiliary declarations of
  `zeta.pointsChunk` entries, each ending in a reference to the previous one, so that their
  nesting depth does not grow with the batch.
* If anything on this path throws, the tactic logs a warning and builds the batch row by row.
-/
@[expose] public section

open Lean Elab Term Meta

namespace Zeta.Certificates

/-- One built point of a batch: the endpoint `tn/td`, which approximant, and its enclosure `r`
(`r.proof` is the endpoint's auxiliary theorem, stated at the approximant applied to
`sfrac false tn td`). -/
meta structure PointRS where
  full : Bool
  tn : ℕ
  td : ℕ
  r : BSN.RNear

/-- The meta mirror of `pointMarginOk un ud r.cn r.cd r.rn r.rd`. -/
meta def pointMarginOkM (un ud : ℕ) (r : BSN.RNear) : Bool :=
  1 ≤ r.cd && 1 ≤ r.rd && un * (r.cd * r.rd) + r.rn * (ud * r.cd) < r.cn * (ud * r.rd)

/-- The upper end `un/ud` of the enclosure of the error bound (`hardyZErrorBoundRS` with `withC₁`,
else `hardyZErrorBoundRS₀`) at `sn/sd`, in lowest terms, with the proof of
`bound (sfrac false sn sd) ≤ sfrac false un ud`. The enclosure is the one the row-by-row path
shares across a batch (`BSN.mkErrBoundLoRS`). -/
meta def errUpperLoRS (sn sd D : ℕ) (withC₁ : Bool) : MetaM (ℕ × ℕ × Expr) := do
  let (sE, rLo) ← BSN.withPhase "errStrong enclosure (batch)" (BSN.mkErrBoundLoRS sn sd D withC₁)
  let bnd := mkApp (mkConst (if withC₁ then ``hardyZErrorBoundRS else ``hardyZErrorBoundRS₀)) sE
  let he ← BSN.ofEqNearAt bnd (BSN.mkReflR rLo.x) rLo
  if he.neg || he.cd == 0 || he.rd == 0 then
    throwError "errUpperLoRS: unexpected enclosure of the error bound at {sn}/{sd}"
  let num := he.cn * he.rd + he.rn * he.cd
  let den := he.cd * he.rd
  let g := Nat.gcd num den
  let (un, ud) := (num / g, den / g)
  let lit := BSN.natLitShared
  let pf := mkAppN (mkConst ``le_sfrac_of_isNear.raw)
    #[bnd, lit he.cn, lit he.cd, lit he.rn, lit he.rd, lit un, lit ud, he.proof,
      BSN.reflBoolTrue, BSN.reflBoolTrue, BSN.reflBoolTrue, BSN.reflBoolTrue]
  return (un, ud, pf)

/-- One point at working precision `D`: the linear-free enclosure if it clears the bound
`u₀n/u₀d`, else the full enclosure, which must clear the full error bound at the anchor `lo`
(enclosed at the segment's precision `D₀`). With `forceFull` the linear-free attempt is skipped. -/
meta def buildPointRS (tn td D D₀ : ℕ) (lo : ℕ × ℕ) (u₀n u₀d : ℕ) (forceFull : Bool) :
    MetaM PointRS := do
  let tE := BSN.mkSfracR false tn td
  let htE := BSN.mkReflR tE
  unless forceFull do
    try
      let r ← BSN.withPhase s!"Zeta.hardyZ enclosure t={tn}/{td}"
        (BSN.mkHardyZCachedRS tE htE tn td D false)
      if pointMarginOkM u₀n u₀d r then return { full := false, tn, td, r }
    catch _ => pure ()
  BSN.withPhase "RS: fall back to C₁" do
    let r ← BSN.mkHardyZCachedRS tE htE tn td D true
    let (u₁n, u₁d, _) ← errUpperLoRS lo.1 lo.2 D₀ true
    unless pointMarginOkM u₁n u₁d r do
      throwError "build_batch_rs_points: at {tn}/{td} neither approximant clears the error \
        bound at {lo.1}/{lo.2} at working precision {D}"
    return { full := true, tn, td, r }

/-- `buildPointRS`, retried at `precisionStepRS · D`, … up to `retries` more times while it
throws; the last failure is reported. -/
meta def buildPointRetriesRS (tn td D : ℕ) (lo : ℕ × ℕ) (u₀n u₀d : ℕ) (forceFull : Bool)
    (retries : ℕ) : MetaM PointRS := do
  try buildPointRS tn td D D lo u₀n u₀d forceFull
  catch err =>
    let mut err := err
    let mut D' := D
    for _ in [0:retries] do
      D' := D' * precisionStepRS
      try
        return ← BSN.withPhase s!"RS: raise precision to {D'}"
          (buildPointRS tn td D' D lo u₀n u₀d forceFull)
      catch e => err := e
    throw err

/-- An entry of the table being built: a point, or new error bounds `u₀n/u₀d`, `u₁n/u₁d` at the
anchor `sn/sd` with their proofs. -/
meta inductive EntryRS where
  | point (p : PointRS)
  | bound (sn sd u₀n u₀d u₁n u₁d : ℕ) (h₀ h₁ : Expr)

/-- A run of consecutive points checked against the same error bounds: the bounds' anchor (the
point before the run, or the batch's first point), the working precision they are enclosed at,
the bound of the linear-free approximant, and the points. -/
meta structure RunRS where
  anchor : ℕ × ℕ
  D : ℕ
  u₀ : ℕ × ℕ × Expr
  pts : Array PointRS := #[]

/-- The table of the entries as a `PointTab` term and the proof of its `PointsValid`, each cut
into auxiliary declarations of `chunk` entries: a chunk's literal ends in the constant of the next
chunk, and its validity theorem cites the next chunk's. Returns the two outermost constants. -/
meta def buildPointTable (entries : Array EntryRS) (chunk : ℕ) : MetaM (Expr × Expr) := do
  let lit := BSN.natLitShared
  let mut tabE : Expr := mkConst ``PointTab.nil
  let mut pf : Expr := mkConst ``PointsValid.nil
  let mut inChunk := 0
  -- the number of the point being added: the last one is the number of points minus one
  let mut num := entries.foldl (fun n e ↦ if e matches .point _ then n + 1 else n) 0
  for i in [0:entries.size] do
    let j := entries.size - 1 - i
    let some e := entries[j]? | throwError "buildPointTable: index"
    match e with
    | .point p =>
      num := num - 1
      let fields := #[lit p.tn, lit p.td, toExpr p.r.neg, lit p.r.cn, lit p.r.cd, lit p.r.rn,
        lit p.r.rd]
      pf := mkAppN (mkConst (if p.full then ``PointsValid.cons₁ else ``PointsValid.cons₀))
        (#[lit num] ++ fields ++ #[tabE, p.r.proof, pf])
      tabE := mkAppN (mkConst ``PointTab.cons) (#[lit num, toExpr p.full] ++ fields ++ #[tabE])
    | .bound sn sd u₀n u₀d u₁n u₁d h₀ h₁ =>
      let fields := #[lit sn, lit sd, lit u₀n, lit u₀d, lit u₁n, lit u₁d, tabE]
      pf := mkAppN (mkConst ``PointsValid.bound) (fields ++ #[h₀, h₁, pf])
      tabE := mkAppN (mkConst ``PointTab.bound) fields
    inChunk := inChunk + 1
    if inChunk ≥ max 1 chunk || j == 0 then
      let tabName ← mkAuxDeclName `_pointTab
      addDecl <| .defnDecl
        { name := tabName, levelParams := [], type := mkConst ``PointTab, value := tabE
          hints := .abbrev, safety := .safe }
      let htabName ← mkAuxLemma [] (mkApp (mkConst ``PointsValid) (mkConst tabName)) pf
      tabE := mkConst tabName
      pf := mkConst htabName
      inChunk := 0
  return (tabE, pf)

/-- A `ℕ` literal argument of the goal, in either spelling. -/
meta def natArg? (e : Expr) : Option ℕ :=
  e.nat? <|> e.rawNatLit?

/-- The two error bounds of a run anchored at `lo`, at its working precision `D`:
`(u₀n, u₀d, h₀, u₁n, u₁d, h₁)`. The full approximant's bound is enclosed only if the run has a
full point (`anyFull`); otherwise it is bounded by the linear-free one's. -/
meta def segmentBoundsRS (lo : ℕ × ℕ) (D : ℕ) (u₀ : ℕ × ℕ × Expr) (anyFull : Bool) :
    MetaM (ℕ × ℕ × Expr × ℕ × ℕ × Expr) := do
  let (u₀n, u₀d, h₀) := u₀
  if anyFull then
    let (u₁n, u₁d, h₁) ← errUpperLoRS lo.1 lo.2 D true
    return (u₀n, u₀d, h₀, u₁n, u₁d, h₁)
  let lit := BSN.natLitShared
  return (u₀n, u₀d, h₀, u₀n, u₀d, mkAppN (mkConst ``hardyZErrorBoundRS_le_of_le₀)
    #[lit lo.1, lit lo.2, lit u₀n, lit u₀d, h₀])

/-- The literals `#[n, an, ad, bn, bd]` of the goal `BatchSpec n an ad bn bd`, checked against
`rows`: their number, the left end of the first and the right end of the last. A mismatch is an
error of the batch file, not of the path, so `build_batch_rs_points` does not fall back on it. -/
meta def pointsGoalRS (rows : Array RowRS) (goal : MVarId) : MetaM (Array ℕ) := do
  let some r₀ := rows[0]? | throwError "build_batch_rs_points: no rows"
  let some rLast := rows.back? | throwError "build_batch_rs_points: no rows"
  let first := (r₀.lm, 10 ^ r₀.ldp)
  let last := (rLast.rm, 10 ^ rLast.rdp)
  let ty ← instantiateMVars (← goal.getType)
  unless ty.isAppOfArity ``BatchSpec 5 do
    throwError "build_batch_rs_points: expected a `BatchSpec` goal, got{indentExpr ty}"
  let some nums := ty.getAppArgs.mapM natArg?
    | throwError "build_batch_rs_points: the goal's arguments must be literals{indentExpr ty}"
  unless nums == #[rows.size, first.1, first.2, last.1, last.2] do
    throwError "build_batch_rs_points: the rows give `BatchSpec {rows.size} {first.1} {first.2} \
      {last.1} {last.2}`, the goal is{indentExpr ty}"
  return nums

/-- Close the goal `BatchSpec n an ad bn bd`, whose literals are `nums` (`pointsGoalRS`), from
`rows` through `batchSpec_of_points`. Throws if the rows do not tile, the first point is below
`32π`, a point clears neither error bound, or two consecutive points have the same sign. -/
meta def buildPointsRS (rows : Array RowRS) (nums : Array ℕ) (retries : ℕ) (goal : MVarId) :
    MetaM Unit := do
  let some r₀ := rows[0]? | throwError "build_batch_rs_points: no rows"
  for i in [0:rows.size - 1] do
    let (a, b) := (rows[i]!, rows[i + 1]!)
    unless a.rm == b.lm && a.rdp == b.ldp do
      throwError "build_batch_rs_points: rows {i} and {i + 1} of the batch do not share an \
        endpoint"
  let (an, ad) := (r₀.lm, 10 ^ r₀.ldp)
  unless 504 * ad ≤ 5 * an do
    throwError "build_batch_rs_points: the first point {an}/{ad} is below 32π"
  let opts ← getOptions
  let fullEvery := zeta.pointsFullEvery.get opts
  let segSize := max 1 (zeta.pointsSegment.get opts)
  let forceFull (tn : ℕ) : Bool := fullEvery != 0 && tn % fullEvery == 0
  let mut runs : Array RunRS := #[]
  let mut cur? : Option RunRS := none
  let mut prev : Option PointRS := none
  let mut start := 0
  while start < rows.size do
    let seg := rows.extract start (min rows.size (start + segSize))
    let some s₀ := seg[0]? | throwError "build_batch_rs_points: empty segment"
    -- the segment's working precision and its anchor, as for a batch of the row-by-row path
    let D := batchPrecRS seg
    let lo := (s₀.lm, 10 ^ s₀.ldp)
    if let some c := cur? then runs := runs.push c
    let mut cur : RunRS := { anchor := lo, D, u₀ := ← errUpperLoRS lo.1 lo.2 D false }
    let ends := (if start == 0 then #[lo] else #[]) ++ seg.map fun r ↦ (r.rm, 10 ^ r.rdp)
    for (tn, td) in ends do
      -- each point gets the default `maxHeartbeats` budget, as each row does on the row path
      let build (c : RunRS) (retries : ℕ) : MetaM PointRS := withCurrHeartbeats
        (buildPointRetriesRS tn td D c.anchor c.u₀.1 c.u₀.2.1 (forceFull tn) retries)
      let first? ← try some <$> build cur 0 catch _ => pure none
      let p ← match first? with
        | some p => pure p
        | none => do
          -- the bounds at the run's anchor are too coarse here: anchor new ones at the previous
          -- point (the row path uses the endpoint's own bound), then raise the precision
          if let some q := prev then
            if (q.tn, q.td) != cur.anchor then
              runs := runs.push cur
              cur := { anchor := (q.tn, q.td), D, u₀ := ← errUpperLoRS q.tn q.td D false }
          build cur retries
      if let some q := prev then
        unless q.tn * td ≤ tn * q.td do
          throwError "build_batch_rs_points: the points {q.tn}/{q.td} and {tn}/{td} are out of \
            order"
        if q.r.neg == p.r.neg then
          throwError "build_batch_rs_points: the values at {q.tn}/{q.td} and {tn}/{td} have the \
            same sign"
      prev := some p
      cur := { cur with pts := cur.pts.push p }
    cur? := some cur
    start := start + segSize
  if let some c := cur? then runs := runs.push c
  -- the table: each run's bounds (the first run's go to the theorem), then its points
  let mut entries : Array EntryRS := #[]
  let mut headBounds : Option (ℕ × ℕ × Expr × ℕ × ℕ × Expr) := none
  for run in runs do
    let bounds ← segmentBoundsRS run.anchor run.D run.u₀ (run.pts.any (·.full))
    if headBounds.isNone then
      headBounds := some bounds
    else
      let (u₀n, u₀d, h₀, u₁n, u₁d, h₁) := bounds
      entries := entries.push (.bound run.anchor.1 run.anchor.2 u₀n u₀d u₁n u₁d h₀ h₁)
    entries := entries ++ run.pts.map .point
  withCurrHeartbeats do
    let some (u₀n, u₀d, h₀, u₁n, u₁d, h₁) := headBounds
      | throwError "build_batch_rs_points: no segment"
    let (tabC, htabC) ← BSN.withPhase "points: table"
      (buildPointTable entries (zeta.pointsChunk.get opts))
    let lit := BSN.natLitShared
    goal.assign <| mkAppN (mkConst ``batchSpec_of_points.raw)
      (nums.map lit ++ #[lit u₀n, lit u₀d, lit u₁n, lit u₁d, h₀, h₁, tabC, htabC,
        BSN.reflBoolTrue])

open Elab Tactic in
/-- `build_batch_rs_points lo hi` closes a `BatchSpec` goal from rows `[lo, hi)` of the
Riemann–Siegel store, as `build_batch_rs lo hi` does, through `batchSpec_of_points`: a table with
one entry per point and one check that the kernel evaluates as a loop over it, instead of a
certificate per row. If that path fails (the rows do not tile, or a point clears neither error
bound even when it is anchored at the point before), a warning is logged and the batch is built
row by row. -/
elab "build_batch_rs_points " lo:num hi:num : tactic => do
  let retries ← retriesRS
  let rows ← ofExcept <| parseRowsRS (← storeLines storeDirRS lo.getNat hi.getNat) lo.getNat
  liftMetaFinishingTactic fun g ↦ do
    let nums ← pointsGoalRS rows g
    try
      buildPointsRS rows nums retries g
    catch ex =>
      logWarning m!"build_batch_rs_points: {ex.toMessageData}\nbuilding the batch row by row"
      let e ← buildBundleRS rows retries
      withCurrHeartbeats (closeBatchSpec e g)

end Zeta.Certificates

end
