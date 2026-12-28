import Init.Data.Rat.Basic

namespace Melpomene.Scaling

/-!
# Additive-Offset-Invariant Multi-Point Scaling Classifier

Uses exact-`Rat` `1/N`-weighted mean-centered least squares over sorted `(Nᵢ, Tᵢ)` observations,
eliminating any constant startup/import overhead `c₀` identically.
-/

inductive ScalingClass where
  | insufficientData
  | flatOrNoise
  | linear
  | logLinear
  | mixedQuadratic (quadShareBps : Nat)
  | superlinear (quadShareBps : Nat)
  | exponential
  deriving Repr, BEq, DecidableEq

private def pad2 (n : Nat) : String :=
  if n < 10 then s!"0{n}" else toString n

def ScalingClass.toString : ScalingClass → String
  | .insufficientData   => "insufficient_data"
  | .flatOrNoise        => "flat_or_noise"
  | .linear             => "linear"
  | .logLinear          => "n_log_n"
  | .mixedQuadratic bps => s!"quadratic_mixed ({bps / 100}.{pad2 (bps % 100)}% quad at N_max)"
  | .superlinear bps    => s!"superlinear ({bps / 100}.{pad2 (bps % 100)}% quad at N_max)"
  | .exponential        => "exponential"

def insertByN (x : Nat × Rat) : List (Nat × Rat) → List (Nat × Rat)
  | []      => [x]
  | y :: ys => if x.1 < y.1 then x :: y :: ys else y :: insertByN x ys

def sortByN : List (Nat × Rat) → List (Nat × Rat)
  | []      => []
  | x :: xs => insertByN x (sortByN xs)

def weightsForN (ns : List Rat) : List Rat :=
  let minPos? : Option Rat := ns.foldl (fun acc n =>
    if 0 < n then match acc with | none => some n | some m => some (min m n)
    else acc) none
  let wZero : Rat := match minPos? with | some m => 1 / m | none => 1
  ns.map fun n => if n <= 0 then wZero else 1 / n

def wCenterRat (xs ws : List Rat) : List Rat :=
  let sw := ws.foldl (· + ·) 0
  if xs.isEmpty || sw == 0 then xs
  else
    let mu := (ws.zip xs).foldl (fun acc (w, x) => acc + w * x) 0 / sw
    xs.map (· - mu)

def wDotRat (xs ys ws : List Rat) : Rat :=
  ((xs.zip ys).zip ws).foldl (fun acc ((x, y), w) => acc + w * x * y) 0

def wFitCentered1D (cx cy ws : List Rat) : Rat × Rat :=
  let sxx := wDotRat cx cx ws
  if sxx == 0 then (0, wDotRat cy cy ws)
  else
    let b := wDotRat cx cy ws / sxx
    let rss := ((cx.zip cy).zip ws).foldl (fun acc ((x, y), w) => let r := y - b * x; acc + w * r * r) 0
    (b, rss)

def wFitCentered2D (cx1 cx2 cy ws : List Rat) : Rat × Rat × Rat :=
  let a11 := wDotRat cx1 cx1 ws; let a12 := wDotRat cx1 cx2 ws; let a22 := wDotRat cx2 cx2 ws
  let rhs1 := wDotRat cx1 cy ws; let rhs2 := wDotRat cx2 cy ws
  let det := a11 * a22 - a12 * a12
  if det == 0 then
    let (b1, rss1) := wFitCentered1D cx1 cy ws
    (b1, 0, rss1)
  else
    let b1 := (rhs1 * a22 - rhs2 * a12) / det
    let b2 := (a11 * rhs2 - a12 * rhs1) / det
    let rss := (((cx1.zip cx2).zip cy).zip ws).foldl (fun acc (((x1, x2), y), w) =>
      let r := y - b1 * x1 - b2 * x2; acc + w * r * r) 0
    (b1, b2, rss)

/-- True when every adjacent interval has positive growth and strictly increasing secant slope
    `Δy / ΔN`. Evaluated on centered `cy` so it is identically invariant to additive offsets. -/
def secantSlopesIncreasing (ns cy : List Rat) : Bool :=
  let rec go (prevSlope? : Option Rat) : List (Rat × Rat) → Bool
    | (n1, y1) :: (n2, y2) :: rest =>
      let dn := n2 - n1
      let dy := y2 - y1
      if dn <= 0 || dy <= 0 then false
      else
        let s := dy / dn
        match prevSlope? with
        | none    => go (some s) ((n2, y2) :: rest)
        | some ps => if s > ps then go (some s) ((n2, y2) :: rest) else false
    | _ => prevSlope?.isSome
  go none (ns.zip cy)

private def ln2Float : Float := 0.69314718055994530942

private def ratToFloatSafe (r : Rat) : Float :=
  if r.num == 0 then 0.0
  else
    let a := r.num.natAbs; let d := r.den
    let sa := if a.log2 > 56 then a.log2 - 56 else 0
    let sd := if d.log2 > 56 then d.log2 - 56 else 0
    let q := Float.ofNat (a >>> sa) / Float.ofNat (d >>> sd)
    let mag := if sa == sd then q else Float.scaleB q ((sa : Int) - (sd : Int))
    if r.num < 0 then -mag else mag

/-- Natural log of a strictly positive `Rat` without Float64 overflow even for `r > 2^1024`. -/
private def ratLogPos (r : Rat) : Option Float :=
  if r.num <= 0 then none
  else
    let a := r.num.natAbs; let d := r.den
    let sa := if a.log2 > 56 then a.log2 - 56 else 0
    let sd := if d.log2 > 56 then d.log2 - 56 else 0
    let q := Float.ofNat (a >>> sa) / Float.ofNat (d >>> sd)
    let res := Float.log q + Float.ofNat sa * ln2Float - Float.ofNat sd * ln2Float
    if res.isNaN || res.isInf then none else some res

private def collapseDuplicateN (ns cy : List Rat) : Array (Rat × Rat) := Id.run do
  let raw := (ns.zip cy).toArray
  let mut out : Array (Rat × Rat) := Array.mkEmpty raw.size
  let mut i : Nat := 0
  while i < raw.size do
    let n0 := raw[i]!.1
    let mut sumY := raw[i]!.2
    let mut cnt : Nat := 1
    let mut j := i + 1
    while j < raw.size && raw[j]!.1 == n0 do
      sumY := sumY + raw[j]!.2
      cnt := cnt + 1
      j := j + 1
    out := out.push (n0, sumY / (cnt : Rat))
    i := j
  return out

private def fit1DFloat (xs ys : Array Float) : Float × Float × Float := Id.run do
  let n := min xs.size ys.size
  if n < 2 then return (0.0, 0.0, 0.0)
  let mut mx := 0.0; let mut my := 0.0
  for i in [0:n] do mx := mx + xs[i]!; my := my + ys[i]!
  mx := mx / Float.ofNat n; my := my / Float.ofNat n
  let mut sxx := 0.0; let mut sxy := 0.0; let mut sst := 0.0
  for i in [0:n] do
    let dx := xs[i]! - mx; let dy := ys[i]! - my
    sxx := sxx + dx * dx; sxy := sxy + dx * dy; sst := sst + dy * dy
  if sxx <= 0.0 then return (0.0, sst, sst)
  let b := sxy / sxx
  let mut rss := 0.0
  for i in [0:n] do
    let r := (ys[i]! - my) - b * (xs[i]! - mx)
    rss := rss + r * r
  return (b, rss, sst)

/-- Detect offset-invariant exponential growth (`T(N) ≈ c₀ + A · bᴺ`) from centered `cy`.
    Collapses duplicate `N` values, extracts the longest strictly increasing positive-slope
    suffix covering ≥ 90% of `netGrowth` (tolerating tiny small-`N` jitter), requires strictly
    increasing positive second divided differences (`d₀ < d₁ < ...` with `d_last ≥ 1.8 · d_first`),
    and verifies `log sᵢ ~ α + β mᵢ` fits ≥ 2× tighter than `log sᵢ ~ α + β log mᵢ` with
    `R² ≥ 0.985` (via overflow-free `ratLogPos`). Depends only on `(ns, cy)`, preserving exact
    additive-offset invariance. -/
def isExponentialSecants (ns cy : List Rat) : Bool := Id.run do
  let pts := collapseDuplicateN ns cy
  if pts.size < 4 then return false
  let net := pts[pts.size - 1]!.2 - pts[0]!.2
  if net <= 0 then return false
  let nSeg := pts.size - 1
  let mut segs : Array (Rat × Rat × Rat × Rat × Rat) := Array.mkEmpty nSeg
  for i in [0:nSeg] do
    let (n1, y1) := pts[i]!; let (n2, y2) := pts[i + 1]!
    let dn := n2 - n1; let dy := y2 - y1
    let s : Rat := if dn > 0 then dy / dn else -1
    segs := segs.push (n1, n2, y1, y2, s)
  if segs[nSeg - 1]!.2.2.2.2 <= 0 then return false
  let mut start := nSeg - 1
  while start > 0 do
    let sPrev := segs[start - 1]!.2.2.2.2
    let sCur := segs[start]!.2.2.2.2
    if sPrev > 0 && sPrev < sCur then start := start - 1 else break
  let tail := segs.extract start nSeg
  if tail.size < 3 then return false
  let tailGrowth := tail[tail.size - 1]!.2.2.2.1 - tail[0]!.2.2.1
  if tailGrowth * 10 < net * 9 then return false
  -- Require every adjacent second divided difference `dᵢ = 2(sᵢ₊₁ - sᵢ) / (Nᵢ₊₂ - Nᵢ)` to be
  -- strictly positive AND strictly increasing (`d_{i+1} > d_i`), with `d_last ≥ 1.8 · d_first`.
  let mut dFirst : Rat := 0
  let mut dPrev : Rat := 0
  for i in [0:tail.size - 1] do
    let span := tail[i + 1]!.2.1 - tail[i]!.1
    if span <= 0 then return false
    let d := 2 * (tail[i + 1]!.2.2.2.2 - tail[i]!.2.2.2.2) / span
    if d <= 0 then return false
    if i == 0 then dFirst := d
    else if d <= dPrev then return false
    dPrev := d
  if dPrev * 5 < dFirst * 9 then return false
  let mut mids : Array Float := Array.mkEmpty tail.size
  let mut logMids : Array Float := Array.mkEmpty tail.size
  let mut logSlopes : Array Float := Array.mkEmpty tail.size
  for seg in tail do
    let midR := (seg.1 + seg.2.1) / 2
    let midF := ratToFloatSafe midR
    if midF <= 0.0 || midF.isNaN || midF.isInf then return false
    let some logS := ratLogPos seg.2.2.2.2 | return false
    let some logM := ratLogPos midR | return false
    mids := mids.push midF
    logMids := logMids.push logM
    logSlopes := logSlopes.push logS
  let (bExp, rssExp, sstL) := fit1DFloat mids logSlopes
  let (_, rssPow, _) := fit1DFloat logMids logSlopes
  if sstL <= 0.0 || bExp <= 0.0 || rssExp.isNaN || rssPow.isNaN then return false
  return rssExp * 2.0 < rssPow && rssExp <= sstL * 0.015

def nLog2NRat (n : Nat) : Rat :=
  if n <= 1 then 0
  else
    let f := Float.ofNat n * (Float.log (Float.ofNat n) / Float.log 2.0)
    mkRat (f * 1000.0 + 0.5).toUInt64.toNat 1000

structure ScalingDiagnosis where
  cls          : ScalingClass
  quadShareBps : Nat
  deriving Repr, BEq

private def quadClass (quadShareBps : Nat) : ScalingClass :=
  if quadShareBps >= 8000 then .superlinear quadShareBps else .mixedQuadratic quadShareBps

private def classifyThreePoints (ns cy : List Rat) (bLin b2 : Rat) (quadShareBps : Nat) : ScalingDiagnosis :=
  match ns, cy with
  | [n1, n2, n3], [y1, y2, y3] =>
    let dy1 := y2 - y1; let dy2 := y3 - y2
    let dn1 := n2 - n1; let dn2 := n3 - n2
    if dn1 <= 0 || dn2 <= 0 || dy1 <= 0 || dy2 <= 0 then
      { cls := if bLin > 0 then .linear else .flatOrNoise, quadShareBps := 0 }
    else
      let accel := (dy2 / dn2) / (dy1 / dn1)
      if b2 > 0 && accel >= mkRat 8 5 && quadShareBps >= 3500 then
        { cls := quadClass quadShareBps, quadShareBps }
      else { cls := .linear, quadShareBps }
  | _, _ => { cls := .insufficientData, quadShareBps := 0 }

def classifyScaling (points : List (Nat × Rat)) : ScalingDiagnosis :=
  if points.length < 3 then { cls := .insufficientData, quadShareBps := 0 }
  else
    let sortedPts := sortByN points
    let ns    := sortedPts.map fun (n, _) => (n : Rat)
    let ws    := weightsForN ns
    let nlogn := sortedPts.map fun (n, _) => nLog2NRat n
    let n2s   := sortedPts.map fun (n, _) => (n : Rat) * (n : Rat)
    let cy    := wCenterRat (sortedPts.map Prod.snd) ws
    let sst   := wDotRat cy cy ws
    if sst == 0 then { cls := .flatOrNoise, quadShareBps := 0 }
    else
      let (bLin, rssLin) := wFitCentered1D (wCenterRat ns ws) cy ws
      let (bLog, rssLog) := wFitCentered1D (wCenterRat nlogn ws) cy ws
      let (_, b2, rssMix) := wFitCentered2D (wCenterRat ns ws) (wCenterRat n2s ws) cy ws
      let netGrowth := cy.getLastD 0 - cy.headD 0
      if netGrowth <= 0 then { cls := .flatOrNoise, quadShareBps := 0 }
      else
        let nMin := ns.headD 0; let nMax := ns.getLastD 0
        let quadShareBps : Nat :=
          if b2 <= 0 then 0
          else min 10000 (max 0 (((b2 * (nMax * nMax - nMin * nMin)) * 10000) / netGrowth).floor).toNat
        if sortedPts.length == 3 then classifyThreePoints ns cy bLin b2 quadShareBps
        else
          let bestSimpleRss := min rssLin rssLog
          let cls :=
            if b2 > 0 && quadShareBps >= 8000 && rssMix * 1000 > sst && isExponentialSecants ns cy then
              .exponential
            else if b2 > 0 && rssMix * 4 <= bestSimpleRss && rssMix * 5 <= sst && quadShareBps >= 3500 then
              quadClass quadShareBps
            else if b2 > 0 && rssMix < bestSimpleRss && quadShareBps >= 8000 &&
                (rssMix * 2 <= sst || secantSlopesIncreasing ns cy) then
              .superlinear quadShareBps
            else if min bestSimpleRss rssMix * 2 > sst then .flatOrNoise
            else if bLog > 0 && rssLog * 4 < rssLin && secantSlopesIncreasing ns cy then .logLinear
            else if bLin <= 0 && b2 <= 0 then .flatOrNoise
            else .linear
          { cls, quadShareBps }

end Melpomene.Scaling
