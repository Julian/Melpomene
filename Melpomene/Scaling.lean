module

public import Init.Data.Rat.Basic

namespace Melpomene.Scaling

/-!
# Additive-Offset-Invariant Multi-Point Scaling Classifier

Uses exact-`Rat` `1/N`-weighted mean-centered least squares over sorted `(Nᵢ, Tᵢ)` observations,
eliminating any constant startup/import overhead `c₀` identically.
-/

@[expose] public section

inductive ScalingClass where
  | insufficientData
  | flatOrNoise
  | sublinear
  | linear
  | logLinear
  | mixedQuadratic (quadShareBps : Nat)
  | superlinear (quadShareBps : Nat)
  | exponential
  deriving Repr, BEq, DecidableEq

end

def pad2 (n : Nat) : String :=
  if n < 10 then s!"0{n}" else toString n

/-- Clean machine-readable classification token for `--json`. -/
public def ScalingClass.jsonName : ScalingClass → String
  | .insufficientData => "insufficient_data"
  | .flatOrNoise      => "flat_or_noise"
  | .sublinear        => "sublinear"
  | .linear           => "linear"
  | .logLinear        => "n_log_n"
  | .mixedQuadratic _ => "quadratic_mixed"
  | .superlinear _    => "superlinear"
  | .exponential      => "exponential"

/-- Human-readable scaling diagnosis label for text output. -/
public def ScalingClass.toString : ScalingClass → String
  | .insufficientData   => "insufficient data"
  | .flatOrNoise        => "O(1) / noise-dominated"
  | .sublinear          => "sublinear (O(log N) / O(sqrt N))"
  | .linear             => "O(N) linear"
  | .logLinear          => "O(N log N)"
  | .mixedQuadratic bps => s!"mixed linear + quadratic ({bps / 100}.{pad2 (bps % 100)}% quadratic at N_max)"
  | .superlinear bps    => s!"superlinear / O(N^2+) ({bps / 100}.{pad2 (bps % 100)}% quadratic at N_max)"
  | .exponential        => "exponential"

@[expose] public section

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

end

public section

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

end

def ln2Float : Float := 0.69314718055994530942

def ratToFloatSafe (r : Rat) : Float :=
  if r.num == 0 then 0.0
  else
    let a := r.num.natAbs; let d := r.den
    let sa := if a.log2 > 56 then a.log2 - 56 else 0
    let sd := if d.log2 > 56 then d.log2 - 56 else 0
    let q := Float.ofNat (a >>> sa) / Float.ofNat (d >>> sd)
    let mag := if sa == sd then q else Float.scaleB q ((sa : Int) - (sd : Int))
    if r.num < 0 then -mag else mag

/-- Natural log of a strictly positive `Rat` without Float64 overflow even for `r > 2^1024`. -/
def ratLogPos (r : Rat) : Option Float :=
  if r.num <= 0 then none
  else
    let a := r.num.natAbs; let d := r.den
    let sa := if a.log2 > 56 then a.log2 - 56 else 0
    let sd := if d.log2 > 56 then d.log2 - 56 else 0
    let q := Float.ofNat (a >>> sa) / Float.ofNat (d >>> sd)
    let res := Float.log q + Float.ofNat sa * ln2Float - Float.ofNat sd * ln2Float
    if res.isNaN || res.isInf then none else some res

def collapseDuplicateN (ns cy : List Rat) : Array (Rat × Rat) := Id.run do
  let raw := (ns.zip cy).toArray
  let mut out : Array (Rat × Rat) := Array.emptyWithCapacity raw.size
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

def fit1DFloat (xs ys : Array Float) : Float × Float × Float := Id.run do
  let n := min xs.size ys.size
  if n < 2 then return (0.0, 0.0, 0.0)
  let mut mx := 0.0; let mut my := 0.0
  for i in 0...<n do mx := mx + xs[i]!; my := my + ys[i]!
  mx := mx / Float.ofNat n; my := my / Float.ofNat n
  let mut sxx := 0.0; let mut sxy := 0.0; let mut sst := 0.0
  for i in 0...<n do
    let dx := xs[i]! - mx; let dy := ys[i]! - my
    sxx := sxx + dx * dx; sxy := sxy + dx * dy; sst := sst + dy * dy
  if sxx <= 0.0 then return (0.0, sst, sst)
  let b := sxy / sxx
  let mut rss := 0.0
  for i in 0...<n do
    let r := (ys[i]! - my) - b * (xs[i]! - mx)
    rss := rss + r * r
  return (b, rss, sst)

/-- Overflow-safe `log(sinh(x) / x)` for `x ≥ 0`, used to remove interval-width distortion from
    secant slopes on non-uniform / shrinking `N` grids (`2^N` on `[10, 15, 20, 22]`). -/
def logSinhc (x : Float) : Float :=
  let ax := Float.abs x
  if ax <= 1.0e-6 then (ax * ax) / 6.0
  else if ax < 1.0 then
    let e := Float.exp ax
    let sh := 0.5 * (e - 1.0 / e)
    Float.log (sh / ax)
  else
    let e2 := Float.exp (-2.0 * ax)
    ax - Float.log (2.0 * ax) + Float.log (1.0 - e2)

/-- Detect offset-invariant exponential growth (`T(N) ≈ c₀ + A · bᴺ`) from centered `cy`.
    Collapses duplicate `N` values, extracts the longest strictly increasing positive-slope
    suffix covering ≥ 90% of `netGrowth`, requires strictly increasing positive second divided
    differences (ruling out linear & quadratic curves), corrects secant-spacing bias via 6-step
    fixed-point iteration on `log sᵢ - log(sinh(k Δᵢ/2)/(k Δᵢ/2)) ~ α + k mᵢ` (handling shrinking
    non-uniform grids and slower bases like `1.1ᴺ` / `φᴺ`), and compares against spacing-corrected
    power-law fits (`rssExp * 3 < rssPow`, `R² ≥ 0.985`, `k · ΔN ≥ 0.45`). Depends only on
    `(ns, cy)`, preserving exact additive-offset invariance. -/
public def isExponentialSecants (ns cy : List Rat) : Bool := Id.run do
  let pts := collapseDuplicateN ns cy
  if pts.size < 4 then return false
  let net := pts[pts.size - 1]!.2 - pts[0]!.2
  if net <= 0 then return false
  let nSeg := pts.size - 1
  let mut segs : Array (Rat × Rat × Rat × Rat × Rat) := Array.emptyWithCapacity nSeg
  for i in 0...<nSeg do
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
  -- Require strictly positive, strictly increasing second divided differences (`d₀ < d₁ < ...`)
  -- with ≥1.8× total curvature growth (`d_last ≥ 1.8 * d_first`), ruling out constant-curvature
  -- and noisy quadratics while accepting slower exponentials (`1.1^N`, `φ^N`, shrinking grids).
  let mut dFirst? : Option Rat := none
  let mut dPrev? : Option Rat := none
  for i in 0...<(tail.size - 1) do
    let span := tail[i + 1]!.2.1 - tail[i]!.1
    if span <= 0 then return false
    let d := 2 * (tail[i + 1]!.2.2.2.2 - tail[i]!.2.2.2.2) / span
    if d <= 0 then return false
    if let some dp := dPrev? then
      if d <= dp then return false
    else
      dFirst? := some d
    dPrev? := some d
  match dFirst?, dPrev? with
  | some d0, some dLast => if dLast * 5 < d0 * 9 then return false
  | _, _ => return false
  let mut mids : Array Float := Array.emptyWithCapacity tail.size
  let mut dns : Array Float := Array.emptyWithCapacity tail.size
  let mut logMids : Array Float := Array.emptyWithCapacity tail.size
  let mut rawLogSlopes : Array Float := Array.emptyWithCapacity tail.size
  for seg in tail do
    let midR := (seg.1 + seg.2.1) / 2
    let midF := ratToFloatSafe midR
    let dnF := ratToFloatSafe (seg.2.1 - seg.1)
    if midF <= 0.0 || dnF <= 0.0 || midF.isNaN || midF.isInf || dnF.isNaN || dnF.isInf then
      return false
    let some logS := ratLogPos seg.2.2.2.2 | return false
    let some logM := ratLogPos midR | return false
    mids := mids.push midF
    dns := dns.push dnF
    logMids := logMids.push logM
    rawLogSlopes := rawLogSlopes.push logS
  let (k0, rssExp0, sstL0) := fit1DFloat mids rawLogSlopes
  if sstL0 <= 0.0 || k0 <= 0.0 || rssExp0.isNaN then return false
  let mut k := k0
  let mut rssExp := rssExp0
  let mut sstL := sstL0
  for _ in 0...<6 do
    let mut adj : Array Float := Array.emptyWithCapacity tail.size
    for i in 0...<tail.size do
      let corr := logSinhc (0.5 * k * dns[i]!)
      if corr.isNaN || corr.isInf then return false
      adj := adj.push (rawLogSlopes[i]! - corr)
    let (kNew, rNew, sNew) := fit1DFloat mids adj
    if sNew <= 0.0 || kNew <= 0.0 || rNew.isNaN || kNew.isNaN || kNew.isInf then return false
    k := kNew; rssExp := rNew; sstL := sNew
  let (pSlope, rssPow0, _) := fit1DFloat logMids rawLogSlopes
  if rssPow0.isNaN then return false
  let mut rssPow := rssPow0
  let mut p := pSlope + 1.0
  -- 6-step overflow-free fixed-point spacing correction for `T(N) = c · N^p` (including `N = 0`).
  if p > 1.01 && p < 30.0 then
    for _ in 0...<6 do
      let mut powAdj : Array Float := Array.emptyWithCapacity tail.size
      let mut powOk := true
      for i in 0...<tail.size do
        let n1F := ratToFloatSafe tail[i]!.1
        let n2F := ratToFloatSafe tail[i]!.2.1
        let mF := mids[i]!
        if n1F < 0.0 || n2F <= n1F || mF <= 0.0 then powOk := false; break
        let r := n1F / n2F
        let ratio := (1.0 - Float.pow r p) / (p * (1.0 - r))
        let corr := Float.log ratio + (p - 1.0) * Float.log (n2F / mF)
        if ratio > 0.0 && !corr.isNaN && !corr.isInf then
          powAdj := powAdj.push (rawLogSlopes[i]! - corr)
        else
          powOk := false; break
      if !powOk then break
      let (pSlopeNew, rssPowNew, _) := fit1DFloat logMids powAdj
      let pNew := pSlopeNew + 1.0
      if rssPowNew.isNaN || pNew.isNaN || pNew <= 1.01 || pNew >= 30.0 then break
      rssPow := min rssPow rssPowNew
      p := pNew
  let spanN := ratToFloatSafe (tail[tail.size - 1]!.2.1 - tail[0]!.1)
  if spanN <= 0.0 || k * spanN < 0.45 then return false
  -- On 4-point grids (3 secant segments = 1 residual df) with low apparent polynomial degree
  -- (`p < 5.0`), require tighter exponential dominance so noisy `O(N³)` doesn't masquerade as `bᴺ`.
  if tail.size == 3 && p < 5.0 then
    return rssExp * 12.0 < rssPow && rssExp <= sstL * 0.0020
  return rssExp * 3.0 < rssPow && rssExp <= sstL * 0.015

public def sqrtNRat (n : Nat) : Rat :=
  if n == 0 then 0
  else
    let f := Float.sqrt (Float.ofNat n)
    mkRat (f * 1000.0 + 0.5).toUInt64.toNat 1000

public def log2NRat (n : Nat) : Rat :=
  if n <= 1 then 0
  else
    let f := Float.log (Float.ofNat n) / Float.log 2.0
    mkRat (f * 1000.0 + 0.5).toUInt64.toNat 1000

public def nLog2NRat (n : Nat) : Rat :=
  if n <= 1 then 0
  else
    let f := Float.ofNat n * (Float.log (Float.ofNat n) / Float.log 2.0)
    mkRat (f * 1000.0 + 0.5).toUInt64.toNat 1000

@[expose] public section

structure ScalingDiagnosis where
  cls          : ScalingClass
  quadShareBps : Nat
  deriving Repr, BEq

end

@[expose] public def classifyScaling (points : List (Nat × Rat)) : ScalingDiagnosis :=
  if points.length < 3 then { cls := .insufficientData, quadShareBps := 0 }
  else
    let quadClass (quadShareBps : Nat) : ScalingClass :=
      if quadShareBps >= 8000 then .superlinear quadShareBps else .mixedQuadratic quadShareBps
    let sortedPts := sortByN points
    let nPts  := sortedPts.length
    let ns    := sortedPts.map fun (n, _) => (n : Rat)
    let ws    := weightsForN ns
    let sqrts := sortedPts.map fun (n, _) => sqrtNRat n
    let log2s := sortedPts.map fun (n, _) => log2NRat n
    let nlogn := sortedPts.map fun (n, _) => nLog2NRat n
    let n2s   := sortedPts.map fun (n, _) => (n : Rat) * (n : Rat)
    let cy    := wCenterRat (sortedPts.map Prod.snd) ws
    let sst   := wDotRat cy cy ws
    if sst == 0 then { cls := .flatOrNoise, quadShareBps := 0 }
    else
      let (bSqrt, rssSqrt) := wFitCentered1D (wCenterRat sqrts ws) cy ws
      let (bLog2, rssLog2) := wFitCentered1D (wCenterRat log2s ws) cy ws
      let ws1 := List.replicate nPts (1 : Rat)
      let cyUnw := wCenterRat (sortedPts.map Prod.snd) ws1
      let sstUnw := wDotRat cyUnw cyUnw ws1
      let (bLog2Unw, rssLog2Unw) := wFitCentered1D (wCenterRat log2s ws1) cyUnw ws1
      let (bLin, rssLin) := wFitCentered1D (wCenterRat ns ws) cy ws
      let (bLog, rssLog) := wFitCentered1D (wCenterRat nlogn ws) cy ws
      let (_, b2, rssMix) := wFitCentered2D (wCenterRat ns ws) (wCenterRat n2s ws) cy ws
      let netGrowth := cy.getLastD 0 - cy.headD 0
      let yMin := cy.foldl min (cy.headD 0)
      let yMax := cy.foldl max (cy.headD 0)
      let span := yMax - yMin
      if netGrowth <= 0 || netGrowth * 3 < span * 2 then { cls := .flatOrNoise, quadShareBps := 0 }
      else
        -- On decade grids `1/N` weights put 99% weight on the smallest two points, allowing flat
        -- `O(1) + jitter` noise to overfit `log2(N)`; require unweighted `R²_adj ≥ 0.70` as well.
        let log2UnwOk :=
          bLog2 > 0 && bLog2Unw > 0 && sstUnw > 0 &&
          (if nPts == 3 then rssLog2Unw * 10 <= sstUnw
           else rssLog2Unw * 10 * ((nPts - 1 : Nat) : Rat) <= 3 * sstUnw * ((nPts - 2 : Nat) : Rat))
        let rssSub := if log2UnwOk then min rssSqrt rssLog2 else rssSqrt
        let bSubPos := if log2UnwOk && rssLog2 < rssSqrt then bLog2 > 0 else bSqrt > 0
        let nMin := ns.headD 0; let nMax := ns.getLastD 0
        let quadShareBps : Nat :=
          if b2 <= 0 then 0
          else min 10000 (max 0 (((b2 * (nMax * nMax - nMin * nMin)) * 10000) / netGrowth).floor).toNat
        if nPts == 3 then
          match ns, cy with
          | [n1, n2, n3], [y1, y2, y3] =>
            let dy1 := y2 - y1; let dy2 := y3 - y2
            let dn1 := n2 - n1; let dn2 := n3 - n2
            if dn1 <= 0 || dn2 <= 0 || dy1 <= 0 || dy2 <= 0 then
              { cls := .flatOrNoise, quadShareBps := 0 }
            else
              let accel := (dy2 / dn2) / (dy1 / dn1)
              if b2 > 0 && accel >= mkRat 8 5 && quadShareBps >= 3500 then
                { cls := quadClass quadShareBps, quadShareBps }
              else if b2 < 0 && accel <= mkRat 7 10 && rssSub * 10 <= sst && rssSub * 4 < rssLin then
                { cls := .sublinear, quadShareBps := 0 }
              else if rssLin * 10 <= sst then
                { cls := .linear, quadShareBps }
              else
                { cls := .flatOrNoise, quadShareBps := 0 }
          | _, _ => { cls := .insufficientData, quadShareBps := 0 }
        else
          let bestSimpleRss := min rssSub (min rssLin rssLog)
          -- Adjusted-R² noise gates accounting for residual degrees of freedom (n - 2 and n - 3):
          -- 1-param fit requires R²_adj ≥ 0.70; 2-param fit requires R²_adj ≥ 0.80.
          let simpleOk := bestSimpleRss * 10 * ((nPts - 1 : Nat) : Rat) <= 3 * sst * ((nPts - 2 : Nat) : Rat)
          let mixOk := rssMix * 5 * ((nPts - 1 : Nat) : Rat) <= sst * ((nPts - 3 : Nat) : Rat)
          let subOk := rssSub * 10 * ((nPts - 1 : Nat) : Rat) <= 3 * sst * ((nPts - 2 : Nat) : Rat)
          let linOk := rssLin * 10 * ((nPts - 1 : Nat) : Rat) <= 3 * sst * ((nPts - 2 : Nat) : Rat)
          let logOk := rssLog * 10 * ((nPts - 1 : Nat) : Rat) <= 3 * sst * ((nPts - 2 : Nat) : Rat)
          let cls :=
            if b2 > 0 && quadShareBps >= 7000 && rssMix * 1000 > sst && isExponentialSecants ns cy then
              .exponential
            else if b2 > 0 && mixOk && rssMix * 4 <= bestSimpleRss && quadShareBps >= 3500 then
              quadClass quadShareBps
            else if b2 > 0 && rssMix < bestSimpleRss && quadShareBps >= 8000 &&
                (mixOk || (rssMix * 2 <= sst && secantSlopesIncreasing ns cy)) then
              .superlinear quadShareBps
            else if !simpleOk then .flatOrNoise
            else if bSubPos && b2 < 0 && subOk && rssSub * 2 < rssLin then .sublinear
            else if bLog > 0 && b2 > 0 && logOk &&
                (rssLog * 2 < rssLin || (rssLog * 5 < rssLin * 4 && secantSlopesIncreasing ns cy)) then
              .logLinear
            else if linOk && bLin > 0 then .linear
            else .flatOrNoise
          { cls, quadShareBps }

end Melpomene.Scaling
