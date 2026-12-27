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
            if b2 > 0 && rssMix * 4 <= bestSimpleRss && rssMix * 5 <= sst && quadShareBps >= 3500 then
              quadClass quadShareBps
            else if min bestSimpleRss rssMix * 2 > sst then .flatOrNoise
            else if bLog > 0 && rssLog * 4 < rssLin && secantSlopesIncreasing ns cy then .logLinear
            else if bLin <= 0 && b2 <= 0 then .flatOrNoise
            else .linear
          { cls, quadShareBps }

end Melpomene.Scaling
