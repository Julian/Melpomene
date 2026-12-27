import Init.Data.Rat.Basic

namespace Melpomene.Scaling

/-!
# Additive-Offset-Invariant Multi-Point Scaling Classifier

Uses exact-`Rat` mean-centered least squares over sorted `(Nᵢ, Tᵢ)` observations,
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

def centerRat (xs : List Rat) : List Rat :=
  if xs.isEmpty then []
  else
    let mu := xs.foldl (· + ·) 0 / (xs.length : Rat)
    xs.map (· - mu)

def dotRat (xs ys : List Rat) : Rat :=
  (xs.zip ys).foldl (fun acc (x, y) => acc + x * y) 0

def fitCentered1D (cx cy : List Rat) : Rat × Rat :=
  let sxx := dotRat cx cx
  if sxx == 0 then (0, dotRat cy cy)
  else
    let b := dotRat cx cy / sxx
    let rss := (cx.zip cy).foldl (fun acc (x, y) => let r := y - b * x; acc + r * r) 0
    (b, rss)

def fitCentered2D (cx1 cx2 cy : List Rat) : Rat × Rat × Rat :=
  let a11 := dotRat cx1 cx1; let a12 := dotRat cx1 cx2; let a22 := dotRat cx2 cx2
  let rhs1 := dotRat cx1 cy; let rhs2 := dotRat cx2 cy
  let det := a11 * a22 - a12 * a12
  if det == 0 then
    let (b1, rss1) := fitCentered1D cx1 cy
    (b1, 0, rss1)
  else
    let b1 := (rhs1 * a22 - rhs2 * a12) / det
    let b2 := (a11 * rhs2 - a12 * rhs1) / det
    let rss := ((cx1.zip cx2).zip cy).foldl (fun acc ((x1, x2), y) =>
      let r := y - b1 * x1 - b2 * x2; acc + r * r) 0
    (b1, b2, rss)

def nLog2NRat (n : Nat) : Rat :=
  if n <= 1 then 0
  else
    let f := Float.ofNat n * (Float.log (Float.ofNat n) / Float.log 2.0)
    mkRat (f * 1000.0 + 0.5).toUInt64.toNat 1000

structure ScalingDiagnosis where
  cls          : ScalingClass
  quadShareBps : Nat
  deriving Repr, BEq

private def classifyThreePoints (ns cy : List Rat) (bLin b2 : Rat) : ScalingDiagnosis :=
  match ns, cy with
  | [n1, n2, n3], [y1, y2, y3] =>
    let dy1 := y2 - y1; let dy2 := y3 - y2
    let dn1 := n2 - n1; let dn2 := n3 - n2
    if dn1 <= 0 || dn2 <= 0 || dy1 <= 0 || dy2 <= 0 then
      { cls := if bLin > 0 && y3 > y1 then .linear else .flatOrNoise, quadShareBps := 0 }
    else
      let accel := (dy2 / dn2) / (dy1 / dn1)
      let netGrowth := y3 - y1
      let qShareBps : Nat :=
        if netGrowth <= 0 || b2 <= 0 then 0
        else min 10000 (max 0 (((b2 * (n3 * n3 - n1 * n1)) * 10000) / netGrowth).floor).toNat
      if b2 > 0 && accel >= mkRat 8 5 && qShareBps >= 3500 then
        { cls := if qShareBps >= 8000 then .superlinear qShareBps else .mixedQuadratic qShareBps,
          quadShareBps := qShareBps }
      else { cls := .linear, quadShareBps := qShareBps }
  | _, _ => { cls := .insufficientData, quadShareBps := 0 }

def classifyScaling (points : List (Nat × Rat)) : ScalingDiagnosis :=
  if points.length < 3 then { cls := .insufficientData, quadShareBps := 0 }
  else
    let sortedPts := sortByN points
    let ns    := sortedPts.map fun (n, _) => (n : Rat)
    let nlogn := sortedPts.map fun (n, _) => nLog2NRat n
    let n2s   := sortedPts.map fun (n, _) => (n : Rat) * (n : Rat)
    let cy    := centerRat (sortedPts.map Prod.snd)
    let sst   := dotRat cy cy
    if sst == 0 then { cls := .flatOrNoise, quadShareBps := 0 }
    else
      let (bLin, rssLin) := fitCentered1D (centerRat ns) cy
      let (bLog, rssLog) := fitCentered1D (centerRat nlogn) cy
      let (_, b2, rssMix) := fitCentered2D (centerRat ns) (centerRat n2s) cy
      let netGrowth := cy.getLastD 0 - cy.headD 0
      if netGrowth <= 0 then { cls := .flatOrNoise, quadShareBps := 0 }
      else if sortedPts.length == 3 then classifyThreePoints ns cy bLin b2
      else
        let nMin := ns.headD 0; let nMax := ns.getLastD 0
        let qShareBps : Nat :=
          if b2 <= 0 then 0
          else min 10000 (max 0 (((b2 * (nMax * nMax - nMin * nMin)) * 10000) / netGrowth).floor).toNat
        let bestSimpleRss := min rssLin rssLog
        let cls :=
          if b2 > 0 && rssMix * 4 <= bestSimpleRss && rssMix * 5 <= sst && qShareBps >= 3500 then
            if qShareBps >= 8000 then .superlinear qShareBps else .mixedQuadratic qShareBps
          else if min bestSimpleRss rssMix * 2 > sst then .flatOrNoise
          else if bLog > 0 && rssLog * 4 < rssLin && rssLin * 100 > sst then .logLinear
          else if bLin <= 0 && b2 <= 0 then .flatOrNoise
          else .linear
        { cls, quadShareBps := qShareBps }

end Melpomene.Scaling
