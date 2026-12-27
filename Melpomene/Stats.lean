import Init.Data.Rat.Basic

namespace Melpomene.Stats

/-!
# Exact-`Rat` Group-Sequential Performance Comparison

Uses paired linear differences `Zᵢ = candᵢ - r · baseᵢ` (zero Jensen bias for `total_time`),
exact `Rat` Kim–DeMets α-spending, guarded Marriott–Pope AR(1) variance inflation,
conservative Zwiers–von Storch `dfEffOpt` (never clamped upward), exact bisected Student-t
critical values, and a conservative monotone skewness guard.
-/

structure PosNat where
  val : Nat
  pos : 0 < val
  deriving Repr, BEq, DecidableEq

def PosNat.one : PosNat := ⟨1, Nat.zero_lt_one⟩

inductive Verdict where
  | dominantWin
  | provisionalWin
  | regression
  | equivalent
  | inconclusive (reason : String)
  | parityMismatch
  | memRegression (deltaBps : Int)
  | verifyFailed (gate : String)
  deriving Repr, BEq

def Verdict.name : Verdict → String
  | .dominantWin     => "DOMINANT_WIN"
  | .provisionalWin  => "PROVISIONAL_WIN"
  | .regression      => "REGRESSION"
  | .equivalent      => "EQUIVALENT"
  | .inconclusive _  => "INCONCLUSIVE"
  | .parityMismatch  => "PARITY_MISMATCH"
  | .memRegression _ => "MEMORY_REGRESSION"
  | .verifyFailed _  => "VERIFY_FAILED"

def Verdict.exitCode : Verdict → UInt32
  | .dominantWin | .provisionalWin | .equivalent | .inconclusive _ => 0
  | .regression      => 3
  | .memRegression _ => 4
  | .parityMismatch  => 5
  | .verifyFailed _  => 6

def sumRat (xs : List Rat) : Rat := xs.foldl (· + ·) 0

def meanRat (xs : List Rat) : Rat :=
  if xs.isEmpty then 0 else sumRat xs / (xs.length : Rat)

def sampleVarRat (xs : List Rat) : Rat :=
  let n := xs.length
  if n < 2 then 0
  else
    let mu := meanRat xs
    xs.foldl (fun acc x => let d := x - mu; acc + d * d) 0 / ((n - 1 : Nat) : Rat)

def thirdCentralMomentRat (xs : List Rat) : Rat :=
  let n := xs.length
  if n < 3 then 0
  else
    let mu := meanRat xs
    xs.foldl (fun acc x => let d := x - mu; acc + d * d * d) 0 / (n : Rat)

def lag1AutocovRat (xs : List Rat) : Rat :=
  let n := xs.length
  if n < 2 then 0
  else
    let mu := meanRat xs
    let rec go : List Rat → Rat → Rat
      | x1 :: x2 :: rest, acc => go (x2 :: rest) (acc + (x2 - mu) * (x1 - mu))
      | _, acc => acc
    go xs 0 / ((n - 1 : Nat) : Rat)

/-- Guarded Marriott–Pope lag-1 autocorrelation clamped to `[0, 3/4]`. -/
def marriottPopeRho (xs : List Rat) : Rat :=
  let n := xs.length
  let g0 := sampleVarRat xs
  if n < 4 || g0 == 0 then 0
  else
    let raw := ((n : Rat) * (lag1AutocovRat xs / g0) + 1) / ((n - 3 : Nat) : Rat)
    min (mkRat 3 4) (max 0 raw)

def seEffSqRat (xs : List Rat) : Rat :=
  let n := xs.length
  if n < 2 then 0
  else
    let rho := marriottPopeRho xs
    (sampleVarRat xs / (n : Rat)) * ((1 + rho) / (1 - rho))

/-- Conservative Zwiers–von Storch effective degrees of freedom (`none` if `< 3`). -/
def dfEffOpt (xs : List Rat) : Option Nat :=
  let n := xs.length
  if n < 4 then none
  else
    let rho := marriottPopeRho xs
    let nEff : Int := ((n : Rat) * ((1 - rho) / (1 + rho))).floor
    if nEff < 4 then none else some (nEff.toNat - 1)

def hasDifferentialDrift (xs : List Rat) : Bool :=
  marriottPopeRho xs > mkRat 9 20

/-- Exact `Rat` Kim–DeMets cubic α-spending budget for look `(uPrev, uCurr]` out of `uMax`. -/
def kimDeMetsSpend (alpha : Rat) (batchK : PosNat) (uPrev uCurr uMax : Nat) : Rat :=
  if uMax == 0 then 0
  else
    let m0 : Nat := min uPrev uMax
    let m1 : Nat := min uCurr uMax
    let t0 : Rat := mkRat m0 uMax
    let t1 : Rat := mkRat m1 uMax
    (alpha / (batchK.val : Rat)) * (t1 * t1 * t1 - t0 * t0 * t0)

def kimDeMetsSchedule (alpha : Rat) (batchK : PosNat) (looks : List Nat) (uMax : Nat) : List Rat :=
  let rec go (prev : Nat) : List Nat → List Rat
    | []      => []
    | u :: us => kimDeMetsSpend alpha batchK prev u uMax :: go u us
  go 0 looks

def linearPairedDiffs (base cand : List Nat) (ratio : Rat) : List Rat :=
  (base.zip cand).map fun (b, c) => (c : Rat) - ratio * (b : Rat)

def ratToFloat (r : Rat) : Float :=
  Float.ofInt r.num / Float.ofNat r.den

private partial def logGamma (x : Float) : Float := Id.run do
  let pi := 3.14159265358979323846
  if x < 0.5 then
    return Float.log pi - Float.log (Float.sin (pi * x)) - logGamma (1.0 - x)
  let p := #[
    0.99999999999980993, 676.5203681218851, -1259.1392167224028,
    771.32342877765313, -176.61502916214059, 12.507343278686905,
    -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7
  ]
  let z := x - 1.0
  let mut acc := p[0]!
  for i in [1:p.size] do acc := acc + p[i]! / (z + Float.ofNat i)
  let t := z + 7.5
  return 0.5 * Float.log (2.0 * pi) + (z + 0.5) * Float.log t - t + Float.log acc

private def betacf (a b x : Float) : Float := Id.run do
  let qab := a + b; let qap := a + 1.0; let qam := a - 1.0
  let mut c := 1.0
  let mut d := 1.0 - qab * x / qap
  if Float.abs d < 1.0e-30 then d := 1.0e-30
  d := 1.0 / d
  let mut h := d
  for m in [1:251] do
    let mf := Float.ofNat m; let m2 := 2.0 * mf
    let aa1 := mf * (b - mf) * x / ((qam + m2) * (a + m2))
    d := 1.0 + aa1 * d; if Float.abs d < 1.0e-30 then d := 1.0e-30
    c := 1.0 + aa1 / c; if Float.abs c < 1.0e-30 then c := 1.0e-30
    d := 1.0 / d; h := h * d * c
    let aa2 := -(a + mf) * (qab + mf) * x / ((a + m2) * (qap + m2))
    d := 1.0 + aa2 * d; if Float.abs d < 1.0e-30 then d := 1.0e-30
    c := 1.0 + aa2 / c; if Float.abs c < 1.0e-30 then c := 1.0e-30
    d := 1.0 / d
    let del := d * c; h := h * del
    if Float.abs (del - 1.0) < 3.0e-13 then break
  return h

def regIncBeta (a b x : Float) : Float :=
  if x <= 0.0 then 0.0
  else if x >= 1.0 then 1.0
  else
    let bt := Float.exp (logGamma (a + b) - logGamma a - logGamma b +
                         a * Float.log x + b * Float.log (1.0 - x))
    if x < (a + 1.0) / (a + b + 2.0) then bt * betacf a b x / a
    else 1.0 - bt * betacf b a (1.0 - x) / b

def studentTUpperPVal (tObs : Float) (df : Nat) : Float :=
  let v := Float.ofNat (max 1 df)
  let x := v / (v + tObs * tObs)
  let halfTwoTail := 0.5 * regIncBeta (v / 2.0) 0.5 x
  if tObs >= 0.0 then halfTwoTail else 1.0 - halfTwoTail

/-- Exact conservative upper-tail Student-t quantile `t_{1 - alpha, df}` via bisection. -/
def tCritFloat (alpha : Float) (df : Nat) : Float := Id.run do
  let dfUse := max 1 df
  if alpha >= 0.5 then return 0.0
  let a := if alpha <= 1.0e-12 then 1.0e-12 else alpha
  let mut lo := 0.0
  let mut hi := 1.0
  for _ in [0:60] do
    if studentTUpperPVal hi dfUse <= a then break
    lo := hi; hi := hi * 2.0
  for _ in [0:64] do
    let mid := 0.5 * (lo + hi)
    if mid == lo || mid == hi then break
    if studentTUpperPVal mid dfUse > a then lo := mid else hi := mid
  return hi * (1.0 + 1.0e-9)

def tCritSqRat (alpha : Rat) (df : Nat) : Rat :=
  let tc := tCritFloat (ratToFloat alpha) df
  let sq := min 1.0e12 (tc * tc)
  mkRat (sq * 1000000.0 + 1.0).toUInt64.toNat 1000000

/-- Conservative monotone skewness-adjusted mean for lower-tail test (`H₁: E[X] < 0`). -/
def johnsonLowerMean (xs : List Rat) (tCritSq seSq : Rat) : Rat :=
  let mu := meanRat xs; let g0 := sampleVarRat xs; let mu3 := thirdCentralMomentRat xs
  if xs.length < 3 || g0 <= 0 || mu3 <= 0 || tCritSq < 0 || seSq < 0 then mu
  else mu + mu3 / (6 * g0 * (xs.length : Rat)) + (mu3 * (tCritSq * seSq)) / (3 * g0 * g0)

def rejectLowerTailExact (xs : List Rat) (tCritSq : Rat) : Bool :=
  if xs.length < 2 then false
  else
    let mu := meanRat xs; let seSq := seEffSqRat xs
    if seSq == 0 then mu < 0
    else
      let eff := johnsonLowerMean xs tCritSq seSq
      mu < 0 && eff < 0 && (eff * eff >= tCritSq * seSq)

def guardedRejectLower (xs : List Rat) (alpha : Rat) : Bool :=
  if alpha <= 0 || hasDifferentialDrift xs then false
  else match dfEffOpt xs with
    | none    => false
    | some df => rejectLowerTailExact xs (tCritSqRat alpha df)

/-- Upper-tail test (`H₁: E[X] > 0`) via exact negation into `guardedRejectLower`,
    inheriting all lower-tail skewness, drift, and effective-df guarantees. -/
def guardedRejectUpper (xs : List Rat) (alpha : Rat) : Bool :=
  guardedRejectLower (xs.map (- ·)) alpha

structure CompareDecision where
  verdict        : Verdict
  blocksUsed     : Nat
  looksEvaluated : Nat
  speedupBps     : Int
  rhoCorr        : Rat
  dfEff          : Option Nat
  driftBlocked   : Bool
  deriving Repr

/-- Scheduled look sizes for early `REGRESSION` stops (and `DOMINANT_WIN`/`EQUIVALENT` once `u ≥ minWin`). -/
def buildAllLooks (uMax : Nat) : List Nat :=
  if uMax <= 8 then [uMax]
  else if uMax <= 16 then [8, uMax]
  else if uMax <= 24 then [8, 16, uMax]
  else if uMax <= 32 then [8, 16, 24, uMax]
  else [16, 24, 32, uMax]

/-- Win/equivalence-eligible look schedule (`u ≥ minWin`) so α-budget is never wasted on unreachable looks. -/
def buildWinLooks (uMax minWin : Nat) : List Nat :=
  let reach := (buildAllLooks uMax).filter (· >= minWin)
  if reach.isEmpty then [uMax] else reach

structure LookPlan where
  u          : Nat
  alphaReg   : Rat
  alphaWin?  : Option Rat
  deriving Repr, Inhabited

/-- Pair each look `u` with its regression budget `alphaReg` and (when `u ≥ minWin`) its
    full non-wasted win/equivalence budget `alphaWin?`, both Bonferroni-divided by `batchK`
    for multi-cell suites so family-wise false-win, false-equivalence, and false-regression
    rates each remain ≤ `alpha`. -/
def buildLookPlan (uMax minWin : Nat) (alpha : Rat := mkRat 1 20)
    (batchK : PosNat := PosNat.one) : List LookPlan :=
  let allLooks := buildAllLooks uMax
  let regSpends := kimDeMetsSchedule alpha batchK allLooks uMax
  let winLooks := buildWinLooks uMax minWin
  let winSpends := kimDeMetsSchedule alpha batchK winLooks uMax
  let winMap := winLooks.zip winSpends
  (allLooks.zip regSpends).map fun (u, aReg) =>
    let aWin? := if u >= minWin then (winMap.find? (fun p => p.1 == u)).map Prod.snd else none
    { u, alphaReg := aReg, alphaWin? := aWin? }

/-- Nominal fixed-sample AR(1)-adjusted two-sided 95% Student-t confidence interval
    `(lowBps, highBps)` for percentage speedup `1 - sum(cand) / sum(base)` using paired linear
    residuals at `r̂` (not sequentially, Bonferroni, or skewness-adjusted, so boundary verdicts
    at one-sided `α = 0.05 / batchK` may differ slightly from the nominal 95% endpoints).
    Endpoints are rounded strictly outward (`lo ≤ exact - half`, `hi ≥ exact + half`).
    Returns `none` when `base` sums to 0, drift is detected, or `dfEffOpt` is unavailable. -/
def speedupCi95Bps (base cand : List Nat) : Option (Int × Int) :=
  let n := min base.length cand.length
  if n < 4 then none
  else
    let b := base.take n; let c := cand.take n
    let sb : Nat := b.foldl (· + ·) 0
    let sc : Nat := c.foldl (· + ·) 0
    if sb == 0 then none
    else
      let ratio : Rat := mkRat sc sb
      let spdRat : Rat := (1 - ratio) * 10000
      let spdFloor : Int := spdRat.floor
      let resid := linearPairedDiffs b c ratio
      if hasDifferentialDrift resid then none
      else match dfEffOpt resid with
      | none => none
      | some df =>
        let seSq := seEffSqRat resid
        if seSq <= 0 then
          let frac := ratToFloat (spdRat - (spdFloor : Rat))
          let hi : Int := if frac > 0.0 then spdFloor + 1 else spdFloor
          some (spdFloor, hi)
        else
          let meanB := Float.ofNat sb / Float.ofNat n
          let seRatio := Float.sqrt (ratToFloat seSq) / meanB
          let tc := tCritFloat 0.025 df
          let half := tc * seRatio * 10000.0
          if half.isNaN || half.isInf || half < 0.0 || half > 1.0e12 then none
          else
            let frac := ratToFloat (spdRat - (spdFloor : Rat))
            let lo : Int :=
              spdFloor - (if half <= frac then 0 else ((Float.ceil (half - frac)).toUInt64.toNat : Int))
            let hi : Int := spdFloor + ((Float.ceil (frac + half)).toUInt64.toNat : Int)
            some (lo, hi)

structure LookEval where
  blocksUsed   : Nat
  speedupBps   : Int
  rhoCorr      : Rat
  dfEff        : Option Nat
  driftBlocked : Bool
  speedCert    : Bool
  regCert      : Bool
  equivCert    : Bool
  deriving Repr, Inhabited

def evalLook (base cand : List Nat) (plan : LookPlan) (ropeBps regBps : Nat) : LookEval :=
  let n := min base.length cand.length
  let b := base.take n; let c := cand.take n
  let sb : Nat := b.foldl (· + ·) 0
  let sc : Nat := c.foldl (· + ·) 0
  let ratio : Rat := if sb == 0 then 1 else mkRat sc sb
  let spdBps : Int := ((1 - ratio) * 10000).floor
  let zSpeed := linearPairedDiffs b c (1 - mkRat ropeBps 10000)
  let zReg   := linearPairedDiffs b c (1 + mkRat regBps 10000)
  let zEqHi  := linearPairedDiffs b c (1 + mkRat ropeBps 10000)
  let speedOk := match plan.alphaWin? with
    | some aWin => guardedRejectLower zSpeed aWin
    | none      => false
  let regOk   := guardedRejectUpper zReg plan.alphaReg
  let eqOk    := match plan.alphaWin? with
    | some aEq => guardedRejectUpper zSpeed aEq && guardedRejectLower zEqHi aEq
    | none     => false
  { blocksUsed := n, speedupBps := spdBps, rhoCorr := marriottPopeRho zSpeed,
    dfEff := dfEffOpt zSpeed, driftBlocked := hasDifferentialDrift zSpeed,
    speedCert := speedOk, regCert := regOk, equivCert := eqOk }

def earlyStopVerdict (ev : LookEval) (minWin layoutFloorBps : Nat) : Option Verdict :=
  if ev.regCert then some .regression
  else if ev.blocksUsed >= minWin && ev.speedCert && ev.speedupBps >= (layoutFloorBps : Int) then
    some .dominantWin
  else if ev.blocksUsed >= minWin && ev.equivCert then some .equivalent
  else none

def finalizeDecision (ev : LookEval) (looksEvaluated minWin : Nat) : CompareDecision :=
  let v :=
    if ev.blocksUsed >= minWin && ev.speedCert then .provisionalWin
    else if ev.driftBlocked then .inconclusive "differential_drift"
    else if ev.dfEff.isNone then .inconclusive "insufficient_df_eff"
    else .inconclusive "underpowered"
  { verdict := v, blocksUsed := ev.blocksUsed, looksEvaluated,
    speedupBps := ev.speedupBps, rhoCorr := ev.rhoCorr,
    dfEff := ev.dfEff, driftBlocked := ev.driftBlocked }

/-- Evaluate paired `(base, cand)` timings using exact-`Rat` sequential linear differences. -/
def compareSamples
    (base cand : List Nat)
    (ropeBps : Nat := 100)
    (regBps : Nat := 200)
    (layoutFloorBps : Nat := 0)
    (minWinBlocks : Nat := 32)
    (alpha : Rat := mkRat 1 20) : CompareDecision := Id.run do
  let nTotal := min base.length cand.length
  if nTotal < 4 then
    return { verdict := .inconclusive "insufficient_samples", blocksUsed := nTotal,
             looksEvaluated := 0, speedupBps := 0, rhoCorr := 0, dfEff := none, driftBlocked := false }
  let plans := buildLookPlan nTotal minWinBlocks alpha
  let mut evaluated : Nat := 0
  let mut lastEv : LookEval := default
  for plan in plans do
    let ev := evalLook (base.take plan.u) (cand.take plan.u) plan ropeBps regBps
    evaluated := evaluated + 1
    lastEv := ev
    if let some v := earlyStopVerdict ev minWinBlocks layoutFloorBps then
      return { verdict := v, blocksUsed := ev.blocksUsed, looksEvaluated := evaluated,
               speedupBps := ev.speedupBps, rhoCorr := ev.rhoCorr,
               dfEff := ev.dfEff, driftBlocked := ev.driftBlocked }
  return finalizeDecision lastEv evaluated minWinBlocks

def maxMemRegression? (vs : List Verdict) (acc : Option Int := none) : Option Int :=
  vs.foldl (fun a v =>
    match v with
    | .memRegression bps =>
      match a with
      | none     => some bps
      | some cur => some (max cur bps)
    | _ => a) acc

/-- Fail-closed suite verdict aggregation across multiple benchmarks/runtimes:
    `PARITY_MISMATCH > VERIFY_FAILED > REGRESSION > MEMORY_REGRESSION > INCONCLUSIVE > DOMINANT_WIN > PROVISIONAL_WIN > EQUIVALENT`. -/
def aggregateSuiteVerdict (vs : List Verdict) : Verdict :=
  if vs.isEmpty then .inconclusive "empty_suite"
  else if vs.any (· == .parityMismatch) then .parityMismatch
  else match vs.find? (fun v => match v with | .verifyFailed _ => true | _ => false) with
    | some (.verifyFailed g) => .verifyFailed g
    | _ =>
      if vs.any (· == .regression) then .regression
      else match maxMemRegression? vs with
        | some maxBps => .memRegression maxBps
        | none =>
          match vs.find? (fun v => match v with | .inconclusive _ => true | _ => false) with
          | some (.inconclusive r) => .inconclusive r
          | _ =>
            if vs.any (· == .dominantWin) then .dominantWin
            else if vs.any (· == .provisionalWin) then .provisionalWin
            else .equivalent

/-- Apply post-compare `[[verify]]` gate outcome to a performance verdict.
    Any failed gate overrides wins/equivalence/inconclusive to `.verifyFailed` while keeping
    `.parityMismatch` as the highest-priority correctness failure. -/
def applyVerifyGate (perfVerdict : Verdict) (failedGate? : Option String) : Verdict :=
  match failedGate? with
  | none => perfVerdict
  | some gate =>
    match perfVerdict with
    | .parityMismatch => .parityMismatch
    | _               => .verifyFailed gate

/-- Effective `(uMax, minWin)` block budget for a comparison cell: enforces `uMax ≥ max 4 minWin`
    and raises `minWin` (and `uMax`) to at least `32` for JIT runtimes (e.g. PyPy). -/
def effectiveBlockParams (uMax minWin : Nat) (isJit : Bool) : Nat × Nat :=
  let minWin' := if isJit then max 32 minWin else minWin
  let uMax' := max 4 (max uMax minWin')
  (uMax', minWin')

end Melpomene.Stats
