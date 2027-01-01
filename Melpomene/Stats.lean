module

public import Init.Data.Rat.Basic

namespace Melpomene.Stats

/-!
# Exact-`Rat` Group-Sequential Performance Comparison

Uses paired linear differences `Zᵢ = candᵢ - r · baseᵢ` (zero Jensen bias for `total_time`),
exact `Rat` Kim–DeMets α-spending, guarded Marriott–Pope AR(1) variance inflation,
conservative Zwiers–von Storch `dfEffOpt` (never clamped upward), exact bisected Student-t
critical values, and a conservative monotone skewness guard.
-/

@[expose] public section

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

/-- Clamp a lag-1 autocorrelation estimate into `[0, 3/4]` so public `*WithRho` helpers can never
    deflate standard errors or inflate `dfEff` above `n - 1` on negative/out-of-range inputs. -/
def clampRho (rho : Rat) : Rat :=
  min (mkRat 3 4) (max 0 rho)

/-- Guarded Marriott–Pope lag-1 autocorrelation clamped to `[0, 3/4]`. -/
def marriottPopeRho (xs : List Rat) : Rat :=
  let n := xs.length
  let g0 := sampleVarRat xs
  if n < 4 || g0 == 0 then 0
  else
    let raw := ((n : Rat) * (lag1AutocovRat xs / g0) + 1) / ((n - 3 : Nat) : Rat)
    clampRho raw

def seEffSqWithRho (xs : List Rat) (rho : Rat) : Rat :=
  let n := xs.length
  if n < 2 then 0
  else
    let r := clampRho rho
    (sampleVarRat xs / (n : Rat)) * ((1 + r) / (1 - r))

def seEffSqRat (xs : List Rat) : Rat :=
  seEffSqWithRho xs (marriottPopeRho xs)

/-- Conservative Zwiers–von Storch effective degrees of freedom from precomputed `rho` (`none` if `< 3`). -/
def dfEffFromRho (n : Nat) (rho : Rat) : Option Nat :=
  if n < 4 then none
  else
    let r := clampRho rho
    let nEff : Int := ((n : Rat) * ((1 - r) / (1 + r))).floor
    if nEff < 4 then none else some (nEff.toNat - 1)

/-- Conservative Zwiers–von Storch effective degrees of freedom (`none` if `< 3`). -/
def dfEffOpt (xs : List Rat) : Option Nat :=
  dfEffFromRho xs.length (marriottPopeRho xs)

def isDriftRho (rho : Rat) : Bool :=
  clampRho rho > mkRat 9 20

def hasDifferentialDrift (xs : List Rat) : Bool :=
  isDriftRho (marriottPopeRho xs)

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

/-- Welch–Satterthwaite effective degrees of freedom of baseline block weights `bᵢ`,
    `max 1 (min (n - 1) ⌊(∑ bᵢ²)² / ∑ bᵢ⁴⌋)`. Equals `n - 1` under uniform timings and degrades
    conservatively under severe common-mode stalls so delete-1 jackknife tests preserve `H₀` FPR. -/
def dfBaseWeights (base : List Nat) : Nat :=
  let n := base.length
  if n <= 1 then 1
  else
    let s2 : Nat := base.foldl (fun acc b => acc + b * b) 0
    let s4 : Nat := base.foldl (fun acc b => let b2 := b * b; acc + b2 * b2) 0
    if s4 == 0 then n - 1
    else max 1 (min (n - 1) ((s2 * s2) / s4))

/-- Delete-1 jackknife ratio-residual paired series with exact arithmetic-ratio mean
    `meanRat = meanRat (linearPairedDiffs base cand ratio)` (zero Jensen bias) and residuals
    `uᵢ = ((n - 1)/n) · (candᵢ - r̂ · baseᵢ) / max(1/20, 1 - baseᵢ / sum(base))`.
    Cancels arbitrary multiplicative common-mode stalls (`candᵢ = r · baseᵢ`) identically even
    under large true shifts, while leverage-unshrinking high-weight stalled blocks under `H₀`. -/
def ratioJackknifeDiffs (base cand : List Nat) (ratio : Rat) : List Rat :=
  let n := min base.length cand.length
  let b := base.take n; let c := cand.take n
  let sb : Nat := b.foldl (· + ·) 0
  let sc : Nat := c.foldl (· + ·) 0
  if n < 2 || sb == 0 then linearPairedDiffs b c ratio
  else
    let muZ : Rat := ((sc : Rat) - ratio * (sb : Rat)) / (n : Rat)
    let rHat : Rat := mkRat sc sb
    let scale : Rat := mkRat (n - 1) n
    let floorDen : Rat := mkRat 1 20
    let us : List Rat := (b.zip c).map fun (bi, ci) =>
      let ei : Rat := (ci : Rat) - rHat * (bi : Rat)
      let den : Rat := max floorDen (1 - mkRat bi sb)
      (ei * scale) / den
    let muU := meanRat us
    us.map fun u => muZ + (u - muU)

/-- Scale-invariant paired residuals `Eᵢ = sum(base) · candᵢ - sum(cand) · baseᵢ` (exact integer
    multiple `sum(base) · (candᵢ - r̂ · baseᵢ)` when `sum(base) > 0`, keeping `den = 1` with zero
    per-element GCD overhead while yielding identical `marriottPopeRho`). Cancels arbitrary
    multiplicative common-mode drift (`candᵢ = r · baseᵢ`) identically so thermal ramps never
    trigger differential-drift vetoes while true ratio drift still triggers. -/
def pairedResiduals (base cand : List Nat) : List Rat :=
  let n := min base.length cand.length
  let b := base.take n; let c := cand.take n
  let sb : Nat := b.foldl (· + ·) 0
  let sc : Nat := c.foldl (· + ·) 0
  if sb == 0 then c.map fun (ci : Nat) => (ci : Rat)
  else (b.zip c).map fun (bi, ci) => (((sb : Int) * (ci : Int) - (sc : Int) * (bi : Int)) : Rat)

end

/-- Convert an arbitrary-precision `Rat` to `Float` without intermediate `DBL_MAX` overflow on
    large numerators/denominators (shifts into ~57-bit mantissas and rescales via `scaleB`). -/
public def ratToFloat (r : Rat) : Float :=
  if r.num == 0 then 0.0
  else
    let a := r.num.natAbs
    let d := r.den
    let sa := if a.log2 > 56 then a.log2 - 56 else 0
    let sd := if d.log2 > 56 then d.log2 - 56 else 0
    let q := Float.ofNat (a >>> sa) / Float.ofNat (d >>> sd)
    let mag := if sa == sd then q else Float.scaleB q ((sa : Int) - (sd : Int))
    if r.num < 0 then -mag else mag

def piFloat : Float := 3.14159265358979323846
def twoPiFloat : Float := 2.0 * piFloat
def lanczosCoeffs : Array Float := #[
  0.99999999999980993, 676.5203681218851, -1259.1392167224028,
  771.32342877765313, -176.61502916214059, 12.507343278686905,
  -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7
]
def betacfTiny : Float := 1.0e-30
def betacfEps : Float := 3.0e-13
def tCritMinAlpha : Float := 1.0e-12
def tCritSafetyMul : Float := 1.0 + 1.0e-9
def tCritSqCap : Float := 1.0e12
def tCritSqScale : Float := 1000000.0

partial def logGamma (x : Float) : Float := Id.run do
  if x < 0.5 then
    return Float.log piFloat - Float.log (Float.sin (piFloat * x)) - logGamma (1.0 - x)
  let z := x - 1.0
  let mut acc := lanczosCoeffs[0]!
  for i in 1...<lanczosCoeffs.size do acc := acc + lanczosCoeffs[i]! / (z + Float.ofNat i)
  let t := z + 7.5
  return 0.5 * Float.log twoPiFloat + (z + 0.5) * Float.log t - t + Float.log acc

def betacf (a b x : Float) : Float := Id.run do
  let qab := a + b; let qap := a + 1.0; let qam := a - 1.0
  let mut c := 1.0
  let mut d := 1.0 - qab * x / qap
  if Float.abs d < betacfTiny then d := betacfTiny
  d := 1.0 / d
  let mut h := d
  for m in 1...<251 do
    let mf := Float.ofNat m; let m2 := 2.0 * mf
    let aa1 := mf * (b - mf) * x / ((qam + m2) * (a + m2))
    d := 1.0 + aa1 * d; if Float.abs d < betacfTiny then d := betacfTiny
    c := 1.0 + aa1 / c; if Float.abs c < betacfTiny then c := betacfTiny
    d := 1.0 / d; h := h * d * c
    let aa2 := -(a + mf) * (qab + mf) * x / ((a + m2) * (qap + m2))
    d := 1.0 + aa2 * d; if Float.abs d < betacfTiny then d := betacfTiny
    c := 1.0 + aa2 / c; if Float.abs c < betacfTiny then c := betacfTiny
    d := 1.0 / d
    let del := d * c; h := h * del
    if Float.abs (del - 1.0) < betacfEps then break
  return h

public def regIncBeta (a b x : Float) : Float :=
  if x <= 0.0 then 0.0
  else if x >= 1.0 then 1.0
  else
    let bt := Float.exp (logGamma (a + b) - logGamma a - logGamma b +
                         a * Float.log x + b * Float.log (1.0 - x))
    if x < (a + 1.0) / (a + b + 2.0) then bt * betacf a b x / a
    else 1.0 - bt * betacf b a (1.0 - x) / b

public def studentTUpperPVal (tObs : Float) (df : Nat) : Float :=
  let v := Float.ofNat (max 1 df)
  let x := v / (v + tObs * tObs)
  let halfTwoTail := 0.5 * regIncBeta (v / 2.0) 0.5 x
  if tObs >= 0.0 then halfTwoTail else 1.0 - halfTwoTail

/-- Exact conservative upper-tail Student-t quantile `t_{1 - alpha, df}` via bisection. -/
public def tCritFloat (alpha : Float) (df : Nat) : Float := Id.run do
  let dfUse := max 1 df
  if alpha >= 0.5 then return 0.0
  let a := if alpha <= tCritMinAlpha then tCritMinAlpha else alpha
  let mut lo := 0.0
  let mut hi := 1.0
  for _ in 0...<60 do
    if studentTUpperPVal hi dfUse <= a then break
    lo := hi; hi := hi * 2.0
  for _ in 0...<64 do
    let mid := 0.5 * (lo + hi)
    if mid == lo || mid == hi then break
    if studentTUpperPVal mid dfUse > a then lo := mid else hi := mid
  return hi * tCritSafetyMul

public def tCritSqRat (alpha : Rat) (df : Nat) : Rat :=
  let tc := tCritFloat (ratToFloat alpha) df
  let sq := min tCritSqCap (tc * tc)
  mkRat (sq * tCritSqScale + 1.0).toUInt64.toNat 1000000

@[expose] public section

/-- Conservative monotone skewness-adjusted mean for lower-tail test (`H₁: E[X] < 0`) computed
    from precomputed moments `(n, mu, g0, mu3)`. Combines Johnson (1978) with Hall's (1992)
    exact-`Rat` monotone cubic transformation using the unbiased Fisher–Pearson 3rd central moment
    `mu3Unb = mu3 · n² / ((n - 1)(n - 2))`, taking `max jEff hEff` so `eff ≥ jEff ≥ mu` always
    holds while cutting strongly right-skewed null anti-conservatism ~3–4×. -/
def johnsonLowerMeanFromStats (n : Nat) (mu g0 mu3 tCritSq seSq : Rat) : Rat :=
  if n < 3 || g0 <= 0 || mu3 <= 0 || tCritSq < 0 || seSq < 0 then mu
  else
    let mu3Unb : Rat := (mu3 * ((n * n : Nat) : Rat)) / (((n - 1) * (n - 2) : Nat) : Rat)
    let g0Sq : Rat := g0 * g0
    let jEff : Rat :=
      mu + mu3Unb / (6 * g0 * (n : Rat)) + (mu3Unb * (tCritSq * seSq)) / (3 * g0Sq)
    let hEff : Rat :=
      mu + (mu3Unb * mu * mu) / (2 * g0Sq) +
           (mu3Unb * mu3Unb * mu * mu * mu) / (12 * g0Sq * g0Sq) +
           (mu3Unb * seSq) / (4 * g0Sq)
    max jEff hEff

/-- Conservative monotone skewness-adjusted mean for lower-tail test (`H₁: E[X] < 0`). -/
def johnsonLowerMean (xs : List Rat) (tCritSq seSq : Rat) : Rat :=
  johnsonLowerMeanFromStats xs.length (meanRat xs) (sampleVarRat xs) (thirdCentralMomentRat xs) tCritSq seSq

def rejectLowerTailWithRho (xs : List Rat) (rho tCritSq : Rat) : Bool :=
  if xs.length < 2 then false
  else
    let mu := meanRat xs; let seSq := seEffSqWithRho xs rho
    if seSq == 0 then mu < 0
    else
      let eff := johnsonLowerMean xs tCritSq seSq
      mu < 0 && eff < 0 && (eff * eff >= tCritSq * seSq)

def rejectLowerTailExact (xs : List Rat) (tCritSq : Rat) : Bool :=
  rejectLowerTailWithRho xs (marriottPopeRho xs) tCritSq

def guardedRejectLowerWithRhoDf (xs : List Rat) (rho alpha : Rat) (dfCap? : Option Nat := none) : Bool :=
  if alpha <= 0 || isDriftRho rho then false
  else match dfEffFromRho xs.length rho with
    | none    => false
    | some df =>
      let dfUse := match dfCap? with
        | some cap => max 1 (min df cap)
        | none     => df
      rejectLowerTailWithRho xs rho (tCritSqRat alpha dfUse)

def guardedRejectLowerWithRho (xs : List Rat) (rho alpha : Rat) : Bool :=
  guardedRejectLowerWithRhoDf xs rho alpha none

def guardedRejectLower (xs : List Rat) (alpha : Rat) : Bool :=
  guardedRejectLowerWithRho xs (marriottPopeRho xs) alpha

def guardedRejectUpperWithRhoDf (xs : List Rat) (rho alpha : Rat) (dfCap? : Option Nat := none) : Bool :=
  guardedRejectLowerWithRhoDf (xs.map (- ·)) rho alpha dfCap?

/-- Upper-tail test (`H₁: E[X] > 0`) via exact negation into `guardedRejectLowerWithRho`,
    inheriting all lower-tail skewness, drift, and effective-df guarantees. -/
def guardedRejectUpperWithRho (xs : List Rat) (rho alpha : Rat) : Bool :=
  guardedRejectLowerWithRho (xs.map (- ·)) rho alpha

/-- Upper-tail test (`H₁: E[X] > 0`) via exact negation into `guardedRejectLower`,
    inheriting all lower-tail skewness, drift, and effective-df guarantees. -/
def guardedRejectUpper (xs : List Rat) (alpha : Rat) : Bool :=
  guardedRejectLower (xs.map (- ·)) alpha

/-- Round an exact `Rat` to the nearest integer (half away from zero). -/
def roundRat (r : Rat) : Int :=
  if r >= 0 then (r + mkRat 1 2).floor
  else -((-r + mkRat 1 2).floor)

/-- Relative change `(cand - base) / base` in basis points (`1 bps = 0.01%`), rounded to nearest:
    negative means reduction (faster / less memory), positive means increase (slower / more memory). -/
def relDeltaBps (base cand : Nat) : Int :=
  if base == 0 then 0
  else roundRat ((mkRat cand base - 1) * 10000)

/-- Exact ceiling of `(cand - base) / base` in basis points (`0` when `base == 0`).
    Preserves exact rational threshold comparisons without 0.5 bps rounding slack:
    `relDeltaCeilBps b c ≤ k ↔ (c/b - 1) * 10000 ≤ k` and
    `relDeltaCeilBps b c > k ↔ (c/b - 1) * 10000 > k` for all `b > 0`. -/
def relDeltaCeilBps (base cand : Nat) : Int :=
  if base == 0 then 0
  else ((mkRat cand base - 1) * 10000).ceil

end

/-- Speedup ratio `base / cand` (`> 1.0` = faster, `< 1.0` = slower), returning `0.0` when either
    measurement is zero so formatters display `"n/a"` rather than fabricating `1.00x`. -/
public def speedupRatio (base cand : Nat) : Float :=
  if base > 0 && cand > 0 then Float.ofNat base / Float.ofNat cand else 0.0

@[expose] public section

structure CompareDecision where
  verdict        : Verdict
  blocksUsed     : Nat
  looksEvaluated : Nat
  deltaBps       : Int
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

end

/-- Nominal fixed-sample AR(1)-adjusted two-sided 95% Student-t confidence interval
    `(lowBps, highBps)` for relative time delta `sum(cand) / sum(base) - 1` (negative = faster,
    positive = slower) using paired linear residuals at `r̂` (not sequentially, Bonferroni, or
    skewness-adjusted, so boundary verdicts at one-sided `α = 0.05 / batchK` may differ slightly
    from the nominal 95% endpoints).
    Endpoints are rounded strictly outward (`lo ≤ exact - half`, `hi ≥ exact + half`).
    Returns `none` when `base` sums to 0, drift is detected, or `dfEffOpt` is unavailable. -/
public def deltaCi95Bps (base cand : List Nat) : Option (Int × Int) :=
  let n := min base.length cand.length
  if n < 4 then none
  else
    let b := base.take n; let c := cand.take n
    let sb : Nat := b.foldl (· + ·) 0
    let sc : Nat := c.foldl (· + ·) 0
    if sb == 0 then none
    else
      let ratio : Rat := mkRat sc sb
      let deltaRat : Rat := (ratio - 1) * 10000
      let deltaFloor : Int := deltaRat.floor
      let resid := pairedResiduals b c
      let rho := marriottPopeRho resid
      if isDriftRho rho then none
      else match dfEffFromRho n rho with
      | none => none
      | some df =>
        let sbRat : Rat := (sb : Rat)
        let seSq := seEffSqWithRho resid rho / (sbRat * sbRat)
        if seSq <= 0 then
          let hi : Int := if deltaRat > (deltaFloor : Rat) then deltaFloor + 1 else deltaFloor
          some (deltaFloor, hi)
        else
          let meanB := ratToFloat (mkRat sb n)
          let seVal := Float.sqrt (ratToFloat seSq)
          if meanB <= 0.0 || meanB.isNaN || meanB.isInf || seVal.isNaN || seVal.isInf then none
          else
            let seRatio := seVal / meanB
            let tc := tCritFloat 0.025 df
            let half := tc * seRatio * 10000.0
            let frac := ratToFloat (deltaRat - (deltaFloor : Rat))
            if half.isNaN || half.isInf || half < 0.0 || half > 1.0e12 || frac.isNaN || frac.isInf then none
            else
              let lo : Int :=
                deltaFloor - (if half <= frac then 0 else ((Float.ceil (half - frac)).toUInt64.toNat : Int))
              let hi : Int := deltaFloor + ((Float.ceil (frac + half)).toUInt64.toNat : Int)
              some (lo, hi)

@[expose] public section

structure LookEval where
  blocksUsed   : Nat
  deltaBps     : Int
  deltaCeilBps : Int := 0
  rhoCorr      : Rat
  dfEff        : Option Nat
  driftBlocked : Bool
  speedCert    : Bool
  regCert      : Bool
  equivCert    : Bool
  deriving Repr, Inhabited

end

public def evalLook (base cand : List Nat) (plan : LookPlan) (ropeBps regBps : Nat) : LookEval :=
  let n := min base.length cand.length
  let b := base.take n; let c := cand.take n
  let sb : Nat := b.foldl (· + ·) 0
  let sc : Nat := c.foldl (· + ·) 0
  let deltaBps : Int := relDeltaBps sb sc
  let deltaCeilBps : Int := relDeltaCeilBps sb sc
  let resid := pairedResiduals b c
  let rho := marriottPopeRho resid
  let dfEff := dfEffFromRho n rho
  let driftBlocked := isDriftRho rho
  let dfCap := some (dfBaseWeights b)
  let zSpeed := ratioJackknifeDiffs b c (1 - mkRat ropeBps 10000)
  let zReg   := ratioJackknifeDiffs b c (1 + mkRat regBps 10000)
  let zEqHi  := ratioJackknifeDiffs b c (1 + mkRat ropeBps 10000)
  let speedOk := match plan.alphaWin? with
    | some aWin => guardedRejectLowerWithRhoDf zSpeed rho aWin dfCap
    | none      => false
  let regOk   := guardedRejectUpperWithRhoDf zReg rho plan.alphaReg dfCap
  let eqOk    := match plan.alphaWin? with
    | some aEq => guardedRejectUpperWithRhoDf zSpeed rho aEq dfCap && guardedRejectLowerWithRhoDf zEqHi rho aEq dfCap
    | none     => false
  { blocksUsed := n, deltaBps, deltaCeilBps, rhoCorr := rho,
    dfEff, driftBlocked, speedCert := speedOk, regCert := regOk, equivCert := eqOk }

@[expose] public section

def earlyStopVerdict (ev : LookEval) (minWin layoutFloorBps : Nat) : Option Verdict :=
  if ev.regCert then some .regression
  else if ev.blocksUsed >= minWin && ev.speedCert && ev.deltaCeilBps <= -(layoutFloorBps : Int) then
    some .dominantWin
  else if ev.blocksUsed >= minWin && !ev.speedCert && ev.equivCert then some .equivalent
  else none

def finalizeDecision (ev : LookEval) (looksEvaluated minWin : Nat)
    (layoutFloorBps : Nat := 0) : CompareDecision :=
  let v :=
    if ev.regCert then .regression
    else if ev.blocksUsed >= minWin && ev.speedCert then
      if ev.deltaCeilBps <= -(layoutFloorBps : Int) then .dominantWin else .provisionalWin
    else if ev.blocksUsed >= minWin && ev.equivCert then .equivalent
    else if ev.driftBlocked then .inconclusive "differential_drift"
    else if ev.dfEff.isNone then .inconclusive "insufficient_df_eff"
    else .inconclusive "underpowered"
  { verdict := v, blocksUsed := ev.blocksUsed, looksEvaluated,
    deltaBps := ev.deltaBps, rhoCorr := ev.rhoCorr,
    dfEff := ev.dfEff, driftBlocked := ev.driftBlocked }

end

/-- Evaluate paired `(base, cand)` timings using exact-`Rat` sequential linear differences. -/
public def compareSamples
    (base cand : List Nat)
    (ropeBps : Nat := 100)
    (regBps : Nat := 200)
    (layoutFloorBps : Nat := 0)
    (minWinBlocks : Nat := 32)
    (alpha : Rat := mkRat 1 20) : CompareDecision := Id.run do
  let nTotal := min base.length cand.length
  if nTotal < 4 then
    return { verdict := .inconclusive "insufficient_samples", blocksUsed := nTotal,
             looksEvaluated := 0, deltaBps := 0, rhoCorr := 0, dfEff := none, driftBlocked := false }
  let plans := buildLookPlan nTotal minWinBlocks alpha
  let mut evaluated : Nat := 0
  let mut lastEv : LookEval := default
  for plan in plans do
    let ev := evalLook (base.take plan.u) (cand.take plan.u) plan ropeBps regBps
    evaluated := evaluated + 1
    lastEv := ev
    if let some v := earlyStopVerdict ev minWinBlocks layoutFloorBps then
      return { verdict := v, blocksUsed := ev.blocksUsed, looksEvaluated := evaluated,
               deltaBps := ev.deltaBps, rhoCorr := ev.rhoCorr,
               dfEff := ev.dfEff, driftBlocked := ev.driftBlocked }
  return finalizeDecision lastEv evaluated minWinBlocks layoutFloorBps

@[expose] public section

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

/-- Apply peak-RSS memory-regression gate (`maxMemRegBps` with optional `memFloorBytes` floor).
    Preserves higher-priority failures (`.parityMismatch`, `.verifyFailed`, `.regression`), while
    promoting wins, equivalence, and `.inconclusive _` (e.g. noisy/drifted wall time) to
    `.memRegression` whenever BOTH `relDeltaCeilBps medBMem medCMem > maxMemRegBps` AND
    `medCMem > medBMem + memFloorBytes`
    (matching `REGRESSION > MEMORY_REGRESSION > INCONCLUSIVE`). When `memFloorBytes = 0`,
    `relDeltaCeilBps medBMem medCMem > maxMemRegBps` already implies `medCMem > medBMem`. -/
def applyMemoryGate (v : Verdict) (medBMem medCMem maxMemRegBps : Nat)
    (memFloorBytes : Nat := 0) : Verdict :=
  match v with
  | .parityMismatch | .verifyFailed _ | .regression | .memRegression _ => v
  | .dominantWin | .provisionalWin | .equivalent | .inconclusive _ =>
    if relDeltaCeilBps medBMem medCMem > (maxMemRegBps : Int) &&
       medCMem > medBMem + memFloorBytes then
      .memRegression (relDeltaBps medBMem medCMem)
    else v

/-- Asymmetric Apple Silicon P-core cycle share skew threshold in basis points (`300` = 3%,
    corresponding to ~3.2% wall-time bias on heterogeneous Apple Silicon). -/
def eCoreSkewThresholdBps : Nat := 300

/-- True when Apple Silicon P-core cycle shares exhibit persistent asymmetric scheduling between
    baseline and candidate (`|basePCore - candPCore| ≥ eCoreSkewThresholdBps` = 3%). Symmetric
    Low Power Mode (`0%` vs `0%`) has `|diff| = 0` and is not flagged as asymmetric skew. -/
def hasPersistentECoreSkew (basePCore? candPCore? : Option Nat) : Bool :=
  match basePCore?, candPCore? with
  | some bp, some cp =>
    let diff := if bp >= cp then bp - cp else cp - bp
    diff >= eCoreSkewThresholdBps
  | _, _ => false

/-- True when the candidate suffered significantly lower Apple Silicon P-core cycle share than
    baseline (`candPCore + eCoreSkewThresholdBps ≤ basePCore`), which could artificially cause a
    spurious regression. Conversely, if candidate had higher P-core share than baseline and still
    regressed, the regression is strictly genuine and must not be silenced. -/
def hasCandDisadvantagedECoreSkew (basePCore? candPCore? : Option Nat) : Bool :=
  match basePCore?, candPCore? with
  | some bp, some cp => cp + eCoreSkewThresholdBps <= bp
  | _, _             => false

/-- Gate performance verdicts to `INCONCLUSIVE (e_core_skew)` when persistent asymmetric E-core
    scheduling could explain the result:
    - Positive/equivalence verdicts (`DOMINANT_WIN`, `PROVISIONAL_WIN`, `EQUIVALENT`) are gated
      on any symmetric asymmetry (`|basePCore - candPCore| ≥ eCoreSkewThresholdBps`);
    - `REGRESSION` is gated ONLY when the candidate was disadvantaged on P-core share
      (`candPCore + eCoreSkewThresholdBps ≤ basePCore`), never silencing a genuine regression
      where the candidate had equal or higher P-core share than baseline;
    - Correctness, memory, and existing `INCONCLUSIVE` verdicts are always preserved unchanged. -/
def applyECoreGate (v : Verdict) (basePCore? candPCore? : Option Nat) : Verdict :=
  match v with
  | .dominantWin | .provisionalWin | .equivalent =>
    if hasPersistentECoreSkew basePCore? candPCore? then .inconclusive "e_core_skew" else v
  | .regression =>
    if hasCandDisadvantagedECoreSkew basePCore? candPCore? then .inconclusive "e_core_skew" else v
  | other => other

/-- Primary comparison metric for non-suite A/B certification. -/
inductive CompareMetric where
  | wall
  | instructions
  | cycles
  | user
  | minorFaults
  deriving Repr, BEq, DecidableEq, Inhabited

def CompareMetric.asStr : CompareMetric → String
  | .wall         => "wall"
  | .instructions => "instructions"
  | .cycles       => "cycles"
  | .user         => "user"
  | .minorFaults  => "minor-faults"

def CompareMetric.displayName : CompareMetric → String
  | .wall         => "Time"
  | .instructions => "Instructions"
  | .cycles       => "Cycles"
  | .user         => "User CPU"
  | .minorFaults  => "Minor faults"

def CompareMetric.parseNormalized? : String → Option CompareMetric
  | "wall" | "time"                              => some .wall
  | "instructions" | "inst"                      => some .instructions
  | "cycles" | "cyc"                             => some .cycles
  | "user" | "user-cpu" | "user_cpu"             => some .user
  | "minor-faults" | "minor_faults" | "reclaims" => some .minorFaults
  | _                                            => none

def CompareMetric.parse? (s : String) : Option CompareMetric :=
  CompareMetric.parseNormalized? s.trimAscii.copy.toLower

/-- True for duration metrics formatted in ns/us/ms/s (`wall`, `user`), false for counts. -/
def CompareMetric.isDuration : CompareMetric → Bool
  | .wall | .user => true
  | _             => false

/-- True when the metric is sensitive to Apple Silicon P-core vs E-core scheduling
    (`wall`, `cycles`, `user`), and false for ISA- and OS-count-invariant metrics
    (`instructions`, `minorFaults`). -/
def CompareMetric.isECoreSensitive : CompareMetric → Bool
  | .wall | .cycles | .user      => true
  | .instructions | .minorFaults => false

/-- Metric-aware E-core gate: applies `applyECoreGate` for core-type-sensitive metrics
    (`wall`, `cycles`, `user`) and leaves ISA/OS-count-invariant metrics (`instructions`,
    `minorFaults`) unchanged. -/
def applyECoreGateForMetric (m : CompareMetric) (v : Verdict)
    (basePCore? candPCore? : Option Nat) : Verdict :=
  if m.isECoreSensitive then applyECoreGate v basePCore? candPCore? else v

/-- Minimum peak involuntary context switches (`ru_nivcsw`) required before flagging asymmetric
    OS scheduler preemption between baseline and candidate. -/
def involCtxSkewMinPeak : Nat := 50

/-- Ratio factor (`3x`) between higher and lower involuntary context switch counts required to
    flag asymmetric scheduler preemption. -/
def involCtxSkewRatio : Nat := 3

/-- True when baseline and candidate experienced strongly asymmetric involuntary context switches
    (`max ≥ 50` and `max ≥ 3 · min`), indicating OS scheduler preemption skew that may bias
    wall-time measurements. -/
def hasAsymmetricInvolCtxSwitches (baseInvol? candInvol? : Option Nat) : Bool :=
  match baseInvol?, candInvol? with
  | some b, some c =>
    let hi := max b c
    let lo := min b c
    hi >= involCtxSkewMinPeak && hi >= involCtxSkewRatio * lo
  | _, _ => false

/-- Minimum user CPU duration (50 ms) before checking whether task-scoped hardware cycle counters
    fall implausibly below total user CPU time (indicating forked child work was excluded). -/
def missingChildPmuMinUserNs : Nat := 50000000

/-- True when total user CPU time (including reaped children) is ≥ 50 ms and positive hardware
    `cycles` imply an implausible effective frequency `< 0.5 GHz` (`cycles * 2 < userNs`),
    indicating task-scoped PMU counters (such as macOS `proc_pid_rusage`) omitted forked child
    processes' work. -/
def hasMissingChildPmuCounters (userNs : Nat) (cycles? : Option Nat) : Bool :=
  match cycles? with
  | some c => userNs >= missingChildPmuMinUserNs && c > 0 && c * 2 < userNs
  | none   => false

/-- Effective `(uMax, minWin)` block budget for a comparison cell, honoring explicit user overrides
    (`--blocks`, `--min-win-blocks`, or per-benchmark `blocks`) while preserving statistical safety
    defaults for JIT runtimes (e.g. PyPy):
    - Non-JIT (`!isJit`): enforces `uMax' = max 4 (max uMax minWin)` and preserves `minWin`.
    - JIT with no explicit overrides: raises `minWin' = max 32 minWin` and `uMax' = max 4 (max uMax minWin')`.
    - JIT with explicit `minWin`: enforces `uMax' = max 4 (max uMax minWin)` and honors `minWin`.
    - JIT with explicit `uMax` only: enforces `uMax' = max 4 (max uMax minWin)` and clamps the
      JIT `minWin` floor to `min uMax' (max 32 minWin)` so explicit `--blocks` is never silently
      inflated while premature wins remain guarded up to `min uMax' 32`. -/
def effectiveBlockParamsWithOverrides (uMax minWin : Nat) (isJit : Bool)
    (uMaxExplicit minWinExplicit : Bool) : Nat × Nat :=
  if !isJit then
    let uMax' := max 4 (max uMax minWin)
    (uMax', minWin)
  else if !uMaxExplicit && !minWinExplicit then
    let minWin' := max 32 minWin
    let uMax' := max 4 (max uMax minWin')
    (uMax', minWin')
  else if minWinExplicit then
    let uMax' := max 4 (max uMax minWin)
    (uMax', minWin)
  else
    let uMax' := max 4 (max uMax minWin)
    let minWin' := min uMax' (max 32 minWin)
    (uMax', minWin')

/-- Effective `(uMax, minWin)` block budget for a comparison cell: enforces `uMax ≥ max 4 minWin`
    and raises `minWin` (and `uMax`) to at least `32` for JIT runtimes (e.g. PyPy). -/
def effectiveBlockParams (uMax minWin : Nat) (isJit : Bool) : Nat × Nat :=
  effectiveBlockParamsWithOverrides uMax minWin isJit false false

/-! ### Exact-`Rat` Holm–Bonferroni Step-Down & Multi-Case Suite Statistics -/

/-- One Holm–Bonferroni step-down pass over `n` hypotheses: unrejected hypotheses are tested at
    `alpha / (n - countTrue rej)`. -/
def holmStepOnce (n : Nat) (alpha : Rat) (rejectAt : Nat → Rat → Bool) (rej : List Bool) : List Bool :=
  let k := rej.count true
  let rem := n - k
  if rem == 0 then rej
  else
    let thr := alpha / (rem : Rat)
    (List.range n).map fun i => rej.getD i false || rejectAt i thr

/-- Exact iterative fixed-point Holm–Bonferroni step-down over `n` hypotheses.
    For any monotone test family `rejectAt` (`a1 ≤ a2 → rejectAt i a1 → rejectAt i a2`),
    this converges in at most `n` rounds to the exact sorted-p-value Holm–Bonferroni rejection
    set while calling exact-`Rat` guarded tests directly (no Float p-value inversion). -/
def holmStepDown (n : Nat) (alpha : Rat) (rejectAt : Nat → Rat → Bool) : List Bool :=
  let rec go (fuel : Nat) (rej : List Bool) : List Bool :=
    match fuel with
    | 0 => rej
    | f + 1 =>
      let next := holmStepOnce n alpha rejectAt rej
      if next == rej then rej else go f next
  go n (List.replicate n false)

end

/-- Compute fixed positive integer case weights from baseline warmup timings so every active
    case contributes approximately equally (`~wMax * 1024`) to the suite aggregate while keeping
    all per-block sums as plain `Nat`s (exact linearity, zero Jensen bias, and `O(1)` `Rat`
    denominators independent of suite size). -/
public def suiteCaseWeights (warmupBaseNs : Array Nat) : Array Nat := Id.run do
  let wMax := warmupBaseNs.foldl (fun acc w => max acc w) 1
  let scale := wMax * 1024
  return warmupBaseNs.map fun w => max 1 (scale / max 1 w)

/-- Linearly combine per-case timings `(baseCaseNs, candCaseNs)` into a single exact `Nat` pair
    using fixed positive weights derived from warmup (`suiteCaseWeights`). -/
public def normalizeSuiteBlock (baseCaseNs candCaseNs weights : Array Nat) : Nat × Nat := Id.run do
  let m := min baseCaseNs.size (min candCaseNs.size weights.size)
  let mut bSum : Nat := 0
  let mut cSum : Nat := 0
  for i in 0...<m do
    let w := weights[i]!
    bSum := bSum + w * baseCaseNs[i]!
    cSum := cSum + w * candCaseNs[i]!
  return (bSum, cSum)

@[expose] public section

def assignFinalWinAlpha (finalAlpha? : Option Rat) : List LookPlan → List LookPlan
  | []      => []
  | [p]     => [{ p with alphaWin? := finalAlpha? }]
  | p :: ps => { p with alphaWin? := none } :: assignFinalWinAlpha finalAlpha? ps

/-- Paired sequential look schedules `(aggPlans, casePlans)` for a multi-case suite (`m ≥ 2`):
    splits `alpha` evenly into `alpha / 2` for the equal-weighted aggregate test and `alpha / 2`
    for the per-case Holm–Bonferroni family. Because per-case wins are only used at the final
    look (`finalizeSuiteDecision`), `casePlans` concentrates 100% of its per-case win budget
    `(alpha / 2) / batchK` on the final look (when `uMax ≥ minWin`) instead of wasting α on
    intermediate looks, while retaining sequential regression spending at every look. -/
def buildSuiteLookPlan (uMax minWin : Nat) (alpha : Rat := mkRat 1 20)
    (batchK : PosNat := PosNat.one) : List LookPlan × List LookPlan :=
  let half := alpha / 2
  let aggPlans := buildLookPlan uMax minWin half batchK
  let finalCaseWin? := if uMax >= minWin then some (half / (batchK.val : Rat)) else none
  let casePlans := assignFinalWinAlpha finalCaseWin? aggPlans
  (aggPlans, casePlans)

structure SuiteCaseEval where
  deltaBps       : Int
  deltaCeilBps   : Int := 0
  rhoCorr        : Rat
  dfEff          : Option Nat
  driftBlocked   : Bool
  slowUntestable : Bool := false
  winCert        : Bool
  regCert        : Bool
  regWarn        : Bool := false
  deriving Repr, Inhabited

end

structure CaseTailCache where
  len          : Nat
  mu           : Rat
  g0           : Rat
  mu3          : Rat
  seSq         : Rat
  dfEff        : Option Nat
  driftBlocked : Bool

def mkCaseTailCacheWithRho (xs : List Rat) (rho : Rat) (dfEff : Option Nat)
    (driftBlocked : Bool) : CaseTailCache :=
  { len := xs.length
    mu := meanRat xs
    g0 := sampleVarRat xs
    mu3 := thirdCentralMomentRat xs
    seSq := seEffSqWithRho xs rho
    dfEff
    driftBlocked }

def rejectLowerCached (c : CaseTailCache) (alpha : Rat) : Bool :=
  if alpha <= 0 || c.driftBlocked || c.len < 2 || c.mu >= 0 then false
  else match c.dfEff with
    | none => false
    | some df =>
      if c.seSq == 0 then true
      else
        let tCritSq := tCritSqRat alpha df
        let eff := johnsonLowerMeanFromStats c.len c.mu c.g0 c.mu3 tCritSq c.seSq
        eff < 0 && (eff * eff >= tCritSq * c.seSq)

/-- Flag an untestable (drifted or low-`dfEff`) case as `slowUntestable` when `zRegNeg` shows a
    slowdown beyond `+regBps` exceeding 2 uninflated standard errors (`mu < 0` and
    `mu² ≥ 4 · rawSeSq`, or `rawSeSq == 0`). Using uninflated `rawSeSq = s² / n` prevents
    step/cliff/ramp regressions (which inflate `rho` to the `3/4` clamp) from masking themselves
    behind a 7× inflated `seEffSq`, while keeping white-noise false positives negligible. -/
@[expose] public def isSlowUntestable (zRegNeg : List Rat) (untestable : Bool) : Bool :=
  if !untestable then false
  else
    let n := zRegNeg.length
    if n == 0 then false
    else
      let mu := meanRat zRegNeg
      if n == 1 then mu < 0
      else
        let rawSeSq := sampleVarRat zRegNeg / (n : Rat)
        mu < 0 && (rawSeSq == 0 || mu * mu >= 4 * rawSeSq)

/-- Evaluate all active cases in a multi-case suite at one sequential look using exact-`Rat`
    Holm–Bonferroni step-down separately for regressions (`plan.alphaReg`) and wins (`plan.alphaWin?`),
    with lag-1 autocorrelation (`rhoCorr`), `dfEff`, and `driftBlocked` computed once per case on
    scale-invariant residuals `Eᵢ = sum(base) · candᵢ - sum(cand) · baseᵢ`. Also computes:
    - `slowUntestable`: `isSlowUntestable zRegNeg (drift || dfEff.isNone)`;
    - `regWarn`: skewness-guarded Bonferroni Tier-2 per-case regression screen (observed slowdown
      strictly beyond `+regBps` AND `H₀: ratio ≤ 1 + min(ropeBps, regBps)/10000` rejected via
      `rejectLowerCached` at `0.05 / m`), controlling familywise false-`INCONCLUSIVE` rate `≤ 5%`
      across all suite sizes `m`, sample sizes `n`, noise levels, skewed nulls, and harmless
      in-ROPE shifts while catching genuine single-case regressions below the full Holm `REGRESSION`
      (exit 3) threshold. -/
public def evalSuiteCasesHolm (baseCases candCases : Array (List Nat)) (plan : LookPlan)
    (ropeBps regBps : Nat) : Array SuiteCaseEval := Id.run do
  let m := min baseCases.size candCases.size
  let regRatio := 1 + mkRat regBps 10000
  let winRatio := 1 - mkRat ropeBps 10000
  let warnRatio := 1 + mkRat (min ropeBps regBps) 10000
  let slowThr : Int := (regBps : Int)
  let warnAlpha := mkRat 1 20 / (max 1 m : Rat)
  let mut regCaches : Array CaseTailCache := Array.emptyWithCapacity m
  let mut winCaches : Array CaseTailCache := Array.emptyWithCapacity m
  let mut warnFlags : Array Bool := Array.emptyWithCapacity m
  let mut slowUntestFlags : Array Bool := Array.emptyWithCapacity m
  let mut deltas : Array Int := Array.emptyWithCapacity m
  let mut deltaCeils : Array Int := Array.emptyWithCapacity m
  let mut rhos : Array Rat := Array.emptyWithCapacity m
  let mut dfs : Array (Option Nat) := Array.emptyWithCapacity m
  let mut drifts : Array Bool := Array.emptyWithCapacity m
  for i in 0...<m do
    let b := baseCases[i]!; let c := candCases[i]!
    let n := min b.length c.length
    let bt := b.take n; let ct := c.take n
    let sb : Nat := bt.foldl (· + ·) 0
    let sc : Nat := ct.foldl (· + ·) 0
    let dBps := relDeltaBps sb sc
    let dCeil := relDeltaCeilBps sb sc
    deltas := deltas.push dBps
    deltaCeils := deltaCeils.push dCeil
    let resid := pairedResiduals bt ct
    let rho := marriottPopeRho resid
    let dfEff := dfEffFromRho n rho
    let dfUse := dfEff.map fun d => max 1 (min d (dfBaseWeights bt))
    let drift := isDriftRho rho
    rhos := rhos.push rho
    dfs := dfs.push dfEff
    drifts := drifts.push drift
    let zSpeed := ratioJackknifeDiffs bt ct winRatio
    let zRegNeg := (ratioJackknifeDiffs bt ct regRatio).map (- ·)
    let zWarnNeg := (ratioJackknifeDiffs bt ct warnRatio).map (- ·)
    let rc := mkCaseTailCacheWithRho zRegNeg rho dfUse drift
    slowUntestFlags := slowUntestFlags.push (isSlowUntestable zRegNeg (drift || dfEff.isNone))
    winCaches := winCaches.push (mkCaseTailCacheWithRho zSpeed rho dfUse drift)
    regCaches := regCaches.push rc
    let wc := mkCaseTailCacheWithRho zWarnNeg rho dfUse drift
    let warnHit := dCeil > slowThr && rejectLowerCached wc warnAlpha
    warnFlags := warnFlags.push warnHit
  let regRej := holmStepDown m plan.alphaReg fun i a =>
    match regCaches[i]? with | some c => rejectLowerCached c a | none => false
  let winRej := match plan.alphaWin? with
    | some aWin => holmStepDown m aWin fun i a =>
        match winCaches[i]? with | some c => rejectLowerCached c a | none => false
    | none      => List.replicate m false
  let regArr := regRej.toArray
  let winArr := winRej.toArray
  let mut out : Array SuiteCaseEval := Array.emptyWithCapacity m
  for i in 0...<m do
    let regC := regArr.getD i false
    out := out.push {
      deltaBps := deltas[i]!
      deltaCeilBps := deltaCeils[i]!
      rhoCorr := rhos[i]!
      dfEff := dfs[i]!
      driftBlocked := drifts[i]!
      slowUntestable := slowUntestFlags[i]!
      winCert := winArr.getD i false
      regCert := regC
      regWarn := !regC && warnFlags.getD i false
    }
  return out

@[expose] public section

/-- Maximum isolated non-slowing untestable (drifted or low-`dfEff`) cases tolerated in a suite
    of size `m` (`0` for `m < 3`, otherwise `⌊(m + 4) / 7⌋`, i.e. `1` for `m = 3..9`, `2` for
    `m = 10..16`, `~14%` asymptotically), eliminating the `m = 9` cliff while failing closed
    well below systemic contamination (and any single slowing untestable case or drifted aggregate
    always fails closed immediately). -/
def suiteDriftThreshold (m : Nat) : Nat :=
  if m < 3 then 0 else (m + 4) / 7

def caseUntestable (c : SuiteCaseEval) : Bool :=
  c.driftBlocked || c.dfEff.isNone

/-- Fail-closed suite-level testability check combining `driftBlocked` and `dfEff.isNone` so
    disjoint drifted and low-`dfEff` cases are counted together and any untestable case with
    `c.slowUntestable` (`isSlowUntestable`) immediately blocks positive certifications
    (`DOMINANT_WIN`, `PROVISIONAL_WIN`, `EQUIVALENT`). Returns `some "differential_drift"` or
    `some "insufficient_df_eff"` when blocked, or `none`. -/
def suiteUntestableReason? (agg : LookEval) (caseEvals : Array SuiteCaseEval) :
    Option String :=
  let slowDrifted := caseEvals.any fun c => c.driftBlocked && c.slowUntestable
  let slowMissing := caseEvals.any fun c => c.dfEff.isNone && c.slowUntestable
  let untestableCnt := (caseEvals.filter caseUntestable).size
  let systemic := untestableCnt > suiteDriftThreshold caseEvals.size
  let anyCaseDrift := caseEvals.any (·.driftBlocked)
  if agg.driftBlocked || slowDrifted || (systemic && anyCaseDrift) then
    some "differential_drift"
  else if agg.dfEff.isNone || slowMissing || systemic then
    some "insufficient_df_eff"
  else none

def suiteHasDrift (agg : LookEval) (caseEvals : Array SuiteCaseEval) : Bool :=
  suiteUntestableReason? agg caseEvals == some "differential_drift"

/-- Early-stopping rule for multi-case suites (`m ≥ 2`): stop immediately on any certified
    regression (aggregate or per-case Holm), or stop on a clean aggregate dominant win once
    `blocksUsed ≥ minWin` with no suite-level drift/low-`dfEff`, suspected case regression
    (`regWarn`), or raw case slowdown beyond `regBps`. Equivalence and targeted single-case wins
    always run to full `uMax` so subtle per-case regressions retain full detection power. -/
def suiteEarlyStopVerdict (agg : LookEval) (caseEvals : Array SuiteCaseEval)
    (minWin regBps layoutFloorBps : Nat) : Option Verdict :=
  if agg.regCert || caseEvals.any (·.regCert) then some .regression
  else if (suiteUntestableReason? agg caseEvals).isSome then none
  else if caseEvals.any (·.regWarn) then none
  else if agg.blocksUsed >= minWin && agg.speedCert &&
      agg.deltaCeilBps <= -(layoutFloorBps : Int) &&
      caseEvals.all (fun c => c.deltaCeilBps <= (regBps : Int)) then
    some .dominantWin
  else none

/-- Fail-closed final verdict for a multi-case suite combining equal-weighted aggregate evaluation
    and per-case Holm–Bonferroni outcomes. Any certified regression fails closed first; any
    suite-level untestable drift/low-`dfEff` or calibrated Tier-2 suspected case regression
    (`regWarn`) blocks positive certifications (`DOMINANT_WIN`, `PROVISIONAL_WIN`, `EQUIVALENT`),
    remaining 100% consistent with `suiteEarlyStopVerdict`. -/
def finalizeSuiteDecision (agg : LookEval) (caseEvals : Array SuiteCaseEval)
    (looksEvaluated minWin ropeBps layoutFloorBps : Nat) : CompareDecision :=
  let anyReg := agg.regCert || caseEvals.any (·.regCert)
  let untest? := suiteUntestableReason? agg caseEvals
  let anyRegWarn := caseEvals.any (·.regWarn)
  let bestCaseWinDeltaCeil? : Option Int := caseEvals.foldl (fun acc c =>
    if c.winCert then
      match acc with
      | none     => some c.deltaCeilBps
      | some cur => some (min cur c.deltaCeilBps)
    else acc) none
  let v :=
    if anyReg then .regression
    else match untest? with
      | some reason => .inconclusive reason
      | none =>
        if anyRegWarn then .inconclusive "suspected_case_regression"
        else if agg.blocksUsed >= minWin && agg.speedCert then
          if agg.deltaCeilBps <= -(layoutFloorBps : Int) then .dominantWin else .provisionalWin
        else match bestCaseWinDeltaCeil? with
          | some bestDeltaCeil =>
            if agg.blocksUsed >= minWin then
              if agg.deltaCeilBps > (ropeBps : Int) then .inconclusive "mixed_shifts"
              else if bestDeltaCeil <= -(layoutFloorBps : Int) then .dominantWin else .provisionalWin
            else .inconclusive "underpowered"
          | none =>
            if agg.blocksUsed >= minWin && agg.equivCert then .equivalent
            else .inconclusive "underpowered"
  { verdict := v, blocksUsed := agg.blocksUsed, looksEvaluated,
    deltaBps := agg.deltaBps, rhoCorr := agg.rhoCorr,
    dfEff := agg.dfEff, driftBlocked := untest? == some "differential_drift" }

end

public section

structure SuiteGroupSummary where
  group         : String
  count         : Nat
  geoMeanFactor : Float
  minFactor     : Float
  maxFactor     : Float
  deriving Repr, Inhabited

/-- Geometric mean of speedup factors `base / cand` (`> 1.0` = faster, `< 1.0` = slower),
    computed in log-space for numerical stability across large suites. Returns `none` when no
    positive `(base, cand)` pairs exist. -/
def geoMeanFactor (pairs : List (Nat × Nat)) : Option Float := Id.run do
  let mut logSum : Float := 0.0
  let mut cnt : Nat := 0
  let mut firstF : Float := 1.0
  for (b, c) in pairs do
    if b > 0 && c > 0 then
      let f := Float.ofNat b / Float.ofNat c
      if cnt == 0 then firstF := f
      logSum := logSum + Float.log f
      cnt := cnt + 1
  if cnt == 0 then return none
  if cnt == 1 then return some firstF
  return some (Float.exp (logSum / Float.ofNat cnt))

/-- Convert a speedup factor `base / cand` (`> 1.0` = faster, `< 1.0` = slower) to signed
    relative time delta `(cand / base - 1) * 10000 = (1 / f - 1) * 10000` in basis points
    (negative = faster, positive = slower), clamping extreme values safely before integer conversion. -/
def factorToDeltaBps (f : Float) : Int :=
  if f <= 0.0 || f.isNaN || f.isInf then 0
  else
    let bps := (1.0 / f - 1.0) * 10000.0
    if bps.isNaN then 0
    else if bps >= 1.0e12 then 1000000000000
    else if bps >= 0.0 then (Float.floor (bps + 0.5)).toUInt64.toNat
    else -((Float.floor (-bps + 0.5)).toUInt64.toNat : Int)

/-- Compute per-group geometric-mean speedup rollups sorted alphabetically by group name. -/
def computeGroupRollups (items : Array (String × Nat × Nat)) : Array SuiteGroupSummary := Id.run do
  let mut groups : Array (String × Array (Nat × Nat)) := #[]
  for (grp, b, c) in items do
    if b > 0 && c > 0 then
      match groups.findIdx? (·.1 == grp) with
      | some idx =>
        groups := groups.modify idx fun (g, ps) => (g, ps.push (b, c))
      | none =>
        groups := groups.push (grp, #[(b, c)])
  let mut out : Array SuiteGroupSummary := Array.emptyWithCapacity groups.size
  for (grp, ps) in groups do
    if let some gm := geoMeanFactor ps.toList then
      let mut lo := Float.ofNat ps[0]!.1 / Float.ofNat ps[0]!.2
      let mut hi := lo
      for (b, c) in ps do
        let f := Float.ofNat b / Float.ofNat c
        if f < lo then lo := f
        if f > hi then hi := f
      out := out.push { group := grp, count := ps.size, geoMeanFactor := gm, minFactor := lo, maxFactor := hi }
  return out.qsort (·.group < ·.group)

end

end Melpomene.Stats
