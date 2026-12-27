import Lean
import Init.Data.Rat.Lemmas
import Melpomene.Stats
import Melpomene.Profile
import Melpomene.Scaling

namespace Melpomene.Proofs

open Melpomene.Stats Melpomene.Profile Melpomene.Scaling

/-!
# Core Formal Guarantees & Compile-Time Axiom Attestation

Proves exact algebraic, combinatorial, and conservation invariants directly over the
executable `Stats`, `Profile`, and `Scaling` implementations (distributional assumptions
on hardware latencies and empirical Student-t quantile evaluation remain outside the kernel
proof boundary). A compile-time `Lean.collectAxioms` check verifies every attested theorem
uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx`.
-/

/-! ### 1. Exact-`Rat` Kim–DeMets α-Spending, FWER & Statistical Guards -/

private theorem rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  simpa [Rat.mul_zero] using Rat.mul_le_mul_of_nonneg_left hb ha

private theorem rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  simpa [Rat.mul_zero] using Rat.mul_lt_mul_of_pos_left hb ha

private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact rat_mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

private theorem rat_neg_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a := by
  have h1 := Rat.add_le_add_right (c := -a - b).mpr h
  have h2 : a + (-a - b) = -b := by grind
  have h3 : b + (-a - b) = -a := by grind
  rw [h2, h3] at h1; exact h1

private theorem rat_add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr hab) (Rat.add_le_add_left.mpr hcd)

private theorem sumRat_cons (x : Rat) (xs : List Rat) : sumRat (x :: xs) = x + sumRat xs := by
  unfold sumRat
  have aux : ∀ (l : List Rat) (acc : Rat), l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0 := by
    intro l; induction l with
    | nil => intro acc; simp [Rat.add_zero]
    | cons h t ih => intro acc; simp only [List.foldl_cons, Rat.zero_add]; rw [ih (acc + h), ih h, Rat.add_assoc]
  simp only [List.foldl_cons, Rat.zero_add]; exact aux xs x

private theorem mkRat_nat_nonneg (a b : Nat) : (0 : Rat) ≤ mkRat a b := by
  by_cases hb : b = 0
  · subst hb; simp [mkRat]
  · rw [Rat.mkRat_eq_div]
    exact rat_div_nonneg (Rat.natCast_nonneg (a := a)) (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hb))

private theorem mkRat_nat_mono {a b d : Nat} (hd : 0 < d) (hle : a ≤ b) :
    mkRat a d ≤ mkRat b d := by
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div, Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hle)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hd)))

theorem kimDeMetsSpend_nonneg (alpha : Rat) (batchK : PosNat) (uPrev uCurr uMax : Nat)
    (hAlpha : 0 ≤ alpha) (hMono : uPrev ≤ uCurr) :
    0 ≤ kimDeMetsSpend alpha batchK uPrev uCurr uMax := by
  unfold kimDeMetsSpend
  by_cases hU : uMax = 0
  · simp [hU]
  · have hPos : 0 < uMax := Nat.pos_of_ne_zero hU
    simp only [hU, beq_iff_eq, ↓reduceIte]
    have hKPos : (0 : Rat) < (batchK.val : Rat) := Rat.natCast_pos.mpr batchK.pos
    have hFactor : 0 ≤ alpha / (batchK.val : Rat) := rat_div_nonneg hAlpha hKPos
    have ht0 : 0 ≤ mkRat ((min uPrev uMax : Nat) : Int) uMax := mkRat_nat_nonneg _ _
    have ht01 : mkRat ((min uPrev uMax : Nat) : Int) uMax ≤ mkRat ((min uCurr uMax : Nat) : Int) uMax :=
      mkRat_nat_mono hPos (by omega)
    have hCubeLe : ∀ (a b : Rat), 0 ≤ a → a ≤ b → 0 ≤ b * b * b - a * a * a := by
      intro a b ha hab
      have hb := Rat.le_trans ha hab
      have hSq := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hab ha) (Rat.mul_le_mul_of_nonneg_right hab hb)
      have hC := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hab (rat_mul_nonneg ha ha))
                              (Rat.mul_le_mul_of_nonneg_right hSq hb)
      have h := Rat.add_le_add_right (c := -(a * a * a)).mpr hC
      have hL : a * a * a + -(a * a * a) = 0 := by grind
      have hR : b * b * b + -(a * a * a) = b * b * b - a * a * a := by grind
      rw [hL, hR] at h; exact h
    exact rat_mul_nonneg hFactor (hCubeLe _ _ ht0 ht01)

private theorem kimDeMets_go_sum (alpha : Rat) (batchK : PosNat) (uMax : Nat) (hPos : 0 < uMax) :
    ∀ (prev : Nat) (looks : List Nat), looks.getLastD prev = uMax →
      sumRat (kimDeMetsSchedule.go alpha batchK uMax prev looks) =
      (alpha / (batchK.val : Rat)) * (1 - (mkRat ((min prev uMax : Nat) : Int) uMax) ^ 3) := by
  intro prev looks
  induction looks generalizing prev with
  | nil =>
    intro hLast
    simp only [List.getLastD_nil] at hLast
    rw [hLast]
    have hOne : mkRat (uMax : Int) uMax = 1 := by
      rw [Rat.mkRat_eq_div]
      have hNz : (uMax : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hPos)
      rw [Rat.div_def]; grind
    simp [kimDeMetsSchedule.go, sumRat, hOne]; grind
  | cons u us ih =>
    intro hLast
    have hLast' : us.getLastD u = uMax := by
      cases us with
      | nil => simpa [List.getLastD] using hLast
      | cons v vs => simpa [List.getLastD] using hLast
    simp only [kimDeMetsSchedule.go, sumRat_cons]
    rw [ih u hLast']
    unfold kimDeMetsSpend
    have hNe : uMax ≠ 0 := Nat.ne_of_gt hPos
    simp only [hNe, beq_iff_eq, ↓reduceIte]
    have hPow : ∀ (r : Rat), r ^ 3 = r * r * r := by intro r; grind
    rw [hPow, hPow]; grind

theorem kimDeMetsSchedule_sum (alpha : Rat) (batchK : PosNat) (looks : List Nat) (uMax : Nat)
    (hPos : 0 < uMax) (hLast : looks.getLastD 0 = uMax) :
    sumRat (kimDeMetsSchedule alpha batchK looks uMax) = alpha / (batchK.val : Rat) := by
  unfold kimDeMetsSchedule
  rw [kimDeMets_go_sum alpha batchK uMax hPos 0 looks hLast]
  have hZero : mkRat ((min 0 uMax : Nat) : Int) uMax = 0 := by
    rw [Nat.zero_min, Rat.mkRat_eq_div, Rat.div_def]; simp
  rw [hZero]; grind

structure SubAdditiveProb (Event : Type) where
  prob     : Event → Rat
  unionAll : List Event → Event
  nonneg   : ∀ e, 0 ≤ prob e
  unionLe  : ∀ es, prob (unionAll es) ≤ sumRat (es.map prob)

private theorem sumRat_le_of_pointwise {xs ys : List Rat} (hLen : xs.length = ys.length)
    (hPt : ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), xs[i] ≤ ys[i]) :
    sumRat xs ≤ sumRat ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact Rat.le_refl | cons _ _ => simp at hLen
  | cons x xt ih =>
    cases ys with
    | nil => simp at hLen
    | cons y yt =>
      rw [sumRat_cons, sumRat_cons]
      have h0 : x ≤ y := hPt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have hT := ih (Nat.succ.inj hLen) fun i hx hy =>
        hPt (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy)
      exact rat_add_le_add h0 hT

theorem kimDeMets_anytime_fwer_bound {Event : Type} (P : SubAdditiveProb Event)
    (alpha : Rat) (batchK : PosNat) (looks : List Nat) (uMax : Nat)
    (hPos : 0 < uMax) (hLast : looks.getLastD 0 = uMax)
    (rejectEvents : List Event)
    (hLen : rejectEvents.length = (kimDeMetsSchedule alpha batchK looks uMax).length)
    (hCalib : ∀ (i : Nat) (h1 : i < rejectEvents.length)
        (h2 : i < (kimDeMetsSchedule alpha batchK looks uMax).length),
      P.prob rejectEvents[i] ≤ (kimDeMetsSchedule alpha batchK looks uMax)[i]) :
    P.prob (P.unionAll rejectEvents) ≤ alpha / (batchK.val : Rat) := by
  have h1 := P.unionLe rejectEvents
  have h2 : sumRat (rejectEvents.map P.prob) ≤ sumRat (kimDeMetsSchedule alpha batchK looks uMax) := by
    apply sumRat_le_of_pointwise (by simp [hLen])
    intro i hx hy
    have hi : i < rejectEvents.length := by simpa using hx
    simpa [List.getElem_map] using hCalib i hi hy
  rw [kimDeMetsSchedule_sum alpha batchK looks uMax hPos hLast] at h2
  exact Rat.le_trans h1 h2

private theorem sumRat_replicate (n : Nat) (c : Rat) : sumRat (List.replicate n c) = (n : Rat) * c := by
  induction n with
  | zero => simp [sumRat]
  | succ k ih =>
    rw [List.replicate_succ, sumRat_cons, ih]
    have hCast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
      apply Rat.ext <;> simp [Rat.add_def', Rat.num_mkRat, Rat.den_mkRat]
    rw [hCast]; grind

theorem kimDeMets_batch_fwer_bound {Event : Type} (P : SubAdditiveProb Event)
    (alpha : Rat) (batchK : PosNat) (candEvents : List Event)
    (hLen : candEvents.length = batchK.val)
    (hPerCand : ∀ (i : Nat) (h : i < candEvents.length), P.prob candEvents[i] ≤ alpha / (batchK.val : Rat)) :
    P.prob (P.unionAll candEvents) ≤ alpha := by
  have h1 := P.unionLe candEvents
  have h2 : sumRat (candEvents.map P.prob) ≤ sumRat (List.replicate batchK.val (alpha / (batchK.val : Rat))) := by
    apply sumRat_le_of_pointwise (by simp [hLen])
    intro i hx hy
    have hi : i < candEvents.length := by simpa using hx
    simpa [List.getElem_map, List.getElem_replicate] using hPerCand i hi
  rw [sumRat_replicate] at h2
  have hNz : (batchK.val : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr batchK.pos)
  have hEq : (batchK.val : Rat) * (alpha / (batchK.val : Rat)) = alpha := by rw [Rat.div_def]; grind
  rw [hEq] at h2
  exact Rat.le_trans h1 h2

theorem dfEffOpt_ge_three (xs : List Rat) (df : Nat) (h : dfEffOpt xs = some df) : 3 ≤ df := by
  unfold dfEffOpt at h
  by_cases hLt : xs.length < 4
  · simp [hLt] at h
  · simp only [hLt, ↓reduceIte] at h
    by_cases hFl : (((xs.length : Rat) * ((1 - marriottPopeRho xs) / (1 + marriottPopeRho xs))).floor < 4)
    · simp [hFl] at h
    · simp only [hFl, ↓reduceIte, Option.some.injEq] at h; omega

theorem guardedRejectLower_sound (xs : List Rat) (alpha : Rat)
    (h : guardedRejectLower xs alpha = true) :
    0 < alpha ∧ hasDifferentialDrift xs = false ∧ ∃ df, dfEffOpt xs = some df ∧ 3 ≤ df := by
  unfold guardedRejectLower at h
  by_cases hA : alpha ≤ 0
  · simp [hA] at h
  · have hPos : 0 < alpha := Rat.not_le.mp hA
    cases hD : hasDifferentialDrift xs with
    | true => simp [hD] at h
    | false =>
      simp only [hA, decide_false, hD, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
      cases hDf : dfEffOpt xs with
      | none => simp [hDf] at h
      | some df => exact ⟨hPos, rfl, df, rfl, dfEffOpt_ge_three xs df hDf⟩

theorem johnsonLowerMean_ge_meanRat (xs : List Rat) (tCritSq seSq : Rat) :
    meanRat xs ≤ johnsonLowerMean xs tCritSq seSq := by
  unfold johnsonLowerMean; dsimp only; split
  · exact Rat.le_refl
  · rename_i hCond
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Rat.not_le, Rat.not_lt] at hCond
    rcases hCond with ⟨⟨⟨⟨hLen, hG0⟩, hMu3⟩, hTc⟩, hSe⟩
    have hD1 : (0 : Rat) < 6 * sampleVarRat xs * (xs.length : Rat) :=
      rat_mul_pos (rat_mul_pos (by decide) hG0) (Rat.natCast_pos.mpr (by omega))
    have hD2 : (0 : Rat) < 3 * sampleVarRat xs * sampleVarRat xs :=
      rat_mul_pos (rat_mul_pos (by decide) hG0) hG0
    have hT1 : 0 ≤ thirdCentralMomentRat xs / (6 * sampleVarRat xs * (xs.length : Rat)) :=
      rat_div_nonneg (Rat.le_of_lt hMu3) hD1
    have hT2 : 0 ≤ (thirdCentralMomentRat xs * (tCritSq * seSq)) / (3 * sampleVarRat xs * sampleVarRat xs) :=
      rat_div_nonneg (rat_mul_nonneg (Rat.le_of_lt hMu3) (rat_mul_nonneg hTc hSe)) hD2
    have hSum : 0 ≤ thirdCentralMomentRat xs / (6 * sampleVarRat xs * (xs.length : Rat)) +
        (thirdCentralMomentRat xs * (tCritSq * seSq)) / (3 * sampleVarRat xs * sampleVarRat xs) := by
      simpa [Rat.add_zero] using rat_add_le_add hT1 hT2
    have hStep := Rat.add_le_add_left (c := meanRat xs).mpr hSum
    have hEq : meanRat xs + (thirdCentralMomentRat xs / (6 * sampleVarRat xs * (xs.length : Rat)) +
        (thirdCentralMomentRat xs * (tCritSq * seSq)) / (3 * sampleVarRat xs * sampleVarRat xs)) =
        meanRat xs + thirdCentralMomentRat xs / (6 * sampleVarRat xs * (xs.length : Rat)) +
        (thirdCentralMomentRat xs * (tCritSq * seSq)) / (3 * sampleVarRat xs * sampleVarRat xs) := by grind
    rw [Rat.add_zero, hEq] at hStep; exact hStep

theorem rejectLowerTailExact_conservative_vs_studentT (xs : List Rat) (tCritSq : Rat)
    (hNz : seEffSqRat xs ≠ 0) (hRej : rejectLowerTailExact xs tCritSq = true) :
    meanRat xs < 0 ∧ tCritSq * seEffSqRat xs ≤ meanRat xs * meanRat xs := by
  unfold rejectLowerTailExact at hRej; dsimp only at hRej
  split at hRej
  · simp at hRej
  · have hBeq : (seEffSqRat xs == 0) = false := beq_false_of_ne hNz
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hRej
    rcases hRej with ⟨⟨hMuNeg, hEffNeg⟩, hGe⟩
    refine ⟨hMuNeg, ?_⟩
    have hNegLe := rat_neg_le_neg (johnsonLowerMean_ge_meanRat xs tCritSq (seEffSqRat xs))
    have hEffPos : 0 ≤ -(johnsonLowerMean xs tCritSq (seEffSqRat xs)) := by
      simpa using rat_neg_le_neg (Rat.le_of_lt hEffNeg)
    have hMuPos : 0 ≤ -(meanRat xs) := Rat.le_trans hEffPos hNegLe
    have hSq := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hNegLe hEffPos)
                             (Rat.mul_le_mul_of_nonneg_right hNegLe hMuPos)
    have h1 : (-(johnsonLowerMean xs tCritSq (seEffSqRat xs))) * (-(johnsonLowerMean xs tCritSq (seEffSqRat xs))) =
              johnsonLowerMean xs tCritSq (seEffSqRat xs) * johnsonLowerMean xs tCritSq (seEffSqRat xs) := by grind
    have h2 : (-(meanRat xs)) * (-(meanRat xs)) = meanRat xs * meanRat xs := by grind
    rw [h1, h2] at hSq
    exact Rat.le_trans hGe hSq

/-! ### 2. Owned-Code Attribution Conservation, Amdahl Ceilings & McKenney Diffs -/

theorem deepestOwnedAncestor_is_owned (ir : ProfileIR) (idx sid : Nat)
    (h : deepestOwnedAncestor ir idx = some sid) :
    ∃ sym, ir.symbols[sid]? = some sym ∧ sym.isOwned = true := by
  unfold deepestOwnedAncestor at h
  suffices ∀ fuel cur, deepestOwnedAncestor.go ir fuel cur = some sid →
      ∃ sym, ir.symbols[sid]? = some sym ∧ sym.isOwned = true from this (idx + 1) idx h
  intro fuel; induction fuel with
  | zero => intro cur hc; simp [deepestOwnedAncestor.go] at hc
  | succ f ih =>
    intro cur hc; unfold deepestOwnedAncestor.go at hc
    cases hNd : ir.cctNodes[cur]? with
    | none => simp [hNd] at hc
    | some nd =>
      simp only [hNd] at hc
      cases hSym : ir.symbols[nd.symbolId]? with
      | none =>
        simp only [hSym] at hc
        cases hPar : nd.parentId with | none => simp [hPar] at hc | some p => simp only [hPar] at hc; exact ih p hc
      | some sym =>
        simp only [hSym] at hc
        cases hOwn : sym.isOwned with
        | true => simp only [hOwn, ↓reduceIte, Option.some.injEq] at hc; subst hc; exact ⟨sym, hSym, hOwn⟩
        | false =>
          simp only [hOwn, Bool.false_eq_true, ↓reduceIte] at hc
          cases hPar : nd.parentId with | none => simp [hPar] at hc | some p => simp only [hPar] at hc; exact ih p hc

private def arraySum (a : Array Nat) : Nat := a.foldl (· + ·) 0

private theorem listFoldl_add_shift (l : List Nat) (a : Nat) :
    l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons h t ih => simp only [List.foldl_cons, Nat.zero_add]; rw [ih (a + h), ih h, Nat.add_assoc]

private theorem listSum_set_add (l : List Nat) (i cost : Nat) (h : i < l.length) :
    (l.set i (l[i] + cost)).foldl (· + ·) 0 = l.foldl (· + ·) 0 + cost := by
  induction l generalizing i with
  | nil => simp at h
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, List.foldl_cons, Nat.zero_add]
      rw [listFoldl_add_shift tl (hd + cost), listFoldl_add_shift tl hd]; omega
    | succ i' =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, List.foldl_cons, Nat.zero_add]
      have h' : i' < tl.length := by simp at h; omega
      rw [listFoldl_add_shift _ hd, listFoldl_add_shift tl hd, ih i' h']; omega

private theorem addBucketArr_sum (a : Array Nat) (sid cost : Nat) (h : sid < a.size) :
    arraySum (addBucketArr a sid cost) = arraySum a + cost := by
  unfold addBucketArr arraySum; simp only [h, ↓reduceDIte]
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_set]
  exact listSum_set_add a.toList sid cost h

private theorem aggregateAssignmentsArr_sum (nSyms : Nat) (assigns : List (Option Nat × Nat)) :
    let res := aggregateAssignmentsArr nSyms assigns
    arraySum res.1 + res.2 = (assigns.map Prod.snd).foldl (· + ·) 0 := by
  let step : Array Nat × Nat → Option Nat × Nat → Array Nat × Nat :=
    fun a p => match p.1 with
      | some sid => if sid < a.1.size then (addBucketArr a.1 sid p.2, a.2) else (a.1, a.2 + p.2)
      | none     => (a.1, a.2 + p.2)
  have aux : ∀ (xs : List (Option Nat × Nat)) (acc : Array Nat × Nat),
      let r := xs.foldl step acc
      arraySum r.1 + r.2 = arraySum acc.1 + acc.2 + (xs.map Prod.snd).foldl (· + ·) 0 := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc; rcases hd with ⟨b, c⟩
      simp only [List.foldl_cons, List.map_cons, Nat.zero_add]
      rw [listFoldl_add_shift (tl.map Prod.snd) c]
      cases b with
      | none => have h := ih (acc.1, acc.2 + c); dsimp only [step] at h ⊢; omega
      | some sid =>
        by_cases hLt : sid < acc.1.size
        · have h := ih (addBucketArr acc.1 sid c, acc.2); dsimp only [step] at h ⊢
          simp only [hLt, ↓reduceIte]; rw [addBucketArr_sum acc.1 sid c hLt] at h; omega
        · have h := ih (acc.1, acc.2 + c); dsimp only [step] at h ⊢; simp only [hLt, ↓reduceIte]; omega
  have h := aux assigns (Array.replicate nSyms 0, 0)
  have hZ : arraySum (Array.replicate nSyms 0) = 0 := by
    clear h
    unfold arraySum; rw [← Array.foldl_toList, Array.toList_replicate]
    induction nSyms with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.foldl_cons, Nat.zero_add]; exact ih
  rw [hZ, Nat.zero_add, Nat.zero_add] at h; exact h

private theorem addBucketArr_zero (a : Array Nat) (sid : Nat) :
    addBucketArr a sid 0 = a := by
  unfold addBucketArr
  split
  · simp [Nat.add_zero]
  · rfl

private theorem aggregateCctLoop_eq_foldl (ir : ProfileIR) :
    ∀ (k : Nat) (i : Nat) (buckets : Array Nat) (ext : Nat),
      ir.cctNodes.size - i = k →
      aggregateCctLoop ir i buckets ext =
      ((List.range' i k).map fun j =>
        let cost := match ir.cctNodes[j]? with | some nd => nd.selfNs | none => 0
        (deepestOwnedAncestor ir j, cost)).foldl (fun (acc : Array Nat × Nat) (p : Option Nat × Nat) =>
        match p.1 with
        | some sid =>
          if sid < acc.1.size then (addBucketArr acc.1 sid p.2, acc.2)
          else (acc.1, acc.2 + p.2)
        | none => (acc.1, acc.2 + p.2)) (buckets, ext) := by
  intro k; induction k with
  | zero =>
    intro i buckets ext hk
    have hNotLt : ¬ (i < ir.cctNodes.size) := by omega
    unfold aggregateCctLoop
    simp [hNotLt]
  | succ k' ih =>
    intro i buckets ext hk
    have hLt : i < ir.cctNodes.size := by omega
    have hk' : ir.cctNodes.size - (i + 1) = k' := by omega
    rw [List.range'_succ, List.map_cons, List.foldl_cons]
    simp only [Array.getElem?_eq_getElem hLt]
    unfold aggregateCctLoop
    simp only [hLt, ↓reduceDIte]
    by_cases hZero : ir.cctNodes[i].selfNs = 0
    · simp only [hZero, beq_self_eq_true, ↓reduceIte]
      rw [ih (i + 1) buckets ext hk']
      cases deepestOwnedAncestor ir i with
      | none => simp
      | some sid =>
        by_cases hSid : sid < buckets.size
        · simp [hSid, addBucketArr_zero]
        · simp [hSid]
    · have hBeq : (ir.cctNodes[i].selfNs == 0) = false := beq_false_of_ne hZero
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      cases deepestOwnedAncestor ir i with
      | none => exact ih (i + 1) buckets (ext + ir.cctNodes[i].selfNs) hk'
      | some sid =>
        by_cases hSid : sid < buckets.size
        · simp only [hSid, ↓reduceIte]
          exact ih (i + 1) (addBucketArr buckets sid ir.cctNodes[i].selfNs) ext hk'
        · simp only [hSid, ↓reduceIte]
          exact ih (i + 1) buckets (ext + ir.cctNodes[i].selfNs) hk'

/-- The zero-allocation `aggregateCctArr` loop is extensionally identical to `aggregateAssignmentsArr`. -/
theorem aggregateCctArr_eq_spec (ir : ProfileIR) :
    aggregateCctArr ir = aggregateAssignmentsArr ir.symbols.size (attributionAssignments ir) := by
  unfold aggregateCctArr aggregateAssignmentsArr attributionAssignments
  have h := aggregateCctLoop_eq_foldl ir ir.cctNodes.size 0 (Array.replicate ir.symbols.size 0) 0 (Nat.sub_zero _)
  rw [h, List.range_eq_range']; rfl

theorem computeOwnedAttribution_exact_conservation (ir : ProfileIR) :
    (computeOwnedAttribution ir).totalCost = totalSelfNs ir.cctNodes := by
  have hRange : ((List.range ir.cctNodes.size).map (fun i =>
      match ir.cctNodes[i]? with | some nd => nd.selfNs | none => 0)).foldl (· + ·) 0 =
      totalSelfNs ir.cctNodes := by
    unfold totalSelfNs; rw [← Array.foldl_toList]
    have hSize : ir.cctNodes.size = ir.cctNodes.toList.length := rfl
    have aux : ∀ k (hk : k ≤ ir.cctNodes.size),
        ((List.range k).map (fun i =>
          match ir.cctNodes[i]? with | some nd => nd.selfNs | none => 0)).foldl (· + ·) 0 =
        (ir.cctNodes.toList.take k).foldl (fun a n => a + n.selfNs) 0 := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k' ih =>
        intro hk; have hlt : k' < ir.cctNodes.size := Nat.lt_of_succ_le hk
        rw [List.range_succ, List.map_append, List.foldl_append, ih (Nat.le_of_lt hlt)]
        simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Array.getElem?_eq_getElem hlt]
        have hT : ir.cctNodes.toList.take (k' + 1) = ir.cctNodes.toList.take k' ++ [ir.cctNodes[k']] := by
          rw [List.take_succ_eq_append_getElem hlt]; rfl
        rw [hT, List.foldl_append]; simp
    have hFull := aux ir.cctNodes.size (Nat.le_refl _)
    rw [hSize, List.take_length] at hFull
    exact hFull
  have hAgg := aggregateAssignmentsArr_sum ir.symbols.size (attributionAssignments ir)
  have hMapEq : (attributionAssignments ir).map Prod.snd =
      (List.range ir.cctNodes.size).map (fun i =>
        match ir.cctNodes[i]? with | some nd => nd.selfNs | none => 0) := by
    unfold attributionAssignments; rw [List.map_map]; rfl
  rw [hMapEq, hRange] at hAgg
  unfold computeOwnedAttribution; dsimp only
  rw [aggregateCctArr_eq_spec]
  rw [← Array.foldl_toList, listFoldl_add_shift]
  have hS : (aggregateAssignmentsArr ir.symbols.size (attributionAssignments ir)).1.toList.foldl (· + ·) 0 =
      arraySum (aggregateAssignmentsArr ir.symbols.size (attributionAssignments ir)).1 := by
    unfold arraySum; rw [← Array.foldl_toList]
  rw [hS]; omega

private theorem mkRat_antitone_den {t d1 d2 : Nat} (hd2 : 0 < d2) (hle : d2 ≤ d1) :
    mkRat t d1 ≤ mkRat t d2 := by
  have hd1Pos : (0 : Rat) < (d1 : Rat) := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le hd2 hle)
  have hd2Pos : (0 : Rat) < (d2 : Rat) := Rat.natCast_pos.mpr hd2
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div, Rat.div_def, Rat.div_def]
  have hInv : ((d1 : Rat))⁻¹ ≤ ((d2 : Rat))⁻¹ := by
    apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos hd1Pos hd2Pos)
    have h1 : (d1 : Rat) ≠ 0 := Rat.ne_of_gt hd1Pos
    have h2 : (d2 : Rat) ≠ 0 := Rat.ne_of_gt hd2Pos
    have hL : ((d1 : Rat) * (d2 : Rat)) * ((d1 : Rat))⁻¹ = (d2 : Rat) := by grind
    have hR : ((d1 : Rat) * (d2 : Rat)) * ((d2 : Rat))⁻¹ = (d1 : Rat) := by grind
    rw [hL, hR]; exact Rat.natCast_le_natCast.mpr hle
  exact Rat.mul_le_mul_of_nonneg_left hInv (Rat.natCast_nonneg (a := t))

theorem amdahl_speedup_upper_bound (totalCost regionCost optRegionCost : Nat)
    (hTotal : 0 < totalCost) (hLt : regionCost < totalCost) :
    ∃ ceiling, amdahlCeilingRat totalCost regionCost = some ceiling ∧
      mkRat totalCost (totalCost - regionCost + optRegionCost) ≤ ceiling := by
  refine ⟨mkRat totalCost (totalCost - regionCost), ?_, mkRat_antitone_den (by omega) (Nat.le_add_right _ _)⟩
  unfold amdahlCeilingRat
  have h1 : totalCost ≠ 0 := Nat.ne_of_gt hTotal
  have h2 : ¬ (regionCost ≥ totalCost) := by omega
  simp [h1, h2]

theorem wallTime_amdahl_le_onCpu_amdahl (wallNs cpuTotalNs sampleTotal regionOnCpu : Nat)
    (hWall : 0 < wallNs) (hCpuPos : 0 < cpuTotalNs) (hCpuLe : cpuTotalNs ≤ wallNs)
    (hSamp : 0 < sampleTotal) (hRegLt : regionOnCpu < sampleTotal) :
    ∃ wallCeil onCpuCeil,
      wallTimeAmdahlCeilingRat wallNs cpuTotalNs sampleTotal regionOnCpu = some wallCeil ∧
      amdahlCeilingRat sampleTotal regionOnCpu = some onCpuCeil ∧
      wallCeil ≤ onCpuCeil := by
  have hWNe : wallNs ≠ 0 := Nat.ne_of_gt hWall
  have hSNe : sampleTotal ≠ 0 := Nat.ne_of_gt hSamp
  have hCNe : cpuTotalNs ≠ 0 := Nat.ne_of_gt hCpuPos
  have hNotGt : ¬ (cpuTotalNs > wallNs) := by omega
  have hSubLt : regionOnCpu * cpuTotalNs < sampleTotal * wallNs :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left regionOnCpu hCpuLe) (Nat.mul_lt_mul_of_pos_right hRegLt hWall)
  have hNotSub : ¬ (regionOnCpu * cpuTotalNs ≥ sampleTotal * wallNs) := by omega
  have hNotReg : ¬ (regionOnCpu ≥ sampleTotal) := by omega
  refine ⟨mkRat (sampleTotal * wallNs) (sampleTotal * wallNs - regionOnCpu * cpuTotalNs),
          mkRat sampleTotal (sampleTotal - regionOnCpu), ?_, ?_, ?_⟩
  · unfold wallTimeAmdahlCeilingRat; simp [hWNe, hSNe, hNotGt, hCNe, hNotSub]
  · unfold amdahlCeilingRat; simp [hSNe, hNotReg]
  · have hDenLe : (sampleTotal - regionOnCpu) * wallNs ≤ sampleTotal * wallNs - regionOnCpu * cpuTotalNs := by
      rw [Nat.sub_mul]; have := Nat.mul_le_mul_left regionOnCpu hCpuLe; omega
    have hStep := mkRat_antitone_den (t := sampleTotal * wallNs) (Nat.mul_pos (by omega) hWall) hDenLe
    have hEq : mkRat ((sampleTotal * wallNs : Nat) : Int) ((sampleTotal - regionOnCpu) * wallNs) =
               mkRat sampleTotal (sampleTotal - regionOnCpu) := by
      rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]; push_cast
      have h1 : (wallNs : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hWall)
      have h2 : ((sampleTotal - regionOnCpu : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
      rw [Rat.div_def, Rat.div_def]; grind
    rw [hEq] at hStep; simpa [Int.natCast_mul] using hStep

theorem mckenney_sum_conservation (pairs : List (Nat × Nat)) :
    (pairs.map (fun (ca, cb) => mckenneyDelta ca cb)).foldl (· + ·) 0 =
    mckenneyDelta (pairs.foldl (fun a p => a + p.1) 0) (pairs.foldl (fun a p => a + p.2) 0) := by
  have shI : ∀ (l : List Int) (a : Int), l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
    intro l; induction l with | nil => simp | cons h t ih => intro a; simp only [List.foldl_cons, Int.zero_add]; rw [ih (a + h), ih h, Int.add_assoc]
  have sh1 : ∀ (l : List (Nat × Nat)) (a : Nat), l.foldl (fun x p => x + p.1) a = a + l.foldl (fun x p => x + p.1) 0 := by
    intro l; induction l with | nil => simp | cons h t ih => intro a; simp only [List.foldl_cons, Nat.zero_add]; rw [ih (a + h.1), ih h.1, Nat.add_assoc]
  have sh2 : ∀ (l : List (Nat × Nat)) (a : Nat), l.foldl (fun x p => x + p.2) a = a + l.foldl (fun x p => x + p.2) 0 := by
    intro l; induction l with | nil => simp | cons h t ih => intro a; simp only [List.foldl_cons, Nat.zero_add]; rw [ih (a + h.2), ih h.2, Nat.add_assoc]
  induction pairs with
  | nil => simp [mckenneyDelta]
  | cons hd tl ih =>
    rcases hd with ⟨ca, cb⟩
    simp only [List.map_cons, List.foldl_cons, Int.zero_add, Nat.zero_add]
    rw [shI _ (mckenneyDelta ca cb), ih, sh1 tl ca, sh2 tl cb]
    unfold mckenneyDelta; push_cast; grind

/-! ### 3. Unconditional Scaling Classifier Additive-Offset Invariance (`T(N) + c₀`) -/

private theorem foldl_add_rat_shift (l : List Rat) (acc : Rat) :
    l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0 := by
  induction l generalizing acc with
  | nil => simp [Rat.add_zero]
  | cons h t ih => simp only [List.foldl_cons, Rat.zero_add]; rw [ih (acc + h), ih h, Rat.add_assoc]

private theorem centerRat_shift_invariant (xs : List Rat) (c : Rat) :
    centerRat (xs.map (· + c)) = centerRat xs := by
  have hSum : ∀ (ys : List Rat), (ys.map (· + c)).foldl (· + ·) 0 = ys.foldl (· + ·) 0 + (ys.length : Rat) * c := by
    intro ys; induction ys with
    | nil => simp [Rat.zero_mul, Rat.add_zero]
    | cons h t ih =>
      simp only [List.map_cons, List.foldl_cons, Rat.zero_add, List.length_cons]
      rw [foldl_add_rat_shift (t.map (· + c)) (h + c), foldl_add_rat_shift t h, ih]
      have hC : ((t.length + 1 : Nat) : Rat) = (t.length : Rat) + 1 := by
        apply Rat.ext <;> simp [Rat.add_def', Rat.num_mkRat, Rat.den_mkRat]
      rw [hC]; grind
  unfold centerRat; cases xs with
  | nil => simp
  | cons h t =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_map, List.map_map, hSum]
    have hNz : ((h :: t).length : Rat) ≠ 0 := by
      intro h0; have := Rat.natCast_eq_zero_iff.mp h0; simp at this
    have hM : ((h :: t).foldl (· + ·) 0 + ((h :: t).length : Rat) * c) / ((h :: t).length : Rat) =
              (h :: t).foldl (· + ·) 0 / ((h :: t).length : Rat) + c := by rw [Rat.div_def, Rat.div_def]; grind
    rw [hM]; apply List.map_congr_left; intro x _; simp only [Function.comp_apply]; grind

private theorem sortByN_map_shift (points : List (Nat × Rat)) (c0 : Rat) :
    sortByN (points.map fun p => (p.1, p.2 + c0)) = (sortByN points).map fun p => (p.1, p.2 + c0) := by
  have hIns : ∀ (x : Nat × Rat) (ys : List (Nat × Rat)),
      insertByN (x.1, x.2 + c0) (ys.map fun p => (p.1, p.2 + c0)) =
      (insertByN x ys).map fun p => (p.1, p.2 + c0) := by
    intro x ys; induction ys with
    | nil => simp [insertByN]
    | cons y rest ih => simp only [List.map_cons, insertByN]; split <;> simp [ih]
  induction points with
  | nil => simp [sortByN]
  | cons x xs ih => simp only [List.map_cons, sortByN]; rw [ih, hIns]

theorem classifyScaling_offset_invariant (points : List (Nat × Rat)) (c0 : Rat) :
    classifyScaling (points.map fun p => (p.1, p.2 + c0)) = classifyScaling points := by
  unfold classifyScaling
  simp only [List.length_map, sortByN_map_shift]
  have h1 : (((sortByN points).map fun p => (p.1, p.2 + c0)).map fun (n, _) => (n : Rat)) =
            ((sortByN points).map fun (n, _) => (n : Rat)) := by rw [List.map_map]; rfl
  have h2 : (((sortByN points).map fun p => (p.1, p.2 + c0)).map fun (n, _) => nLog2NRat n) =
            ((sortByN points).map fun (n, _) => nLog2NRat n) := by rw [List.map_map]; rfl
  have h3 : (((sortByN points).map fun p => (p.1, p.2 + c0)).map fun (n, _) => (n : Rat) * (n : Rat)) =
            ((sortByN points).map fun (n, _) => (n : Rat) * (n : Rat)) := by rw [List.map_map]; rfl
  have h4 : (((sortByN points).map fun p => (p.1, p.2 + c0)).map Prod.snd) =
            (((sortByN points).map Prod.snd).map (· + c0)) := by rw [List.map_map, List.map_map]; rfl
  simp only [h1, h2, h3, h4, centerRat_shift_invariant]

/-! ### 4. Compile-Time Axiom Audit (Zero `sorryAx`) -/

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let attested : List Name := [
    ``kimDeMetsSpend_nonneg,
    ``kimDeMetsSchedule_sum,
    ``kimDeMets_anytime_fwer_bound,
    ``kimDeMets_batch_fwer_bound,
    ``dfEffOpt_ge_three,
    ``guardedRejectLower_sound,
    ``johnsonLowerMean_ge_meanRat,
    ``rejectLowerTailExact_conservative_vs_studentT,
    ``deepestOwnedAncestor_is_owned,
    ``aggregateCctArr_eq_spec,
    ``computeOwnedAttribution_exact_conservation,
    ``amdahl_speedup_upper_bound,
    ``wallTime_amdahl_le_onCpu_amdahl,
    ``mckenney_sum_conservation,
    ``classifyScaling_offset_invariant
  ]
  let env ← getEnv
  for thm in attested do
    if !env.contains thm then throwError "missing theorem {thm}"
    for ax in ← Lean.collectAxioms thm do
      if !allowed.contains ax then throwError "theorem {thm} uses disallowed axiom {ax}"
  logInfo m!"Proofs verified: {attested.length} core theorems checked (standard Lean axioms only, zero sorryAx)."

end Melpomene.Proofs
