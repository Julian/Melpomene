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

private theorem foldl_op_shift {α β : Type} (add : α → α → α) (zero : α) (f : β → α)
    (hZeroL : ∀ x, add zero x = x) (hZeroR : ∀ x, add x zero = x)
    (hAssoc : ∀ x y z, add (add x y) z = add x (add y z))
    (l : List β) (acc : α) :
    l.foldl (fun a b => add a (f b)) acc = add acc (l.foldl (fun a b => add a (f b)) zero) := by
  induction l generalizing acc with
  | nil => simp [hZeroR]
  | cons h t ih => simp only [List.foldl_cons, hZeroL]; rw [ih (add acc (f h)), ih (f h), hAssoc]

private theorem listFoldl_nat_shift {β : Type} (f : β → Nat) (l : List β) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 :=
  foldl_op_shift (· + ·) 0 f Nat.zero_add Nat.add_zero Nat.add_assoc l a

private theorem listFoldl_add_nat_shift (l : List Nat) (a : Nat) :
    l.foldl (· + ·) a = a + l.foldl (· + ·) 0 :=
  foldl_op_shift (· + ·) 0 id Nat.zero_add Nat.add_zero Nat.add_assoc l a

private theorem listFoldl_add_int_shift (l : List Int) (a : Int) :
    l.foldl (· + ·) a = a + l.foldl (· + ·) 0 :=
  foldl_op_shift (· + ·) 0 id Int.zero_add Int.add_zero Int.add_assoc l a

private theorem listFoldl_rat_shift (l : List Rat) (acc : Rat) :
    l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0 :=
  foldl_op_shift (· + ·) 0 id Rat.zero_add Rat.add_zero Rat.add_assoc l acc

private theorem rat_natCast_succ (k : Nat) : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
  apply Rat.ext <;> simp [Rat.add_def', Rat.num_mkRat, Rat.den_mkRat]

private theorem sumRat_cons (x : Rat) (xs : List Rat) : sumRat (x :: xs) = x + sumRat xs := by
  unfold sumRat; simp only [List.foldl_cons, Rat.zero_add]; exact listFoldl_rat_shift xs x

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
    rw [List.replicate_succ, sumRat_cons, ih, rat_natCast_succ]; grind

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

private theorem sumRat_map_neg (xs : List Rat) : sumRat (xs.map (- ·)) = -sumRat xs := by
  induction xs with
  | nil => simp [sumRat]
  | cons h t ih => rw [List.map_cons, sumRat_cons, sumRat_cons, ih]; grind

private theorem meanRat_map_neg (xs : List Rat) : meanRat (xs.map (- ·)) = -meanRat xs := by
  unfold meanRat; cases xs with
  | nil => simp
  | cons h t => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_map, sumRat_map_neg]; rw [Rat.div_def, Rat.div_def]; grind

private theorem sampleVarRat_map_neg (xs : List Rat) : sampleVarRat (xs.map (- ·)) = sampleVarRat xs := by
  unfold sampleVarRat; simp only [List.length_map, meanRat_map_neg]
  split
  · rfl
  · have hFold : ∀ (l : List Rat) (mu acc : Rat),
        (l.map (- ·)).foldl (fun a x => let d := x - (-mu); a + d * d) acc =
        l.foldl (fun a x => let d := x - mu; a + d * d) acc := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons h t ih =>
        intro mu acc; simp only [List.map_cons, List.foldl_cons]
        have hEq : acc + (-h - -mu) * (-h - -mu) = acc + (h - mu) * (h - mu) := by grind
        rw [hEq]; exact ih mu _
    rw [hFold]

private theorem lag1AutocovRat_map_neg (xs : List Rat) : lag1AutocovRat (xs.map (- ·)) = lag1AutocovRat xs := by
  unfold lag1AutocovRat; simp only [List.length_map, meanRat_map_neg]
  split
  · rfl
  · have hGo : ∀ (l : List Rat) (mu acc : Rat),
        lag1AutocovRat.go (-mu) (l.map (- ·)) acc = lag1AutocovRat.go mu l acc := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons h t ih =>
        intro mu acc
        cases t with
        | nil => rfl
        | cons h2 t2 =>
          simp only [List.map_cons, lag1AutocovRat.go]
          have hEq : acc + (-h2 - -mu) * (-h - -mu) = acc + (h2 - mu) * (h - mu) := by grind
          rw [hEq]
          exact ih mu _
    rw [hGo]

private theorem marriottPopeRho_map_neg (xs : List Rat) :
    marriottPopeRho (xs.map (- ·)) = marriottPopeRho xs := by
  unfold marriottPopeRho; simp [sampleVarRat_map_neg, lag1AutocovRat_map_neg]

private theorem hasDifferentialDrift_map_neg (xs : List Rat) :
    hasDifferentialDrift (xs.map (- ·)) = hasDifferentialDrift xs := by
  unfold hasDifferentialDrift; rw [marriottPopeRho_map_neg]

private theorem dfEffOpt_map_neg (xs : List Rat) :
    dfEffOpt (xs.map (- ·)) = dfEffOpt xs := by
  unfold dfEffOpt; simp [marriottPopeRho_map_neg]

theorem guardedRejectUpper_sound (xs : List Rat) (alpha : Rat)
    (h : guardedRejectUpper xs alpha = true) :
    0 < alpha ∧ hasDifferentialDrift xs = false ∧ ∃ df, dfEffOpt xs = some df ∧ 3 ≤ df := by
  have hL := guardedRejectLower_sound (xs.map (- ·)) alpha h
  rwa [hasDifferentialDrift_map_neg, dfEffOpt_map_neg] at hL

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

private theorem maxMemRegression?_from_some (vs : List Verdict) (x : Int) :
    ∃ m, maxMemRegression? vs (some x) = some m ∧ x ≤ m := by
  induction vs generalizing x with
  | nil => exact ⟨x, rfl, Int.le_refl x⟩
  | cons hd tl ih =>
    unfold maxMemRegression?; simp only [List.foldl_cons]
    cases hd with
    | memRegression bps =>
      rcases ih (max x bps) with ⟨m, hm, hle⟩
      exact ⟨m, hm, Int.le_trans (Int.le_max_left x bps) hle⟩
    | _ => exact ih x

private theorem maxMemRegression?_mem_acc (vs : List Verdict) (acc : Option Int) (bps : Int)
    (h : .memRegression bps ∈ vs) :
    ∃ m, maxMemRegression? vs acc = some m ∧ bps ≤ m := by
  induction vs generalizing acc with
  | nil => cases h
  | cons hd tl ih =>
    unfold maxMemRegression?; simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hTl
    · cases acc with
      | none => exact maxMemRegression?_from_some tl bps
      | some a =>
        rcases maxMemRegression?_from_some tl (max a bps) with ⟨m, hm, hle⟩
        exact ⟨m, hm, Int.le_trans (Int.le_max_right a bps) hle⟩
    · cases hd with
      | memRegression b0 =>
        cases acc with
        | none   => exact ih (some b0) hTl
        | some a => exact ih (some (max a b0)) hTl
      | _ => exact ih acc hTl

theorem aggregateSuiteVerdict_singleton (v : Verdict) :
    aggregateSuiteVerdict [v] = v := by
  cases v <;> rfl

theorem aggregateSuiteVerdict_parity_fail_closed (vs : List Verdict) (h : .parityMismatch ∈ vs) :
    aggregateSuiteVerdict vs = .parityMismatch := by
  have hNe : vs.isEmpty = false := by cases vs with | nil => cases h | cons _ _ => rfl
  have hAny : vs.any (· == .parityMismatch) = true :=
    List.any_eq_true.mpr ⟨.parityMismatch, h, rfl⟩
  unfold aggregateSuiteVerdict
  simp [hNe, hAny]

theorem aggregateSuiteVerdict_verifyFailed_blocks_win (vs : List Verdict) (g : String)
    (h : .verifyFailed g ∈ vs) :
    aggregateSuiteVerdict vs = .parityMismatch ∨ ∃ g', aggregateSuiteVerdict vs = .verifyFailed g' := by
  have hNe : vs.isEmpty = false := by cases vs with | nil => cases h | cons _ _ => rfl
  unfold aggregateSuiteVerdict
  by_cases hPar : vs.any (· == .parityMismatch) = true
  · exact Or.inl (by simp [hNe, hPar])
  · simp only [hNe, Bool.false_eq_true, ↓reduceIte, hPar]
    split
    · rename_i g' _; exact Or.inr ⟨g', rfl⟩
    · rename_i hNotVf
      exfalso
      cases hF : vs.find? (fun v => match v with | .verifyFailed _ => true | _ => false) with
      | none =>
        have hBad := List.find?_eq_none.mp hF (.verifyFailed g) h
        simp at hBad
      | some w =>
        have hBad := List.find?_some hF
        cases w with
        | verifyFailed g' => exact hNotVf g' hF
        | _ => simp at hBad

theorem aggregateSuiteVerdict_regression_blocks_win (vs : List Verdict) (h : .regression ∈ vs) :
    aggregateSuiteVerdict vs = .regression ∨
    aggregateSuiteVerdict vs = .parityMismatch ∨
    ∃ g, aggregateSuiteVerdict vs = .verifyFailed g := by
  have hNe : vs.isEmpty = false := by cases vs with | nil => cases h | cons _ _ => rfl
  have hReg : vs.any (· == .regression) = true :=
    List.any_eq_true.mpr ⟨.regression, h, rfl⟩
  unfold aggregateSuiteVerdict
  by_cases hPar : vs.any (· == .parityMismatch) = true
  · exact Or.inr (Or.inl (by simp [hNe, hPar]))
  · simp only [hNe, Bool.false_eq_true, ↓reduceIte, hPar]
    split
    · rename_i g _; exact Or.inr (Or.inr ⟨g, rfl⟩)
    · exact Or.inl (by simp [hReg])

theorem aggregateSuiteVerdict_memRegression_blocks_win (vs : List Verdict) (bps : Int)
    (h : .memRegression bps ∈ vs) :
    aggregateSuiteVerdict vs = .parityMismatch ∨
    (∃ g, aggregateSuiteVerdict vs = .verifyFailed g) ∨
    aggregateSuiteVerdict vs = .regression ∨
    ∃ m, aggregateSuiteVerdict vs = .memRegression m ∧ bps ≤ m := by
  have hNe : vs.isEmpty = false := by cases vs with | nil => cases h | cons _ _ => rfl
  unfold aggregateSuiteVerdict
  by_cases hPar : vs.any (· == .parityMismatch) = true
  · exact Or.inl (by simp [hNe, hPar])
  · simp only [hNe, Bool.false_eq_true, ↓reduceIte, hPar]
    split
    · rename_i g _; exact Or.inr (Or.inl ⟨g, rfl⟩)
    · by_cases hReg : vs.any (· == .regression) = true
      · exact Or.inr (Or.inr (Or.inl (by simp [hReg])))
      · rcases maxMemRegression?_mem_acc vs none bps h with ⟨m, hm, hle⟩
        exact Or.inr (Or.inr (Or.inr ⟨m, by simp [hReg, hm], hle⟩))

theorem aggregateSuiteVerdict_fail_closed_exitCode (vs : List Verdict) (v : Verdict)
    (hv : v ∈ vs) (hNz : v.exitCode ≠ 0) :
    (aggregateSuiteVerdict vs).exitCode ≠ 0 := by
  cases v with
  | dominantWin | provisionalWin | equivalent | inconclusive _ =>
    exact absurd rfl hNz
  | parityMismatch =>
    rw [aggregateSuiteVerdict_parity_fail_closed vs hv]; decide
  | verifyFailed g =>
    rcases aggregateSuiteVerdict_verifyFailed_blocks_win vs g hv with h | ⟨g', h⟩ <;> (rw [h]; simp [Verdict.exitCode])
  | regression =>
    rcases aggregateSuiteVerdict_regression_blocks_win vs hv with h | h | ⟨g, h⟩ <;> (rw [h]; simp [Verdict.exitCode])
  | memRegression bps =>
    rcases aggregateSuiteVerdict_memRegression_blocks_win vs bps hv with h | ⟨g, h⟩ | h | ⟨m, h, _⟩ <;> (rw [h]; simp [Verdict.exitCode])

theorem aggregateSuiteVerdict_dominantWin_sound (vs : List Verdict)
    (h : aggregateSuiteVerdict vs = .dominantWin) :
    .dominantWin ∈ vs ∧ ∀ v ∈ vs, v = .dominantWin ∨ v = .provisionalWin ∨ v = .equivalent := by
  unfold aggregateSuiteVerdict at h
  by_cases hEmpty : vs.isEmpty = true
  · simp [hEmpty] at h
  simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hPar : vs.any (· == .parityMismatch) = true
  · simp [hPar] at h
  simp only [hPar, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · rename_i hNotVf
    have hVfNone : vs.find? (fun v => match v with | .verifyFailed _ => true | _ => false) = none := by
      cases hF : vs.find? (fun v => match v with | .verifyFailed _ => true | _ => false) with
      | none => rfl
      | some w =>
        have hBad := List.find?_some hF
        cases w with
        | verifyFailed g => exact absurd hF (hNotVf g)
        | _ => simp at hBad
    by_cases hReg : vs.any (· == .regression) = true
    · simp [hReg] at h
    simp only [hReg, Bool.false_eq_true, ↓reduceIte] at h
    cases hMem : maxMemRegression? vs with
    | some bps => rw [hMem] at h; cases h
    | none =>
      rw [hMem] at h; dsimp only at h
      split at h
      · cases h
      · rename_i hNotInc
        have hInc : vs.find? (fun v => match v with | .inconclusive _ => true | _ => false) = none := by
          cases hF : vs.find? (fun v => match v with | .inconclusive _ => true | _ => false) with
          | none => rfl
          | some w =>
            have hBad := List.find?_some hF
            cases w with
            | inconclusive r => exact absurd hF (hNotInc r)
            | _ => simp at hBad
        by_cases hDom : vs.any (· == .dominantWin) = true
        · have hDomMem : .dominantWin ∈ vs := by
            rcases List.any_eq_true.mp hDom with ⟨w, hwMem, hwEq⟩
            cases w with
            | dominantWin => exact hwMem
            | _ => cases hwEq
          refine ⟨hDomMem, fun v hv => ?_⟩
          cases v with
          | dominantWin => exact Or.inl rfl
          | provisionalWin => exact Or.inr (Or.inl rfl)
          | equivalent => exact Or.inr (Or.inr rfl)
          | parityMismatch =>
            have : vs.any (· == .parityMismatch) = true := List.any_eq_true.mpr ⟨.parityMismatch, hv, rfl⟩
            exact absurd this hPar
          | verifyFailed g =>
            have hNone := List.find?_eq_none.mp hVfNone (.verifyFailed g) hv
            simp at hNone
          | regression =>
            have : vs.any (· == .regression) = true := List.any_eq_true.mpr ⟨.regression, hv, rfl⟩
            exact absurd this hReg
          | memRegression bps =>
            rcases maxMemRegression?_mem_acc vs none bps hv with ⟨m, hm, _⟩
            rw [hMem] at hm; cases hm
          | inconclusive r =>
            have hNone := List.find?_eq_none.mp hInc (.inconclusive r) hv
            simp at hNone
        · simp only [hDom, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hProv : vs.any (· == .provisionalWin) = true <;> simp [hProv] at h

theorem applyVerifyGate_pass_preserves (v : Verdict) :
    applyVerifyGate v none = v := rfl

theorem applyVerifyGate_fail_blocks_win (v : Verdict) (gate : String) :
    (applyVerifyGate v (some gate) = .parityMismatch ∨ applyVerifyGate v (some gate) = .verifyFailed gate) ∧
    (applyVerifyGate v (some gate)).exitCode ≠ 0 := by
  cases v <;> simp [applyVerifyGate, Verdict.exitCode]

theorem effectiveBlockParams_sound (uMax minWin : Nat) (isJit : Bool) :
    let (u, m) := effectiveBlockParams uMax minWin isJit
    4 ≤ u ∧ uMax ≤ u ∧ minWin ≤ m ∧ m ≤ u ∧ (isJit = true → 32 ≤ m) := by
  cases isJit <;> simp [effectiveBlockParams] <;> omega

theorem earlyStopVerdict_equiv_requires_minWin (ev : LookEval) (minWin floorBps : Nat)
    (h : earlyStopVerdict ev minWin floorBps = some .equivalent) :
    minWin ≤ ev.blocksUsed := by
  unfold earlyStopVerdict at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hEq
        exact decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hEq).1
      · cases h

private theorem kimDeMetsSchedule_go_length (alpha : Rat) (batchK : PosNat) (uMax : Nat) :
    ∀ (prev : Nat) (looks : List Nat),
      (kimDeMetsSchedule.go alpha batchK uMax prev looks).length = looks.length := by
  intro prev looks
  induction looks generalizing prev with
  | nil => rfl
  | cons u us ih => simp [kimDeMetsSchedule.go, ih u]

private theorem buildAllLooks_getLastD (uMax : Nat) :
    (buildAllLooks uMax).getLastD 0 = uMax := by
  unfold buildAllLooks
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem buildLookPlan_reg_fwer_bound (uMax minWin : Nat) (alpha : Rat) (batchK : PosNat)
    (hPos : 0 < uMax) :
    sumRat ((buildLookPlan uMax minWin alpha batchK).map LookPlan.alphaReg) =
    alpha / (batchK.val : Rat) := by
  unfold buildLookPlan
  dsimp only
  rw [List.map_map]
  have hLen : (kimDeMetsSchedule alpha batchK (buildAllLooks uMax) uMax).length =
      (buildAllLooks uMax).length :=
    kimDeMetsSchedule_go_length alpha batchK uMax 0 (buildAllLooks uMax)
  have hSnd : ∀ (xs : List Nat) (ys : List Rat) (g : Nat × Rat → LookPlan),
      (∀ p, (g p).alphaReg = p.2) → xs.length = ys.length →
      (xs.zip ys).map (LookPlan.alphaReg ∘ g) = ys := by
    intro xs; induction xs with
    | nil => intro ys _ _ h; cases ys with | nil => rfl | cons _ _ => simp at h
    | cons x xt ih =>
      intro ys g hg h
      cases ys with
      | nil => simp at h
      | cons y yt => simp [Function.comp_apply, hg, ih yt g hg (Nat.succ.inj h)]
  rw [hSnd _ _ _ (fun _ => rfl) hLen.symm]
  exact kimDeMetsSchedule_sum alpha batchK (buildAllLooks uMax) uMax hPos (buildAllLooks_getLastD uMax)

theorem buildLookPlan_win_none_below_minWin (uMax minWin : Nat) (alpha : Rat) (batchK : PosNat) :
    ∀ p ∈ buildLookPlan uMax minWin alpha batchK, p.u < minWin → p.alphaWin? = none := by
  intro p hp hLt
  unfold buildLookPlan at hp
  rcases List.mem_map.mp hp with ⟨⟨u, aReg⟩, _, rfl⟩
  dsimp only at hLt ⊢
  have hNotGe : ¬ (u ≥ minWin) := by omega
  simp [hNotGe]

/-! ### 2. Owned-Code Attribution Conservation, Amdahl Ceilings & McKenney Diffs -/

theorem deepestOwnedAncestor_is_owned (ir : ProfileIR) (idx sid : Nat)
    (h : deepestOwnedAncestor ir idx = some sid) :
    ∃ sym, ir.symbols[sid]? = some sym ∧ sym.isOwned = true := by
  unfold deepestOwnedAncestor at h
  suffices ∀ fuel cur, deepestOwnedAncestor.go ir fuel cur = some sid →
      ∃ sym, ir.symbols[sid]? = some sym ∧ sym.isOwned = true from this ir.cctNodes.size idx h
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

/-- Reference list-based attribution specification for proving `aggregateCctArr_eq_spec`. -/
def attributionAssignments (ir : ProfileIR) : List (Option Nat × Nat) :=
  (List.range ir.cctNodes.size).map fun i =>
    let cost := match ir.cctNodes[i]? with | some nd => nd.selfNs | none => 0
    (deepestOwnedAncestor ir i, cost)

def aggregateAssignmentsArr (nSyms : Nat) (assigns : List (Option Nat × Nat)) : Array Nat × Nat :=
  assigns.foldl (fun (acc : Array Nat × Nat) (p : Option Nat × Nat) =>
    match p.1 with
    | some sid =>
      if sid < acc.1.size then (addBucketArr acc.1 sid p.2, acc.2)
      else (acc.1, acc.2 + p.2)
    | none => (acc.1, acc.2 + p.2)) (Array.replicate nSyms 0, 0)

private theorem listSum_set_add (l : List Nat) (i cost : Nat) (h : i < l.length) :
    (l.set i (l[i] + cost)).foldl (· + ·) 0 = l.foldl (· + ·) 0 + cost := by
  induction l generalizing i with
  | nil => simp at h
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, List.foldl_cons, Nat.zero_add]
      rw [listFoldl_add_nat_shift tl (hd + cost), listFoldl_add_nat_shift tl hd]; omega
    | succ i' =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, List.foldl_cons, Nat.zero_add]
      have h' : i' < tl.length := by simp at h; omega
      rw [listFoldl_add_nat_shift _ hd, listFoldl_add_nat_shift tl hd, ih i' h']; omega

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
      rw [listFoldl_add_nat_shift (tl.map Prod.snd) c]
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
  rw [h, List.range_eq_range']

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
  rw [← Array.foldl_toList, listFoldl_add_nat_shift]
  have hS : (aggregateAssignmentsArr ir.symbols.size (attributionAssignments ir)).1.toList.foldl (· + ·) 0 =
      arraySum (aggregateAssignmentsArr ir.symbols.size (attributionAssignments ir)).1 := by
    unfold arraySum; rw [← Array.foldl_toList]
  rw [hS]; omega

private theorem collectHotCallPathsLoop_sum (ir : ProfileIR) :
    ∀ (k : Nat) (i : Nat) (acc : Array HotCallPath),
      ir.cctNodes.size - i = k →
      (collectHotCallPathsLoop ir i acc).foldl (fun s p => s + p.costNs) 0 =
        acc.foldl (fun s p => s + p.costNs) 0 +
        (ir.cctNodes.toList.drop i).foldl (fun s nd => s + nd.selfNs) 0 := by
  intro k; induction k with
  | zero =>
    intro i acc hk
    have hGe : ir.cctNodes.size ≤ i := by omega
    have hNotLt : ¬ (i < ir.cctNodes.size) := by omega
    unfold collectHotCallPathsLoop
    simp only [hNotLt, ↓reduceDIte]
    have hDrop : ir.cctNodes.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using hGe)
    rw [hDrop]; simp
  | succ k' ih =>
    intro i acc hk
    have hLt : i < ir.cctNodes.size := by omega
    have hk' : ir.cctNodes.size - (i + 1) = k' := by omega
    have hDrop : ir.cctNodes.toList.drop i = ir.cctNodes[i] :: ir.cctNodes.toList.drop (i + 1) := by
      have hLtL : i < ir.cctNodes.toList.length := by simpa using hLt
      rw [List.drop_eq_getElem_cons hLtL]; rfl
    rw [hDrop, List.foldl_cons, Nat.zero_add, listFoldl_nat_shift CctNode.selfNs]
    unfold collectHotCallPathsLoop
    simp only [hLt, ↓reduceDIte]
    by_cases hZero : ir.cctNodes[i].selfNs = 0
    · simp only [hZero, beq_self_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih (i + 1) acc hk'
    · have hBeq : (ir.cctNodes[i].selfNs == 0) = false := beq_false_of_ne hZero
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) _ hk']
      simp only [← Array.foldl_toList, Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil]
      omega

theorem collectHotCallPaths_exact_conservation (ir : ProfileIR) :
    (collectHotCallPaths ir).foldl (fun s p => s + p.costNs) 0 = totalSelfNs ir.cctNodes := by
  unfold collectHotCallPaths totalSelfNs
  have h := collectHotCallPathsLoop_sum ir ir.cctNodes.size 0 #[] (Nat.sub_zero _)
  rw [h, ← Array.foldl_toList]; simp

private theorem collectHotCallPathsLoop_owned (ir : ProfileIR) :
    ∀ (k : Nat) (i : Nat) (acc : Array HotCallPath),
      ir.cctNodes.size - i = k →
      (∀ p ∈ acc.toList, ∀ sid, p.ownerSid = some sid → ∃ sym, ir.symbols[sid]? = some sym ∧ sym.isOwned = true) →
      ∀ p ∈ (collectHotCallPathsLoop ir i acc).toList, ∀ sid, p.ownerSid = some sid →
        ∃ sym, ir.symbols[sid]? = some sym ∧ sym.isOwned = true := by
  intro k; induction k with
  | zero =>
    intro i acc hk hAcc
    have hNotLt : ¬ (i < ir.cctNodes.size) := by omega
    unfold collectHotCallPathsLoop; simp only [hNotLt, ↓reduceDIte]
    exact hAcc
  | succ k' ih =>
    intro i acc hk hAcc
    have hLt : i < ir.cctNodes.size := by omega
    have hk' : ir.cctNodes.size - (i + 1) = k' := by omega
    unfold collectHotCallPathsLoop; simp only [hLt, ↓reduceDIte]
    by_cases hZero : ir.cctNodes[i].selfNs = 0
    · simp only [hZero, beq_self_eq_true, ↓reduceIte]
      exact ih (i + 1) acc hk' hAcc
    · have hBeq : (ir.cctNodes[i].selfNs == 0) = false := beq_false_of_ne hZero
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      apply ih (i + 1) _ hk'
      intro p hp sid hOwn
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with hInAcc | rfl
      · exact hAcc p hInAcc sid hOwn
      · exact deepestOwnedAncestor_is_owned ir i sid hOwn

theorem collectHotCallPaths_owner_is_owned (ir : ProfileIR) :
    ∀ p ∈ (collectHotCallPaths ir).toList, ∀ sid, p.ownerSid = some sid →
      ∃ sym, ir.symbols[sid]? = some sym ∧ sym.isOwned = true := by
  unfold collectHotCallPaths
  exact collectHotCallPathsLoop_owned ir ir.cctNodes.size 0 #[] (Nat.sub_zero _) (by simp)

private theorem collectHotCallPathsLoop_cost_pos (ir : ProfileIR) :
    ∀ (k : Nat) (i : Nat) (acc : Array HotCallPath),
      ir.cctNodes.size - i = k →
      (∀ p ∈ acc.toList, 0 < p.costNs) →
      ∀ p ∈ (collectHotCallPathsLoop ir i acc).toList, 0 < p.costNs := by
  intro k; induction k with
  | zero =>
    intro i acc hk hAcc
    have hNotLt : ¬ (i < ir.cctNodes.size) := by omega
    unfold collectHotCallPathsLoop; simp only [hNotLt, ↓reduceDIte]; exact hAcc
  | succ k' ih =>
    intro i acc hk hAcc
    have hLt : i < ir.cctNodes.size := by omega
    have hk' : ir.cctNodes.size - (i + 1) = k' := by omega
    unfold collectHotCallPathsLoop; simp only [hLt, ↓reduceDIte]
    by_cases hZero : ir.cctNodes[i].selfNs = 0
    · simp only [hZero, beq_self_eq_true, ↓reduceIte]
      exact ih (i + 1) acc hk' hAcc
    · have hBeq : (ir.cctNodes[i].selfNs == 0) = false := beq_false_of_ne hZero
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      apply ih (i + 1) _ hk'
      intro p hp
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with hInAcc | rfl
      · exact hAcc p hInAcc
      · exact Nat.pos_of_ne_zero hZero

theorem collectHotCallPaths_cost_pos (ir : ProfileIR) :
    ∀ p ∈ (collectHotCallPaths ir).toList, 0 < p.costNs := by
  unfold collectHotCallPaths
  exact collectHotCallPathsLoop_cost_pos ir ir.cctNodes.size 0 #[] (Nat.sub_zero _) (by simp)

private theorem cctNodePath_go_subset (ir : ProfileIR) (fuel : Nat) :
    ∀ (cur : Nat) (vis acc : List Nat) (x : Nat),
      x ∈ acc → x ∈ cctNodePath.go ir fuel cur vis acc := by
  induction fuel with
  | zero => intro _ _ _ _ hx; exact hx
  | succ fuel' ih =>
    intro cur vis acc x hx
    unfold cctNodePath.go
    cases hVis : vis.contains cur with
    | true => simp only [↓reduceIte]; exact hx
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hNd : ir.cctNodes[cur]? with
      | none => exact hx
      | some nd =>
        simp only
        have hx' (b : Bool) : x ∈ (if b = true then acc else nd.symbolId :: acc) := by
          cases b <;> simp [hx]
        cases nd.parentId with
        | none => exact hx' _
        | some p => exact ih p (cur :: vis) _ x (hx' _)

private theorem exists_min_go (ir : ProfileIR) (cur sid : Nat) :
    ∀ f, deepestOwnedAncestor.go ir f cur = some sid →
      ∃ m ≤ f, deepestOwnedAncestor.go ir m cur = some sid ∧
        ∀ g < m, deepestOwnedAncestor.go ir g cur ≠ some sid := by
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro hf
    by_cases hLess : ∃ g < f, deepestOwnedAncestor.go ir g cur = some sid
    · rcases hLess with ⟨g, hgf, hg⟩
      rcases ih g hgf hg with ⟨m, hmg, hm, hmin⟩
      exact ⟨m, Nat.le_trans hmg (Nat.le_of_lt hgf), hm, hmin⟩
    · exact ⟨f, Nat.le_refl f, hf, fun g hgf hEq => hLess ⟨g, hgf, hEq⟩⟩

private theorem cctNodePath_go_contains_owner (ir : ProfileIR) (sid : Nat) :
    ∀ (m fuel cur : Nat) (vis acc : List Nat),
      deepestOwnedAncestor.go ir m cur = some sid →
      (∀ g < m, deepestOwnedAncestor.go ir g cur ≠ some sid) →
      m ≤ fuel →
      (∀ v ∈ vis, ∀ g ≤ m, deepestOwnedAncestor.go ir g v ≠ some sid) →
      sid ∈ cctNodePath.go ir fuel cur vis acc := by
  intro m; induction m with
  | zero => intro _ _ _ _ h0; simp [deepestOwnedAncestor.go] at h0
  | succ m' ih =>
    intro fuel cur vis acc hGo hMin hLe hVis
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hNotVis : vis.contains cur = false := by
        cases hC : vis.contains cur with
        | false => rfl
        | true =>
          have hMem : cur ∈ vis := List.contains_iff_mem.mp hC
          exact absurd hGo (hVis cur hMem (m' + 1) (Nat.le_refl _))
      unfold deepestOwnedAncestor.go at hGo
      unfold cctNodePath.go
      simp only [hNotVis, Bool.false_eq_true, ↓reduceIte]
      cases hNd : ir.cctNodes[cur]? with
      | none => simp [hNd] at hGo
      | some nd =>
        simp only [hNd] at hGo ⊢
        cases hSym : ir.symbols[nd.symbolId]? with
        | some sym =>
          simp only [hSym] at hGo ⊢
          by_cases hOwn : sym.isOwned = true
          · simp only [hOwn, ↓reduceIte, Option.some.injEq] at hGo
            subst hGo
            simp only [hOwn, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            cases nd.parentId with
            | none => exact List.mem_cons_self
            | some p => exact cctNodePath_go_subset ir fuel' p (cur :: vis) (nd.symbolId :: acc) nd.symbolId List.mem_cons_self
          · have hOwnF : sym.isOwned = false := Bool.eq_false_iff.mpr hOwn
            simp only [hOwnF, Bool.false_eq_true, ↓reduceIte] at hGo
            cases hPar : nd.parentId with
            | none => simp [hPar] at hGo
            | some p =>
              simp only [hPar] at hGo ⊢
              apply ih fuel' p (cur :: vis) _ hGo
              · intro g hg hPg
                have hCur : deepestOwnedAncestor.go ir (g + 1) cur = some sid := by
                  unfold deepestOwnedAncestor.go; simp [hNd, hSym, hOwnF, hPar, hPg]
                exact hMin (g + 1) (by omega) hCur
              · omega
              · intro v hv g hg
                rcases List.mem_cons.mp hv with rfl | hvOld
                · exact hMin g (by omega)
                · exact hVis v hvOld g (by omega)
        | none =>
          simp only [hSym] at hGo ⊢
          cases hPar : nd.parentId with
          | none => simp [hPar] at hGo
          | some p =>
            simp only [hPar] at hGo ⊢
            apply ih fuel' p (cur :: vis) _ hGo
            · intro g hg hPg
              have hCur : deepestOwnedAncestor.go ir (g + 1) cur = some sid := by
                unfold deepestOwnedAncestor.go; simp [hNd, hSym, hPar, hPg]
              exact hMin (g + 1) (by omega) hCur
            · omega
            · intro v hv g hg
              rcases List.mem_cons.mp hv with rfl | hvOld
              · exact hMin g (by omega)
              · exact hVis v hvOld g (by omega)

private theorem collectHotCallPathsLoop_owner_in_frames (ir : ProfileIR) :
    ∀ (k : Nat) (i : Nat) (acc : Array HotCallPath),
      ir.cctNodes.size - i = k →
      (∀ p ∈ acc.toList, ∀ sid, p.ownerSid = some sid → sid ∈ p.frames.toList) →
      ∀ p ∈ (collectHotCallPathsLoop ir i acc).toList, ∀ sid, p.ownerSid = some sid →
        sid ∈ p.frames.toList := by
  intro k; induction k with
  | zero =>
    intro i acc hk hAcc
    have hNotLt : ¬ (i < ir.cctNodes.size) := by omega
    unfold collectHotCallPathsLoop; simp only [hNotLt, ↓reduceDIte]; exact hAcc
  | succ k' ih =>
    intro i acc hk hAcc
    have hLt : i < ir.cctNodes.size := by omega
    have hk' : ir.cctNodes.size - (i + 1) = k' := by omega
    unfold collectHotCallPathsLoop; simp only [hLt, ↓reduceDIte]
    by_cases hZero : ir.cctNodes[i].selfNs = 0
    · simp only [hZero, beq_self_eq_true, ↓reduceIte]
      exact ih (i + 1) acc hk' hAcc
    · have hBeq : (ir.cctNodes[i].selfNs == 0) = false := beq_false_of_ne hZero
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      apply ih (i + 1) _ hk'
      intro p hp sid hOwn
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with hInAcc | rfl
      · exact hAcc p hInAcc sid hOwn
      · unfold cctNodePath
        unfold deepestOwnedAncestor at hOwn
        rcases exists_min_go ir i sid ir.cctNodes.size hOwn with ⟨m, hmLe, hmGo, hmMin⟩
        exact cctNodePath_go_contains_owner ir sid m ir.cctNodes.size i [] [] hmGo hmMin (by omega) (by simp)

/-- Pre-sort hot-path invariant: every attributed `ownerSid` appears in its reconstructed `frames`. -/
theorem collectHotCallPaths_owner_in_frames (ir : ProfileIR) :
    ∀ p ∈ (collectHotCallPaths ir).toList, ∀ sid, p.ownerSid = some sid →
      sid ∈ p.frames.toList := by
  unfold collectHotCallPaths
  exact collectHotCallPathsLoop_owner_in_frames ir ir.cctNodes.size 0 #[] (Nat.sub_zero _) (by simp)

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
    ∃ ceiling, amdahlCeiling totalCost regionCost = .bound ceiling ∧
      mkRat totalCost (totalCost - regionCost + optRegionCost) ≤ ceiling := by
  refine ⟨mkRat totalCost (totalCost - regionCost), ?_, mkRat_antitone_den (by omega) (Nat.le_add_right _ _)⟩
  unfold amdahlCeiling
  have h1 : totalCost ≠ 0 := Nat.ne_of_gt hTotal
  have h2 : ¬ (regionCost ≥ totalCost) := by omega
  simp [h1, h2]

theorem wallTime_amdahl_le_onCpu_amdahl (wallNs cpuTotalNs sampleTotal regionOnCpu : Nat)
    (hWall : 0 < wallNs) (hCpuPos : 0 < cpuTotalNs) (hCpuLe : cpuTotalNs ≤ wallNs)
    (hSamp : 0 < sampleTotal) (hRegLt : regionOnCpu < sampleTotal) :
    ∃ wallCeil onCpuCeil,
      wallTimeAmdahlCeiling wallNs cpuTotalNs sampleTotal regionOnCpu = .bound wallCeil ∧
      amdahlCeiling sampleTotal regionOnCpu = .bound onCpuCeil ∧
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
  · unfold wallTimeAmdahlCeiling; simp [hWNe, hSNe, hNotGt, hCNe, hNotSub]
  · unfold amdahlCeiling; simp [hSNe, hNotReg]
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
  induction pairs with
  | nil => simp [mckenneyDelta]
  | cons hd tl ih =>
    rcases hd with ⟨ca, cb⟩
    simp only [List.map_cons, List.foldl_cons, Int.zero_add, Nat.zero_add]
    rw [listFoldl_add_int_shift _ (mckenneyDelta ca cb),
        ih, listFoldl_nat_shift Prod.fst tl ca, listFoldl_nat_shift Prod.snd tl cb]
    unfold mckenneyDelta; push_cast; grind

theorem scaleProfileIR_le_one (ir : ProfileIR) (div : Nat) (h : div ≤ 1) :
    scaleProfileIR ir div = ir := by
  simp [scaleProfileIR, h]

/-- Scaling a `div`-run merged profile back to per-run nanoseconds never inflates total cost. -/
theorem scaleProfileIR_total_mul_le (ir : ProfileIR) (div : Nat) :
    totalSelfNs (scaleProfileIR ir div).cctNodes * div ≤ totalSelfNs ir.cctNodes := by
  unfold scaleProfileIR
  by_cases hLe : div ≤ 1
  · simp only [hLe, ↓reduceIte]
    have hCases : div = 0 ∨ div = 1 := by omega
    rcases hCases with rfl | rfl <;> simp
  · simp only [hLe, ↓reduceIte]
    unfold totalSelfNs
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
    suffices ∀ (l : List CctNode),
        (l.map fun nd => { nd with selfNs := nd.selfNs / div }).foldl (fun a nd => a + nd.selfNs) 0 * div ≤
        l.foldl (fun a nd => a + nd.selfNs) 0 from this ir.cctNodes.toList
    intro l; induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
      rw [listFoldl_nat_shift CctNode.selfNs _ (hd.selfNs / div), listFoldl_nat_shift CctNode.selfNs tl hd.selfNs, Nat.add_mul]
      have hHead : hd.selfNs / div * div ≤ hd.selfNs := Nat.div_mul_le_self hd.selfNs div
      exact Nat.add_le_add hHead ih

/-- Truncation loss from `scaleProfileIR ir div` is strictly bounded by `div` per CCT node. -/
theorem scaleProfileIR_total_le_upper (ir : ProfileIR) (div : Nat) (hDiv : 0 < div) :
    totalSelfNs ir.cctNodes ≤ (totalSelfNs (scaleProfileIR ir div).cctNodes + ir.cctNodes.size) * div := by
  unfold scaleProfileIR
  by_cases hLe : div ≤ 1
  · have h1 : div = 1 := by omega
    subst h1; simp [Nat.le_add_right]
  · simp only [hLe, ↓reduceIte]
    unfold totalSelfNs
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
    suffices ∀ (l : List CctNode),
        l.foldl (fun a nd => a + nd.selfNs) 0 ≤
        ((l.map fun nd => { nd with selfNs := nd.selfNs / div }).foldl (fun a nd => a + nd.selfNs) 0 + l.length) * div
      from by simpa using this ir.cctNodes.toList
    intro l; induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [listFoldl_nat_shift CctNode.selfNs _ (hd.selfNs / div), listFoldl_nat_shift CctNode.selfNs tl hd.selfNs]
      have hMod : hd.selfNs % div < div := Nat.mod_lt hd.selfNs hDiv
      have hDivMod : hd.selfNs / div * div + hd.selfNs % div = hd.selfNs := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod hd.selfNs div
      have hHead : hd.selfNs ≤ (hd.selfNs / div + 1) * div := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      let s := (tl.map fun nd => { nd with selfNs := nd.selfNs / div }).foldl (fun a nd => a + nd.selfNs) 0
      have hCombine : (hd.selfNs / div + 1) * div + (s + tl.length) * div =
          (hd.selfNs / div + s + (tl.length + 1)) * div := by
        rw [← Nat.add_mul]; congr 1; omega
      change hd.selfNs + tl.foldl (fun a nd => a + nd.selfNs) 0 ≤ (hd.selfNs / div + s + (tl.length + 1)) * div
      rw [← hCombine]
      exact Nat.add_le_add hHead ih

/-! ### 3. Unconditional Scaling Classifier Additive-Offset Invariance (`T(N) + c₀`) -/

private theorem weightsForN_pos : ∀ (ns : List Rat) (w : Rat), w ∈ weightsForN ns → 0 < w := by
  have hMinPos : ∀ (xs : List Rat) (acc : Option Rat),
      (∀ m, acc = some m → 0 < m) →
      ∀ m, xs.foldl (fun a n =>
        if 0 < n then match a with | none => some n | some k => some (min k n)
        else a) acc = some m → 0 < m := by
    intro xs; induction xs with
    | nil => intro acc hAcc m hm; exact hAcc m hm
    | cons x xt ih =>
      intro acc hAcc m hm
      simp only [List.foldl_cons] at hm
      apply ih _ _ m hm
      intro k hk
      by_cases hx : 0 < x
      · simp only [hx, ↓reduceIte] at hk
        cases acc with
        | none => cases hk; exact hx
        | some a =>
          cases hk
          have ha : 0 < a := hAcc a rfl
          change 0 < if a ≤ x then a else x
          split <;> assumption
      · simp only [hx, ↓reduceIte] at hk
        exact hAcc k hk
  intro ns w hw
  unfold weightsForN at hw
  dsimp only at hw
  rcases List.mem_map.mp hw with ⟨n, _, rfl⟩
  by_cases hLe : n ≤ 0
  · simp only [hLe, ↓reduceIte]
    split
    · rename_i m hFold
      have hm : 0 < m := hMinPos ns none (fun _ h => by cases h) m hFold
      rw [Rat.div_def, Rat.one_mul]
      exact Rat.inv_pos.mpr hm
    · decide
  · simp only [hLe, ↓reduceIte]
    have hPos : (0 : Rat) < n := Rat.not_le.mp hLe
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr hPos

private theorem foldl_rat_sum_pos : ∀ (ws : List Rat), ws ≠ [] → (∀ w ∈ ws, 0 < w) →
    0 < ws.foldl (· + ·) 0 := by
  intro ws hNe hPos
  induction ws with
  | nil => exact absurd rfl hNe
  | cons w wt ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [listFoldl_rat_shift wt w]
    have hw : 0 < w := hPos w List.mem_cons_self
    cases wt with
    | nil => simpa [Rat.add_zero] using hw
    | cons w2 wt2 =>
      have hTail : 0 < (w2 :: wt2).foldl (· + ·) 0 :=
        ih (List.cons_ne_nil _ _) fun u hu => hPos u (List.mem_cons_of_mem w hu)
      have hAdd : 0 + w < (w2 :: wt2).foldl (· + ·) 0 + w := Rat.add_lt_add_right.mpr hTail
      rw [Rat.zero_add, Rat.add_comm] at hAdd
      exact Std.lt_trans hw hAdd

private theorem wCenterRat_shift_invariant (xs ws : List Rat) (c : Rat)
    (hLen : ws.length = xs.length) (hSwPos : 0 < ws.foldl (· + ·) 0) :
    wCenterRat (xs.map (· + c)) ws = wCenterRat xs ws := by
  have hZipSum : ∀ (as bs : List Rat), as.length = bs.length →
      (as.zip (bs.map (· + c))).foldl (fun acc (w, x) => acc + w * x) 0 =
      (as.zip bs).foldl (fun acc (w, x) => acc + w * x) 0 + (as.foldl (· + ·) 0) * c := by
    intro as; induction as with
    | nil => intro bs h; cases bs with | nil => simp [Rat.zero_mul, Rat.add_zero] | cons _ _ => simp at h
    | cons w wt ih =>
      intro bs h
      cases bs with
      | nil => simp at h
      | cons x xt =>
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, Rat.zero_add]
        have h1 := foldl_op_shift (· + ·) 0 (fun p : Rat × Rat => p.1 * p.2)
          Rat.zero_add Rat.add_zero Rat.add_assoc (wt.zip (xt.map (· + c))) (w * (x + c))
        have h2 := foldl_op_shift (· + ·) 0 (fun p : Rat × Rat => p.1 * p.2)
          Rat.zero_add Rat.add_zero Rat.add_assoc (wt.zip xt) (w * x)
        have h3 := listFoldl_rat_shift wt w
        rw [h1, h2, h3, ih xt (Nat.succ.inj h)]
        grind
  unfold wCenterRat
  have hNz : ws.foldl (· + ·) 0 ≠ 0 := Rat.ne_of_gt hSwPos
  have hSwF : (ws.foldl (· + ·) 0 == 0) = false := beq_false_of_ne hNz
  cases xs with
  | nil => simp
  | cons x xt =>
    have hEmp : ((x :: xt).map (· + c)).isEmpty = false := by simp
    simp only [hEmp, List.isEmpty_cons, Bool.false_eq_true, Bool.false_or, hSwF, ↓reduceIte]
    have hSum := hZipSum ws (x :: xt) hLen
    rw [hSum]
    have hM : ((ws.zip (x :: xt)).foldl (fun acc (w, y) => acc + w * y) 0 +
               ws.foldl (· + ·) 0 * c) / ws.foldl (· + ·) 0 =
              (ws.zip (x :: xt)).foldl (fun acc (w, y) => acc + w * y) 0 / ws.foldl (· + ·) 0 + c := by
      rw [Rat.div_def, Rat.div_def]; grind
    rw [hM, List.map_map]
    apply List.map_congr_left
    intro y _
    simp only [Function.comp_apply]; grind

private theorem sortByN_length (points : List (Nat × Rat)) :
    (sortByN points).length = points.length := by
  have hIns : ∀ (x : Nat × Rat) (ys : List (Nat × Rat)), (insertByN x ys).length = ys.length + 1 := by
    intro x ys; induction ys with
    | nil => rfl
    | cons y rest ih => simp only [insertByN]; split <;> simp [ih]
  induction points with
  | nil => rfl
  | cons x xs ih => simp [sortByN, hIns, ih]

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
  simp only [List.length_map]
  by_cases hShort : points.length < 3
  · simp [hShort]
  · simp only [hShort, ↓reduceIte, sortByN_map_shift]
    have h1 : (((sortByN points).map fun p => (p.1, p.2 + c0)).map fun (n, _) => (n : Rat)) =
              ((sortByN points).map fun (n, _) => (n : Rat)) := by rw [List.map_map]; rfl
    have h2 : (((sortByN points).map fun p => (p.1, p.2 + c0)).map fun (n, _) => nLog2NRat n) =
              ((sortByN points).map fun (n, _) => nLog2NRat n) := by rw [List.map_map]; rfl
    have h3 : (((sortByN points).map fun p => (p.1, p.2 + c0)).map fun (n, _) => (n : Rat) * (n : Rat)) =
              ((sortByN points).map fun (n, _) => (n : Rat) * (n : Rat)) := by rw [List.map_map]; rfl
    have h4 : (((sortByN points).map fun p => (p.1, p.2 + c0)).map Prod.snd) =
              (((sortByN points).map Prod.snd).map (· + c0)) := by rw [List.map_map, List.map_map]; rfl
    have hWLen : (weightsForN ((sortByN points).map fun (n, _) => (n : Rat))).length =
                 ((sortByN points).map Prod.snd).length := by
      simp [weightsForN]
    have hWNe : weightsForN ((sortByN points).map fun (n, _) => (n : Rat)) ≠ [] := by
      intro hNil
      have hLen0 : (weightsForN ((sortByN points).map fun (n, _) => (n : Rat))).length = 0 := by rw [hNil]; rfl
      rw [hWLen, List.length_map, sortByN_length] at hLen0
      omega
    have hSwPos : 0 < (weightsForN ((sortByN points).map fun (n, _) => (n : Rat))).foldl (· + ·) 0 :=
      foldl_rat_sum_pos _ hWNe (weightsForN_pos _)
    simp only [h1, h2, h3, h4, List.length_map, wCenterRat_shift_invariant _ _ c0 hWLen hSwPos]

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
    ``guardedRejectUpper_sound,
    ``johnsonLowerMean_ge_meanRat,
    ``rejectLowerTailExact_conservative_vs_studentT,
    ``aggregateSuiteVerdict_singleton,
    ``aggregateSuiteVerdict_parity_fail_closed,
    ``aggregateSuiteVerdict_verifyFailed_blocks_win,
    ``aggregateSuiteVerdict_regression_blocks_win,
    ``aggregateSuiteVerdict_memRegression_blocks_win,
    ``aggregateSuiteVerdict_fail_closed_exitCode,
    ``aggregateSuiteVerdict_dominantWin_sound,
    ``applyVerifyGate_pass_preserves,
    ``applyVerifyGate_fail_blocks_win,
    ``effectiveBlockParams_sound,
    ``earlyStopVerdict_equiv_requires_minWin,
    ``buildLookPlan_reg_fwer_bound,
    ``buildLookPlan_win_none_below_minWin,
    ``deepestOwnedAncestor_is_owned,
    ``aggregateCctArr_eq_spec,
    ``computeOwnedAttribution_exact_conservation,
    ``collectHotCallPaths_exact_conservation,
    ``collectHotCallPaths_owner_is_owned,
    ``collectHotCallPaths_cost_pos,
    ``collectHotCallPaths_owner_in_frames,
    ``amdahl_speedup_upper_bound,
    ``wallTime_amdahl_le_onCpu_amdahl,
    ``mckenney_sum_conservation,
    ``scaleProfileIR_le_one,
    ``scaleProfileIR_total_mul_le,
    ``scaleProfileIR_total_le_upper,
    ``classifyScaling_offset_invariant
  ]
  let env ← getEnv
  for thm in attested do
    if !env.contains thm then throwError "missing theorem {thm}"
    for ax in ← Lean.collectAxioms thm do
      if !allowed.contains ax then throwError "theorem {thm} uses disallowed axiom {ax}"
  logInfo m!"Proofs verified: {attested.length} core theorems checked (standard Lean axioms only, zero sorryAx)."

end Melpomene.Proofs
