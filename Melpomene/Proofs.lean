import Lean
import Init.Data.Rat.Lemmas
import Melpomene.Stats
import Melpomene.ProfileTiming
import Melpomene.ProfileCore
import Melpomene.Scaling

namespace Melpomene.Proofs

open Melpomene.Stats Melpomene.ProfileTiming Melpomene.Profile Melpomene.Scaling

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

theorem clampRho_bounds (rho : Rat) : 0 ≤ clampRho rho ∧ clampRho rho ≤ mkRat 3 4 := by
  unfold clampRho
  have h1 : (0 : Rat) ≤ max 0 rho := by
    change 0 ≤ if 0 ≤ rho then rho else 0
    split
    · assumption
    · exact Rat.le_refl
  have h34 : (0 : Rat) ≤ mkRat 3 4 := by decide
  constructor
  · change 0 ≤ if mkRat 3 4 ≤ max 0 rho then mkRat 3 4 else max 0 rho
    split <;> assumption
  · change (if mkRat 3 4 ≤ max 0 rho then mkRat 3 4 else max 0 rho) ≤ mkRat 3 4
    split
    · exact Rat.le_refl
    · rename_i hNot; exact Rat.le_of_lt (Rat.not_le.mp hNot)

theorem dfEffFromRho_bounds (n : Nat) (rho : Rat) (df : Nat) (h : dfEffFromRho n rho = some df) :
    3 ≤ df ∧ df ≤ n - 1 := by
  unfold dfEffFromRho at h
  by_cases hLt : n < 4
  · simp [hLt] at h
  · simp only [hLt, ↓reduceIte] at h
    by_cases hFl : (((n : Rat) * ((1 - clampRho rho) / (1 + clampRho rho))).floor < 4)
    · simp [hFl] at h
    · simp only [hFl, ↓reduceIte, Option.some.injEq] at h
      have hGe3 : 3 ≤ df := by omega
      have hCr0 : 0 ≤ clampRho rho := (clampRho_bounds rho).1
      have hDenPos : (0 : Rat) < 1 + clampRho rho := by
        have := Rat.add_le_add_left (c := (1 : Rat)).mpr hCr0
        have h1 : (0 : Rat) < 1 := by decide
        rw [Rat.add_zero] at this
        exact Std.lt_of_lt_of_le h1 this
      have hNumLe : 1 - clampRho rho ≤ 1 + clampRho rho := by
        have hSub := Rat.add_le_add_left (c := (1 : Rat)).mpr (rat_neg_le_neg hCr0)
        have hAdd := Rat.add_le_add_left (c := (1 : Rat)).mpr hCr0
        have hEq1 : (1 : Rat) + -clampRho rho = 1 - clampRho rho := by grind
        rw [Rat.add_zero] at hAdd
        have hEq2 : (1 : Rat) + -0 = 1 := by grind
        rw [hEq1, hEq2] at hSub
        exact Rat.le_trans hSub hAdd
      have hFracLe1 : (1 - clampRho rho) / (1 + clampRho rho) ≤ 1 := by
        rw [Rat.div_def]
        have hMul := Rat.mul_le_mul_of_nonneg_right hNumLe (Rat.le_of_lt (Rat.inv_pos.mpr hDenPos))
        have hNz : (1 + clampRho rho) ≠ 0 := Rat.ne_of_gt hDenPos
        have hOne : (1 + clampRho rho) * (1 + clampRho rho)⁻¹ = 1 := by grind
        rw [hOne] at hMul
        exact hMul
      have hProdLe : (n : Rat) * ((1 - clampRho rho) / (1 + clampRho rho)) ≤ (n : Rat) := by
        simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hFracLe1 (Rat.natCast_nonneg (a := n))
      have hFloorLe : ((n : Rat) * ((1 - clampRho rho) / (1 + clampRho rho))).floor ≤ (n : Int) := by
        generalize hqEq : (n : Rat) * ((1 - clampRho rho) / (1 + clampRho rho)) = q at hProdLe ⊢
        have hDenPos : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
        have hDenIntPos : (0 : Int) < (q.den : Int) := Int.natCast_pos.mpr hDenPos
        have hMul := Rat.mul_le_mul_of_nonneg_right hProdLe (Rat.natCast_nonneg (a := q.den))
        have hQ : q = (q.num : Rat) / (q.den : Rat) := by
          rw [← Rat.mkRat_eq_div]
          apply Rat.ext <;> simp
        have hL : q * (q.den : Rat) = (q.num : Rat) := by
          conv => lhs; rw [hQ]
          rw [Rat.div_def]
          have hNz : (q.den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hDenPos)
          grind
        have hR : (n : Rat) * (q.den : Rat) = (((n : Int) * (q.den : Int) : Int) : Rat) := by
          push_cast; rfl
        rw [hL, hR] at hMul
        have hNumLe : q.num ≤ (n : Int) * (q.den : Int) := Rat.intCast_le_intCast.mp hMul
        unfold Rat.floor
        split
        · rename_i hD1; rw [hD1] at hNumLe; omega
        · exact Int.ediv_le_of_le_mul hDenIntPos (by omega)
      exact ⟨hGe3, by omega⟩

theorem dfEffFromRho_ge_three (n : Nat) (rho : Rat) (df : Nat) (h : dfEffFromRho n rho = some df) :
    3 ≤ df := (dfEffFromRho_bounds n rho df h).1

theorem dfEffOpt_ge_three (xs : List Rat) (df : Nat) (h : dfEffOpt xs = some df) : 3 ≤ df :=
  dfEffFromRho_ge_three xs.length (marriottPopeRho xs) df h

theorem guardedRejectLowerWithRhoDf_sound (xs : List Rat) (rho alpha : Rat) (dfCap? : Option Nat)
    (h : guardedRejectLowerWithRhoDf xs rho alpha dfCap? = true) :
    0 < alpha ∧ isDriftRho rho = false ∧ ∃ df, dfEffFromRho xs.length rho = some df ∧ 3 ≤ df ∧ df ≤ xs.length - 1 := by
  unfold guardedRejectLowerWithRhoDf at h
  by_cases hA : alpha ≤ 0
  · simp [hA] at h
  · have hPos : 0 < alpha := Rat.not_le.mp hA
    cases hD : isDriftRho rho with
    | true => simp [hD] at h
    | false =>
      simp only [hA, decide_false, hD, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
      cases hDf : dfEffFromRho xs.length rho with
      | none => simp [hDf] at h
      | some df =>
        have hb := dfEffFromRho_bounds xs.length rho df hDf
        exact ⟨hPos, rfl, df, rfl, hb.1, hb.2⟩

theorem guardedRejectUpperWithRhoDf_sound (xs : List Rat) (rho alpha : Rat) (dfCap? : Option Nat)
    (h : guardedRejectUpperWithRhoDf xs rho alpha dfCap? = true) :
    0 < alpha ∧ isDriftRho rho = false ∧ ∃ df, dfEffFromRho xs.length rho = some df ∧ 3 ≤ df ∧ df ≤ xs.length - 1 := by
  have hL := guardedRejectLowerWithRhoDf_sound (xs.map (- ·)) rho alpha dfCap? h
  simpa [List.length_map] using hL

theorem guardedRejectLowerWithRho_sound (xs : List Rat) (rho alpha : Rat)
    (h : guardedRejectLowerWithRho xs rho alpha = true) :
    0 < alpha ∧ isDriftRho rho = false ∧ ∃ df, dfEffFromRho xs.length rho = some df ∧ 3 ≤ df ∧ df ≤ xs.length - 1 :=
  guardedRejectLowerWithRhoDf_sound xs rho alpha none h

theorem guardedRejectUpperWithRho_sound (xs : List Rat) (rho alpha : Rat)
    (h : guardedRejectUpperWithRho xs rho alpha = true) :
    0 < alpha ∧ isDriftRho rho = false ∧ ∃ df, dfEffFromRho xs.length rho = some df ∧ 3 ≤ df ∧ df ≤ xs.length - 1 :=
  guardedRejectUpperWithRhoDf_sound xs rho alpha none h

theorem guardedRejectLower_sound (xs : List Rat) (alpha : Rat)
    (h : guardedRejectLower xs alpha = true) :
    0 < alpha ∧ hasDifferentialDrift xs = false ∧ ∃ df, dfEffOpt xs = some df ∧ 3 ≤ df := by
  rcases guardedRejectLowerWithRho_sound xs (marriottPopeRho xs) alpha h with ⟨h1, h2, df, h3, h4, _⟩
  exact ⟨h1, h2, df, h3, h4⟩

private theorem sumRat_map_mul (k : Rat) (xs : List Rat) :
    sumRat (xs.map (k * ·)) = k * sumRat xs := by
  induction xs with
  | nil => simp [sumRat]
  | cons h t ih => rw [List.map_cons, sumRat_cons, sumRat_cons, ih]; grind

private theorem meanRat_map_mul (k : Rat) (xs : List Rat) :
    meanRat (xs.map (k * ·)) = k * meanRat xs := by
  unfold meanRat; cases xs with
  | nil => simp
  | cons h t =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_map, sumRat_map_mul]
    rw [Rat.div_def, Rat.div_def]; grind

private theorem sampleVarRat_map_mul (k : Rat) (xs : List Rat) :
    sampleVarRat (xs.map (k * ·)) = (k * k) * sampleVarRat xs := by
  unfold sampleVarRat; dsimp only; simp only [List.length_map, meanRat_map_mul]
  split
  · simp
  · have hFold : ∀ (l : List Rat) (mu acc : Rat),
        (l.map (k * ·)).foldl (fun a x => let d := x - k * mu; a + d * d) (k * k * acc) =
        (k * k) * l.foldl (fun a x => let d := x - mu; a + d * d) acc := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons h t ih =>
        intro mu acc; simp only [List.map_cons, List.foldl_cons]
        have hEq : k * k * acc + (k * h - k * mu) * (k * h - k * mu) =
            k * k * (acc + (h - mu) * (h - mu)) := by grind
        rw [hEq]; exact ih mu _
    have h0 := hFold xs (meanRat xs) 0
    rw [Rat.mul_zero] at h0
    rw [h0, Rat.div_def, Rat.div_def]; grind

private theorem lag1AutocovRat_map_mul (k : Rat) (xs : List Rat) :
    lag1AutocovRat (xs.map (k * ·)) = (k * k) * lag1AutocovRat xs := by
  unfold lag1AutocovRat; dsimp only; simp only [List.length_map, meanRat_map_mul]
  split
  · simp
  · have hGo : ∀ (l : List Rat) (mu acc : Rat),
        lag1AutocovRat.go (k * mu) (l.map (k * ·)) (k * k * acc) =
        (k * k) * lag1AutocovRat.go mu l acc := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons h t ih =>
        intro mu acc
        cases t with
        | nil => rfl
        | cons h2 t2 =>
          simp only [List.map_cons, lag1AutocovRat.go]
          have hEq : k * k * acc + (k * h2 - k * mu) * (k * h - k * mu) =
              k * k * (acc + (h2 - mu) * (h - mu)) := by grind
          rw [hEq]; exact ih mu _
    have h0 := hGo xs (meanRat xs) 0
    rw [Rat.mul_zero] at h0
    rw [h0, Rat.div_def, Rat.div_def]; grind

/-- Exact positive-scaling invariance of `marriottPopeRho` for all series (zero or non-zero). -/
theorem marriottPopeRho_scale_pos (xs : List Rat) (k : Rat) (hk : 0 < k) :
    marriottPopeRho (xs.map (k * ·)) = marriottPopeRho xs := by
  have hkNe : k ≠ 0 := Rat.ne_of_gt hk
  have hk2Ne : k * k ≠ 0 := by
    intro h; exact hkNe (by cases Rat.mul_eq_zero.mp h <;> assumption)
  unfold marriottPopeRho; dsimp only
  simp only [List.length_map, sampleVarRat_map_mul, lag1AutocovRat_map_mul]
  by_cases hG0 : sampleVarRat xs = 0
  · simp [hG0]
  · have hScaledNe : k * k * sampleVarRat xs ≠ 0 := by
      intro h; cases Rat.mul_eq_zero.mp h with | inl h1 => exact hk2Ne h1 | inr h2 => exact hG0 h2
    simp only [beq_false_of_ne hG0, beq_false_of_ne hScaledNe, Bool.or_false]
    by_cases hLen : xs.length < 4
    · simp [hLen]
    · simp only [hLen, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hDiv : k * k * lag1AutocovRat xs / (k * k * sampleVarRat xs) =
          lag1AutocovRat xs / sampleVarRat xs := by
        rw [Rat.div_def, Rat.div_def]; grind
      rw [hDiv]

/-- Exact equivalence between integer-scaled `pairedResiduals` and rational `linearPairedDiffs`
    at `r̂ = sum(cand) / sum(base)` for ALL inputs with positive baseline sum (both zero-drift
    and non-zero differential drift). -/
theorem marriottPopeRho_pairedResiduals_eq (base cand : List Nat)
    (hPos : 0 < (base.take (min base.length cand.length)).foldl (· + ·) 0) :
    let n := min base.length cand.length
    let b := base.take n; let c := cand.take n
    let sb : Nat := b.foldl (· + ·) 0; let sc : Nat := c.foldl (· + ·) 0
    marriottPopeRho (pairedResiduals base cand) =
    marriottPopeRho (linearPairedDiffs b c (mkRat (sc : Int) sb)) := by
  dsimp only
  let n := min base.length cand.length
  let b := base.take n; let c := cand.take n
  let sb : Nat := b.foldl (· + ·) 0; let sc : Nat := c.foldl (· + ·) 0
  have hSbNe : sb ≠ 0 := Nat.ne_of_gt hPos
  have hSbPos : (0 : Rat) < (sb : Rat) := Rat.natCast_pos.mpr hPos
  have hSbRatNe : (sb : Rat) ≠ 0 := Rat.ne_of_gt hSbPos
  have hScaleEq : pairedResiduals base cand =
      (linearPairedDiffs b c (mkRat (sc : Int) sb)).map ((sb : Rat) * ·) := by
    unfold pairedResiduals linearPairedDiffs
    dsimp only
    change (if (sb == 0) = true then c.map fun (ci : Nat) => (ci : Rat)
            else (b.zip c).map fun (bi, ci) => (((sb : Int) * (ci : Int) - (sc : Int) * (bi : Int)) : Rat)) =
           ((b.zip c).map fun (bi, ci) => (ci : Rat) - mkRat (sc : Int) sb * (bi : Rat)).map ((sb : Rat) * ·)
    simp only [beq_false_of_ne hSbNe, Bool.false_eq_true, ↓reduceIte, List.map_map]
    apply List.map_congr_left
    intro p _
    rcases p with ⟨bi, ci⟩
    simp only [Function.comp_apply]
    rw [Rat.mkRat_eq_div]
    have hC1 : (((sb : Int) * (ci : Int) - (sc : Int) * (bi : Int)) : Rat) =
        (sb : Rat) * (ci : Rat) - (sc : Rat) * (bi : Rat) := by push_cast; rfl
    have hC2 : ((sc : Int) : Rat) = (sc : Rat) := Rat.intCast_natCast sc
    rw [hC1, hC2, Rat.div_def]; grind
  rw [hScaleEq]
  exact marriottPopeRho_scale_pos _ (sb : Rat) hSbPos

private theorem sum_nat_mul_ratio (r : Rat) :
    ∀ (b c : List Nat), b.length = c.length →
      (∀ (i : Nat) (hb : i < b.length) (hc : i < c.length), (c[i] : Rat) = r * (b[i] : Rat)) →
      ((c.foldl (· + ·) 0 : Nat) : Rat) = r * ((b.foldl (· + ·) 0 : Nat) : Rat) := by
  intro b; induction b with
  | nil =>
    intro c hLen _
    cases c with
    | nil => simp
    | cons _ _ => simp at hLen
  | cons bh bt ih =>
    intro c hLen hEq
    cases c with
    | nil => simp at hLen
    | cons ch ct =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [listFoldl_add_nat_shift ct ch, listFoldl_add_nat_shift bt bh]
      have h0 : (ch : Rat) = r * (bh : Rat) := hEq 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have hT := ih ct (Nat.succ.inj hLen) (fun i hb hc =>
        hEq (i + 1) (Nat.succ_lt_succ hb) (Nat.succ_lt_succ hc))
      push_cast; rw [h0, hT]; grind

private theorem scaledResiduals_all_zero (r : Rat) (sb sc : Nat) (hRatio : (sc : Rat) = r * (sb : Rat)) :
    ∀ (b c : List Nat), b.length = c.length →
      (∀ (i : Nat) (hb : i < b.length) (hc : i < c.length), (c[i] : Rat) = r * (b[i] : Rat)) →
      ∀ x ∈ (b.zip c).map (fun (bi, ci) => (((sb : Int) * (ci : Int) - (sc : Int) * (bi : Int)) : Rat)), x = 0 := by
  intro b; induction b with
  | nil => intro c _ _ x hx; simp at hx
  | cons bh bt ih =>
    intro c hLen hEq x hx
    cases c with
    | nil => simp at hLen
    | cons ch ct =>
      simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hTl
      · have h0 : (ch : Rat) = r * (bh : Rat) := hEq 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        have hCast : (((sb : Int) * (ch : Int) - (sc : Int) * (bh : Int)) : Rat) =
            (sb : Rat) * (ch : Rat) - (sc : Rat) * (bh : Rat) := by push_cast; rfl
        rw [hCast, h0, hRatio]; grind
      · exact ih ct (Nat.succ.inj hLen)
          (fun i hb hc => hEq (i + 1) (Nat.succ_lt_succ hb) (Nat.succ_lt_succ hc)) x hTl

private theorem all_zero_sumRat (xs : List Rat) (hz : ∀ x ∈ xs, x = 0) : sumRat xs = 0 := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    rw [sumRat_cons, hz h List.mem_cons_self, ih (fun y hy => hz y (List.mem_cons_of_mem h hy))]
    exact Rat.zero_add 0

private theorem all_zero_meanRat (xs : List Rat) (hz : ∀ x ∈ xs, x = 0) : meanRat xs = 0 := by
  unfold meanRat; split
  · rfl
  · rw [all_zero_sumRat xs hz, Rat.div_def, Rat.zero_mul]

private theorem all_zero_sampleVarRat (xs : List Rat) (hz : ∀ x ∈ xs, x = 0) : sampleVarRat xs = 0 := by
  unfold sampleVarRat; dsimp only; split
  · rfl
  · rw [all_zero_meanRat xs hz]
    have hFold : ∀ (l : List Rat), (∀ x ∈ l, x = 0) →
        l.foldl (fun acc x => let d := x - 0; acc + d * d) 0 = 0 := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons h t ih =>
        intro hzl
        have h0 : (0 : Rat) + (0 - 0) * (0 - 0) = 0 := by grind
        simp only [List.foldl_cons, hzl h List.mem_cons_self, h0]
        exact ih (fun y hy => hzl y (List.mem_cons_of_mem h hy))
    rw [hFold xs hz, Rat.div_def, Rat.zero_mul]

/-- Scale-invariance of `pairedResiduals` under arbitrary multiplicative common-mode drift:
    when `candᵢ = r · baseᵢ` for any positive `base` sum (e.g. a thermal ramp scaling both sides
    identically), all residuals vanish identically so `marriottPopeRho = 0` and
    `hasDifferentialDrift = false`. -/
theorem pairedResiduals_common_mode_zero (base cand : List Nat) (r : Rat)
    (hLen : base.length = cand.length)
    (hPos : 0 < base.foldl (· + ·) 0)
    (hProp : ∀ (i : Nat) (hb : i < base.length) (hc : i < cand.length), (cand[i] : Rat) = r * (base[i] : Rat)) :
    (∀ x ∈ pairedResiduals base cand, x = 0) ∧
    marriottPopeRho (pairedResiduals base cand) = 0 ∧
    hasDifferentialDrift (pairedResiduals base cand) = false := by
  have hMin : min base.length cand.length = base.length := by omega
  have hB : base.take (min base.length cand.length) = base := by rw [hMin]; exact List.take_length
  have hC : cand.take (min base.length cand.length) = cand := by rw [hMin, hLen]; exact List.take_length
  have hSumEq := sum_nat_mul_ratio r base cand hLen hProp
  have hSbNe : base.foldl (· + ·) 0 ≠ 0 := Nat.ne_of_gt hPos
  have hResidEq : pairedResiduals base cand =
      (base.zip cand).map (fun (bi, ci) =>
        ((((base.foldl (· + ·) 0 : Nat) : Int) * (ci : Int) - ((cand.foldl (· + ·) 0 : Nat) : Int) * (bi : Int)) : Rat)) := by
    unfold pairedResiduals
    simp only [hB, hC, beq_false_of_ne hSbNe, Bool.false_eq_true, ↓reduceIte]
  have hAllZero : ∀ x ∈ pairedResiduals base cand, x = 0 := by
    rw [hResidEq]
    exact scaledResiduals_all_zero r (base.foldl (· + ·) 0) (cand.foldl (· + ·) 0) hSumEq base cand hLen hProp
  have hVarZero : sampleVarRat (pairedResiduals base cand) = 0 := all_zero_sampleVarRat _ hAllZero
  have hRhoZero : marriottPopeRho (pairedResiduals base cand) = 0 := by
    unfold marriottPopeRho; simp [hVarZero]
  refine ⟨hAllZero, hRhoZero, ?_⟩
  unfold hasDifferentialDrift isDriftRho; rw [hRhoZero]; decide

private theorem list_all_const_sampleVarRat (xs : List Rat) (c : Rat) (hc : ∀ x ∈ xs, x = c) :
    sampleVarRat xs = 0 := by
  have hSum : ∀ (ys : List Rat), (∀ y ∈ ys, y = c) → sumRat ys = (ys.length : Rat) * c := by
    intro ys; induction ys with
    | nil => intro _; simp [sumRat]
    | cons h t ih =>
      intro hy
      rw [sumRat_cons, hy h List.mem_cons_self, ih (fun y hy' => hy y (List.mem_cons_of_mem h hy'))]
      have hLenCast : ((t.length + 1 : Nat) : Rat) = (t.length : Rat) + 1 := by
        rw [Rat.natCast_add]; rfl
      simp only [List.length_cons, hLenCast]
      grind
  unfold sampleVarRat
  by_cases hLt : xs.length < 2
  · simp [hLt]
  · simp only [hLt, ↓reduceIte]
    have hNe : xs.isEmpty = false := by cases xs with | nil => simp at hLt | cons _ _ => rfl
    have hLenNe : (xs.length : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
    have hMu : meanRat xs = c := by
      unfold meanRat; simp only [hNe, Bool.false_eq_true, ↓reduceIte]
      rw [hSum xs hc, Rat.div_def]
      grind
    rw [hMu]
    have hFold : ∀ (ys : List Rat), (∀ y ∈ ys, y = c) →
        ys.foldl (fun acc x => let d := x - c; acc + d * d) 0 = 0 := by
      intro ys; induction ys with
      | nil => intro _; rfl
      | cons h t ih =>
        intro hy
        have hh : h = c := hy h List.mem_cons_self
        have h0 : (0 : Rat) + (c - c) * (c - c) = 0 := by grind
        simp only [List.foldl_cons, hh, h0]
        exact ih (fun y hy' => hy y (List.mem_cons_of_mem h hy'))
    rw [hFold xs hc, Rat.div_def, Rat.zero_mul]

private theorem zip_take_min (xs ys : List Nat) :
    xs.zip ys = (xs.take (min xs.length ys.length)).zip (ys.take (min xs.length ys.length)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xt ih =>
    cases ys with
    | nil => simp
    | cons y yt =>
      have hMin : min (xt.length + 1) (yt.length + 1) = min xt.length yt.length + 1 := by omega
      simp only [List.length_cons, hMin, List.take_succ_cons, List.zip_cons_cons]
      exact congrArg ((x, y) :: ·) (ih yt)

private theorem sumRat_linearPairedDiffs (ratio : Rat) :
    ∀ (b c : List Nat), b.length = c.length →
      sumRat (linearPairedDiffs b c ratio) =
      ((c.foldl (· + ·) 0 : Nat) : Rat) - ratio * ((b.foldl (· + ·) 0 : Nat) : Rat) := by
  intro b; induction b with
  | nil =>
    intro c hLen; cases c with
    | nil => simp [linearPairedDiffs, sumRat]; grind
    | cons _ _ => simp at hLen
  | cons bh bt ih =>
    intro c hLen; cases c with
    | nil => simp at hLen
    | cons ch ct =>
      simp only [linearPairedDiffs, List.zip_cons_cons, List.map_cons, sumRat_cons,
                 List.foldl_cons, Nat.zero_add]
      rw [listFoldl_add_nat_shift ct ch, listFoldl_add_nat_shift bt bh]
      have hT := ih ct (Nat.succ.inj hLen)
      unfold linearPairedDiffs at hT
      rw [hT]; push_cast; grind

private theorem sumRat_map_shift_const (k : Rat) (xs : List Rat) :
    sumRat (xs.map fun u => k + u) = (xs.length : Rat) * k + sumRat xs := by
  induction xs with
  | nil => simp [sumRat]; grind
  | cons h t ih =>
    rw [List.map_cons, sumRat_cons, sumRat_cons, ih, List.length_cons, rat_natCast_succ]
    grind

/-- Exact zero Jensen bias: `ratioJackknifeDiffs` preserves the arithmetic-ratio paired mean
    `meanRat (linearPairedDiffs base cand ratio)` identically for all `base`, `cand`, `ratio`. -/
theorem ratioJackknifeDiffs_mean_eq_linearPairedDiffs (base cand : List Nat) (ratio : Rat) :
    meanRat (ratioJackknifeDiffs base cand ratio) = meanRat (linearPairedDiffs base cand ratio) := by
  let n := min base.length cand.length
  let b := base.take n
  let c := cand.take n
  have hLinTake : linearPairedDiffs base cand ratio = linearPairedDiffs b c ratio := by
    unfold linearPairedDiffs; rw [zip_take_min base cand]
  rw [hLinTake]
  unfold ratioJackknifeDiffs
  dsimp only
  change meanRat (if (decide (n < 2) || (b.foldl (· + ·) 0 == 0)) = true then linearPairedDiffs b c ratio else _) =
         meanRat (linearPairedDiffs b c ratio)
  split
  · rfl
  · rename_i hCond
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hCond
    rcases hCond with ⟨hGe2, _⟩
    have hBLen : b.length = n := by simp [b, n]
    have hCLen : c.length = n := by simp [c, n]
    have hZipLen : (b.zip c).length = n := by simp [List.length_zip, hBLen, hCLen]
    have hNPos : 0 < n := by omega
    have hNRatNe : (n : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hNPos)
    let sb : Nat := b.foldl (· + ·) 0
    let sc : Nat := c.foldl (· + ·) 0
    let muZ : Rat := ((sc : Rat) - ratio * (sb : Rat)) / (n : Rat)
    let us : List Rat := (b.zip c).map fun (bi, ci) =>
      let ei : Rat := (ci : Rat) - mkRat sc sb * (bi : Rat)
      let den : Rat := max (mkRat 1 20) (1 - mkRat bi sb)
      (ei * mkRat (n - 1) n) / den
    have hUsLen : us.length = n := by simp [us, hZipLen]
    have hUsNe : us.isEmpty = false := by
      cases hEq : us with
      | nil => rw [hEq] at hUsLen; simp at hUsLen; omega
      | cons _ _ => rfl
    have hMappedNe : (us.map fun u => (muZ - meanRat us) + u).isEmpty = false := by
      cases hEq : us with
      | nil => rw [hEq] at hUsLen; simp at hUsLen; omega
      | cons _ _ => rfl
    have hLinLen : (linearPairedDiffs b c ratio).length = n := by
      simp [linearPairedDiffs, hZipLen]
    have hLinNe : (linearPairedDiffs b c ratio).isEmpty = false := by
      cases hEq : linearPairedDiffs b c ratio with
      | nil => rw [hEq] at hLinLen; simp at hLinLen; omega
      | cons _ _ => rfl
    have hMeanUs : (n : Rat) * meanRat us = sumRat us := by
      unfold meanRat; simp only [hUsNe, Bool.false_eq_true, ↓reduceIte, hUsLen]
      rw [Rat.div_def]; grind
    have hRewrite : (us.map fun u => muZ + (u - meanRat us)) = us.map (fun u => (muZ - meanRat us) + u) := by
      apply List.map_congr_left; intro u _; grind
    have hLhs : meanRat (us.map fun u => muZ + (u - meanRat us)) = muZ := by
      rw [hRewrite]
      generalize hMU : meanRat us = mU at hMappedNe hMeanUs ⊢
      unfold meanRat
      simp only [hMappedNe, Bool.false_eq_true, ↓reduceIte, List.length_map, hUsLen]
      rw [sumRat_map_shift_const, hUsLen]
      have hSumEq : (n : Rat) * (muZ - mU) + sumRat us = (n : Rat) * muZ := by
        rw [← hMeanUs]; grind
      rw [hSumEq, Rat.div_def]; grind
    have hRhs : meanRat (linearPairedDiffs b c ratio) = muZ := by
      unfold meanRat
      simp only [hLinNe, Bool.false_eq_true, ↓reduceIte, hLinLen]
      rw [sumRat_linearPairedDiffs ratio b c (by rw [hBLen, hCLen])]
    exact hLhs.trans hRhs.symm

/-- Exact common-mode stall invariance of `ratioJackknifeDiffs`: whenever `candᵢ = r · baseᵢ`
    (for any positive `base` sum, arbitrary stall magnitudes, and any shift `r` vs hypothesis
    `ratio`), every jackknife residual vanishes identically so `sampleVarRat = 0` and
    `seEffSqWithRho = 0`. -/
theorem ratioJackknifeDiffs_common_mode_zero_var (base cand : List Nat) (r ratio rho : Rat)
    (hLen : base.length = cand.length)
    (hGe2 : 2 ≤ base.length)
    (hPos : 0 < base.foldl (· + ·) 0)
    (hProp : ∀ (i : Nat) (hb : i < base.length) (hc : i < cand.length), (cand[i] : Rat) = r * (base[i] : Rat)) :
    sampleVarRat (ratioJackknifeDiffs base cand ratio) = 0 ∧
    seEffSqWithRho (ratioJackknifeDiffs base cand ratio) rho = 0 := by
  have hMin : min base.length cand.length = base.length := by omega
  have hB : base.take (min base.length cand.length) = base := by rw [hMin]; exact List.take_length
  have hC : cand.take (min base.length cand.length) = cand := by rw [hMin, hLen]; exact List.take_length
  let sb : Nat := base.foldl (· + ·) 0
  let sc : Nat := cand.foldl (· + ·) 0
  have hSbNe : sb ≠ 0 := Nat.ne_of_gt hPos
  have hSumEq : (sc : Rat) = r * (sb : Rat) := sum_nat_mul_ratio r base cand hLen hProp
  have hRHat : mkRat (sc : Int) sb = r := by
    have hSbPos : (0 : Rat) < (sb : Rat) := Rat.natCast_pos.mpr hPos
    have hSbRatNe : (sb : Rat) ≠ 0 := Rat.ne_of_gt hSbPos
    have hMk : mkRat (sc : Int) sb = (sc : Rat) / (sb : Rat) := by
      have hInt : ((sc : Int) : Rat) = (sc : Rat) := rfl
      rw [← hInt, Rat.mkRat_eq_div]
    rw [hMk, hSumEq, Rat.div_def]
    grind
  have hUsZero : ∀ (bs cs : List Nat), bs.length = cs.length →
      (∀ (i : Nat) (hb : i < bs.length) (hc : i < cs.length), (cs[i] : Rat) = r * (bs[i] : Rat)) →
      ∀ u ∈ (bs.zip cs).map (fun (bi, ci) =>
        let ei : Rat := (ci : Rat) - r * (bi : Rat)
        let den : Rat := max (mkRat 1 20) (1 - mkRat (bi : Int) sb)
        (ei * mkRat ((base.length : Int) - 1) base.length) / den), u = 0 := by
    intro bs; induction bs with
    | nil => intro cs hL _ u hu; simp at hu
    | cons bh bt ih =>
      intro cs hL hP u hu
      cases cs with
      | nil => simp at hL
      | cons ch ct =>
        simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hu
        rcases hu with rfl | huT
        · have h0 := hP 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero] at h0
          rw [h0]; simp [Rat.sub_self, Rat.zero_mul, Rat.div_def]
        · exact ih ct (Nat.succ.inj hL)
            (fun i hb hc => by
              have hi := hP (i + 1) (Nat.succ_lt_succ hb) (Nat.succ_lt_succ hc)
              simpa only [List.getElem_cons_succ] using hi) u huT
  have hNotLt2 : ¬ (base.length < 2) := by omega
  let muZ : Rat := ((sc : Rat) - ratio * (sb : Rat)) / (base.length : Rat)
  have hAllConst : ∀ x ∈ ratioJackknifeDiffs base cand ratio, x = muZ := by
    intro x hx
    unfold ratioJackknifeDiffs at hx
    dsimp only at hx
    rw [hB, hC, hMin] at hx
    have hCond : (decide (base.length < 2) || sb == 0) = false := by
      simp [hNotLt2, beq_false_of_ne hSbNe]
    change x ∈ (if (decide (base.length < 2) || sb == 0) = true then linearPairedDiffs base cand ratio else _) at hx
    rw [hCond] at hx
    simp only [Bool.false_eq_true, ↓reduceIte] at hx
    change x ∈ (let us := (base.zip cand).map (fun (bi, ci) =>
      let ei : Rat := (ci : Rat) - mkRat (sc : Int) sb * (bi : Rat)
      let den : Rat := max (mkRat 1 20) (1 - mkRat (bi : Int) sb)
      (ei * mkRat ((base.length : Int) - 1) base.length) / den);
      us.map fun u => muZ + (u - meanRat us)) at hx
    rw [hRHat] at hx
    dsimp only at hx
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    have hUZ := hUsZero base cand hLen hProp
    have hU0 : u = 0 := hUZ u hu
    have hMeanU : meanRat ((base.zip cand).map (fun (bi, ci) =>
        let ei : Rat := (ci : Rat) - r * (bi : Rat)
        let den : Rat := max (mkRat 1 20) (1 - mkRat (bi : Int) sb)
        (ei * mkRat ((base.length : Int) - 1) base.length) / den)) = 0 := by
      have hSum0 : ∀ (ys : List Rat), (∀ y ∈ ys, y = 0) → sumRat ys = 0 := by
        intro ys; induction ys with
        | nil => intro _; rfl
        | cons h t ih =>
          intro hy; rw [sumRat_cons, hy h List.mem_cons_self, Rat.zero_add]
          exact ih (fun y hy' => hy y (List.mem_cons_of_mem h hy'))
      unfold meanRat; split
      · rfl
      · rw [hSum0 _ hUZ, Rat.div_def, Rat.zero_mul]
    rw [hU0, hMeanU]; grind
  have hVar : sampleVarRat (ratioJackknifeDiffs base cand ratio) = 0 :=
    list_all_const_sampleVarRat _ muZ hAllConst
  refine ⟨hVar, ?_⟩
  unfold seEffSqWithRho; dsimp only; split
  · rfl
  · rw [hVar, Rat.div_def, Rat.zero_mul, Rat.zero_mul]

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
  unfold johnsonLowerMean johnsonLowerMeanFromStats; dsimp only; split
  · exact Rat.le_refl
  · rename_i hCond
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Rat.not_le, Rat.not_lt] at hCond
    rcases hCond with ⟨⟨⟨⟨hLen, hG0⟩, hMu3⟩, hTc⟩, hSe⟩
    have hNPos : (0 : Rat) < (xs.length : Rat) := Rat.natCast_pos.mpr (by omega)
    have hNSqPos : (0 : Rat) < ((xs.length * xs.length : Nat) : Rat) :=
      Rat.natCast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have hDenUnbPos : (0 : Rat) < (((xs.length - 1) * (xs.length - 2) : Nat) : Rat) :=
      Rat.natCast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have hMu3UnbPos : 0 < (thirdCentralMomentRat xs * ((xs.length * xs.length : Nat) : Rat)) /
        (((xs.length - 1) * (xs.length - 2) : Nat) : Rat) := by
      rw [Rat.div_def]
      exact rat_mul_pos (rat_mul_pos hMu3 hNSqPos) (Rat.inv_pos.mpr hDenUnbPos)
    have hD1 : (0 : Rat) < 6 * sampleVarRat xs * (xs.length : Rat) :=
      rat_mul_pos (rat_mul_pos (by decide) hG0) hNPos
    have hG0SqPos : (0 : Rat) < sampleVarRat xs * sampleVarRat xs := rat_mul_pos hG0 hG0
    have hD2 : (0 : Rat) < 3 * (sampleVarRat xs * sampleVarRat xs) :=
      rat_mul_pos (by decide) hG0SqPos
    have hT1 : 0 ≤ ((thirdCentralMomentRat xs * ((xs.length * xs.length : Nat) : Rat)) /
        (((xs.length - 1) * (xs.length - 2) : Nat) : Rat)) / (6 * sampleVarRat xs * (xs.length : Rat)) :=
      rat_div_nonneg (Rat.le_of_lt hMu3UnbPos) hD1
    have hT2 : 0 ≤ (((thirdCentralMomentRat xs * ((xs.length * xs.length : Nat) : Rat)) /
        (((xs.length - 1) * (xs.length - 2) : Nat) : Rat)) * (tCritSq * seSq)) /
        (3 * (sampleVarRat xs * sampleVarRat xs)) :=
      rat_div_nonneg (rat_mul_nonneg (Rat.le_of_lt hMu3UnbPos) (rat_mul_nonneg hTc hSe)) hD2
    have hSum : 0 ≤ ((thirdCentralMomentRat xs * ((xs.length * xs.length : Nat) : Rat)) /
        (((xs.length - 1) * (xs.length - 2) : Nat) : Rat)) / (6 * sampleVarRat xs * (xs.length : Rat)) +
        (((thirdCentralMomentRat xs * ((xs.length * xs.length : Nat) : Rat)) /
        (((xs.length - 1) * (xs.length - 2) : Nat) : Rat)) * (tCritSq * seSq)) /
        (3 * (sampleVarRat xs * sampleVarRat xs)) := by
      simpa [Rat.add_zero] using rat_add_le_add hT1 hT2
    have hStep := Rat.add_le_add_left (c := meanRat xs).mpr hSum
    rw [Rat.add_zero] at hStep
    have hJGe : meanRat xs ≤
        meanRat xs + ((thirdCentralMomentRat xs * ((xs.length * xs.length : Nat) : Rat)) /
        (((xs.length - 1) * (xs.length - 2) : Nat) : Rat)) / (6 * sampleVarRat xs * (xs.length : Rat)) +
        (((thirdCentralMomentRat xs * ((xs.length * xs.length : Nat) : Rat)) /
        (((xs.length - 1) * (xs.length - 2) : Nat) : Rat)) * (tCritSq * seSq)) /
        (3 * (sampleVarRat xs * sampleVarRat xs)) := by
      have hAssoc : ∀ a b c : Rat, a + (b + c) = a + b + c := fun a b c => by grind
      rwa [hAssoc] at hStep
    have hLeMax : ∀ a b : Rat, a ≤ max a b := by
      intro a b; change a ≤ if a ≤ b then b else a
      split
      · assumption
      · exact Rat.le_refl
    exact Rat.le_trans hJGe (hLeMax _ _)

theorem rejectLowerTailWithRho_conservative_vs_studentT (xs : List Rat) (rho tCritSq : Rat)
    (hNz : seEffSqWithRho xs rho ≠ 0) (hRej : rejectLowerTailWithRho xs rho tCritSq = true) :
    meanRat xs < 0 ∧ tCritSq * seEffSqWithRho xs rho ≤ meanRat xs * meanRat xs := by
  unfold rejectLowerTailWithRho at hRej; dsimp only at hRej
  split at hRej
  · simp at hRej
  · have hBeq : (seEffSqWithRho xs rho == 0) = false := beq_false_of_ne hNz
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hRej
    rcases hRej with ⟨⟨hMuNeg, hEffNeg⟩, hGe⟩
    refine ⟨hMuNeg, ?_⟩
    have hNegLe := rat_neg_le_neg (johnsonLowerMean_ge_meanRat xs tCritSq (seEffSqWithRho xs rho))
    have hEffPos : 0 ≤ -(johnsonLowerMean xs tCritSq (seEffSqWithRho xs rho)) := by
      simpa using rat_neg_le_neg (Rat.le_of_lt hEffNeg)
    have hMuPos : 0 ≤ -(meanRat xs) := Rat.le_trans hEffPos hNegLe
    have hSq := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hNegLe hEffPos)
                             (Rat.mul_le_mul_of_nonneg_right hNegLe hMuPos)
    have h1 : (-(johnsonLowerMean xs tCritSq (seEffSqWithRho xs rho))) * (-(johnsonLowerMean xs tCritSq (seEffSqWithRho xs rho))) =
              johnsonLowerMean xs tCritSq (seEffSqWithRho xs rho) * johnsonLowerMean xs tCritSq (seEffSqWithRho xs rho) := by grind
    have h2 : (-(meanRat xs)) * (-(meanRat xs)) = meanRat xs * meanRat xs := by grind
    rw [h1, h2] at hSq
    exact Rat.le_trans hGe hSq

theorem rejectLowerTailExact_conservative_vs_studentT (xs : List Rat) (tCritSq : Rat)
    (hNz : seEffSqRat xs ≠ 0) (hRej : rejectLowerTailExact xs tCritSq = true) :
    meanRat xs < 0 ∧ tCritSq * seEffSqRat xs ≤ meanRat xs * meanRat xs :=
  rejectLowerTailWithRho_conservative_vs_studentT xs (marriottPopeRho xs) tCritSq hNz hRej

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

theorem applyMemoryGate_preserves_higher_priority (v : Verdict) (b c cap floor : Nat)
    (hHigh : v = .parityMismatch ∨ (∃ g, v = .verifyFailed g) ∨ v = .regression ∨ (∃ d, v = .memRegression d)) :
    applyMemoryGate v b c cap floor = v := by
  rcases hHigh with rfl | ⟨g, rfl⟩ | rfl | ⟨d, rfl⟩ <;> rfl

theorem applyMemoryGate_promotes_on_exceed (v : Verdict) (b c cap floor : Nat)
    (hLow : v = .dominantWin ∨ v = .provisionalWin ∨ v = .equivalent ∨ (∃ r, v = .inconclusive r))
    (hEx : relDeltaCeilBps b c > (cap : Int))
    (hFloor : c > b + floor) :
    applyMemoryGate v b c cap floor = .memRegression (relDeltaBps b c) ∧
    (applyMemoryGate v b c cap floor).exitCode = 4 := by
  rcases hLow with rfl | rfl | rfl | ⟨r, rfl⟩ <;>
    simp [applyMemoryGate, hEx, hFloor, Verdict.exitCode]

theorem applyMemoryGate_respects_floor (v : Verdict) (b c cap floor : Nat)
    (hWithin : c ≤ b + floor) :
    applyMemoryGate v b c cap floor = v := by
  have hNotGt : ¬ (c > b + floor) := by omega
  cases v <;> simp [applyMemoryGate, hNotGt]

theorem hasPersistentECoreSkew_iff (bp cp : Nat) :
    hasPersistentECoreSkew (some bp) (some cp) = true ↔
      (if bp ≥ cp then bp - cp else cp - bp) ≥ eCoreSkewThresholdBps := by
  unfold hasPersistentECoreSkew
  simp only [ge_iff_le, decide_eq_true_eq]

theorem hasCandDisadvantagedECoreSkew_iff (bp cp : Nat) :
    hasCandDisadvantagedECoreSkew (some bp) (some cp) = true ↔
      cp + eCoreSkewThresholdBps ≤ bp := by
  unfold hasCandDisadvantagedECoreSkew
  simp only [decide_eq_true_eq]

theorem applyECoreGate_skew_blocks_perf_verdicts (v : Verdict) (bp? cp? : Option Nat)
    (hSkew : hasPersistentECoreSkew bp? cp? = true) :
    let out := applyECoreGate v bp? cp?
    out ≠ .dominantWin ∧ out ≠ .provisionalWin ∧ out ≠ .equivalent := by
  unfold applyECoreGate
  cases v with
  | regression =>
    by_cases hD : hasCandDisadvantagedECoreSkew bp? cp? <;> simp [hD]
  | _ => simp [hSkew]

theorem applyECoreGate_cand_disadvantaged_blocks_regression (bp? cp? : Option Nat)
    (hDis : hasCandDisadvantagedECoreSkew bp? cp? = true) :
    applyECoreGate .regression bp? cp? = .inconclusive "e_core_skew" := by
  simp [applyECoreGate, hDis]

theorem applyECoreGate_preserves_regression_when_cand_advantaged (bp cp : Nat) (hLe : bp ≤ cp) :
    applyECoreGate .regression (some bp) (some cp) = .regression := by
  unfold applyECoreGate hasCandDisadvantagedECoreSkew eCoreSkewThresholdBps
  have hNot : ¬ (cp + 300 ≤ bp) := by omega
  simp [hNot]

theorem applyECoreGate_preserves_inconclusive (r : String) (bp? cp? : Option Nat) :
    applyECoreGate (.inconclusive r) bp? cp? = .inconclusive r := rfl

theorem applyECoreGate_preserves_correctness (v : Verdict) (bp? cp? : Option Nat)
    (hCorr : v = .parityMismatch ∨ (∃ g, v = .verifyFailed g) ∨ (∃ d, v = .memRegression d)) :
    applyECoreGate v bp? cp? = v := by
  rcases hCorr with rfl | ⟨g, rfl⟩ | ⟨d, rfl⟩ <;> rfl

theorem applyECoreGateForMetric_ecore_sensitive (m : CompareMetric) (v : Verdict)
    (bp? cp? : Option Nat) (hSens : m = .wall ∨ m = .cycles ∨ m = .user) :
    applyECoreGateForMetric m v bp? cp? = applyECoreGate v bp? cp? := by
  rcases hSens with rfl | rfl | rfl <;> rfl

theorem applyECoreGateForMetric_invariant_preserves (m : CompareMetric) (v : Verdict)
    (bp? cp? : Option Nat) (hInv : m = .instructions ∨ m = .minorFaults) :
    applyECoreGateForMetric m v bp? cp? = v := by
  rcases hInv with rfl | rfl <;> rfl

theorem compareMetric_parseNormalized?_asStr (m : CompareMetric) :
    CompareMetric.parseNormalized? m.asStr = some m := by
  cases m <;> rfl

theorem hasAsymmetricInvolCtxSwitches_symmetric (n : Nat) :
    hasAsymmetricInvolCtxSwitches (some n) (some n) = false := by
  unfold hasAsymmetricInvolCtxSwitches involCtxSkewMinPeak involCtxSkewRatio
  simp only [Nat.max_self, Nat.min_self]
  by_cases h : n ≥ 50 <;> simp <;> omega

theorem hasAsymmetricInvolCtxSwitches_below_peak (a b : Nat)
    (ha : a < involCtxSkewMinPeak) (hb : b < involCtxSkewMinPeak) :
    hasAsymmetricInvolCtxSwitches (some a) (some b) = false := by
  unfold hasAsymmetricInvolCtxSwitches involCtxSkewMinPeak at *
  have hMax : max a b < 50 := Nat.max_lt.mpr ⟨ha, hb⟩
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  left; omega

theorem hasAsymmetricInvolCtxSwitches_comm (a b : Option Nat) :
    hasAsymmetricInvolCtxSwitches a b = hasAsymmetricInvolCtxSwitches b a := by
  cases a <;> cases b <;> simp [hasAsymmetricInvolCtxSwitches, Nat.max_comm, Nat.min_comm]

theorem hasMissingChildPmuCounters_none (userNs : Nat) :
    hasMissingChildPmuCounters userNs none = false := rfl

theorem hasMissingChildPmuCounters_below_min (userNs : Nat) (cycles? : Option Nat)
    (hLt : userNs < missingChildPmuMinUserNs) :
    hasMissingChildPmuCounters userNs cycles? = false := by
  cases cycles? with
  | none => rfl
  | some _ =>
    unfold hasMissingChildPmuCounters missingChildPmuMinUserNs at *
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; left; omega

theorem hasMissingChildPmuCounters_normal_clock (userNs c : Nat) (hNorm : userNs ≤ c * 2) :
    hasMissingChildPmuCounters userNs (some c) = false := by
  unfold hasMissingChildPmuCounters
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right; omega

theorem hasMissingChildPmuCounters_iff (userNs : Nat) (cycles? : Option Nat) :
    hasMissingChildPmuCounters userNs cycles? = true ↔
    ∃ c, cycles? = some c ∧ missingChildPmuMinUserNs ≤ userNs ∧ 0 < c ∧ c * 2 < userNs := by
  cases cycles? with
  | none =>
    unfold hasMissingChildPmuCounters
    constructor
    · intro h; cases h
    · intro h; rcases h with ⟨_, hEq, _⟩; cases hEq
  | some c =>
    unfold hasMissingChildPmuCounters
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      rcases h with ⟨⟨hMin, hPos⟩, hRatio⟩
      exact ⟨c, rfl, hMin, hPos, hRatio⟩
    · intro h
      rcases h with ⟨c', hEq, hMin, hPos, hRatio⟩
      cases hEq
      exact ⟨⟨hMin, hPos⟩, hRatio⟩

theorem effectiveBlockParamsWithOverrides_default_eq (uMax minWin : Nat) (isJit : Bool) :
    effectiveBlockParamsWithOverrides uMax minWin isJit false false =
    effectiveBlockParams uMax minWin isJit := rfl

theorem effectiveBlockParamsWithOverrides_sound (uMax minWin : Nat)
    (isJit uMaxExplicit minWinExplicit : Bool) :
    let (u, m) := effectiveBlockParamsWithOverrides uMax minWin isJit uMaxExplicit minWinExplicit
    4 ≤ u ∧ uMax ≤ u ∧ minWin ≤ m ∧ m ≤ u := by
  cases isJit <;> cases uMaxExplicit <;> cases minWinExplicit <;>
    simp [effectiveBlockParamsWithOverrides] <;> omega

theorem effectiveBlockParamsWithOverrides_respects_explicit_uMax (uMax minWin : Nat)
    (isJit minWinExplicit : Bool) (hGe : minWin ≤ uMax) :
    (effectiveBlockParamsWithOverrides uMax minWin isJit true minWinExplicit).1 = max 4 uMax := by
  cases isJit <;> cases minWinExplicit <;> simp [effectiveBlockParamsWithOverrides] <;> omega

theorem effectiveBlockParamsWithOverrides_respects_explicit_minWin (uMax minWin : Nat)
    (isJit uMaxExplicit : Bool) :
    (effectiveBlockParamsWithOverrides uMax minWin isJit uMaxExplicit true).2 = minWin := by
  cases isJit <;> cases uMaxExplicit <;> simp [effectiveBlockParamsWithOverrides]

theorem effectiveBlockParamsWithOverrides_jit_no_premature_win (uMax minWin : Nat)
    (uMaxExplicit : Bool) :
    let (u, m) := effectiveBlockParamsWithOverrides uMax minWin true uMaxExplicit false
    min u 32 ≤ m := by
  cases uMaxExplicit <;> simp [effectiveBlockParamsWithOverrides] <;> omega

theorem effectiveBlockParams_sound (uMax minWin : Nat) (isJit : Bool) :
    let (u, m) := effectiveBlockParams uMax minWin isJit
    4 ≤ u ∧ uMax ≤ u ∧ minWin ≤ m ∧ m ≤ u ∧ (isJit = true → 32 ≤ m) := by
  cases isJit <;> simp [effectiveBlockParams, effectiveBlockParamsWithOverrides] <;> omega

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
        exact decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hEq).1).1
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

private theorem holmStepOnce_length (n : Nat) (alpha : Rat) (rejectAt : Nat → Rat → Bool)
    (rej : List Bool) (hLen : rej.length = n) :
    (holmStepOnce n alpha rejectAt rej).length = n := by
  unfold holmStepOnce
  dsimp only
  split
  · exact hLen
  · simp

private theorem holmStepDown_go_length (n : Nat) (alpha : Rat) (rejectAt : Nat → Rat → Bool) :
    ∀ (fuel : Nat) (rej : List Bool), rej.length = n →
      (holmStepDown.go n alpha rejectAt fuel rej).length = n := by
  intro fuel
  induction fuel with
  | zero => intro rej hLen; exact hLen
  | succ f ih =>
    intro rej hLen
    unfold holmStepDown.go
    dsimp only
    split
    · exact hLen
    · exact ih _ (holmStepOnce_length n alpha rejectAt rej hLen)

theorem holmStepDown_length (n : Nat) (alpha : Rat) (rejectAt : Nat → Rat → Bool) :
    (holmStepDown n alpha rejectAt).length = n := by
  unfold holmStepDown
  exact holmStepDown_go_length n alpha rejectAt n (List.replicate n false) (List.length_replicate)

private theorem holmStepOnce_mono (n : Nat) (alpha : Rat) (rejectAt : Nat → Rat → Bool)
    (rej : List Bool) (i : Nat) (hi : i < n) (hTrue : rej.getD i false = true) :
    (holmStepOnce n alpha rejectAt rej).getD i false = true := by
  unfold holmStepOnce
  dsimp only
  split
  · exact hTrue
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hi,
      Option.map_some, Option.getD_some]
    rw [← List.getD_eq_getElem?_getD, hTrue]
    rfl

private theorem holmStepDown_go_mono (n : Nat) (alpha : Rat) (rejectAt : Nat → Rat → Bool) :
    ∀ (fuel : Nat) (rej : List Bool) (i : Nat), i < n → rej.getD i false = true →
      (holmStepDown.go n alpha rejectAt fuel rej).getD i false = true := by
  intro fuel
  induction fuel with
  | zero => intro rej i _ hTrue; exact hTrue
  | succ f ih =>
    intro rej i hi hTrue
    unfold holmStepDown.go
    dsimp only
    split
    · exact hTrue
    · exact ih _ i hi (holmStepOnce_mono n alpha rejectAt rej i hi hTrue)

theorem holmStepDown_dominates_bonferroni (n : Nat) (alpha : Rat) (rejectAt : Nat → Rat → Bool)
    (i : Nat) (hi : i < n) (hBonf : rejectAt i (alpha / (n : Rat)) = true) :
    (holmStepDown n alpha rejectAt).getD i false = true := by
  cases n with
  | zero => omega
  | succ m =>
    unfold holmStepDown
    unfold holmStepDown.go
    dsimp only
    have hCount0 : (List.replicate (m + 1) false).count true = 0 := by
      simp [List.count_replicate]
    have hStep : (holmStepOnce (m + 1) alpha rejectAt (List.replicate (m + 1) false)).getD i false = true := by
      unfold holmStepOnce
      dsimp only
      rw [hCount0, Nat.sub_zero]
      have hNe : (m + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero m)
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range, hi, Option.map_some, Option.getD_some,
        hBonf, Bool.or_true]
    split
    · rename_i hEq
      have hEq' : holmStepOnce (m + 1) alpha rejectAt (List.replicate (m + 1) false) =
          List.replicate (m + 1) false := beq_iff_eq.mp hEq
      rw [← hEq']; exact hStep
    · exact holmStepDown_go_mono (m + 1) alpha rejectAt m _ i hi hStep

private theorem list_count_true_eq_filter_range (rej : List Bool) :
    rej.count true = ((List.range rej.length).filter fun i => rej.getD i false).length := by
  induction rej with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have hComp : (fun x => (b :: bs).getD x false) ∘ Nat.succ = (fun x => bs.getD x false) := by
      funext x; rfl
    rw [hComp]
    cases b <;> simp [ih]

private theorem disjoint_filter_length_le {α : Type} (l : List α) (p q : α → Bool)
    (hDisj : ∀ x ∈ l, p x = true → q x = false) :
    (l.filter p).length + (l.filter q).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => hDisj y (List.mem_cons_of_mem x hy))
    cases hp : p x <;> cases hq : q x
    · simp [hp, hq]; omega
    · simp [hp, hq]; omega
    · simp [hp, hq]; omega
    · exact absurd hq (by rw [hDisj x (List.mem_cons_self ..) hp]; decide)

private theorem rat_div_antitone_pos (alpha : Rat) (m0 rem : Nat)
    (hAlpha : 0 ≤ alpha) (hM0 : 0 < m0) (hLe : m0 ≤ rem) :
    alpha / (rem : Rat) ≤ alpha / (m0 : Rat) := by
  have hM0Pos : (0 : Rat) < (m0 : Rat) := Rat.natCast_pos.mpr hM0
  have hRemPos : (0 : Rat) < (rem : Rat) := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le hM0 hLe)
  have hDiff : alpha / (m0 : Rat) - alpha / (rem : Rat) =
      (alpha * ((rem : Rat) - (m0 : Rat))) / ((m0 : Rat) * (rem : Rat)) := by
    have hm : (m0 : Rat) ≠ 0 := Rat.ne_of_gt hM0Pos
    have hr : (rem : Rat) ≠ 0 := Rat.ne_of_gt hRemPos
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    grind
  have hSubNonneg : (0 : Rat) ≤ (rem : Rat) - (m0 : Rat) := by
    have hCast : (m0 : Rat) ≤ (rem : Rat) := by exact_mod_cast hLe
    have h1 := Rat.add_le_add_right (c := -(m0 : Rat)).mpr hCast
    have hL : (m0 : Rat) + -(m0 : Rat) = 0 := by grind
    have hR : (rem : Rat) + -(m0 : Rat) = (rem : Rat) - (m0 : Rat) := by grind
    rw [hL, hR] at h1
    exact h1
  have hNonneg : 0 ≤ alpha / (m0 : Rat) - alpha / (rem : Rat) := by
    rw [hDiff]
    exact rat_div_nonneg (rat_mul_nonneg hAlpha hSubNonneg) (rat_mul_pos hM0Pos hRemPos)
  have h2 := Rat.add_le_add_right (c := alpha / (rem : Rat)).mpr hNonneg
  have hL : 0 + alpha / (rem : Rat) = alpha / (rem : Rat) := by grind
  have hR : alpha / (m0 : Rat) - alpha / (rem : Rat) + alpha / (rem : Rat) = alpha / (m0 : Rat) := by grind
  rw [hL, hR] at h2
  exact h2

theorem holmStepDown_first_null_threshold (n : Nat) (alpha : Rat) (rejectAt : Nat → Rat → Bool)
    (isNull : Nat → Bool) (hAlpha : 0 ≤ alpha)
    (hM0Pos : 0 < ((List.range n).filter isNull).length)
    (hRejNull : ∃ i < n, isNull i = true ∧ (holmStepDown n alpha rejectAt).getD i false = true) :
    ∃ j < n, isNull j = true ∧ ∃ a, a ≤ alpha / (((List.range n).filter isNull).length : Rat) ∧
      rejectAt j a = true := by
  let m0 := ((List.range n).filter isNull).length
  suffices hGo : ∀ (fuel : Nat) (rej : List Bool),
      rej.length = n →
      (∀ i < n, isNull i = true → rej.getD i false = false) →
      (∃ i < n, isNull i = true ∧ (holmStepDown.go n alpha rejectAt fuel rej).getD i false = true) →
      ∃ j < n, isNull j = true ∧ ∃ a, a ≤ alpha / (m0 : Rat) ∧ rejectAt j a = true by
    apply hGo n (List.replicate n false) List.length_replicate
    · intro i hi _; simp [List.getD_eq_getElem?_getD, hi]
    · exact hRejNull
  intro fuel
  induction fuel with
  | zero =>
    intro rej _ hClean hEx
    rcases hEx with ⟨i, hi, hNull, hTrue⟩
    unfold holmStepDown.go at hTrue
    have hF := hClean i hi hNull
    rw [hF] at hTrue; cases hTrue
  | succ f ih =>
    intro rej hLen hClean hEx
    unfold holmStepDown.go at hEx
    dsimp only at hEx
    by_cases hEq : (holmStepOnce n alpha rejectAt rej == rej) = true
    · simp only [hEq, ↓reduceIte] at hEx
      rcases hEx with ⟨i, hi, hNull, hTrue⟩
      have hF := hClean i hi hNull
      rw [hF] at hTrue; cases hTrue
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hEx
      have hCountBound : m0 + rej.count true ≤ n := by
        have hDisj := disjoint_filter_length_le (List.range n) isNull (fun i => rej.getD i false)
          (fun x hx hNx => hClean x (List.mem_range.mp hx) hNx)
        rw [List.length_range] at hDisj
        have hCnt := list_count_true_eq_filter_range rej
        rw [hLen] at hCnt
        rw [hCnt]
        exact hDisj
      let next := holmStepOnce n alpha rejectAt rej
      by_cases hNextClean : ∀ i < n, isNull i = true → next.getD i false = false
      · exact ih next (holmStepOnce_length n alpha rejectAt rej hLen) hNextClean hEx
      · have hExists : ∃ j < n, isNull j = true ∧ next.getD j false = true := by
          have hNot := Classical.not_forall.mp hNextClean
          rcases hNot with ⟨j, hj⟩
          have hNot2 := Classical.not_forall.mp hj
          rcases hNot2 with ⟨hjLt, hj2⟩
          have hNot3 := Classical.not_forall.mp hj2
          rcases hNot3 with ⟨hjNull, hjNotFalse⟩
          cases hVal : next.getD j false with
          | false => exact absurd hVal hjNotFalse
          | true => exact ⟨j, hjLt, hjNull, hVal⟩
        rcases hExists with ⟨j, hjLt, hjNull, hjNext⟩
        have hRemGe : m0 ≤ n - rej.count true := by omega
        have hRemNe : (n - rej.count true == 0) = false := by
          have : 0 < n - rej.count true := by omega
          exact beq_false_of_ne (Nat.ne_of_gt this)
        have hRejJ : rej.getD j false = false := hClean j hjLt hjNull
        have hNextEval : next.getD j false = (rej.getD j false || rejectAt j (alpha / ((n - rej.count true : Nat) : Rat))) := by
          dsimp only [next]
          unfold holmStepOnce
          dsimp only
          simp [hRemNe, List.getD_eq_getElem?_getD, hjLt]
        rw [hNextEval, hRejJ, Bool.false_or] at hjNext
        exact ⟨j, hjLt, hjNull, alpha / ((n - rej.count true : Nat) : Rat),
          rat_div_antitone_pos alpha m0 (n - rej.count true) hAlpha hM0Pos hRemGe, hjNext⟩

/-- Abstract sample-space probability measure with event-inclusion monotonicity and countable
    (finite-list) sub-additivity, used to prove Holm–Bonferroni FWER directly over `holmStepDown`. -/
structure SampleProb (Ω : Type) where
  prob    : (Ω → Prop) → Rat
  mono    : ∀ (e1 e2 : Ω → Prop), (∀ ω, e1 ω → e2 ω) → prob e1 ≤ prob e2
  unionLe : ∀ (es : List (Ω → Prop)), prob (fun ω => ∃ e ∈ es, e ω) ≤ sumRat (es.map prob)

/-- Exact Holm–Bonferroni family-wise error rate bound under arbitrary dependence, proved
    directly over `holmStepDown`: for any monotone test family `rejectAt` where each true null
    `j` is level-valid at `alpha / m0`, the probability that `holmStepDown` rejects any true
    null is at most `alpha`. -/
theorem holmStepDown_fwer_bound {Ω : Type} (P : SampleProb Ω) (n : Nat) (alpha : Rat)
    (rejectAt : Ω → Nat → Rat → Bool) (isNull : Nat → Bool)
    (hAlpha : 0 ≤ alpha)
    (hM0Pos : 0 < ((List.range n).filter isNull).length)
    (hMono : ∀ ω i a1 a2, a1 ≤ a2 → rejectAt ω i a1 = true → rejectAt ω i a2 = true)
    (hCalib : ∀ j < n, isNull j = true →
      P.prob (fun ω => rejectAt ω j (alpha / (((List.range n).filter isNull).length : Rat)) = true) ≤
      alpha / (((List.range n).filter isNull).length : Rat)) :
    P.prob (fun ω => ∃ i < n, isNull i = true ∧ (holmStepDown n alpha (rejectAt ω)).getD i false = true) ≤
    alpha := by
  let nulls := (List.range n).filter isNull
  let m0 := nulls.length
  let nullEvents : List (Ω → Prop) :=
    nulls.map fun j => fun ω => rejectAt ω j (alpha / (m0 : Rat)) = true
  have hSub : ∀ ω,
      (∃ i < n, isNull i = true ∧ (holmStepDown n alpha (rejectAt ω)).getD i false = true) →
      (∃ e ∈ nullEvents, e ω) := by
    intro ω hEx
    rcases holmStepDown_first_null_threshold n alpha (rejectAt ω) isNull hAlpha hM0Pos hEx with
      ⟨j, hjLt, hjNull, a, haLe, hRej⟩
    have hjMem : j ∈ nulls := List.mem_filter.mpr ⟨List.mem_range.mpr hjLt, hjNull⟩
    refine ⟨(fun ω' => rejectAt ω' j (alpha / (m0 : Rat)) = true), ?_, hMono ω j a _ haLe hRej⟩
    exact List.mem_map.mpr ⟨j, hjMem, rfl⟩
  have h1 := P.mono _ _ hSub
  have h2 := P.unionLe nullEvents
  have h3 : sumRat (nullEvents.map P.prob) ≤ sumRat (List.replicate m0 (alpha / (m0 : Rat))) := by
    apply sumRat_le_of_pointwise (by simp [nullEvents, m0])
    intro idx hx hy
    have hIdx : idx < nulls.length := by simpa [nullEvents] using hx
    have hjMem : nulls[idx] ∈ nulls := List.getElem_mem hIdx
    have hjProp := List.mem_filter.mp hjMem
    have hjLt : nulls[idx] < n := List.mem_range.mp hjProp.1
    have hjNull : isNull nulls[idx] = true := hjProp.2
    simpa [nullEvents, List.getElem_map, List.getElem_replicate] using hCalib nulls[idx] hjLt hjNull
  rw [sumRat_replicate] at h3
  have hNz : (m0 : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hM0Pos)
  have hEq : (m0 : Rat) * (alpha / (m0 : Rat)) = alpha := by rw [Rat.div_def]; grind
  rw [hEq] at h3
  exact Rat.le_trans h1 (Rat.le_trans h2 h3)

private theorem assignFinalWinAlpha_map_alphaReg (finalAlpha? : Option Rat) (ps : List LookPlan) :
    (assignFinalWinAlpha finalAlpha? ps).map LookPlan.alphaReg = ps.map LookPlan.alphaReg := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons p2 rest2 => simp [assignFinalWinAlpha, ih]

private theorem assignFinalWinAlpha_sum_alphaWin (finalAlpha? : Option Rat) (ps : List LookPlan)
    (hNonneg : ∀ a, finalAlpha? = some a → 0 ≤ a) :
    sumRat ((assignFinalWinAlpha finalAlpha? ps).filterMap LookPlan.alphaWin?) ≤
    finalAlpha?.getD 0 := by
  induction ps with
  | nil =>
    cases finalAlpha? with
    | none => exact Rat.le_refl
    | some a => simpa [assignFinalWinAlpha, sumRat] using hNonneg a rfl
  | cons p rest ih =>
    cases rest with
    | nil =>
      cases finalAlpha? with
      | none => simp [assignFinalWinAlpha, sumRat]
      | some a => simp [assignFinalWinAlpha, sumRat, Rat.zero_add]
    | cons p2 rest2 =>
      simpa [assignFinalWinAlpha] using ih

private theorem buildLookPlan_win_fwer_le (uMax minWin : Nat) (alpha : Rat) (batchK : PosNat)
    (hPos : 0 < uMax) (hAlpha : 0 ≤ alpha) :
    sumRat ((buildLookPlan uMax minWin alpha batchK).filterMap LookPlan.alphaWin?) ≤
    alpha / (batchK.val : Rat) := by
  unfold buildLookPlan
  dsimp only
  let winLooks := buildWinLooks uMax minWin
  let winSpends := kimDeMetsSchedule alpha batchK winLooks uMax
  have hWinLen : winSpends.length = winLooks.length :=
    kimDeMetsSchedule_go_length alpha batchK uMax 0 winLooks
  have hWinLast : winLooks.getLastD 0 = uMax := by
    have hFilterLast : ∀ (l : List Nat) (p : Nat → Bool),
        l ≠ [] → p (l.getLastD 0) = true → (l.filter p).getLastD 0 = l.getLastD 0 := by
      intro l p
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons x xs ih =>
        cases xs with
        | nil =>
          intro _ hp
          simp only [List.getLastD_cons, List.getLastD_nil] at hp ⊢
          simp [hp]
        | cons y ys =>
          intro _ hp
          have hSub : (x :: y :: ys).getLastD 0 = (y :: ys).getLastD 0 := rfl
          rw [hSub] at hp ⊢
          have hIh := ih (List.cons_ne_nil y ys) hp
          have hNonEmpty : (y :: ys).filter p ≠ [] := by
            intro hNil
            have hMem : (y :: ys).getLastD 0 ∈ (y :: ys) := by
              have hRec : ∀ (a : Nat) (tl : List Nat), (a :: tl).getLastD 0 ∈ a :: tl := by
                intro a tl; induction tl generalizing a with
                | nil => simp
                | cons b bs ih2 => exact List.mem_cons_of_mem a (ih2 b)
              exact hRec y ys
            have hInF : (y :: ys).getLastD 0 ∈ (y :: ys).filter p := List.mem_filter.mpr ⟨hMem, hp⟩
            rw [hNil] at hInF; cases hInF
          cases hpx : p x with
          | false =>
            rw [List.filter_cons, hpx]; exact hIh
          | true =>
            rw [List.filter_cons, hpx]
            cases hf : (y :: ys).filter p with
            | nil => exact absurd hf hNonEmpty
            | cons z zs =>
              rw [hf] at hIh
              exact hIh
    have hAllLe : ∀ x ∈ buildAllLooks uMax, x ≤ uMax := by
      unfold buildAllLooks
      split
      · simp
      · split
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega
        · split
          · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega
          · split
            · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega
            · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega
    have hAllNe : buildAllLooks uMax ≠ [] := by
      unfold buildAllLooks
      split
      · exact List.cons_ne_nil _ _
      · split
        · exact List.cons_ne_nil _ _
        · split
          · exact List.cons_ne_nil _ _
          · split <;> exact List.cons_ne_nil _ _
    unfold winLooks buildWinLooks
    dsimp only
    split
    · rfl
    · rename_i hNotEmpty
      have hEx : ∃ x ∈ buildAllLooks uMax, minWin ≤ x := by
        cases hf : (buildAllLooks uMax).filter (fun x => decide (x ≥ minWin)) with
        | nil => simp [hf] at hNotEmpty
        | cons z zs =>
          have hz : z ∈ (buildAllLooks uMax).filter (fun x => decide (x ≥ minWin)) := by
            rw [hf]; exact List.mem_cons_self ..
          rcases List.mem_filter.mp hz with ⟨hzMem, hzGe⟩
          exact ⟨z, hzMem, decide_eq_true_eq.mp hzGe⟩
      rcases hEx with ⟨x, hxMem, hxGe⟩
      have huGe : minWin ≤ uMax := Nat.le_trans hxGe (hAllLe x hxMem)
      have hLast := buildAllLooks_getLastD uMax
      have hpLast : decide ((buildAllLooks uMax).getLastD 0 ≥ minWin) = true := by
        rw [hLast]; exact decide_eq_true_eq.mpr huGe
      rw [hFilterLast (buildAllLooks uMax) (fun x => decide (x ≥ minWin)) hAllNe hpLast, hLast]
  have hSpendsNonneg : ∀ s ∈ winSpends, 0 ≤ s := by
    intro s hs
    have hGo : ∀ (prev : Nat) (ls : List Nat),
        (∀ x ∈ ls, prev ≤ x) → List.Pairwise (· ≤ ·) ls →
        ∀ r ∈ kimDeMetsSchedule.go alpha batchK uMax prev ls, 0 ≤ r := by
      intro prev ls
      induction ls generalizing prev with
      | nil => intro _ _ r hr; cases hr
      | cons x xs ih =>
        intro hGe hPw r hr
        simp only [kimDeMetsSchedule.go, List.mem_cons] at hr
        rcases hr with rfl | hrTail
        · exact kimDeMetsSpend_nonneg alpha batchK prev x uMax hAlpha (hGe x (List.mem_cons_self ..))
        · cases hPw with
          | cons hHead hTail => exact ih x hHead hTail r hrTail
    have hSorted : List.Pairwise (· ≤ ·) winLooks := by
      have hAllSorted : List.Pairwise (· ≤ ·) (buildAllLooks uMax) := by
        unfold buildAllLooks
        split
        · simp
        · split
          · simp; omega
          · split
            · simp; omega
            · split
              · simp; omega
              · simp; omega
      unfold winLooks buildWinLooks
      dsimp only
      split
      · simp
      · exact hAllSorted.filter _
    exact hGo 0 winLooks (fun _ _ => Nat.zero_le _) hSorted s hs
  have hFilterSub : ∀ (us : List (Nat × Rat)) (wm : List (Nat × Rat)),
      List.Pairwise (· ≠ ·) (us.map Prod.fst) →
      (∀ p ∈ wm, 0 ≤ p.2) →
      sumRat (us.filterMap fun p => if p.1 >= minWin then (wm.find? (fun q => q.1 == p.1)).map Prod.snd else none) ≤
      sumRat (wm.map Prod.snd) := by
    intro us
    induction us with
    | nil =>
      intro wm _ hNn
      have hSumNn : ∀ (ls : List Rat), (∀ x ∈ ls, 0 ≤ x) → 0 ≤ sumRat ls := by
        intro ls; induction ls with
        | nil => intro _; exact Rat.le_refl
        | cons x xs ih =>
          intro h; rw [sumRat_cons]
          have hAdd := rat_add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
          simpa [Rat.zero_add] using hAdd
      exact hSumNn _ (fun x hx => by rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hNn p hp)
    | cons u rest ih =>
      intro wm hNodup hNn
      cases hNodup with
      | cons hNeRest hPwRest =>
        by_cases hHit : u.1 >= minWin
        · cases hFind : wm.find? (fun q => q.1 == u.1) with
          | none =>
            simpa [hHit, hFind] using ih wm hPwRest hNn
          | some q =>
            have hqEq : (q.1 == u.1) = true := by simpa using List.find?_some hFind
            have hqFst : q.1 = u.1 := beq_iff_eq.mp hqEq
            have hqMem : q ∈ wm := List.mem_of_find?_eq_some hFind
            let wm' := wm.erase q
            have hSubRest :
                rest.filterMap (fun p => if p.1 >= minWin then (wm.find? (fun r => r.1 == p.1)).map Prod.snd else none) =
                rest.filterMap (fun p => if p.1 >= minWin then (wm'.find? (fun r => r.1 == p.1)).map Prod.snd else none) := by
              have hErase : ∀ (l : List (Nat × Rat)) (k : Nat),
                  (q.1 == k) = false → (l.erase q).find? (fun r => r.1 == k) = l.find? (fun r => r.1 == k) := by
                intro l k hqp
                induction l with
                | nil => rfl
                | cons hd tl ihL =>
                  cases hHd : (hd == q) with
                  | true =>
                    have hEqHd : hd = q := beq_iff_eq.mp hHd
                    simp [hEqHd, hqp]
                  | false =>
                    rw [List.erase_cons, hHd]
                    simp only [Bool.false_eq_true, ↓reduceIte, List.find?_cons]
                    cases hP : (hd.1 == k) <;> simp [ihL]
              have hCongr : ∀ (rs : List (Nat × Rat)),
                  (∀ p ∈ rs, u.1 ≠ p.1) →
                  rs.filterMap (fun p => if p.1 >= minWin then (wm.find? (fun r => r.1 == p.1)).map Prod.snd else none) =
                  rs.filterMap (fun p => if p.1 >= minWin then (wm'.find? (fun r => r.1 == p.1)).map Prod.snd else none) := by
                intro rs
                induction rs with
                | nil => intro _; rfl
                | cons hd tl ihR =>
                  intro hNe
                  have hqp : (q.1 == hd.1) = false := beq_false_of_ne (hqFst ▸ hNe hd (List.mem_cons_self ..))
                  have hF := hErase wm hd.1 hqp
                  simp only [List.filterMap_cons, wm', hF]
                  rw [ihR (fun p hp => hNe p (List.mem_cons_of_mem hd hp))]
              exact hCongr rest (fun p hp => hNeRest p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
            have hEraseSum : sumRat (wm.map Prod.snd) = q.2 + sumRat (wm'.map Prod.snd) := by
              have hAux : ∀ (l : List (Nat × Rat)), q ∈ l →
                  sumRat (l.map Prod.snd) = q.2 + sumRat ((l.erase q).map Prod.snd) := by
                intro l hMem
                induction l with
                | nil => cases hMem
                | cons hd tl ihL =>
                  cases hHd : (hd == q) with
                  | true =>
                    have hEqHd : hd = q := beq_iff_eq.mp hHd
                    simp [hEqHd, sumRat_cons]
                  | false =>
                    have hNeHd : hd ≠ q := fun h => by rw [beq_iff_eq.mpr h] at hHd; cases hHd
                    have hInTl : q ∈ tl := (List.mem_cons.mp hMem).resolve_left hNeHd.symm
                    rw [List.erase_cons, hHd]
                    simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, sumRat_cons]
                    rw [ihL hInTl, ← Rat.add_assoc, Rat.add_comm hd.2 q.2, Rat.add_assoc]
              exact hAux wm hqMem
            have hNn' : ∀ p ∈ wm', 0 ≤ p.2 := fun p hp => hNn p (List.mem_of_mem_erase hp)
            have hTailLe := ih wm' hPwRest hNn'
            simp only [List.filterMap_cons, hHit, ↓reduceIte, hFind, Option.map_some, sumRat_cons]
            rw [hSubRest, hEraseSum]
            exact Rat.add_le_add_left.mpr hTailLe
        · simpa [hHit] using ih wm hPwRest hNn
  have hMapFilter :
      List.filterMap LookPlan.alphaWin?
        (((buildAllLooks uMax).zip (kimDeMetsSchedule alpha batchK (buildAllLooks uMax) uMax)).map
          fun p => LookPlan.mk p.1 p.2
            (if p.1 >= minWin then ((winLooks.zip winSpends).find? (fun q => q.1 == p.1)).map Prod.snd else none)) =
      ((buildAllLooks uMax).zip (kimDeMetsSchedule alpha batchK (buildAllLooks uMax) uMax)).filterMap
        (fun p => if p.1 >= minWin then ((winLooks.zip winSpends).find? (fun q => q.1 == p.1)).map Prod.snd else none) := by
    rw [List.filterMap_map]; rfl
  rw [hMapFilter]
  have hAllNodup : List.Pairwise (· ≠ ·) (buildAllLooks uMax) := by
    unfold buildAllLooks
    split
    · simp
    · split
      · simp; omega
      · split
        · simp; omega
        · split
          · simp; omega
          · simp; omega
  have hZipFst : (((buildAllLooks uMax).zip (kimDeMetsSchedule alpha batchK (buildAllLooks uMax) uMax)).map Prod.fst) =
      buildAllLooks uMax := by
    have hLen := kimDeMetsSchedule_go_length alpha batchK uMax 0 (buildAllLooks uMax)
    exact List.map_fst_zip (Nat.le_of_eq hLen.symm)
  have hStep := hFilterSub _ (winLooks.zip winSpends) (by rw [hZipFst]; exact hAllNodup)
    (fun p hp => hSpendsNonneg p.2 (List.of_mem_zip hp).2)
  have hZipSnd : (winLooks.zip winSpends).map Prod.snd = winSpends :=
    List.map_snd_zip (Nat.le_of_eq hWinLen)
  rw [hZipSnd, kimDeMetsSchedule_sum alpha batchK winLooks uMax hPos hWinLast] at hStep
  exact hStep

/-- Split-α budget conservation for `buildSuiteLookPlan`: across both aggregate and per-case
    Holm–Bonferroni schedules, total sequential regression spend equals `alpha / batchK` and
    total win/equivalence spend is at most `alpha / batchK`. -/
theorem buildSuiteLookPlan_fwer_budget (uMax minWin : Nat) (alpha : Rat) (batchK : PosNat)
    (hPos : 0 < uMax) (hAlpha : 0 ≤ alpha) :
    let (aggPlans, casePlans) := buildSuiteLookPlan uMax minWin alpha batchK
    sumRat (aggPlans.map LookPlan.alphaReg) + sumRat (casePlans.map LookPlan.alphaReg) =
      alpha / (batchK.val : Rat) ∧
    sumRat (aggPlans.filterMap LookPlan.alphaWin?) + sumRat (casePlans.filterMap LookPlan.alphaWin?) ≤
      alpha / (batchK.val : Rat) := by
  unfold buildSuiteLookPlan
  dsimp only
  have hHalfNonneg : 0 ≤ alpha / 2 := rat_div_nonneg hAlpha (by decide)
  have hHalfDivNonneg : 0 ≤ alpha / 2 / (batchK.val : Rat) :=
    rat_div_nonneg hHalfNonneg (Rat.natCast_pos.mpr batchK.pos)
  have hNz : (batchK.val : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr batchK.pos)
  have hSumHalf : alpha / 2 / (batchK.val : Rat) + alpha / 2 / (batchK.val : Rat) = alpha / (batchK.val : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
  constructor
  · rw [assignFinalWinAlpha_map_alphaReg, buildLookPlan_reg_fwer_bound uMax minWin (alpha / 2) batchK hPos]
    exact hSumHalf
  · have hAgg := buildLookPlan_win_fwer_le uMax minWin (alpha / 2) batchK hPos hHalfNonneg
    have hCase := assignFinalWinAlpha_sum_alphaWin
      (if uMax ≥ minWin then some (alpha / 2 / (batchK.val : Rat)) else none)
      (buildLookPlan uMax minWin (alpha / 2) batchK)
      (fun a ha => by split at ha <;> simp_all)
    have hOptLe : (if uMax ≥ minWin then some (alpha / 2 / (batchK.val : Rat)) else none).getD 0 ≤
        alpha / 2 / (batchK.val : Rat) := by
      split
      · exact Rat.le_refl
      · exact hHalfDivNonneg
    have hCase' := Rat.le_trans hCase hOptLe
    have hComb := rat_add_le_add hAgg hCase'
    rw [hSumHalf] at hComb
    exact hComb

theorem finalizeSuiteDecision_regression_fail_closed (agg : LookEval) (caseEvals : Array SuiteCaseEval)
    (looks minWin ropeBps floorBps : Nat)
    (hReg : agg.regCert = true ∨ caseEvals.any (·.regCert) = true) :
    (finalizeSuiteDecision agg caseEvals looks minWin ropeBps floorBps).verdict = .regression := by
  unfold finalizeSuiteDecision
  have hOr : (agg.regCert || caseEvals.any (·.regCert)) = true := by
    rcases hReg with h | h <;> simp [h]
  simp [hOr]

theorem isSlowUntestable_of_two_se (zRegNeg : List Rat) (untestable : Bool)
    (hUnt : untestable = true) (hLen : zRegNeg.length ≥ 2)
    (hNeg : meanRat zRegNeg < 0)
    (hSe : sampleVarRat zRegNeg / (zRegNeg.length : Rat) = 0 ∨
           meanRat zRegNeg * meanRat zRegNeg ≥ 4 * (sampleVarRat zRegNeg / (zRegNeg.length : Rat))) :
    isSlowUntestable zRegNeg untestable = true := by
  unfold isSlowUntestable
  have hNe0 : (zRegNeg.length == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  have hNe1 : (zRegNeg.length == 1) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  simp only [hUnt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNe0, hNe1]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨hNeg, hSe⟩

theorem finalizeSuiteDecision_drift_blocks_win (agg : LookEval) (caseEvals : Array SuiteCaseEval)
    (looks minWin ropeBps floorBps : Nat) (reason : String)
    (hUntest : suiteUntestableReason? agg caseEvals = some reason) :
    let v := (finalizeSuiteDecision agg caseEvals looks minWin ropeBps floorBps).verdict
    v ≠ .dominantWin ∧ v ≠ .provisionalWin ∧ v ≠ .equivalent := by
  unfold finalizeSuiteDecision
  dsimp only
  by_cases hReg : (agg.regCert || caseEvals.any (·.regCert)) = true
  · simp [hReg]
  · simp [hReg, hUntest]

theorem finalizeSuiteDecision_agg_untestable_blocks_win (agg : LookEval) (caseEvals : Array SuiteCaseEval)
    (looks minWin ropeBps floorBps : Nat)
    (hAgg : agg.driftBlocked = true ∨ agg.dfEff = none) :
    let v := (finalizeSuiteDecision agg caseEvals looks minWin ropeBps floorBps).verdict
    v ≠ .dominantWin ∧ v ≠ .provisionalWin ∧ v ≠ .equivalent := by
  have hSome : ∃ r, suiteUntestableReason? agg caseEvals = some r := by
    unfold suiteUntestableReason?; dsimp only
    rcases hAgg with hD | hN
    · exact ⟨"differential_drift", by simp [hD]⟩
    · split
      · exact ⟨"differential_drift", rfl⟩
      · exact ⟨"insufficient_df_eff", by simp [hN]⟩
  rcases hSome with ⟨r, hr⟩
  exact finalizeSuiteDecision_drift_blocks_win agg caseEvals looks minWin ropeBps floorBps r hr

theorem finalizeSuiteDecision_slow_untestable_blocks_win (agg : LookEval) (caseEvals : Array SuiteCaseEval)
    (looks minWin ropeBps floorBps : Nat)
    (hSlow : caseEvals.any (fun c => (c.driftBlocked || c.dfEff.isNone) && c.slowUntestable) = true) :
    let v := (finalizeSuiteDecision agg caseEvals looks minWin ropeBps floorBps).verdict
    v ≠ .dominantWin ∧ v ≠ .provisionalWin ∧ v ≠ .equivalent := by
  have hSome : ∃ r, suiteUntestableReason? agg caseEvals = some r := by
    rw [Array.any_eq_true] at hSlow
    rcases hSlow with ⟨i, hi, hc⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    rcases hc with ⟨hU, hSlowU⟩
    unfold suiteUntestableReason?; dsimp only
    rcases hU with hD | hN
    · have hAnyD : caseEvals.any (fun c => c.driftBlocked && c.slowUntestable) = true :=
        Array.any_eq_true.mpr ⟨i, hi, by simp [hD, hSlowU]⟩
      exact ⟨"differential_drift", by simp [hAnyD]⟩
    · have hAnyN : caseEvals.any (fun c => c.dfEff.isNone && c.slowUntestable) = true :=
        Array.any_eq_true.mpr ⟨i, hi, by simp [hN, hSlowU]⟩
      split
      · exact ⟨"differential_drift", rfl⟩
      · exact ⟨"insufficient_df_eff", by simp [hAnyN]⟩
  rcases hSome with ⟨r, hr⟩
  exact finalizeSuiteDecision_drift_blocks_win agg caseEvals looks minWin ropeBps floorBps r hr

theorem finalizeSuiteDecision_regWarn_blocks_win (agg : LookEval) (caseEvals : Array SuiteCaseEval)
    (looks minWin ropeBps floorBps : Nat)
    (hWarn : caseEvals.any (·.regWarn) = true) :
    let v := (finalizeSuiteDecision agg caseEvals looks minWin ropeBps floorBps).verdict
    v ≠ .dominantWin ∧ v ≠ .provisionalWin ∧ v ≠ .equivalent := by
  unfold finalizeSuiteDecision
  dsimp only
  by_cases hReg : (agg.regCert || caseEvals.any (·.regCert)) = true
  · simp [hReg]
  · cases hU : suiteUntestableReason? agg caseEvals with
    | some r => simp [hReg]
    | none   => simp [hReg, hWarn]

theorem suiteEarlyStopVerdict_consistent_with_finalize (agg : LookEval) (caseEvals : Array SuiteCaseEval)
    (looks minWin ropeBps regBps floorBps : Nat) (v : Verdict)
    (hStop : suiteEarlyStopVerdict agg caseEvals minWin regBps floorBps = some v) :
    (finalizeSuiteDecision agg caseEvals looks minWin ropeBps floorBps).verdict = v := by
  unfold suiteEarlyStopVerdict at hStop
  unfold finalizeSuiteDecision
  dsimp only
  by_cases hReg : (agg.regCert || caseEvals.any (·.regCert)) = true
  · simp [hReg] at hStop ⊢
    cases hStop; rfl
  · simp only [hReg, Bool.false_eq_true, ↓reduceIte] at hStop ⊢
    cases hU : suiteUntestableReason? agg caseEvals with
    | some r => simp [hU] at hStop
    | none =>
      simp only [hU, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hStop ⊢
      by_cases hWarn : caseEvals.any (·.regWarn) = true
      · simp [hWarn] at hStop
      · simp only [hWarn, Bool.false_eq_true, ↓reduceIte] at hStop ⊢
        split at hStop
        · rename_i hCond
          cases hStop
          have h1 : (agg.blocksUsed ≥ minWin && agg.speedCert) = true := by
            simp only [Bool.and_eq_true] at hCond ⊢
            exact ⟨hCond.1.1.1, hCond.1.1.2⟩
          have h2 : agg.deltaCeilBps ≤ -(floorBps : Int) := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
            exact hCond.1.2
          simp [h1, h2]
        · cases hStop

theorem earlyStopVerdict_consistent_with_finalize (ev : LookEval)
    (looks minWin floorBps : Nat) (v : Verdict)
    (hStop : earlyStopVerdict ev minWin floorBps = some v) :
    (finalizeDecision ev looks minWin floorBps).verdict = v := by
  unfold earlyStopVerdict at hStop
  unfold finalizeDecision
  dsimp only
  by_cases hReg : ev.regCert = true
  · simp [hReg] at hStop ⊢; cases hStop; rfl
  · simp only [hReg, Bool.false_eq_true, ↓reduceIte] at hStop ⊢
    by_cases hWin : (ev.blocksUsed ≥ minWin && ev.speedCert && decide (ev.deltaCeilBps ≤ -(floorBps : Int))) = true
    · simp only [hWin, ↓reduceIte, Option.some.injEq] at hStop
      have h1 : (ev.blocksUsed ≥ minWin && ev.speedCert) = true := by
        simp only [Bool.and_eq_true] at hWin ⊢; exact hWin.1
      have h2 : ev.deltaCeilBps ≤ -(floorBps : Int) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hWin; exact hWin.2
      subst hStop; simp [h1, h2]
    · simp only [hWin, Bool.false_eq_true, ↓reduceIte] at hStop
      by_cases hEq : (ev.blocksUsed ≥ minWin && !ev.speedCert && ev.equivCert) = true
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hStop
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hEq
        subst hStop
        simp [hEq.1.1, hEq.1.2, hEq.2]
      · simp [hEq] at hStop

private theorem rat_mul_den_eq_num (q : Rat) : q * (q.den : Rat) = (q.num : Rat) := by
  have hDenPos : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have hQ : q = (q.num : Rat) / (q.den : Rat) := by
    rw [← Rat.mkRat_eq_div]; apply Rat.ext <;> simp
  conv => lhs; rw [hQ]
  rw [Rat.div_def]
  have hNz : (q.den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hDenPos)
  grind

private theorem rat_le_iff_mul_pos {a b c : Rat} (hc : 0 < c) : a ≤ b ↔ a * c ≤ b * c := by
  constructor
  · intro h; exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
  · intro h
    have hInv : 0 < c⁻¹ := Rat.inv_pos.mpr hc
    have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hInv)
    have hNz : c ≠ 0 := Rat.ne_of_gt hc
    have hL : a * c * c⁻¹ = a := by grind
    have hR : b * c * c⁻¹ = b := by grind
    rw [hL, hR] at h1; exact h1

private theorem rat_floor_le (q : Rat) : (q.floor : Rat) ≤ q := by
  have hDenPos : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have hDenRatPos : (0 : Rat) < (q.den : Rat) := Rat.natCast_pos.mpr hDenPos
  rw [rat_le_iff_mul_pos hDenRatPos, rat_mul_den_eq_num]
  have hCast : (q.floor : Rat) * (q.den : Rat) = (((q.floor * (q.den : Int)) : Int) : Rat) := by push_cast; rfl
  rw [hCast]
  apply Rat.intCast_le_intCast.mpr
  unfold Rat.floor
  split
  · rename_i hD1; rw [hD1]; omega
  · have hLe := Int.ediv_mul_le q.num (by omega : (q.den : Int) ≠ 0)
    exact hLe

private theorem rat_lt_floor_add_one (q : Rat) : q < (q.floor : Rat) + 1 := by
  have hDenPos : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have hDenRatPos : (0 : Rat) < (q.den : Rat) := Rat.natCast_pos.mpr hDenPos
  apply Rat.not_le.mp
  intro hGe
  have hMul := (rat_le_iff_mul_pos hDenRatPos).mp hGe
  rw [rat_mul_den_eq_num] at hMul
  have hCast : ((q.floor : Rat) + 1) * (q.den : Rat) = ((((q.floor + 1) * (q.den : Int)) : Int) : Rat) := by
    push_cast; grind
  rw [hCast] at hMul
  have hInt : (q.floor + 1) * (q.den : Int) ≤ q.num := Rat.intCast_le_intCast.mp hMul
  unfold Rat.floor at hInt
  split at hInt
  · rename_i hD1; rw [hD1] at hInt; omega
  · have hLt := Int.lt_ediv_add_one_mul_self q.num (by omega : (0 : Int) < (q.den : Int))
    omega

private theorem rat_floor_mono {a b : Rat} (h : a ≤ b) : a.floor ≤ b.floor := by
  by_cases hLe : a.floor ≤ b.floor
  · exact hLe
  · exfalso
    have hGe : b.floor + 1 ≤ a.floor := by omega
    have h1 : ((b.floor + 1 : Int) : Rat) ≤ (a.floor : Rat) := Rat.intCast_le_intCast.mpr hGe
    have h2 : (b.floor : Rat) + 1 ≤ a := by
      have hC : ((b.floor + 1 : Int) : Rat) = (b.floor : Rat) + 1 := by push_cast; rfl
      rw [hC] at h1
      exact Rat.le_trans h1 (rat_floor_le a)
    exact Std.not_lt.mpr (Rat.le_trans h2 h) (rat_lt_floor_add_one b)

private theorem rat_ceil_le_iff (q : Rat) (k : Int) : q.ceil ≤ k ↔ q ≤ (k : Rat) := by
  have hDenPos : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have hDenRatPos : (0 : Rat) < (q.den : Rat) := Rat.natCast_pos.mpr hDenPos
  have hMulIff : q ≤ (k : Rat) ↔ q.num ≤ k * (q.den : Int) := by
    rw [rat_le_iff_mul_pos hDenRatPos, rat_mul_den_eq_num]
    have hCast : (k : Rat) * (q.den : Rat) = (((k * (q.den : Int)) : Int) : Rat) := by push_cast; rfl
    rw [hCast]
    exact ⟨Rat.intCast_le_intCast.mp, Rat.intCast_le_intCast.mpr⟩
  rw [hMulIff]
  unfold Rat.ceil
  have hDenIntPos : (0 : Int) < (q.den : Int) := Int.natCast_pos.mpr hDenPos
  split
  · rename_i hD1; rw [hD1]; omega
  · rename_i hDne1
    have hNeMul : q.num ≠ k * (q.den : Int) := by
      intro hEq
      have hAbs : q.num.natAbs = k.natAbs * q.den := by
        rw [hEq, Int.natAbs_mul, Int.natAbs_natCast]
      have hDvd : q.den ∣ q.num.natAbs := ⟨k.natAbs, by rw [hAbs, Nat.mul_comm]⟩
      have hGcd : Nat.gcd q.num.natAbs q.den = q.den := Nat.gcd_eq_right hDvd
      have hRed : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
      omega
    constructor
    · intro h
      have hLe : q.num / (q.den : Int) + 1 ≤ k := h
      have hLt := Int.lt_ediv_add_one_mul_self q.num hDenIntPos
      have hMulLe : (q.num / (q.den : Int) + 1) * (q.den : Int) ≤ k * (q.den : Int) :=
        Int.mul_le_mul_of_nonneg_right hLe (Int.le_of_lt hDenIntPos)
      omega
    · intro h
      have hStrict : q.num < k * (q.den : Int) := by omega
      have hDivLt : q.num / (q.den : Int) < k := Int.ediv_lt_of_lt_mul hDenIntPos hStrict
      omega

private theorem rat_floor_nonneg_of_nonneg {q : Rat} (hr : 0 ≤ q) : 0 ≤ q.floor := by
  have h := rat_floor_mono hr
  have hZ : (0 : Rat).floor = 0 := rfl
  rwa [hZ] at h

private theorem half_floor_eq_zero : (mkRat 1 2).floor = 0 := rfl

theorem roundRat_neg (r : Rat) : roundRat (-r) = -roundRat r := by
  unfold roundRat
  by_cases h0 : r = 0
  · subst h0
    have hZ : -(0 : Rat) = 0 := by grind
    simp [hZ, Rat.zero_add, half_floor_eq_zero]
  · by_cases hp : (0 : Rat) ≤ r
    · have hgt : 0 < r := Std.lt_of_le_of_ne hp (Ne.symm h0)
      have hneg : ¬ ((0 : Rat) ≤ -r) := by
        intro hle
        have := rat_add_le_add hle (Rat.le_refl (a := r))
        have hEq : -r + r = 0 := by grind
        rw [Rat.zero_add, hEq] at this
        exact Std.not_lt.mpr this hgt
      have hnn : -(-r) = r := by grind
      simp [hp, hneg, hnn]
    · have hlt : r < 0 := Rat.not_le.mp hp
      have hpos : (0 : Rat) ≤ -r := by
        have := rat_neg_le_neg (Rat.le_of_lt hlt)
        simpa using this
      simp [hp, hpos]

theorem roundRat_bounds (r : Rat) :
    r - mkRat 1 2 ≤ (roundRat r : Rat) ∧ (roundRat r : Rat) ≤ r + mkRat 1 2 := by
  have hHalf : mkRat 1 2 + mkRat 1 2 = 1 := by rw [Rat.mkRat_eq_div]; grind
  unfold roundRat
  by_cases hp : (0 : Rat) ≤ r
  · simp only [hp, ↓reduceIte]
    have hLe := rat_floor_le (r + mkRat 1 2)
    have hLt := rat_lt_floor_add_one (r + mkRat 1 2)
    constructor
    · have h1 := Rat.add_le_add_right (c := -(1 : Rat)).mpr (Rat.le_of_lt hLt)
      have hL : r + mkRat 1 2 + -1 = r - mkRat 1 2 := by grind
      have hR : ((r + mkRat 1 2).floor : Rat) + 1 + -1 = ((r + mkRat 1 2).floor : Rat) := by grind
      rw [hL, hR] at h1; exact h1
    · exact hLe
  · simp only [hp, ↓reduceIte]
    have hLe := rat_floor_le (-r + mkRat 1 2)
    have hLt := rat_lt_floor_add_one (-r + mkRat 1 2)
    have hCast : ((-((-r + mkRat 1 2).floor) : Int) : Rat) = -(((-r + mkRat 1 2).floor : Rat)) := by push_cast; rfl
    rw [hCast]
    constructor
    · have h1 := rat_neg_le_neg hLe
      have hL : -(-r + mkRat 1 2) = r - mkRat 1 2 := by grind
      rw [hL] at h1; exact h1
    · have h1 := rat_neg_le_neg (Rat.le_of_lt hLt)
      have h2 := Rat.add_le_add_right (c := (1 : Rat)).mpr h1
      have hL : -(((-r + mkRat 1 2).floor : Rat) + 1) + 1 = -(((-r + mkRat 1 2).floor : Rat)) := by grind
      have hR : -(-r + mkRat 1 2) + 1 = r + mkRat 1 2 := by grind
      rw [hL, hR] at h2; exact h2

theorem roundRat_intCast (k : Int) : roundRat (k : Rat) = k := by
  have ⟨hLo, hHi⟩ := roundRat_bounds (k : Rat)
  have hHalfLt : mkRat 1 2 < (1 : Rat) := by decide
  have h1 : ((k - 1 : Int) : Rat) < (roundRat (k : Rat) : Rat) := by
    have hSub : ((k - 1 : Int) : Rat) < (k : Rat) - mkRat 1 2 := by
      have hC : ((k - 1 : Int) : Rat) = (k : Rat) - 1 := by push_cast; rfl
      rw [hC]
      have hN : (-1 : Rat) < -(mkRat 1 2) := by decide
      have := Rat.add_lt_add_left (c := (k : Rat)).mpr hN
      have hL : (k : Rat) + -1 = (k : Rat) - 1 := by grind
      have hR : (k : Rat) + -(mkRat 1 2) = (k : Rat) - mkRat 1 2 := by grind
      rwa [hL, hR] at this
    exact Std.lt_of_lt_of_le hSub hLo
  have h2 : (roundRat (k : Rat) : Rat) < ((k + 1 : Int) : Rat) := by
    have hAdd : (k : Rat) + mkRat 1 2 < ((k + 1 : Int) : Rat) := by
      have hC : ((k + 1 : Int) : Rat) = (k : Rat) + 1 := by push_cast; rfl
      rw [hC]
      exact Rat.add_lt_add_left.mpr hHalfLt
    exact Std.lt_of_le_of_lt hHi hAdd
  have hGt : k - 1 < roundRat (k : Rat) := Rat.intCast_lt_intCast.mp h1
  have hLt : roundRat (k : Rat) < k + 1 := Rat.intCast_lt_intCast.mp h2
  omega

theorem roundRat_mono {r1 r2 : Rat} (h : r1 ≤ r2) : roundRat r1 ≤ roundRat r2 := by
  unfold roundRat
  by_cases h1 : (0 : Rat) ≤ r1
  · have h2 : (0 : Rat) ≤ r2 := Rat.le_trans h1 h
    simp only [h1, h2, ↓reduceIte]
    exact rat_floor_mono (Rat.add_le_add_right.mpr h)
  · by_cases h2 : (0 : Rat) ≤ r2
    · simp only [h1, h2, ↓reduceIte]
      have hPos1 : (0 : Rat) ≤ -r1 + mkRat 1 2 := by
        have hN : (0 : Rat) ≤ -r1 := by
          have := rat_neg_le_neg (Rat.le_of_lt (Rat.not_le.mp h1)); simpa using this
        have hSum := rat_add_le_add hN (show (0 : Rat) ≤ mkRat 1 2 by decide)
        rwa [Rat.add_zero] at hSum
      have hPos2 : (0 : Rat) ≤ r2 + mkRat 1 2 := by
        have hSum := rat_add_le_add h2 (show (0 : Rat) ≤ mkRat 1 2 by decide)
        rwa [Rat.add_zero] at hSum
      have hf1 := rat_floor_nonneg_of_nonneg hPos1
      have hf2 := rat_floor_nonneg_of_nonneg hPos2
      omega
    · simp only [h1, h2, ↓reduceIte]
      have hNeg := rat_neg_le_neg h
      have hFl := rat_floor_mono (Rat.add_le_add_right (c := mkRat 1 2).mpr hNeg)
      omega

theorem relDeltaBps_bounds (b c : Nat) (hb : 0 < b) :
    (mkRat (c : Int) b - 1) * 10000 - mkRat 1 2 ≤ (relDeltaBps b c : Rat) ∧
    (relDeltaBps b c : Rat) ≤ (mkRat (c : Int) b - 1) * 10000 + mkRat 1 2 := by
  have hNe : b ≠ 0 := Nat.ne_of_gt hb
  unfold relDeltaBps
  simp only [hNe, beq_iff_eq, ↓reduceIte]
  exact roundRat_bounds ((mkRat (c : Int) b - 1) * 10000)

theorem relDeltaCeilBps_le_iff (b c : Nat) (hb : 0 < b) (k : Int) :
    relDeltaCeilBps b c ≤ k ↔ (mkRat (c : Int) b - 1) * 10000 ≤ (k : Rat) := by
  have hNe : b ≠ 0 := Nat.ne_of_gt hb
  unfold relDeltaCeilBps
  simp only [hNe, beq_iff_eq, ↓reduceIte]
  exact rat_ceil_le_iff ((mkRat (c : Int) b - 1) * 10000) k

theorem relDeltaCeilBps_gt_iff (b c : Nat) (hb : 0 < b) (k : Int) :
    relDeltaCeilBps b c > k ↔ (mkRat (c : Int) b - 1) * 10000 > (k : Rat) := by
  have hIff := relDeltaCeilBps_le_iff b c hb k
  constructor
  · intro hGt
    exact Rat.not_le.mp (fun hLe => by have := hIff.mpr hLe; omega)
  · intro hGt
    by_cases hGtInt : relDeltaCeilBps b c > k
    · exact hGtInt
    · exfalso
      have hRatLe := hIff.mp (by omega)
      exact Std.not_lt.mpr hRatLe hGt

theorem applyMemoryGate_zero_floor_promotes (v : Verdict) (b c cap : Nat)
    (hLow : v = .dominantWin ∨ v = .provisionalWin ∨ v = .equivalent ∨ (∃ r, v = .inconclusive r))
    (hEx : relDeltaCeilBps b c > (cap : Int)) :
    applyMemoryGate v b c cap 0 = .memRegression (relDeltaBps b c) ∧
    (applyMemoryGate v b c cap 0).exitCode = 4 := by
  have hbPos : 0 < b := by
    by_cases hb : b = 0
    · exfalso
      have hZero : relDeltaCeilBps b c = 0 := by simp [relDeltaCeilBps, hb]
      omega
    · exact Nat.pos_of_ne_zero hb
  have hRatGt : (mkRat (c : Int) b - 1) * 10000 > ((cap : Int) : Rat) :=
    (relDeltaCeilBps_gt_iff b c hbPos (cap : Int)).mp hEx
  have hFloor : c > b + 0 := by
    by_cases hLe : c ≤ b
    · exfalso
      have hLe1 : mkRat (c : Int) b ≤ 1 := by
        have h1 : mkRat (c : Int) b ≤ mkRat (b : Int) b := mkRat_nat_mono hbPos hLe
        have hOne : mkRat (b : Int) b = 1 := by
          rw [Rat.mkRat_eq_div, Rat.div_def]
          have hNz : (b : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hbPos)
          grind
        simpa [hOne] using h1
      have hDiffLe : mkRat (c : Int) b - 1 ≤ 0 := by
        have := Rat.add_le_add_right (c := (-1 : Rat)).mpr hLe1
        have hL : mkRat (c : Int) b + -1 = mkRat (c : Int) b - 1 := by grind
        have hR : (1 : Rat) + -1 = 0 := by grind
        rw [hL, hR] at this; exact this
      have hNonPos : (mkRat (c : Int) b - 1) * 10000 ≤ 0 := by
        have hTen : (0 : Rat) ≤ 10000 := by decide
        have := Rat.mul_le_mul_of_nonneg_right hDiffLe hTen
        simpa using this
      have hCapNonNeg : (0 : Rat) ≤ ((cap : Int) : Rat) := by
        rw [Rat.intCast_natCast]
        exact Rat.natCast_nonneg (a := cap)
      exact Std.not_lt.mpr (Rat.le_trans hNonPos hCapNonNeg) hRatGt
    · omega
  exact applyMemoryGate_promotes_on_exceed v b c cap 0 hLow hEx hFloor

theorem relDeltaBps_self (b : Nat) : relDeltaBps b b = 0 := by
  unfold relDeltaBps
  by_cases hb : b = 0
  · simp [hb]
  · have hPos : 0 < b := Nat.pos_of_ne_zero hb
    have hOne : mkRat (b : Int) b = 1 := by
      rw [Rat.mkRat_eq_div, Rat.div_def]
      have hNz : (b : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hPos)
      grind
    have hZero : ((1 : Rat) - 1) * 10000 = 0 := by grind
    simp [hb, hOne, hZero, roundRat, Rat.zero_add, half_floor_eq_zero]

theorem relDeltaBps_nonpos_of_le (b c : Nat) (h : c ≤ b) : relDeltaBps b c ≤ 0 := by
  unfold relDeltaBps
  by_cases hb : b = 0
  · simp [hb]
  · have hPos : 0 < b := Nat.pos_of_ne_zero hb
    have hLe1 : mkRat (c : Int) b ≤ 1 := by
      have h1 : mkRat (c : Int) b ≤ mkRat (b : Int) b := mkRat_nat_mono hPos h
      have hOne : mkRat (b : Int) b = 1 := by
        rw [Rat.mkRat_eq_div, Rat.div_def]
        have hNz : (b : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hPos)
        grind
      simpa [hOne] using h1
    have hDiffLe : mkRat (c : Int) b - 1 ≤ 0 := by
      have := Rat.add_le_add_right (c := (-1 : Rat)).mpr hLe1
      have hL : mkRat (c : Int) b + -1 = mkRat (c : Int) b - 1 := by grind
      have hR : (1 : Rat) + -1 = 0 := by grind
      rw [hL, hR] at this; exact this
    have hR : (mkRat (c : Int) b - 1) * 10000 ≤ 0 := by
      have hTen : (0 : Rat) ≤ 10000 := by decide
      have := Rat.mul_le_mul_of_nonneg_right hDiffLe hTen
      simpa using this
    simp only [hb, beq_iff_eq, ↓reduceIte]
    unfold roundRat
    by_cases hge : 0 ≤ (mkRat (c : Int) b - 1) * 10000
    · have hEq : (mkRat (c : Int) b - 1) * 10000 = 0 := Rat.le_antisymm hR hge
      simp [hEq, Rat.zero_add, half_floor_eq_zero]
    · simp only [hge, ↓reduceIte]
      have hNonneg : (0 : Rat) ≤ -((mkRat (c : Int) b - 1) * 10000) + mkRat 1 2 := by
        have hNeg : (0 : Rat) ≤ -((mkRat (c : Int) b - 1) * 10000) := by
          simpa using rat_neg_le_neg hR
        have hHalf : (0 : Rat) ≤ mkRat 1 2 := by decide
        have hSum := rat_add_le_add hNeg hHalf
        rwa [Rat.add_zero] at hSum
      have hFl := rat_floor_nonneg_of_nonneg hNonneg
      omega

theorem relDeltaBps_nonneg_of_ge (b c : Nat) (h : b ≤ c) : 0 ≤ relDeltaBps b c := by
  unfold relDeltaBps
  by_cases hb : b = 0
  · simp [hb]
  · have hPos : 0 < b := Nat.pos_of_ne_zero hb
    have hGe1 : 1 ≤ mkRat (c : Int) b := by
      have h1 : mkRat (b : Int) b ≤ mkRat (c : Int) b := mkRat_nat_mono hPos h
      have hOne : mkRat (b : Int) b = 1 := by
        rw [Rat.mkRat_eq_div, Rat.div_def]
        have hNz : (b : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hPos)
        grind
      simpa [hOne] using h1
    have hDiffGe : 0 ≤ mkRat (c : Int) b - 1 := by
      have := Rat.add_le_add_right (c := (-1 : Rat)).mpr hGe1
      have hL : (1 : Rat) + -1 = 0 := by grind
      have hR : mkRat (c : Int) b + -1 = mkRat (c : Int) b - 1 := by grind
      rw [hL, hR] at this; exact this
    have hR : 0 ≤ (mkRat (c : Int) b - 1) * 10000 :=
      rat_mul_nonneg hDiffGe (by decide)
    simp only [hb, beq_iff_eq, ↓reduceIte]
    unfold roundRat
    simp only [hR, ↓reduceIte]
    have hHalf : (0 : Rat) ≤ mkRat 1 2 := by decide
    have hNonneg : (0 : Rat) ≤ (mkRat (c : Int) b - 1) * 10000 + mkRat 1 2 := by
      have hSum := rat_add_le_add hR hHalf
      rwa [Rat.add_zero] at hSum
    exact rat_floor_nonneg_of_nonneg hNonneg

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

private theorem splitGlobSegments_no_star :
    ∀ (ps : List Char), '*' ∉ ps → splitGlobSegments ps = [ps] := by
  intro ps
  induction ps with
  | nil => intro _; rfl
  | cons c rest ih =>
    intro h
    have hNe : c ≠ '*' := fun hEq => by subst hEq; exact h List.mem_cons_self
    have hRest : '*' ∉ rest := fun hMem => h (List.mem_cons_of_mem c hMem)
    have hBeq : (c == '*') = false := beq_false_of_ne hNe
    simp only [splitGlobSegments, hBeq, Bool.false_eq_true, ↓reduceIte, ih hRest]

private theorem splitGlobSegments_prefix_star_suffix :
    ∀ (p q : List Char), '*' ∉ p → '*' ∉ q → splitGlobSegments (p ++ '*' :: q) = [p, q] := by
  intro p q
  induction p with
  | nil =>
    intro _ hq
    simp only [List.nil_append, splitGlobSegments, beq_self_eq_true, ↓reduceIte,
      splitGlobSegments_no_star q hq]
  | cons c rest ih =>
    intro hp hq
    have hNe : c ≠ '*' := fun hEq => by subst hEq; exact hp List.mem_cons_self
    have hRest : '*' ∉ rest := fun hMem => hp (List.mem_cons_of_mem c hMem)
    have hBeq : (c == '*') = false := beq_false_of_ne hNe
    simp only [List.cons_append, splitGlobSegments, hBeq, Bool.false_eq_true, ↓reduceIte,
      ih hRest hq]

private theorem splitGlobSegments_prefix_star :
    ∀ (ps : List Char), '*' ∉ ps → splitGlobSegments (ps ++ ['*']) = [ps, []] :=
  fun ps h => splitGlobSegments_prefix_star_suffix ps [] h (fun hMem => by cases hMem)

theorem stripCharPrefix_eq_some_iff :
    ∀ (p s rest : List Char), stripCharPrefix p s = some rest ↔ s = p ++ rest := by
  intro p
  induction p with
  | nil =>
    intro s rest
    simp [stripCharPrefix]
  | cons a ps ih =>
    intro s rest
    cases s with
    | nil =>
      simp [stripCharPrefix]
    | cons c cs =>
      simp only [stripCharPrefix, List.cons_append]
      by_cases hEq : a = c
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, ih cs rest]
        exact ⟨(fun h => by rw [h]), (fun h => by cases h; rfl)⟩
      · have hBeq : (a == c) = false := beq_false_of_ne hEq
        simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h; cases h
        · intro h; cases h; exact absurd rfl hEq

theorem stripCharPrefix_isSome_iff :
    ∀ (p s : List Char), (stripCharPrefix p s).isSome = true ↔ ∃ rest, s = p ++ rest := by
  intro p s
  cases h : stripCharPrefix p s with
  | none =>
    constructor
    · intro hSome; cases hSome
    · intro hEx
      rcases hEx with ⟨rest, hEq⟩
      have hSome := (stripCharPrefix_eq_some_iff p s rest).mpr hEq
      rw [h] at hSome
      cases hSome
  | some rest =>
    constructor
    · intro _; exact ⟨rest, (stripCharPrefix_eq_some_iff p s rest).mp h⟩
    · intro _; rfl

theorem hasCharSuffix_iff :
    ∀ (sfx s : List Char), hasCharSuffix sfx s = true ↔ ∃ pre, s = pre ++ sfx := by
  intro sfx s
  cases sfx with
  | nil =>
    constructor
    · intro _
      refine ⟨s, ?_⟩
      rw [List.append_nil]
    · intro _; rfl
  | cons c cs =>
    simp only [hasCharSuffix, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [stripCharPrefix_isSome_iff]
    constructor
    · intro h
      rcases h with ⟨rest, hEq⟩
      have hRev : s.reverse.reverse = rest.reverse ++ (c :: cs).reverse.reverse := by
        rw [hEq, List.reverse_append]
      rw [List.reverse_reverse, List.reverse_reverse] at hRev
      exact ⟨rest.reverse, hRev⟩
    · intro h
      rcases h with ⟨pre, hEq⟩
      refine ⟨pre.reverse, ?_⟩
      rw [hEq, List.reverse_append]

theorem findAfterCharSublist_sound :
    ∀ (needle s post : List Char),
      findAfterCharSublist needle s = some post → ∃ pre, s = pre ++ needle ++ post := by
  intro needle s
  induction s with
  | nil =>
    intro post h
    cases needle with
    | nil =>
      change some [] = some post at h
      cases h
      exact ⟨[], rfl⟩
    | cons _ _ =>
      change none = some post at h
      cases h
  | cons c cs ih =>
    intro post h
    unfold findAfterCharSublist at h
    cases hStrip : stripCharPrefix needle (c :: cs) with
    | some rest =>
      rw [hStrip] at h
      change some rest = some post at h
      cases h
      refine ⟨[], ?_⟩
      rw [List.nil_append]
      exact (stripCharPrefix_eq_some_iff needle (c :: cs) _).mp hStrip
    | none =>
      rw [hStrip] at h
      change findAfterCharSublist needle cs = some post at h
      rcases ih post h with ⟨pre, hEq⟩
      refine ⟨c :: pre, ?_⟩
      simp only [hEq, List.cons_append]

theorem findAfterCharSublist_complete :
    ∀ (needle s pre post : List Char),
      s = pre ++ needle ++ post → (findAfterCharSublist needle s).isSome = true := by
  intro needle s pre post h
  subst h
  induction pre with
  | nil =>
    cases needle with
    | nil =>
      cases post with
      | nil      => rfl
      | cons _ _ => rfl
    | cons a as =>
      change (findAfterCharSublist (a :: as) (a :: (as ++ post))).isSome = true
      have hStrip : stripCharPrefix (a :: as) (a :: (as ++ post)) = some post :=
        (stripCharPrefix_eq_some_iff (a :: as) (a :: (as ++ post)) post).mpr rfl
      unfold findAfterCharSublist
      rw [hStrip]
      rfl
  | cons c cs ih =>
    change (findAfterCharSublist needle (c :: (cs ++ needle ++ post))).isSome = true
    unfold findAfterCharSublist
    cases stripCharPrefix needle (c :: (cs ++ needle ++ post)) with
    | some _ => rfl
    | none   => exact ih

theorem findAfterCharSublist_isSome_iff :
    ∀ (needle s : List Char),
      (findAfterCharSublist needle s).isSome = true ↔ ∃ pre post, s = pre ++ needle ++ post := by
  intro needle s
  constructor
  · intro h
    cases hFind : findAfterCharSublist needle s with
    | none => rw [hFind] at h; cases h
    | some post =>
      rcases findAfterCharSublist_sound needle s post hFind with ⟨pre, hEq⟩
      exact ⟨pre, post, hEq⟩
  · intro h
    rcases h with ⟨pre, post, hEq⟩
    exact findAfterCharSublist_complete needle s pre post hEq

theorem globMatchChars_no_star (pat s : List Char) (h : '*' ∉ pat) :
    globMatchChars pat s = (pat == s) := by
  simp only [globMatchChars, globMatchSegments, splitGlobSegments_no_star pat h]

theorem globMatchChars_prefix_star (p s : List Char) (h : '*' ∉ p) :
    globMatchChars (p ++ ['*']) s = (stripCharPrefix p s).isSome := by
  simp only [globMatchChars, globMatchSegments, splitGlobSegments_prefix_star p h]
  cases stripCharPrefix p s with
  | none   => rfl
  | some _ => rfl

theorem globMatchChars_prefix_star_iff (p s : List Char) (h : '*' ∉ p) :
    globMatchChars (p ++ ['*']) s = true ↔ ∃ rest, s = p ++ rest := by
  rw [globMatchChars_prefix_star p s h]
  exact stripCharPrefix_isSome_iff p s

theorem globMatchChars_prefix_star_suffix_iff :
    ∀ (p q s : List Char), '*' ∉ p → '*' ∉ q →
      (globMatchChars (p ++ '*' :: q) s = true ↔ ∃ mid, s = p ++ mid ++ q) := by
  intro p q s hp hq
  unfold globMatchChars
  rw [splitGlobSegments_prefix_star_suffix p q hp hq]
  change (match stripCharPrefix p s with
    | none => false
    | some rem => hasCharSuffix q rem) = true ↔ ∃ mid, s = p ++ mid ++ q
  cases hStrip : stripCharPrefix p s with
  | none =>
    change false = true ↔ ∃ mid, s = p ++ mid ++ q
    constructor
    · intro hFalse; cases hFalse
    · intro hEx
      rcases hEx with ⟨mid, hEq⟩
      have hAssoc : s = p ++ (mid ++ q) := by
        rw [hEq, List.append_assoc]
      have hSome : stripCharPrefix p s = some (mid ++ q) :=
        (stripCharPrefix_eq_some_iff p s (mid ++ q)).mpr hAssoc
      rw [hStrip] at hSome
      cases hSome
  | some rem =>
    change hasCharSuffix q rem = true ↔ ∃ mid, s = p ++ mid ++ q
    have hRem : s = p ++ rem := (stripCharPrefix_eq_some_iff p s rem).mp hStrip
    rw [hasCharSuffix_iff]
    constructor
    · intro h
      rcases h with ⟨mid, hEq⟩
      refine ⟨mid, ?_⟩
      rw [hRem, hEq, List.append_assoc]
    · intro h
      rcases h with ⟨mid, hEq⟩
      have hAssoc : s = p ++ (mid ++ q) := by
        rw [hEq, List.append_assoc]
      have hSome : stripCharPrefix p s = some (mid ++ q) :=
        (stripCharPrefix_eq_some_iff p s (mid ++ q)).mpr hAssoc
      rw [hStrip] at hSome
      cases hSome
      exact ⟨mid, rfl⟩

theorem globMatchChars_star_mid_star_iff :
    ∀ (mid s : List Char), '*' ∉ mid →
      (globMatchChars ('*' :: mid ++ ['*']) s = true ↔ ∃ pre post, s = pre ++ mid ++ post) := by
  intro mid s hMid
  have hSeg : splitGlobSegments ('*' :: mid ++ ['*']) = [[], mid, []] := by
    change splitGlobSegments ('*' :: (mid ++ ['*'])) = [[], mid, []]
    simp only [splitGlobSegments, beq_self_eq_true, ↓reduceIte,
      splitGlobSegments_prefix_star mid hMid]
  have hEq : globMatchChars ('*' :: mid ++ ['*']) s = (findAfterCharSublist mid s).isSome := by
    unfold globMatchChars
    rw [hSeg]
    change (match findAfterCharSublist mid s with
      | none => false
      | some rem' => hasCharSuffix [] rem') = (findAfterCharSublist mid s).isSome
    cases findAfterCharSublist mid s with
    | none   => rfl
    | some _ => rfl
  rw [hEq]
  exact findAfterCharSublist_isSome_iff mid s

theorem globMatchChars_star_all (s : List Char) :
    globMatchChars ['*'] s = true :=
  globMatchChars_prefix_star [] s (fun h => by cases h)

theorem globMatchChars_star_star_all (s : List Char) :
    globMatchChars ['*', '*'] s = true := by
  have hSeg : splitGlobSegments ['*', '*'] = [[], [], []] := by
    simp only [splitGlobSegments, beq_self_eq_true, ↓reduceIte]
  unfold globMatchChars
  rw [hSeg]
  cases s <;> rfl

theorem globMatchChars_self (s : List Char) (h : '*' ∉ s) :
    globMatchChars s s = true := by
  rw [globMatchChars_no_star s s h, beq_self_eq_true]

theorem globMatch_star_all (s : String) :
    globMatch "*" s = true := by
  simp only [globMatch, beq_self_eq_true, ↓reduceIte]

theorem globMatch_self (s : String) (h : '*' ∉ s.toList) :
    globMatch s s = true := by
  unfold globMatch
  split
  · rfl
  · exact globMatchChars_self s.toList h

private theorem string_drop_copy_toList (s : String) (n : Nat) :
    (s.drop n).copy.toList = s.toList.drop n :=
  String.toList_copy_drop

private theorem string_startsWith_drop_prefix (a b : String) :
    (a ++ b).startsWith a = true := by
  rw [String.startsWith_string_iff, String.toList_append]
  exact ⟨b.toList, rfl⟩

private theorem string_startsWith_false_of_head_ne {a b : String} {c1 c2 : Char}
    (ha : a.toList.head? = some c1) (hb : b.toList.head? = some c2) (hne : c1 ≠ c2) :
    b.startsWith a = false := by
  rw [String.startsWith_string_eq_false_iff]
  rintro ⟨r, hr⟩
  cases hA : a.toList with
  | nil => simp [hA] at ha
  | cons x xs =>
    cases hB : b.toList with
    | nil => simp [hB] at hb
    | cons y ys =>
      simp only [hA, List.head?_cons, Option.some.injEq] at ha
      simp only [hB, List.head?_cons, Option.some.injEq] at hb
      rw [hA, hB] at hr
      exact hne (ha.symm.trans ((List.cons.inj hr).1.trans hb))

private theorem colon_mem_of_contains_colons {s : String} (h : s.contains "::" = true) :
    ':' ∈ s.toList := by
  rcases String.contains_string_iff.mp h with ⟨l, r, hEq⟩
  rw [← hEq]
  simp

/-- `symMatchesPrefix` is a backwards-compatible superset of `String.startsWith`. -/
theorem symMatchesPrefix_startsWith (pfx sym : String) (h : sym.startsWith pfx = true) :
    symMatchesPrefix pfx sym = true := by
  unfold symMatchesPrefix
  simp [h]

/-- For prefixes without `"::"`, `symMatchesPrefix` coincides identically with `String.startsWith`. -/
theorem symMatchesPrefix_no_colons (pfx sym : String) (h : pfx.contains "::" = false) :
    symMatchesPrefix pfx sym = sym.startsWith pfx := by
  unfold symMatchesPrefix
  cases hS : sym.startsWith pfx <;> simp [h]

/-- Rust inherent and trait-impl symbols `<crate::Type>::...` match `"crate::"` when the prefix
    contains `"::"` and does not start with `'<'`, `'&'`, `'*'`, or `'['`. -/
theorem symMatchesPrefix_rust_impl (pfx rest : String)
    (hCol : pfx.contains "::" = true)
    (hLt : pfx.startsWith "<" = false)
    (hAmp : pfx.startsWith "&" = false)
    (hStar : pfx.startsWith "*" = false)
    (hBrk : pfx.startsWith "[" = false) :
    symMatchesPrefix pfx ("<" ++ pfx ++ rest) = true := by
  have hPfxNe : pfx.toList ≠ [] := by
    intro hEmpty
    have hMem := colon_mem_of_contains_colons hCol
    simp [hEmpty] at hMem
  obtain ⟨c, cs, hPfxCons⟩ := List.exists_cons_of_ne_nil hPfxNe
  have hNotAmp : c ≠ '&' := by
    intro hc
    rw [String.startsWith_string_eq_false_iff] at hAmp
    exact hAmp ⟨cs, by simp [hPfxCons, hc]⟩
  have hNotStar : c ≠ '*' := by
    intro hc
    rw [String.startsWith_string_eq_false_iff] at hStar
    exact hStar ⟨cs, by simp [hPfxCons, hc]⟩
  have hNotBrk : c ≠ '[' := by
    intro hc
    rw [String.startsWith_string_eq_false_iff] at hBrk
    exact hBrk ⟨cs, by simp [hPfxCons, hc]⟩
  unfold symMatchesPrefix stripRustReceiverPrefix?
  by_cases hDir : ("<" ++ pfx ++ rest).startsWith pfx = true
  · simp [hDir]
  · have hStartsLt : ("<" ++ pfx ++ rest).startsWith "<" = true := by
      rw [String.startsWith_string_iff]
      simp [String.toList_append]
    have hDrop1 : (("<" ++ pfx ++ rest).drop 1).copy = pfx ++ rest := by
      apply String.toList_inj.mp
      rw [string_drop_copy_toList]
      simp [String.toList_append]
    have hHeadPR : (pfx ++ rest).toList.head? = some c := by
      simp [String.toList_append, hPfxCons]
    have hNoMut : (pfx ++ rest).startsWith "&mut " = false :=
      string_startsWith_false_of_head_ne (c1 := '&') (c2 := c) rfl hHeadPR hNotAmp.symm
    have hNoAmp : (pfx ++ rest).startsWith "&" = false :=
      string_startsWith_false_of_head_ne (c1 := '&') (c2 := c) rfl hHeadPR hNotAmp.symm
    have hNoConst : (pfx ++ rest).startsWith "*const " = false :=
      string_startsWith_false_of_head_ne (c1 := '*') (c2 := c) rfl hHeadPR hNotStar.symm
    have hNoPtrMut : (pfx ++ rest).startsWith "*mut " = false :=
      string_startsWith_false_of_head_ne (c1 := '*') (c2 := c) rfl hHeadPR hNotStar.symm
    have hNoBrk : (pfx ++ rest).startsWith "[" = false :=
      string_startsWith_false_of_head_ne (c1 := '[') (c2 := c) rfl hHeadPR hNotBrk.symm
    simp only [hDir, ↓reduceIte, hCol, hLt, Bool.not_false, hStartsLt, Bool.not_true, Bool.and_self,
               hDrop1, hNoMut, hNoAmp, hNoConst, hNoPtrMut, hNoBrk, Bool.false_eq_true]
    exact string_startsWith_drop_prefix pfx rest

/-- Rust shared-reference trait-impl symbols `<&crate::Type as Trait>::...` match `"crate::"`
    when the prefix contains `"::"` and does not start with `'<'` or `"mut "`. -/
theorem symMatchesPrefix_rust_ref_impl (pfx rest : String)
    (hCol : pfx.contains "::" = true)
    (hLt : pfx.startsWith "<" = false)
    (hMut : pfx.startsWith "mut " = false) :
    symMatchesPrefix pfx ("<&" ++ pfx ++ rest) = true := by
  unfold symMatchesPrefix stripRustReceiverPrefix?
  by_cases hDir : ("<&" ++ pfx ++ rest).startsWith pfx = true
  · simp [hDir]
  · have hStartsLt : ("<&" ++ pfx ++ rest).startsWith "<" = true := by
      rw [String.startsWith_string_iff]
      simp [String.toList_append]
    have hDrop1 : (("<&" ++ pfx ++ rest).drop 1).copy = "&" ++ pfx ++ rest := by
      apply String.toList_inj.mp
      rw [string_drop_copy_toList]
      simp [String.toList_append]
    have hStartsAmp : ("&" ++ pfx ++ rest).startsWith "&" = true := by
      rw [String.startsWith_string_iff]
      simp [String.toList_append]
    have hDropAmp : (("&" ++ pfx ++ rest).drop 1).copy = pfx ++ rest := by
      apply String.toList_inj.mp
      rw [string_drop_copy_toList]
      simp [String.toList_append]
    have hNoMut : ("&" ++ pfx ++ rest).startsWith "&mut " = false := by
      rw [String.startsWith_string_eq_false_iff]
      intro hPre
      have hPfxPre : "mut ".toList <+: pfx.toList ++ rest.toList := by
        simpa [String.toList_append] using hPre
      have hMutFalse : ¬"mut ".toList <+: pfx.toList :=
        String.startsWith_string_eq_false_iff.mp hMut
      have hColonMem : ':' ∈ pfx.toList := colon_mem_of_contains_colons hCol
      have hNotPrefixOfMut : ∀ t, pfx.toList ++ t ≠ "mut ".toList := by
        intro t hEq
        have hInMut : ':' ∈ "mut ".toList := by
          rw [← hEq]
          exact List.mem_append_left t hColonMem
        simp at hInMut
      rcases hPfxPre with ⟨r, hr⟩
      by_cases hLen : "mut ".toList.length ≤ pfx.toList.length
      · have hTake := congrArg (List.take "mut ".toList.length) hr
        rw [List.take_left, List.take_append_of_le_length hLen] at hTake
        exact hMutFalse ⟨pfx.toList.drop "mut ".toList.length, by
          have hSplit := List.take_append_drop "mut ".toList.length pfx.toList
          rw [← hTake] at hSplit
          exact hSplit⟩
      · have hLen' : pfx.toList.length ≤ "mut ".toList.length := by omega
        have hTake := congrArg (List.take pfx.toList.length) hr
        rw [List.take_append_of_le_length hLen', List.take_left] at hTake
        exact hNotPrefixOfMut ("mut ".toList.drop pfx.toList.length) (by
          have hSplit := List.take_append_drop pfx.toList.length "mut ".toList
          rw [hTake] at hSplit
          exact hSplit)
    simp only [hDir, ↓reduceIte, hCol, hLt, Bool.not_false, hStartsLt, Bool.not_true, Bool.and_self,
               hDrop1, hNoMut, hStartsAmp, hDropAmp, Bool.false_eq_true]
    exact string_startsWith_drop_prefix pfx rest

/-- Rust mutable-reference trait-impl symbols `<&mut crate::Type as Trait>::...` match `"crate::"`
    when the prefix contains `"::"` and does not start with `'<'`. -/
theorem symMatchesPrefix_rust_mut_ref_impl (pfx rest : String)
    (hCol : pfx.contains "::" = true)
    (hLt : pfx.startsWith "<" = false) :
    symMatchesPrefix pfx ("<&mut " ++ pfx ++ rest) = true := by
  unfold symMatchesPrefix stripRustReceiverPrefix?
  by_cases hDir : ("<&mut " ++ pfx ++ rest).startsWith pfx = true
  · simp [hDir]
  · have hStartsLt : ("<&mut " ++ pfx ++ rest).startsWith "<" = true := by
      rw [String.startsWith_string_iff]
      simp [String.toList_append]
    have hDrop1 : (("<&mut " ++ pfx ++ rest).drop 1).copy = "&mut " ++ pfx ++ rest := by
      apply String.toList_inj.mp
      rw [string_drop_copy_toList]
      simp [String.toList_append]
    have hStartsMut : ("&mut " ++ pfx ++ rest).startsWith "&mut " = true := by
      rw [String.startsWith_string_iff]
      simp [String.toList_append]
    have hDrop5 : (("&mut " ++ pfx ++ rest).drop 5).copy = pfx ++ rest := by
      apply String.toList_inj.mp
      rw [string_drop_copy_toList]
      simp [String.toList_append]
    simp only [hDir, ↓reduceIte, hCol, hLt, Bool.not_false, hStartsLt, Bool.not_true, Bool.and_self,
               hDrop1, hStartsMut, hDrop5]
    exact string_startsWith_drop_prefix pfx rest

/-- Rust raw-pointer inherent/trait-impl symbols `<*const crate::T>::...` and `<*mut crate::T>::...`
    match `"crate::"` when the prefix contains `"::"` and does not start with `'<'`. -/
theorem symMatchesPrefix_rust_ptr_impl (pfx rest : String)
    (hCol : pfx.contains "::" = true)
    (hLt : pfx.startsWith "<" = false) :
    symMatchesPrefix pfx ("<*const " ++ pfx ++ rest) = true ∧
    symMatchesPrefix pfx ("<*mut " ++ pfx ++ rest) = true := by
  constructor
  · unfold symMatchesPrefix stripRustReceiverPrefix?
    by_cases hDir : ("<*const " ++ pfx ++ rest).startsWith pfx = true
    · simp [hDir]
    · have hStartsLt : ("<*const " ++ pfx ++ rest).startsWith "<" = true := by
        rw [String.startsWith_string_iff]; simp [String.toList_append]
      have hDrop1 : (("<*const " ++ pfx ++ rest).drop 1).copy = "*const " ++ pfx ++ rest := by
        apply String.toList_inj.mp; rw [string_drop_copy_toList]; simp [String.toList_append]
      have hNoMut : ("*const " ++ pfx ++ rest).startsWith "&mut " = false :=
        string_startsWith_false_of_head_ne (c1 := '&') (c2 := '*') rfl (by simp [String.toList_append]) (by decide)
      have hNoAmp : ("*const " ++ pfx ++ rest).startsWith "&" = false :=
        string_startsWith_false_of_head_ne (c1 := '&') (c2 := '*') rfl (by simp [String.toList_append]) (by decide)
      have hStartsConst : ("*const " ++ pfx ++ rest).startsWith "*const " = true := by
        rw [String.startsWith_string_iff]; simp [String.toList_append]
      have hDrop7 : (("*const " ++ pfx ++ rest).drop 7).copy = pfx ++ rest := by
        apply String.toList_inj.mp; rw [string_drop_copy_toList]; simp [String.toList_append]
      simp only [hDir, ↓reduceIte, hCol, hLt, Bool.not_false, hStartsLt, Bool.not_true, Bool.and_self,
                 hDrop1, hNoMut, hNoAmp, hStartsConst, hDrop7, Bool.false_eq_true]
      exact string_startsWith_drop_prefix pfx rest
  · unfold symMatchesPrefix stripRustReceiverPrefix?
    by_cases hDir : ("<*mut " ++ pfx ++ rest).startsWith pfx = true
    · simp [hDir]
    · have hStartsLt : ("<*mut " ++ pfx ++ rest).startsWith "<" = true := by
        rw [String.startsWith_string_iff]; simp [String.toList_append]
      have hDrop1 : (("<*mut " ++ pfx ++ rest).drop 1).copy = "*mut " ++ pfx ++ rest := by
        apply String.toList_inj.mp; rw [string_drop_copy_toList]; simp [String.toList_append]
      have hNoMut : ("*mut " ++ pfx ++ rest).startsWith "&mut " = false :=
        string_startsWith_false_of_head_ne (c1 := '&') (c2 := '*') rfl (by simp [String.toList_append]) (by decide)
      have hNoAmp : ("*mut " ++ pfx ++ rest).startsWith "&" = false :=
        string_startsWith_false_of_head_ne (c1 := '&') (c2 := '*') rfl (by simp [String.toList_append]) (by decide)
      have hNoConst : ("*mut " ++ pfx ++ rest).startsWith "*const " = false := by
        rw [String.startsWith_string_eq_false_iff]
        rintro ⟨r, hr⟩
        simp [String.toList_append] at hr
      have hStartsPtrMut : ("*mut " ++ pfx ++ rest).startsWith "*mut " = true := by
        rw [String.startsWith_string_iff]; simp [String.toList_append]
      have hDrop5 : (("*mut " ++ pfx ++ rest).drop 5).copy = pfx ++ rest := by
        apply String.toList_inj.mp; rw [string_drop_copy_toList]; simp [String.toList_append]
      simp only [hDir, ↓reduceIte, hCol, hLt, Bool.not_false, hStartsLt, Bool.not_true, Bool.and_self,
                 hDrop1, hNoMut, hNoAmp, hNoConst, hStartsPtrMut, hDrop5, Bool.false_eq_true]
      exact string_startsWith_drop_prefix pfx rest

/-- Rust slice inherent/trait-impl symbols `<[crate::T]>::...` match `"crate::"` when the prefix
    contains `"::"` and does not start with `'<'`. -/
theorem symMatchesPrefix_rust_slice_impl (pfx rest : String)
    (hCol : pfx.contains "::" = true)
    (hLt : pfx.startsWith "<" = false) :
    symMatchesPrefix pfx ("<[" ++ pfx ++ rest) = true := by
  unfold symMatchesPrefix stripRustReceiverPrefix?
  by_cases hDir : ("<[" ++ pfx ++ rest).startsWith pfx = true
  · simp [hDir]
  · have hStartsLt : ("<[" ++ pfx ++ rest).startsWith "<" = true := by
      rw [String.startsWith_string_iff]; simp [String.toList_append]
    have hDrop1 : (("<[" ++ pfx ++ rest).drop 1).copy = "[" ++ pfx ++ rest := by
      apply String.toList_inj.mp; rw [string_drop_copy_toList]; simp [String.toList_append]
    have hNoMut : ("[" ++ pfx ++ rest).startsWith "&mut " = false :=
      string_startsWith_false_of_head_ne (c1 := '&') (c2 := '[') rfl (by simp [String.toList_append]) (by decide)
    have hNoAmp : ("[" ++ pfx ++ rest).startsWith "&" = false :=
      string_startsWith_false_of_head_ne (c1 := '&') (c2 := '[') rfl (by simp [String.toList_append]) (by decide)
    have hNoConst : ("[" ++ pfx ++ rest).startsWith "*const " = false :=
      string_startsWith_false_of_head_ne (c1 := '*') (c2 := '[') rfl (by simp [String.toList_append]) (by decide)
    have hNoPtrMut : ("[" ++ pfx ++ rest).startsWith "*mut " = false :=
      string_startsWith_false_of_head_ne (c1 := '*') (c2 := '[') rfl (by simp [String.toList_append]) (by decide)
    have hStartsBrk : ("[" ++ pfx ++ rest).startsWith "[" = true := by
      rw [String.startsWith_string_iff]; simp [String.toList_append]
    have hDropBrk : (("[" ++ pfx ++ rest).drop 1).copy = pfx ++ rest := by
      apply String.toList_inj.mp; rw [string_drop_copy_toList]; simp [String.toList_append]
    simp only [hDir, ↓reduceIte, hCol, hLt, Bool.not_false, hStartsLt, Bool.not_true, Bool.and_self,
               hDrop1, hNoMut, hNoAmp, hNoConst, hNoPtrMut, hStartsBrk, hDropBrk, Bool.false_eq_true]
    exact string_startsWith_drop_prefix pfx rest

/-- Angle-bracketed external types (e.g. `<alloc::vec::Vec<roche_core::Foo>>::retain`) never
    match `pfx` when the outer self-type `body` starts neither with `'&'`, `'*'`, `'['`, nor `pfx`. -/
theorem symMatchesPrefix_rust_external_angle_false (pfx body : String)
    (hCol : pfx.contains "::" = true)
    (hLt : pfx.startsWith "<" = false)
    (hNoAmp : body.startsWith "&" = false)
    (hNoStar : body.startsWith "*" = false)
    (hNoBrk : body.startsWith "[" = false)
    (hNoPfx : body.startsWith pfx = false) :
    symMatchesPrefix pfx ("<" ++ body) = false := by
  have hPfxNe : pfx.toList ≠ [] := by
    intro hEmpty
    have hMem := colon_mem_of_contains_colons hCol
    simp [hEmpty] at hMem
  obtain ⟨c, cs, hPfxCons⟩ := List.exists_cons_of_ne_nil hPfxNe
  have hNotLt : c ≠ '<' := by
    intro hc
    rw [String.startsWith_string_eq_false_iff] at hLt
    exact hLt ⟨cs, by simp [hPfxCons, hc]⟩
  have hDirFalse : ("<" ++ body).startsWith pfx = false :=
    string_startsWith_false_of_head_ne (c1 := c) (c2 := '<')
      (by simp [hPfxCons]) (by simp [String.toList_append]) hNotLt
  have hStartsLt : ("<" ++ body).startsWith "<" = true := by
    rw [String.startsWith_string_iff]; simp [String.toList_append]
  have hDrop1 : (("<" ++ body).drop 1).copy = body := by
    apply String.toList_inj.mp
    rw [string_drop_copy_toList]
    simp [String.toList_append]
  have hNoMut : body.startsWith "&mut " = false := by
    rw [String.startsWith_string_eq_false_iff] at hNoAmp ⊢
    intro ⟨r, hr⟩
    exact hNoAmp ⟨"mut ".toList ++ r, by simpa [List.cons_append] using hr⟩
  have hNoConst : body.startsWith "*const " = false := by
    rw [String.startsWith_string_eq_false_iff] at hNoStar ⊢
    intro ⟨r, hr⟩
    exact hNoStar ⟨"const ".toList ++ r, by simpa [List.cons_append] using hr⟩
  have hNoPtrMut : body.startsWith "*mut " = false := by
    rw [String.startsWith_string_eq_false_iff] at hNoStar ⊢
    intro ⟨r, hr⟩
    exact hNoStar ⟨"mut ".toList ++ r, by simpa [List.cons_append] using hr⟩
  unfold symMatchesPrefix stripRustReceiverPrefix?
  simp only [hDirFalse, Bool.false_eq_true, ↓reduceIte, hCol, hLt, Bool.not_false,
             hStartsLt, Bool.not_true, Bool.and_self, hDrop1,
             hNoMut, hNoAmp, hNoConst, hNoPtrMut, hNoBrk, hNoPfx]

/-- Generic type arguments inside an external container (`<alloc::vec::Vec<roche_core::...>>`)
    never match `"roche_core::"`. -/
theorem symMatchesPrefix_rust_external_vec_false (rest : String) :
    symMatchesPrefix "roche_core::" ("<alloc::vec::Vec<" ++ rest) = false := by
  have hSplit : "<alloc::vec::Vec<" ++ rest = "<" ++ ("alloc::vec::Vec<" ++ rest) := by
    apply String.toList_inj.mp
    simp [String.toList_append]
  rw [hSplit]
  apply symMatchesPrefix_rust_external_angle_false
  · exact String.contains_string_iff.mpr ⟨"roche_core".toList, [], by decide⟩
  · exact string_startsWith_false_of_head_ne (c1 := '<') (c2 := 'r') rfl rfl (by decide)
  · exact string_startsWith_false_of_head_ne (c1 := '&') (c2 := 'a') rfl
      (by simp [String.toList_append]) (by decide)
  · exact string_startsWith_false_of_head_ne (c1 := '*') (c2 := 'a') rfl
      (by simp [String.toList_append]) (by decide)
  · exact string_startsWith_false_of_head_ne (c1 := '[') (c2 := 'a') rfl
      (by simp [String.toList_append]) (by decide)
  · exact string_startsWith_false_of_head_ne (c1 := 'r') (c2 := 'a') rfl
      (by simp [String.toList_append]) (by decide)

/-- `symMatchesOwnedPrefix` is a backwards-compatible superset of `String.startsWith`. -/
theorem symMatchesOwnedPrefix_startsWith (pfx sym : String) (h : sym.startsWith pfx = true) :
    symMatchesOwnedPrefix pfx sym = true := by
  unfold symMatchesOwnedPrefix
  simp [symMatchesPrefix_startsWith pfx sym h]

/-- `symMatchesOwnedPrefix` extends `symMatchesPrefix` without losing any receiver matches. -/
theorem symMatchesOwnedPrefix_of_symMatchesPrefix (pfx sym : String)
    (h : symMatchesPrefix pfx sym = true) :
    symMatchesOwnedPrefix pfx sym = true := by
  unfold symMatchesOwnedPrefix
  simp [h]

/-- Depth-1 Rust trait impls on external types (`<alloc::vec::Vec<u8> as crate::Trait>::...`)
    match `"crate::"` under `symMatchesOwnedPrefix`, while nested depth-2 `" as "` clauses inside
    generic arguments (`<foo::Bar<baz::A as roche_core::T>>::...`) do NOT match. -/
theorem symMatchesOwnedPrefix_trait_impl (pfx rest : String)
    (hCol : pfx.contains "::" = true)
    (hLt : pfx.startsWith "<" = false) :
    symMatchesOwnedPrefix pfx ("<alloc::vec::Vec<u8> as " ++ pfx ++ rest) = true ∧
    symMatchesOwnedPrefix "roche_core::" ("<foo::Bar<baz::A as roche_core::T>>::" ++ rest) = false := by
  constructor
  · unfold symMatchesOwnedPrefix
    by_cases hP : symMatchesPrefix pfx ("<alloc::vec::Vec<u8> as " ++ pfx ++ rest) = true
    · simp [hP]
    · have hTrait : rustTopLevelTraitAfterAs? ("<alloc::vec::Vec<u8> as " ++ pfx ++ rest) = some (pfx ++ rest) := by
        unfold rustTopLevelTraitAfterAs?
        rw [String.toList_append, String.toList_append]
        change some (String.ofList (pfx.toList ++ rest.toList)) = some (pfx ++ rest)
        rw [← String.toList_append, String.ofList_toList]
      simp only [hP, ↓reduceIte, hCol, hLt, Bool.not_false, Bool.and_self, hTrait]
      exact string_startsWith_drop_prefix pfx rest
  · have hPfxFalse : symMatchesPrefix "roche_core::" ("<foo::Bar<baz::A as roche_core::T>>::" ++ rest) = false := by
      have hSplit : "<foo::Bar<baz::A as roche_core::T>>::" ++ rest =
          "<" ++ ("foo::Bar<baz::A as roche_core::T>>::" ++ rest) := by
        apply String.toList_inj.mp; simp [String.toList_append]
      rw [hSplit]
      apply symMatchesPrefix_rust_external_angle_false
      · exact String.contains_string_iff.mpr ⟨"roche_core".toList, [], by decide⟩
      · exact string_startsWith_false_of_head_ne (c1 := '<') (c2 := 'r') rfl rfl (by decide)
      · exact string_startsWith_false_of_head_ne (c1 := '&') (c2 := 'f') rfl
          (by simp [String.toList_append]) (by decide)
      · exact string_startsWith_false_of_head_ne (c1 := '*') (c2 := 'f') rfl
          (by simp [String.toList_append]) (by decide)
      · exact string_startsWith_false_of_head_ne (c1 := '[') (c2 := 'f') rfl
          (by simp [String.toList_append]) (by decide)
      · exact string_startsWith_false_of_head_ne (c1 := 'r') (c2 := 'f') rfl
          (by simp [String.toList_append]) (by decide)
    have hNoTrait : rustTopLevelTraitAfterAs? ("<foo::Bar<baz::A as roche_core::T>>::" ++ rest) = none := by
      unfold rustTopLevelTraitAfterAs?
      rw [String.toList_append]
      rfl
    unfold symMatchesOwnedPrefix
    simp only [hPfxFalse, Bool.false_eq_true, ↓reduceIte, hNoTrait]
    split <;> rfl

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
    have hSqrt : (((sortByN points).map fun p => (p.1, p.2 + c0)).map fun (n, _) => sqrtNRat n) =
                 ((sortByN points).map fun (n, _) => sqrtNRat n) := by rw [List.map_map]; rfl
    have hLog2 : (((sortByN points).map fun p => (p.1, p.2 + c0)).map fun (n, _) => log2NRat n) =
                 ((sortByN points).map fun (n, _) => log2NRat n) := by rw [List.map_map]; rfl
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
    have hW1Len : (List.replicate (sortByN points).length (1 : Rat)).length =
                  ((sortByN points).map Prod.snd).length := by simp
    have hW1Ne : List.replicate (sortByN points).length (1 : Rat) ≠ [] := by
      intro hNil
      have hLen0 : (List.replicate (sortByN points).length (1 : Rat)).length = 0 := by rw [hNil]; rfl
      rw [List.length_replicate, sortByN_length] at hLen0
      omega
    have hSw1Pos : 0 < (List.replicate (sortByN points).length (1 : Rat)).foldl (· + ·) 0 :=
      foldl_rat_sum_pos _ hW1Ne fun w hw => by rw [(List.mem_replicate.mp hw).2]; decide
    simp only [h1, hSqrt, hLog2, h2, h3, h4, List.length_map,
               wCenterRat_shift_invariant _ _ c0 hWLen hSwPos,
               wCenterRat_shift_invariant _ _ c0 hW1Len hSw1Pos]

/-! ### 4. Steady-State Profiling Window Algebra (Generic End-to-End Proofs over `ClosedInterval α`) -/

/-- Minimal total-order axioms needed for generic closed-interval normalization proofs over `α`
    (instantiated once for `Nat` and once for `Int`). -/
class ClosedOrder (α : Type) [LE α] [Max α] : Prop where
  le_refl      : ∀ a : α, a ≤ a
  le_trans     : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c
  le_total     : ∀ a b : α, a ≤ b ∨ b ≤ a
  le_max_left  : ∀ a b : α, a ≤ max a b
  le_max_right : ∀ a b : α, b ≤ max a b
  max_le       : ∀ {a b c : α}, a ≤ c → b ≤ c → max a b ≤ c
  le_max_elim  : ∀ {a b c : α}, c ≤ max a b → c ≤ a ∨ c ≤ b

instance : ClosedOrder Nat where
  le_refl      := Nat.le_refl
  le_trans     := Nat.le_trans
  le_total     := Nat.le_total
  le_max_left  := Nat.le_max_left
  le_max_right := Nat.le_max_right
  max_le       := fun h1 h2 => by omega
  le_max_elim  := fun h => by omega

instance : ClosedOrder Int where
  le_refl      := Int.le_refl
  le_trans     := Int.le_trans
  le_total     := Int.le_total
  le_max_left  := Int.le_max_left
  le_max_right := Int.le_max_right
  max_le       := fun h1 h2 => by omega
  le_max_elim  := fun h => by omega

private theorem mergeSortedClosedAux_spec {α : Type} [LE α] [DecidableLE α] [Max α] [ClosedOrder α] :
    ∀ (rest : List (ClosedInterval α)) (cur : ClosedInterval α),
      cur.startVal ≤ cur.endVal →
      (∀ w ∈ rest, w.startVal ≤ w.endVal) →
      (∀ w ∈ rest, cur.startVal ≤ w.startVal) →
      List.Pairwise (fun a b => a.startVal ≤ b.startVal) rest →
      let out := mergeSortedClosedAux cur rest
      (∀ w ∈ out, w.startVal ≤ w.endVal) ∧
      (∀ w ∈ out, cur.startVal ≤ w.startVal) ∧
      List.Pairwise (fun a b => ¬(b.startVal ≤ a.endVal)) out := by
  intro rest
  induction rest with
  | nil =>
    intro cur hCur _ _ _
    simp [mergeSortedClosedAux, hCur, ClosedOrder.le_refl]
  | cons w rest ih =>
    intro cur hCur hValid hHeadLe hSorted
    have hwValid : w.startVal ≤ w.endVal := hValid w List.mem_cons_self
    have hwGeCur : cur.startVal ≤ w.startVal := hHeadLe w List.mem_cons_self
    have hRestValid : ∀ u ∈ rest, u.startVal ≤ u.endVal :=
      fun u hu => hValid u (List.mem_cons_of_mem w hu)
    have hRestHeadLeCur : ∀ u ∈ rest, cur.startVal ≤ u.startVal :=
      fun u hu => hHeadLe u (List.mem_cons_of_mem w hu)
    rcases List.pairwise_cons.mp hSorted with ⟨hWLeRest, hRestSorted⟩
    simp only [mergeSortedClosedAux]
    split
    · let cur' : ClosedInterval α := { startVal := cur.startVal, endVal := max cur.endVal w.endVal }
      have hCur' : cur'.startVal ≤ cur'.endVal :=
        ClosedOrder.le_trans hCur (ClosedOrder.le_max_left cur.endVal w.endVal)
      exact ih cur' hCur' hRestValid hRestHeadLeCur hRestSorted
    · rename_i hDisj
      rcases ih w hwValid hRestValid hWLeRest hRestSorted with ⟨hOutValid, hOutGeW, hOutPw⟩
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | huTail
        · exact hCur
        · exact hOutValid u huTail
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | huTail
        · exact ClosedOrder.le_refl _
        · exact ClosedOrder.le_trans hwGeCur (hOutGeW u huTail)
      · exact List.pairwise_cons.mpr
          ⟨fun u hu hLe => hDisj (ClosedOrder.le_trans (hOutGeW u hu) hLe), hOutPw⟩

private theorem mergeSortedClosedAux_endVal_le {α : Type} [LE α] [DecidableLE α] [Max α] [ClosedOrder α]
    (cap : α) :
    ∀ (rest : List (ClosedInterval α)) (cur : ClosedInterval α),
      cur.endVal ≤ cap →
      (∀ w ∈ rest, w.endVal ≤ cap) →
      ∀ w ∈ mergeSortedClosedAux cur rest, w.endVal ≤ cap := by
  intro rest
  induction rest with
  | nil =>
    intro cur hCur _ w hw
    simp only [mergeSortedClosedAux, List.mem_singleton] at hw
    subst hw; exact hCur
  | cons u rest ih =>
    intro cur hCur hRest w hw
    have huCap : u.endVal ≤ cap := hRest u List.mem_cons_self
    have hRestCap : ∀ x ∈ rest, x.endVal ≤ cap := fun x hx => hRest x (List.mem_cons_of_mem u hx)
    simp only [mergeSortedClosedAux] at hw
    split at hw
    · exact ih { startVal := cur.startVal, endVal := max cur.endVal u.endVal }
        (ClosedOrder.max_le hCur huCap) hRestCap w hw
    · rcases List.mem_cons.mp hw with rfl | hwTail
      · exact hCur
      · exact ih u huCap hRestCap w hwTail

private theorem mergeSortedClosedAux_any {α : Type} [LE α] [DecidableLE α] [Max α] [ClosedOrder α]
    (t : α) :
    ∀ (rest : List (ClosedInterval α)) (cur : ClosedInterval α),
      cur.startVal ≤ cur.endVal →
      (∀ w ∈ rest, w.startVal ≤ w.endVal) →
      (∀ w ∈ rest, cur.startVal ≤ w.startVal) →
      List.Pairwise (fun a b => a.startVal ≤ b.startVal) rest →
      inClosedList t (mergeSortedClosedAux cur rest) =
      ((decide (cur.startVal ≤ t) && decide (t ≤ cur.endVal)) || inClosedList t rest) := by
  intro rest
  induction rest with
  | nil =>
    intro cur _ _ _ _
    simp [mergeSortedClosedAux, inClosedList]
  | cons w rest ih =>
    intro cur hCur hValid hHeadLe hSorted
    have hwValid : w.startVal ≤ w.endVal := hValid w List.mem_cons_self
    have hwGeCur : cur.startVal ≤ w.startVal := hHeadLe w List.mem_cons_self
    have hRestValid : ∀ u ∈ rest, u.startVal ≤ u.endVal :=
      fun u hu => hValid u (List.mem_cons_of_mem w hu)
    have hRestHeadLeCur : ∀ u ∈ rest, cur.startVal ≤ u.startVal :=
      fun u hu => hHeadLe u (List.mem_cons_of_mem w hu)
    rcases List.pairwise_cons.mp hSorted with ⟨hWLeRest, hRestSorted⟩
    simp only [mergeSortedClosedAux, inClosedList, List.any_cons]
    split
    · rename_i hOv
      let cur' : ClosedInterval α := { startVal := cur.startVal, endVal := max cur.endVal w.endVal }
      have hCur' : cur'.startVal ≤ cur'.endVal :=
        ClosedOrder.le_trans hCur (ClosedOrder.le_max_left cur.endVal w.endVal)
      have hIh := ih cur' hCur' hRestValid hRestHeadLeCur hRestSorted
      unfold inClosedList at hIh
      rw [hIh, ← Bool.or_assoc]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [cur', Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hSt, hMax⟩
        cases ClosedOrder.le_total t cur.endVal with
        | inl hLe => exact Or.inl ⟨hSt, hLe⟩
        | inr hGe =>
          cases ClosedOrder.le_max_elim hMax with
          | inl hLeCur => exact Or.inl ⟨hSt, hLeCur⟩
          | inr hLeW   => exact Or.inr ⟨ClosedOrder.le_trans hOv hGe, hLeW⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, ClosedOrder.le_trans h2 (ClosedOrder.le_max_left cur.endVal w.endVal)⟩
        · exact ⟨ClosedOrder.le_trans hwGeCur h1, ClosedOrder.le_trans h2 (ClosedOrder.le_max_right cur.endVal w.endVal)⟩
    · simp only [List.any_cons]
      have hIh := ih w hwValid hRestValid hWLeRest hRestSorted
      unfold inClosedList at hIh
      rw [hIh]

private theorem mergeSortedClosed_spec {α : Type} [LE α] [DecidableLE α] [Max α] [ClosedOrder α]
    (xs : List (ClosedInterval α))
    (hValid : ∀ w ∈ xs, w.startVal ≤ w.endVal)
    (hSorted : List.Pairwise (fun a b => a.startVal ≤ b.startVal) xs) :
    (∀ w ∈ mergeSortedClosed xs, w.startVal ≤ w.endVal) ∧
    List.Pairwise (fun a b => ¬(b.startVal ≤ a.endVal)) (mergeSortedClosed xs) := by
  cases xs with
  | nil => simp [mergeSortedClosed]
  | cons w rest =>
    rcases List.pairwise_cons.mp hSorted with ⟨hWLeRest, hRestSorted⟩
    have hwValid : w.startVal ≤ w.endVal := hValid w List.mem_cons_self
    have hRestValid : ∀ u ∈ rest, u.startVal ≤ u.endVal :=
      fun u hu => hValid u (List.mem_cons_of_mem w hu)
    rcases mergeSortedClosedAux_spec rest w hwValid hRestValid hWLeRest hRestSorted with
      ⟨hV, _, hPw⟩
    exact ⟨hV, hPw⟩

private theorem mergeSortedClosed_mem_iff {α : Type} [LE α] [DecidableLE α] [Max α] [ClosedOrder α]
    (xs : List (ClosedInterval α))
    (hValid : ∀ w ∈ xs, w.startVal ≤ w.endVal)
    (hSorted : List.Pairwise (fun a b => a.startVal ≤ b.startVal) xs) (t : α) :
    inClosedList t (mergeSortedClosed xs) = inClosedList t xs := by
  cases xs with
  | nil => rfl
  | cons w rest =>
    rcases List.pairwise_cons.mp hSorted with ⟨hWLeRest, hRestSorted⟩
    have hwValid : w.startVal ≤ w.endVal := hValid w List.mem_cons_self
    have hRestValid : ∀ u ∈ rest, u.startVal ≤ u.endVal :=
      fun u hu => hValid u (List.mem_cons_of_mem w hu)
    simp only [mergeSortedClosed, inClosedList, List.any_cons]
    exact mergeSortedClosedAux_any t rest w hwValid hRestValid hWLeRest hRestSorted

private theorem mergeSort_closed_props {α : Type} [LE α] [DecidableLE α] [Max α] [ClosedOrder α]
    (ws : List (ClosedInterval α)) :
    let valid := ws.filter fun w => decide (w.startVal ≤ w.endVal)
    let sorted := valid.mergeSort fun a b => decide (a.startVal ≤ b.startVal)
    (∀ w ∈ sorted, w.startVal ≤ w.endVal) ∧
    List.Pairwise (fun a b => a.startVal ≤ b.startVal) sorted ∧
    sorted.Perm valid := by
  intro valid sorted
  have hPerm : sorted.Perm valid := List.mergeSort_perm valid _
  have hTrans : ∀ (a b c : ClosedInterval α),
      decide (a.startVal ≤ b.startVal) = true →
      decide (b.startVal ≤ c.startVal) = true →
      decide (a.startVal ≤ c.startVal) = true :=
    fun _ _ _ h1 h2 => decide_eq_true (ClosedOrder.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2))
  have hTotal : ∀ (a b : ClosedInterval α),
      (decide (a.startVal ≤ b.startVal) || decide (b.startVal ≤ a.startVal)) = true := by
    intro a b
    cases ClosedOrder.le_total a.startVal b.startVal with
    | inl h => simp [h]
    | inr h => simp [h]
  have hPwBool := List.pairwise_mergeSort hTrans hTotal valid
  have hPw : List.Pairwise (fun a b => a.startVal ≤ b.startVal) sorted :=
    hPwBool.imp fun h => of_decide_eq_true h
  have hValid : ∀ w ∈ sorted, w.startVal ≤ w.endVal := by
    intro w hw
    have hwF : w ∈ valid := hPerm.mem_iff.mp hw
    exact of_decide_eq_true (List.mem_filter.mp hwF).2
  exact ⟨hValid, hPw, hPerm⟩

/-- End-to-end validity and strict disjointness for `normalizeClosedList`: every output interval
    satisfies `startVal ≤ endVal`, and all ordered pairs are strictly separated (`¬(b.startVal ≤ a.endVal)`). -/
theorem normalizeClosedList_valid_and_disjoint {α : Type} [LE α] [DecidableLE α] [Max α] [ClosedOrder α]
    (ws : List (ClosedInterval α)) :
    (∀ w ∈ normalizeClosedList ws, w.startVal ≤ w.endVal) ∧
    List.Pairwise (fun a b => ¬(b.startVal ≤ a.endVal)) (normalizeClosedList ws) := by
  unfold normalizeClosedList
  rcases mergeSort_closed_props ws with ⟨hValid, hPw, _⟩
  exact mergeSortedClosed_spec _ hValid hPw

/-- No timestamp `t` belongs to two distinct intervals produced by `normalizeClosedList`. -/
theorem normalizeClosedList_disjoint_at_most_one {α : Type} [LE α] [DecidableLE α] [Max α] [ClosedOrder α]
    (ws : List (ClosedInterval α)) (t : α) (i j : Nat)
    (hi : i < (normalizeClosedList ws).length)
    (hj : j < (normalizeClosedList ws).length) (hij : i < j) :
    ¬((normalizeClosedList ws)[i].startVal ≤ t ∧ t ≤ (normalizeClosedList ws)[i].endVal ∧
      (normalizeClosedList ws)[j].startVal ≤ t ∧ t ≤ (normalizeClosedList ws)[j].endVal) := by
  intro ⟨_, hTi, hSj, _⟩
  have hPw := (normalizeClosedList_valid_and_disjoint ws).2
  have hGap := List.pairwise_iff_getElem.mp hPw i j hi hj hij
  exact hGap (ClosedOrder.le_trans hSj hTi)

/-- End-to-end membership preservation for `normalizeClosedList`: normalization loses zero
    in-window samples and admits zero out-of-window samples (while dropping inverted intervals). -/
theorem inClosedList_normalizeClosedList {α : Type} [LE α] [DecidableLE α] [Max α] [ClosedOrder α]
    (ws : List (ClosedInterval α)) (t : α) :
    inClosedList t (normalizeClosedList ws) =
    ws.any (fun w => decide (w.startVal ≤ w.endVal) && decide (w.startVal ≤ t) && decide (t ≤ w.endVal)) := by
  unfold normalizeClosedList
  rcases mergeSort_closed_props ws with ⟨hValid, hPw, hPerm⟩
  rw [mergeSortedClosed_mem_iff _ hValid hPw t]
  apply Bool.eq_iff_iff.mpr
  simp only [inClosedList, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hwS, h1, h2⟩
    have hwF := List.mem_filter.mp (hPerm.mem_iff.mp hwS)
    exact ⟨w, hwF.1, ⟨of_decide_eq_true hwF.2, h1⟩, h2⟩
  · rintro ⟨w, hw, ⟨hV, h1⟩, h2⟩
    have hwS : w ∈ (ws.filter fun u => decide (u.startVal ≤ u.endVal)).mergeSort
        (fun a b => decide (a.startVal ≤ b.startVal)) :=
      hPerm.mem_iff.mpr (List.mem_filter.mpr ⟨hw, decide_eq_true hV⟩)
    exact ⟨w, hwS, h1, h2⟩

private theorem mergeSortedClosed_endVal_le {α : Type} [LE α] [DecidableLE α] [Max α] [ClosedOrder α]
    (cap : α) (xs : List (ClosedInterval α)) (hCap : ∀ w ∈ xs, w.endVal ≤ cap) :
    ∀ w ∈ mergeSortedClosed xs, w.endVal ≤ cap := by
  cases xs with
  | nil => intro w hw; simp [mergeSortedClosed] at hw
  | cons u rest =>
    simp only [mergeSortedClosed]
    exact mergeSortedClosedAux_endVal_le cap rest u (hCap u List.mem_cons_self)
      (fun x hx => hCap x (List.mem_cons_of_mem u hx))

/-- Upper-bound preservation for `normalizeClosedList`. -/
theorem normalizeClosedList_endVal_le {α : Type} [LE α] [DecidableLE α] [Max α] [ClosedOrder α]
    (ws : List (ClosedInterval α)) (cap : α)
    (hCap : ∀ w ∈ ws, w.startVal ≤ w.endVal → w.endVal ≤ cap) :
    ∀ w ∈ normalizeClosedList ws, w.endVal ≤ cap := by
  unfold normalizeClosedList
  rcases mergeSort_closed_props ws with ⟨_, _, hPerm⟩
  apply mergeSortedClosed_endVal_le cap
  intro w hw
  have hwF := List.mem_filter.mp (hPerm.mem_iff.mp hw)
  exact hCap w hwF.1 (of_decide_eq_true hwF.2)

/-- End-to-end validity and strict disjointness (`w1.endNs < w2.startNs`) for `normalizeOffsetWindows`,
    proving multi-window `xctrace show` never double-counts overlapping or adjacent windows. -/
theorem normalizeOffsetWindows_valid_and_disjoint (ws : Array OffsetWindow) :
    (∀ w ∈ (normalizeOffsetWindows ws).toList, w.startNs ≤ w.endNs) ∧
    List.Pairwise (fun a b => a.endNs < b.startNs) (normalizeOffsetWindows ws).toList := by
  have hSpec := normalizeClosedList_valid_and_disjoint (ws.map OffsetWindow.toClosed).toList
  have hToList : (normalizeOffsetWindows ws).toList =
      (normalizeClosedList (ws.map OffsetWindow.toClosed).toList).map OffsetWindow.ofClosed := by
    simp [normalizeOffsetWindows, normalizeClosed]
  rw [hToList]
  constructor
  · intro w hw
    rcases List.mem_map.mp hw with ⟨c, hc, rfl⟩
    exact hSpec.1 c hc
  · rw [List.pairwise_map]
    exact hSpec.2.imp fun {a b} h => Nat.lt_of_not_le h

/-- No relative timestamp can lie in two distinct windows produced by `normalizeOffsetWindows`. -/
theorem normalizeOffsetWindows_disjoint_at_most_one (ws : Array OffsetWindow) (t : Nat) (i j : Nat)
    (hi : i < (normalizeOffsetWindows ws).size)
    (hj : j < (normalizeOffsetWindows ws).size) (hij : i < j) :
    ¬((normalizeOffsetWindows ws)[i].startNs ≤ t ∧ t ≤ (normalizeOffsetWindows ws)[i].endNs ∧
      (normalizeOffsetWindows ws)[j].startNs ≤ t ∧ t ≤ (normalizeOffsetWindows ws)[j].endNs) := by
  have hPw := (normalizeOffsetWindows_valid_and_disjoint ws).2
  have hGap := List.pairwise_iff_getElem.mp hPw i j (by simpa using hi) (by simpa using hj) hij
  simp only [Array.getElem_toList] at hGap
  omega

/-- End-to-end membership preservation for `inOffsetWindows` under `normalizeOffsetWindows`. -/
theorem inOffsetWindows_normalizeOffsetWindows (ws : Array OffsetWindow) (t : Nat) :
    inOffsetWindows t (normalizeOffsetWindows ws) =
    ws.any (fun w => decide (w.startNs ≤ w.endNs) && decide (w.startNs ≤ t) && decide (t ≤ w.endNs)) := by
  unfold inOffsetWindows normalizeOffsetWindows normalizeClosed
  rw [← Array.any_toList, ← Array.any_toList]
  have hMem := inClosedList_normalizeClosedList (ws.toList.map OffsetWindow.toClosed) t
  unfold inClosedList at hMem
  simp only [Array.toList_map, List.any_map, Function.comp_def,
             OffsetWindow.toClosed, OffsetWindow.ofClosed] at hMem ⊢
  exact hMem

/-- End-to-end validity and strict disjointness (`w1.2 < w2.1`) for `normalizeEpochWindows`. -/
theorem normalizeEpochWindows_valid_and_disjoint (ws : Array (Int × Int)) :
    (∀ w ∈ (normalizeEpochWindows ws).toList, w.1 ≤ w.2) ∧
    List.Pairwise (fun a b => a.2 < b.1) (normalizeEpochWindows ws).toList := by
  have hSpec := normalizeClosedList_valid_and_disjoint (ws.map fun (s, e) => ClosedInterval.mk s e).toList
  have hToList : (normalizeEpochWindows ws).toList =
      (normalizeClosedList (ws.map fun (s, e) => ClosedInterval.mk s e).toList).map fun w => (w.startVal, w.endVal) := by
    simp [normalizeEpochWindows, normalizeClosed]
  rw [hToList]
  constructor
  · intro w hw
    rcases List.mem_map.mp hw with ⟨c, hc, rfl⟩
    exact hSpec.1 c hc
  · rw [List.pairwise_map]
    exact hSpec.2.imp fun {a b} h => by omega

/-- End-to-end membership preservation for `inEpochWindows` under `normalizeEpochWindows`. -/
theorem inEpochWindows_normalizeEpochWindows (ws : Array (Int × Int)) (t : Int) :
    inEpochWindows t (normalizeEpochWindows ws) =
    ws.any (fun (s, e) => decide (s ≤ e) && decide (s ≤ t) && decide (t ≤ e)) := by
  unfold inEpochWindows normalizeEpochWindows normalizeClosed
  rw [← Array.any_toList, ← Array.any_toList]
  have hMem := inClosedList_normalizeClosedList (ws.toList.map fun (s, e) => ClosedInterval.mk s e) t
  unfold inClosedList at hMem
  simp only [Array.toList_map, List.any_map, Function.comp_def] at hMem ⊢
  exact hMem

/-- End-to-end validity and strict disjointness for `epochWindowsToOffsetWindows`. -/
theorem epochWindowsToOffsetWindows_valid_and_disjoint (origin : Int) (ws : Array (Int × Int))
    (cap? : Option Nat) :
    (∀ w ∈ (epochWindowsToOffsetWindows origin ws cap?).toList, w.startNs ≤ w.endNs) ∧
    List.Pairwise (fun a b => a.endNs < b.startNs) (epochWindowsToOffsetWindows origin ws cap?).toList :=
  normalizeOffsetWindows_valid_and_disjoint _

/-- When `maxDurationNs? = some cap`, every window produced by `epochWindowsToOffsetWindows`
    respects `w.endNs ≤ cap`. -/
theorem epochWindowsToOffsetWindows_cap_sound (origin : Int) (ws : Array (Int × Int)) (cap : Nat) :
    ∀ w ∈ (epochWindowsToOffsetWindows origin ws (some cap)).toList, w.endNs ≤ cap := by
  unfold epochWindowsToOffsetWindows normalizeOffsetWindows normalizeClosed
  intro w hw
  simp only [Array.toList_map, List.mem_map] at hw
  rcases hw with ⟨c, hc, rfl⟩
  refine normalizeClosedList_endVal_le _ cap ?_ c hc
  intro u hu _
  simp only [List.mem_map, Array.toList_filterMap, List.mem_filterMap] at hu
  rcases hu with ⟨ow, ⟨⟨s, e⟩, _, hMap⟩, rfl⟩
  dsimp only at hMap
  by_cases hSkip : (decide (s > e) || decide (e < origin)) = true
  · simp only [hSkip, ↓reduceIte] at hMap; cases hMap
  · simp only [hSkip, Bool.false_eq_true, ↓reduceIte] at hMap
    by_cases hLoHi : (if s ≤ origin then 0 else (s - origin).toNat) ≤ min (e - origin).toNat cap
    · simp only [hLoHi, ↓reduceIte, Option.some.injEq] at hMap
      subst hMap
      show min (e - origin).toNat cap ≤ cap
      omega
    · simp only [hLoHi, ↓reduceIte] at hMap; cases hMap

/-- Exact end-to-end membership correspondence for `epochWindowsToOffsetWindows` (including
    straddling-origin clamping at `off = 0` and optional `maxDurationNs?` capping). -/
theorem inOffsetWindows_epochWindowsToOffsetWindows (origin : Int) (ws : Array (Int × Int))
    (cap? : Option Nat) (off : Nat) :
    inOffsetWindows off (epochWindowsToOffsetWindows origin ws cap?) =
    ((cap?.all fun cap => decide (off ≤ cap)) &&
     ws.any (fun (s, e) => decide (s ≤ e) && decide (s ≤ origin + (off : Int)) && decide (origin + (off : Int) ≤ e))) := by
  unfold epochWindowsToOffsetWindows
  rw [inOffsetWindows_normalizeOffsetWindows]
  rw [← Array.any_toList, ← Array.any_toList, Array.toList_filterMap]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true]
  cases cap? with
  | none =>
    simp only [Option.all_none, true_and]
    constructor
    · intro hL
      rcases hL with ⟨w, hwMem, hPred⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPred
      rcases hPred with ⟨⟨_, hLo⟩, hHi⟩
      rcases List.mem_filterMap.mp hwMem with ⟨⟨s, e⟩, hMem, hMap⟩
      dsimp only at hMap
      by_cases hSkip : (decide (s > e) || decide (e < origin)) = true
      · simp only [hSkip, ↓reduceIte] at hMap; cases hMap
      · simp only [hSkip, Bool.false_eq_true, ↓reduceIte] at hMap
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hSkip
        by_cases hLoHi : (if s ≤ origin then 0 else (s - origin).toNat) ≤ (e - origin).toNat
        · simp only [hLoHi, ↓reduceIte, Option.some.injEq] at hMap
          subst hMap
          refine ⟨(s, e), hMem, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          simp only at hLo hHi
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          split at hLo <;> omega
        · simp only [hLoHi, ↓reduceIte] at hMap; cases hMap
    · intro hR
      rcases hR with ⟨⟨s, e⟩, hMem, hPred⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPred
      rcases hPred with ⟨⟨hSE, hSOff⟩, hOffE⟩
      have hNotSkip : (decide (s > e) || decide (e < origin)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      have hLoOff : (if s ≤ origin then 0 else (s - origin).toNat) ≤ off := by split <;> omega
      have hOffHi : off ≤ (e - origin).toNat := by omega
      have hLoHi : (if s ≤ origin then 0 else (s - origin).toNat) ≤ (e - origin).toNat :=
        Nat.le_trans hLoOff hOffHi
      refine ⟨{ startNs := if s ≤ origin then 0 else (s - origin).toNat, endNs := (e - origin).toNat },
              List.mem_filterMap.mpr ⟨(s, e), hMem, ?_⟩, ?_⟩
      · dsimp only
        simp only [hNotSkip, Bool.false_eq_true, ↓reduceIte, hLoHi]
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hLoHi, hLoOff⟩, hOffHi⟩
  | some cap =>
    simp only [Option.all_some, decide_eq_true_eq]
    constructor
    · intro hL
      rcases hL with ⟨w, hwMem, hPred⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPred
      rcases hPred with ⟨⟨_, hLo⟩, hHi⟩
      rcases List.mem_filterMap.mp hwMem with ⟨⟨s, e⟩, hMem, hMap⟩
      dsimp only at hMap
      by_cases hSkip : (decide (s > e) || decide (e < origin)) = true
      · simp only [hSkip, ↓reduceIte] at hMap; cases hMap
      · simp only [hSkip, Bool.false_eq_true, ↓reduceIte] at hMap
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hSkip
        by_cases hLoHi : (if s ≤ origin then 0 else (s - origin).toNat) ≤ min (e - origin).toNat cap
        · simp only [hLoHi, ↓reduceIte, Option.some.injEq] at hMap
          subst hMap
          simp only at hLo hHi
          refine ⟨by omega, (s, e), hMem, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          split at hLo <;> omega
        · simp only [hLoHi, ↓reduceIte] at hMap; cases hMap
    · intro hR
      rcases hR with ⟨hOffCap, ⟨s, e⟩, hMem, hPred⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPred
      rcases hPred with ⟨⟨hSE, hSOff⟩, hOffE⟩
      have hNotSkip : (decide (s > e) || decide (e < origin)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      have hLoOff : (if s ≤ origin then 0 else (s - origin).toNat) ≤ off := by split <;> omega
      have hOffHi : off ≤ min (e - origin).toNat cap := by omega
      have hLoHi : (if s ≤ origin then 0 else (s - origin).toNat) ≤ min (e - origin).toNat cap :=
        Nat.le_trans hLoOff hOffHi
      refine ⟨{ startNs := if s ≤ origin then 0 else (s - origin).toNat, endNs := min (e - origin).toNat cap },
              List.mem_filterMap.mpr ⟨(s, e), hMem, ?_⟩, ?_⟩
      · dsimp only
        simp only [hNotSkip, Bool.false_eq_true, ↓reduceIte, hLoHi]
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hLoHi, hLoOff⟩, hOffHi⟩

/-! ### 4b. Binary-Search Window Membership, Interval Overlap, and xctrace Window Coalescing -/

private theorem findFirstEpochEndGe_spec (t : Int) (ws : Array (Int × Int))
    (hMono : ∀ i j (hi : i < ws.size) (hj : j < ws.size), i < j → ws[i].2 ≤ ws[j].2)
    (lo hi : Nat) (hLoHi : lo ≤ hi) (hHiSz : hi ≤ ws.size)
    (hLo : ∀ i (hi' : i < ws.size), i < lo → ws[i].2 < t)
    (hHi : ∀ j (hj' : j < ws.size), hi ≤ j → t ≤ ws[j].2) :
    let idx := findFirstEpochEndGe t ws lo hi
    idx ≤ ws.size ∧
    (∀ i (hi' : i < ws.size), i < idx → ws[i].2 < t) ∧
    (∀ j (hj' : j < ws.size), idx ≤ j → t ≤ ws[j].2) := by
  unfold findFirstEpochEndGe
  split
  · rename_i hLt
    have hMidSz : lo + (hi - lo) / 2 < ws.size := by omega
    simp only [hMidSz, ↓reduceDIte]
    split
    · rename_i hCmp
      refine findFirstEpochEndGe_spec t ws hMono (lo + (hi - lo) / 2 + 1) hi (by omega) hHiSz ?_ hHi
      intro i hi' hILt
      by_cases hEq : i = lo + (hi - lo) / 2
      · subst hEq; exact hCmp
      · have := hMono i (lo + (hi - lo) / 2) hi' hMidSz (by omega)
        omega
    · rename_i hNotCmp
      refine findFirstEpochEndGe_spec t ws hMono lo (lo + (hi - lo) / 2) (by omega) (by omega) hLo ?_
      intro j hj' hJGe
      by_cases hEq : j = lo + (hi - lo) / 2
      · subst hEq; omega
      · have := hMono (lo + (hi - lo) / 2) j hMidSz hj' (by omega)
        omega
  · rename_i hNotLt
    have hEq : lo = hi := by omega
    subst hEq
    exact ⟨hHiSz, hLo, hHi⟩
termination_by hi - lo

/-- `O(log W)` binary-search `inSortedEpochWindows` agrees identically with linear `inEpochWindows`
    on any valid, strictly disjoint sorted epoch-window array. -/
theorem inSortedEpochWindows_of_valid_disjoint (nws : Array (Int × Int)) (t : Int)
    (hValid : ∀ w ∈ nws.toList, w.1 ≤ w.2)
    (hDisj : List.Pairwise (fun a b => a.2 < b.1) nws.toList) :
    inSortedEpochWindows t nws = inEpochWindows t nws := by
  have hVal : ∀ i (hi : i < nws.size), nws[i].1 ≤ nws[i].2 := by
    intro i hi
    exact hValid nws[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have hGap : ∀ i j (hi : i < nws.size) (hj : j < nws.size), i < j → nws[i].2 < nws[j].1 := by
    intro i j hi hj hij
    have h := List.pairwise_iff_getElem.mp hDisj i j (by simpa using hi) (by simpa using hj) hij
    simpa using h
  have hMono : ∀ i j (hi : i < nws.size) (hj : j < nws.size), i < j → nws[i].2 ≤ nws[j].2 := by
    intro i j hi hj hij
    have := hGap i j hi hj hij
    have := hVal j hj
    omega
  have hBin := findFirstEpochEndGe_spec t nws hMono 0 nws.size (Nat.zero_le _) (Nat.le_refl _)
    (fun i _ h => by omega) (fun j hj h => by omega)
  dsimp only at hBin
  rcases hBin with ⟨_, hBefore, hAfter⟩
  let idx := findFirstEpochEndGe t nws 0 nws.size
  unfold inSortedEpochWindows inEpochWindows
  change (if h : idx < nws.size then decide (nws[idx].1 ≤ t) && decide (t ≤ nws[idx].2) else false) =
         (nws.any fun (s, e) => decide (s ≤ t) && decide (t ≤ e))
  rw [← Array.any_toList]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · intro hL
    split at hL
    · rename_i hIdx
      exact ⟨nws[idx], Array.mem_toList_iff.mpr (Array.getElem_mem hIdx), hL⟩
    · simp at hL
  · intro hR
    rcases hR with ⟨⟨s, e⟩, hMem, hPred⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPred
    rcases List.getElem_of_mem hMem with ⟨k, hk, hEqK⟩
    have hkSz : k < nws.size := by simpa using hk
    have hKPair : nws[k] = (s, e) := by simpa [Array.getElem_toList] using hEqK
    have hkGe : idx ≤ k := by
      by_cases hLt : k < idx
      · have hB := hBefore k hkSz hLt
        rw [hKPair] at hB
        omega
      · omega
    have hIdxSz : idx < nws.size := by omega
    have hkEq : k = idx := by
      by_cases hGt : idx < k
      · have hG := hGap idx k hIdxSz hkSz hGt
        have hA := hAfter idx hIdxSz (Nat.le_refl _)
        rw [hKPair] at hG
        omega
      · omega
    subst hkEq
    simp only [hIdxSz, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
    rw [hKPair]
    exact hPred

/-- `O(log W)` binary-search `inSortedEpochWindows` agrees identically with linear `inEpochWindows`
    on every normalized window array `normalizeEpochWindows ws`. -/
theorem inSortedEpochWindows_normalizeEpochWindows (ws : Array (Int × Int)) (t : Int) :
    inSortedEpochWindows t (normalizeEpochWindows ws) =
    inEpochWindows t (normalizeEpochWindows ws) := by
  have hSpec := normalizeEpochWindows_valid_and_disjoint ws
  exact inSortedEpochWindows_of_valid_disjoint (normalizeEpochWindows ws) t hSpec.1 hSpec.2

private theorem findFirstOffsetEndGe_spec (t : Nat) (ws : Array OffsetWindow)
    (hMono : ∀ i j (hi : i < ws.size) (hj : j < ws.size), i < j → ws[i].endNs ≤ ws[j].endNs)
    (lo hi : Nat) (hLoHi : lo ≤ hi) (hHiSz : hi ≤ ws.size)
    (hLo : ∀ i (hi' : i < ws.size), i < lo → ws[i].endNs < t)
    (hHi : ∀ j (hj' : j < ws.size), hi ≤ j → t ≤ ws[j].endNs) :
    let idx := findFirstOffsetEndGe t ws lo hi
    idx ≤ ws.size ∧
    (∀ i (hi' : i < ws.size), i < idx → ws[i].endNs < t) ∧
    (∀ j (hj' : j < ws.size), idx ≤ j → t ≤ ws[j].endNs) := by
  unfold findFirstOffsetEndGe
  split
  · rename_i hLt
    have hMidSz : lo + (hi - lo) / 2 < ws.size := by omega
    simp only [hMidSz, ↓reduceDIte]
    split
    · rename_i hCmp
      refine findFirstOffsetEndGe_spec t ws hMono (lo + (hi - lo) / 2 + 1) hi (by omega) hHiSz ?_ hHi
      intro i hi' hILt
      by_cases hEq : i = lo + (hi - lo) / 2
      · subst hEq; exact hCmp
      · have := hMono i (lo + (hi - lo) / 2) hi' hMidSz (by omega)
        omega
    · rename_i hNotCmp
      refine findFirstOffsetEndGe_spec t ws hMono lo (lo + (hi - lo) / 2) (by omega) (by omega) hLo ?_
      intro j hj' hJGe
      by_cases hEq : j = lo + (hi - lo) / 2
      · subst hEq; omega
      · have := hMono (lo + (hi - lo) / 2) j hMidSz hj' (by omega)
        omega
  · rename_i hNotLt
    have hEq : lo = hi := by omega
    subst hEq
    exact ⟨hHiSz, hLo, hHi⟩
termination_by hi - lo

/-- `O(log W)` binary-search `inSortedOffsetWindows` agrees identically with linear `inOffsetWindows`
    on any valid, strictly disjoint sorted offset-window array (including `normalizeOffsetWindows`
    and `coalesceOffsetWindowsForXctrace`). -/
theorem inSortedOffsetWindows_of_valid_disjoint (nws : Array OffsetWindow) (t : Nat)
    (hValid : ∀ w ∈ nws.toList, w.startNs ≤ w.endNs)
    (hDisj : List.Pairwise (fun a b => a.endNs < b.startNs) nws.toList) :
    inSortedOffsetWindows t nws = inOffsetWindows t nws := by
  have hVal : ∀ i (hi : i < nws.size), nws[i].startNs ≤ nws[i].endNs := by
    intro i hi
    exact hValid nws[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have hGap : ∀ i j (hi : i < nws.size) (hj : j < nws.size), i < j → nws[i].endNs < nws[j].startNs := by
    intro i j hi hj hij
    have h := List.pairwise_iff_getElem.mp hDisj i j (by simpa using hi) (by simpa using hj) hij
    simpa using h
  have hMono : ∀ i j (hi : i < nws.size) (hj : j < nws.size), i < j → nws[i].endNs ≤ nws[j].endNs := by
    intro i j hi hj hij
    have := hGap i j hi hj hij
    have := hVal j hj
    omega
  have hBin := findFirstOffsetEndGe_spec t nws hMono 0 nws.size (Nat.zero_le _) (Nat.le_refl _)
    (fun i _ h => by omega) (fun j hj h => by omega)
  dsimp only at hBin
  rcases hBin with ⟨_, hBefore, hAfter⟩
  let idx := findFirstOffsetEndGe t nws 0 nws.size
  unfold inSortedOffsetWindows inOffsetWindows
  change (if h : idx < nws.size then decide (nws[idx].startNs ≤ t) && decide (t ≤ nws[idx].endNs) else false) =
         (nws.any fun w => decide (w.startNs ≤ t) && decide (t ≤ w.endNs))
  rw [← Array.any_toList]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · intro hL
    split at hL
    · rename_i hIdx
      exact ⟨nws[idx], Array.mem_toList_iff.mpr (Array.getElem_mem hIdx), hL⟩
    · simp at hL
  · intro hR
    rcases hR with ⟨w, hMem, hPred⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPred
    rcases List.getElem_of_mem hMem with ⟨k, hk, hEqK⟩
    have hkSz : k < nws.size := by simpa using hk
    have hKW : nws[k] = w := by simpa [Array.getElem_toList] using hEqK
    have hkGe : idx ≤ k := by
      by_cases hLt : k < idx
      · have hB := hBefore k hkSz hLt
        rw [hKW] at hB
        omega
      · omega
    have hIdxSz : idx < nws.size := by omega
    have hkEq : k = idx := by
      by_cases hGt : idx < k
      · have hG := hGap idx k hIdxSz hkSz hGt
        have hA := hAfter idx hIdxSz (Nat.le_refl _)
        rw [hKW] at hG
        omega
      · omega
    subst hkEq
    simp only [hIdxSz, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
    rw [hKW]
    exact hPred

/-- `O(log W)` binary-search `inSortedOffsetWindows` agrees identically with linear `inOffsetWindows`
    on every normalized window array `normalizeOffsetWindows ws`. -/
theorem inSortedOffsetWindows_normalizeOffsetWindows (ws : Array OffsetWindow) (t : Nat) :
    inSortedOffsetWindows t (normalizeOffsetWindows ws) =
    inOffsetWindows t (normalizeOffsetWindows ws) := by
  have hSpec := normalizeOffsetWindows_valid_and_disjoint ws
  exact inSortedOffsetWindows_of_valid_disjoint (normalizeOffsetWindows ws) t hSpec.1 hSpec.2

private def epochOverlapStep (startNs endNs : Int) (acc : Nat) (w : Int × Int) : Nat :=
  let lo := max startNs w.1
  let hi := min endNs w.2
  if lo < hi then acc + (hi - lo).toNat else acc

private theorem findFirstEpochEndGt_spec (t : Int) (ws : Array (Int × Int))
    (hMono : ∀ i j (hi : i < ws.size) (hj : j < ws.size), i < j → ws[i].2 ≤ ws[j].2)
    (lo hi : Nat) (hLoHi : lo ≤ hi) (hHiSz : hi ≤ ws.size)
    (hLo : ∀ i (hi' : i < ws.size), i < lo → ws[i].2 ≤ t)
    (hHi : ∀ j (hj' : j < ws.size), hi ≤ j → t < ws[j].2) :
    let idx := findFirstEpochEndGt t ws lo hi
    idx ≤ ws.size ∧
    (∀ i (hi' : i < ws.size), i < idx → ws[i].2 ≤ t) ∧
    (∀ j (hj' : j < ws.size), idx ≤ j → t < ws[j].2) := by
  unfold findFirstEpochEndGt
  split
  · rename_i hLt
    have hMidSz : lo + (hi - lo) / 2 < ws.size := by omega
    simp only [hMidSz, ↓reduceDIte]
    split
    · rename_i hCmp
      refine findFirstEpochEndGt_spec t ws hMono (lo + (hi - lo) / 2 + 1) hi (by omega) hHiSz ?_ hHi
      intro i hi' hILt
      by_cases hEq : i = lo + (hi - lo) / 2
      · subst hEq; exact hCmp
      · have := hMono i (lo + (hi - lo) / 2) hi' hMidSz (by omega)
        omega
    · rename_i hNotCmp
      refine findFirstEpochEndGt_spec t ws hMono lo (lo + (hi - lo) / 2) (by omega) (by omega) hLo ?_
      intro j hj' hJGe
      by_cases hEq : j = lo + (hi - lo) / 2
      · subst hEq; omega
      · have := hMono (lo + (hi - lo) / 2) j hMidSz hj' (by omega)
        omega
  · rename_i hNotLt
    have hEq : lo = hi := by omega
    subst hEq
    exact ⟨hHiSz, hLo, hHi⟩
termination_by hi - lo

private theorem foldl_epochOverlap_zero (startNs endNs : Int) (l : List (Int × Int)) (acc : Nat)
    (hZero : ∀ w ∈ l, endNs ≤ w.1 ∨ w.2 ≤ startNs) :
    l.foldl (epochOverlapStep startNs endNs) acc = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.foldl_cons]
    have hw : endNs ≤ w.1 ∨ w.2 ≤ startNs := hZero w (List.mem_cons_self ..)
    have hStep : epochOverlapStep startNs endNs acc w = acc := by
      unfold epochOverlapStep
      have hNot : ¬(max startNs w.1 < min endNs w.2) := by omega
      simp [hNot]
    rw [hStep]
    exact ih acc (fun u hu => hZero u (List.mem_cons_of_mem _ hu))

private theorem intervalOverlapEpochWindowsFrom_eq_drop (startNs endNs : Int)
    (nws : Array (Int × Int))
    (hStartMono : ∀ i j (hi : i < nws.size) (hj : j < nws.size), i < j → nws[i].1 ≤ nws[j].1)
    (idx acc : Nat) :
    intervalOverlapEpochWindowsFrom startNs endNs nws idx acc =
    (nws.toList.drop idx).foldl (epochOverlapStep startNs endNs) acc := by
  unfold intervalOverlapEpochWindowsFrom
  split
  · rename_i hIdx
    have hDrop : nws.toList.drop idx = nws[idx] :: nws.toList.drop (idx + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hIdx)]
      rfl
    rw [hDrop, List.foldl_cons]
    dsimp only
    by_cases hStop : endNs ≤ nws[idx].1
    · simp only [hStop, ↓reduceIte]
      have hAllZero : ∀ w ∈ (nws[idx] :: nws.toList.drop (idx + 1)), endNs ≤ w.1 ∨ w.2 ≤ startNs := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hMemRest
        · exact Or.inl hStop
        · rcases List.getElem_of_mem hMemRest with ⟨k, hk, hEq⟩
          simp only [List.getElem_drop, Array.getElem_toList] at hEq
          have hkSz : idx + 1 + k < nws.size := by
            have := List.length_drop (i := idx + 1) (l := nws.toList)
            simp only [Array.length_toList] at this
            omega
          have hS := hStartMono idx (idx + 1 + k) hIdx hkSz (by omega)
          rw [hEq] at hS
          exact Or.inl (by omega)
      have hRestZero := foldl_epochOverlap_zero startNs endNs (nws[idx] :: nws.toList.drop (idx + 1)) acc hAllZero
      rw [List.foldl_cons] at hRestZero
      exact hRestZero.symm
    · simp only [hStop, ↓reduceIte]
      exact intervalOverlapEpochWindowsFrom_eq_drop startNs endNs nws hStartMono (idx + 1)
        (epochOverlapStep startNs endNs acc nws[idx])
  · rename_i hNotIdx
    have hEmpty : nws.toList.drop idx = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hNotIdx)
    rw [hEmpty]
    rfl
termination_by nws.size - idx

/-- `O(log W + K)` binary-search `intervalOverlapEpochWindows` equals the exact full-scan foldl
    over every normalized window array `normalizeEpochWindows ws`. -/
theorem intervalOverlapEpochWindows_eq_foldl (startNs endNs : Int) (ws : Array (Int × Int)) :
    intervalOverlapEpochWindows startNs endNs (normalizeEpochWindows ws) =
    if startNs >= endNs then 0
    else (normalizeEpochWindows ws).foldl (fun acc (wS, wE) =>
      let lo := max startNs wS
      let hi := min endNs wE
      if lo < hi then acc + (hi - lo).toNat else acc) 0 := by
  let nws := normalizeEpochWindows ws
  show intervalOverlapEpochWindows startNs endNs nws =
    if startNs >= endNs then 0
    else nws.foldl (fun acc (wS, wE) =>
      let lo := max startNs wS
      let hi := min endNs wE
      if lo < hi then acc + (hi - lo).toNat else acc) 0
  unfold intervalOverlapEpochWindows
  split
  · rfl
  · have hSpec := normalizeEpochWindows_valid_and_disjoint ws
    have hVal : ∀ i (hi : i < nws.size), nws[i].1 ≤ nws[i].2 := fun i hi =>
      hSpec.1 nws[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
    have hGap : ∀ i j (hi : i < nws.size) (hj : j < nws.size), i < j → nws[i].2 < nws[j].1 := by
      intro i j hi hj hij
      have h := List.pairwise_iff_getElem.mp hSpec.2 i j (by simpa using hi) (by simpa using hj) hij
      simpa [nws] using h
    have hEndMono : ∀ i j (hi : i < nws.size) (hj : j < nws.size), i < j → nws[i].2 ≤ nws[j].2 := by
      intro i j hi hj hij; have := hGap i j hi hj hij; have := hVal j hj; omega
    have hStartMono : ∀ i j (hi : i < nws.size) (hj : j < nws.size), i < j → nws[i].1 ≤ nws[j].1 := by
      intro i j hi hj hij; have := hGap i j hi hj hij; have := hVal i hi; omega
    have hBin := findFirstEpochEndGt_spec startNs nws hEndMono 0 nws.size (Nat.zero_le _) (Nat.le_refl _)
      (fun i _ h => by omega) (fun j hj h => by omega)
    dsimp only at hBin
    rcases hBin with ⟨_, hBefore, _⟩
    let idx := findFirstEpochEndGt startNs nws 0 nws.size
    change intervalOverlapEpochWindowsFrom startNs endNs nws idx 0 = _
    rw [intervalOverlapEpochWindowsFrom_eq_drop startNs endNs nws hStartMono idx 0]
    rw [← Array.foldl_toList]
    have hStepEq : (fun acc (w : Int × Int) =>
        let lo := max startNs w.1; let hi := min endNs w.2; if lo < hi then acc + (hi - lo).toNat else acc) =
        epochOverlapStep startNs endNs := rfl
    rw [hStepEq]
    have hTakeZero : (nws.toList.take idx).foldl (epochOverlapStep startNs endNs) 0 = 0 := by
      refine foldl_epochOverlap_zero startNs endNs (nws.toList.take idx) 0 ?_
      intro w hw
      rcases List.getElem_of_mem hw with ⟨k, hk, hEq⟩
      have hkTake : k < idx ∧ k < nws.size := by
        simp only [List.length_take, Array.length_toList] at hk
        omega
      simp only [List.getElem_take, Array.getElem_toList] at hEq
      have hB := hBefore k hkTake.2 hkTake.1
      rw [hEq] at hB
      exact Or.inr hB
    have hSplit : nws.toList = nws.toList.take idx ++ nws.toList.drop idx :=
      (List.take_append_drop idx nws.toList).symm
    have hRhs : nws.toList.foldl (epochOverlapStep startNs endNs) 0 =
        (nws.toList.drop idx).foldl (epochOverlapStep startNs endNs) 0 := by
      calc nws.toList.foldl (epochOverlapStep startNs endNs) 0
          = (nws.toList.take idx ++ nws.toList.drop idx).foldl (epochOverlapStep startNs endNs) 0 := by
              rw [← hSplit]
        _ = (nws.toList.drop idx).foldl (epochOverlapStep startNs endNs)
              ((nws.toList.take idx).foldl (epochOverlapStep startNs endNs) 0) :=
              List.foldl_append
        _ = (nws.toList.drop idx).foldl (epochOverlapStep startNs endNs) 0 := by
              rw [hTakeZero]
    exact hRhs.symm

private theorem coalesceSmallGapListAux_spec (minGapNs : Nat) (cur : OffsetWindow) (rest : List OffsetWindow)
    (hValCur : cur.startNs ≤ cur.endNs)
    (hValRest : ∀ w ∈ rest, w.startNs ≤ w.endNs)
    (hDisj : List.Pairwise (fun a b => a.endNs < b.startNs) (cur :: rest)) :
    (coalesceSmallGapListAux minGapNs cur rest).length ≤ rest.length + 1 ∧
    (∀ w ∈ coalesceSmallGapListAux minGapNs cur rest, w.startNs ≤ w.endNs) ∧
    List.Pairwise (fun a b => a.endNs < b.startNs ∧ a.endNs + minGapNs ≤ b.startNs)
      (coalesceSmallGapListAux minGapNs cur rest) ∧
    (∀ w ∈ coalesceSmallGapListAux minGapNs cur rest, cur.startNs ≤ w.startNs) ∧
    (∀ hi, cur.endNs ≤ hi → (∀ u ∈ rest, u.endNs ≤ hi) →
      ∀ w ∈ coalesceSmallGapListAux minGapNs cur rest, w.endNs ≤ hi) ∧
    ((cur.startNs < cur.endNs ∧ ∀ u ∈ rest, u.startNs < u.endNs) →
      ∀ w ∈ coalesceSmallGapListAux minGapNs cur rest, w.startNs < w.endNs) ∧
    (∀ t, ((decide (cur.startNs ≤ t) && decide (t ≤ cur.endNs)) ||
           rest.any (fun w => decide (w.startNs ≤ t) && decide (t ≤ w.endNs))) = true →
          (coalesceSmallGapListAux minGapNs cur rest).any
            (fun w => decide (w.startNs ≤ t) && decide (t ≤ w.endNs)) = true) := by
  induction rest generalizing cur with
  | nil =>
    refine ⟨by simp [coalesceSmallGapListAux], ?_, List.pairwise_singleton _ _, ?_, ?_, ?_, ?_⟩
    · intro w hw; simp only [coalesceSmallGapListAux, List.mem_singleton] at hw; subst hw; exact hValCur
    · intro w hw; simp only [coalesceSmallGapListAux, List.mem_singleton] at hw; subst hw; exact Nat.le_refl _
    · intro hi hCur _ w hw; simp only [coalesceSmallGapListAux, List.mem_singleton] at hw; subst hw; exact hCur
    · intro hPos w hw; simp only [coalesceSmallGapListAux, List.mem_singleton] at hw; subst hw; exact hPos.1
    · intro t ht; simpa [coalesceSmallGapListAux] using ht
  | cons w tail ih =>
    unfold coalesceSmallGapListAux
    rcases List.pairwise_cons.mp hDisj with ⟨hCurLtAll, hPwTail⟩
    have hCurLtW : cur.endNs < w.startNs := hCurLtAll w (List.mem_cons_self ..)
    have hValW : w.startNs ≤ w.endNs := hValRest w (List.mem_cons_self ..)
    have hValTail : ∀ u ∈ tail, u.startNs ≤ u.endNs := fun u hu => hValRest u (List.mem_cons_of_mem _ hu)
    rcases List.pairwise_cons.mp hPwTail with ⟨hWLtTail, hPwTailOnly⟩
    split
    · rename_i hBridge
      let merged : OffsetWindow := { startNs := cur.startNs, endNs := max cur.endNs w.endNs }
      have hValM : merged.startNs ≤ merged.endNs := by dsimp [merged]; omega
      have hDisjM : List.Pairwise (fun a b => a.endNs < b.startNs) (merged :: tail) := by
        refine List.pairwise_cons.mpr ⟨?_, hPwTailOnly⟩
        intro u hu
        have h1 := hCurLtAll u (List.mem_cons_of_mem _ hu)
        have h2 := hWLtTail u hu
        dsimp [merged]; omega
      rcases ih merged hValM hValTail hDisjM with ⟨hLen, hV, hP, hMin, hMax, hPos, hSup⟩
      refine ⟨Nat.le_trans hLen (by simp only [List.length_cons]; omega), hV, hP, hMin, ?_, ?_, ?_⟩
      · intro hi hCurHi hRestHi
        have hWHi := hRestHi w (List.mem_cons_self ..)
        have hMHi : merged.endNs ≤ hi := by dsimp [merged]; omega
        exact hMax hi hMHi (fun u hu => hRestHi u (List.mem_cons_of_mem _ hu))
      · intro hPosIn
        have hPosM : merged.startNs < merged.endNs := by
          have := hPosIn.1; dsimp [merged]; omega
        exact hPos ⟨hPosM, fun u hu => hPosIn.2 u (List.mem_cons_of_mem _ hu)⟩
      · intro t ht
        refine hSup t ?_
        simp only [List.any_cons, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hTail
        · exact Or.inl ⟨h1, by dsimp [merged]; omega⟩
        · exact Or.inl ⟨by dsimp [merged]; omega, by dsimp [merged]; omega⟩
        · exact Or.inr hTail
    · rename_i hNoBridge
      rcases ih w hValW hValTail hPwTail with ⟨hLen, hV, hP, hMin, hMax, hPos, hSup⟩
      refine ⟨by simp only [List.length_cons]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hMem
        · exact hValCur
        · exact hV u hMem
      · refine List.pairwise_cons.mpr ⟨?_, hP⟩
        intro u hu
        have hWLe := hMin u hu
        exact ⟨by omega, by omega⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hMem
        · exact Nat.le_refl _
        · have := hMin u hMem; omega
      · intro hi hCurHi hRestHi u hu
        rcases List.mem_cons.mp hu with rfl | hMem
        · exact hCurHi
        · exact hMax hi (hRestHi w (List.mem_cons_self ..))
            (fun x hx => hRestHi x (List.mem_cons_of_mem _ hx)) u hMem
      · intro hPosIn u hu
        rcases List.mem_cons.mp hu with rfl | hMem
        · exact hPosIn.1
        · exact hPos ⟨hPosIn.2 w (List.mem_cons_self ..),
            fun x hx => hPosIn.2 x (List.mem_cons_of_mem _ hx)⟩ u hMem
      · intro t ht
        simp only [List.any_cons, Bool.or_eq_true] at ht ⊢
        rcases ht with hCur | hRest
        · exact Or.inl hCur
        · exact Or.inr (hSup t ((Bool.or_eq_true _ _).mpr hRest))

private theorem mergeBySplitsAux_spec (minGapNs : Nat) (splits : Array Bool)
    (idx remSplits : Nat) (cur : OffsetWindow) (rest : List OffsetWindow)
    (hValCur : cur.startNs ≤ cur.endNs)
    (hValRest : ∀ w ∈ rest, w.startNs ≤ w.endNs)
    (hSep : List.Pairwise (fun a b => a.endNs < b.startNs ∧ a.endNs + minGapNs ≤ b.startNs) (cur :: rest)) :
    (mergeBySplitsAux splits idx remSplits cur rest).length ≤ remSplits + 1 ∧
    (mergeBySplitsAux splits idx remSplits cur rest).length ≤ rest.length + 1 ∧
    (∀ w ∈ mergeBySplitsAux splits idx remSplits cur rest, w.startNs ≤ w.endNs) ∧
    List.Pairwise (fun a b => a.endNs < b.startNs ∧ a.endNs + minGapNs ≤ b.startNs)
      (mergeBySplitsAux splits idx remSplits cur rest) ∧
    (∀ w ∈ mergeBySplitsAux splits idx remSplits cur rest, cur.startNs ≤ w.startNs) ∧
    (∀ hi, cur.endNs ≤ hi → (∀ u ∈ rest, u.endNs ≤ hi) →
      ∀ w ∈ mergeBySplitsAux splits idx remSplits cur rest, w.endNs ≤ hi) ∧
    ((cur.startNs < cur.endNs ∧ ∀ u ∈ rest, u.startNs < u.endNs) →
      ∀ w ∈ mergeBySplitsAux splits idx remSplits cur rest, w.startNs < w.endNs) ∧
    (∀ t, ((decide (cur.startNs ≤ t) && decide (t ≤ cur.endNs)) ||
           rest.any (fun w => decide (w.startNs ≤ t) && decide (t ≤ w.endNs))) = true →
          (mergeBySplitsAux splits idx remSplits cur rest).any
            (fun w => decide (w.startNs ≤ t) && decide (t ≤ w.endNs)) = true) := by
  induction rest generalizing idx remSplits cur with
  | nil =>
    refine ⟨by simp [mergeBySplitsAux], by simp [mergeBySplitsAux], ?_,
            List.pairwise_singleton _ _, ?_, ?_, ?_, ?_⟩
    · intro w hw; simp only [mergeBySplitsAux, List.mem_singleton] at hw; subst hw; exact hValCur
    · intro w hw; simp only [mergeBySplitsAux, List.mem_singleton] at hw; subst hw; exact Nat.le_refl _
    · intro hi hCur _ w hw; simp only [mergeBySplitsAux, List.mem_singleton] at hw; subst hw; exact hCur
    · intro hPos w hw; simp only [mergeBySplitsAux, List.mem_singleton] at hw; subst hw; exact hPos.1
    · intro t ht; simpa [mergeBySplitsAux] using ht
  | cons w tail ih =>
    unfold mergeBySplitsAux
    rcases List.pairwise_cons.mp hSep with ⟨hCurSepAll, hPwTail⟩
    have hCurSepW := hCurSepAll w (List.mem_cons_self ..)
    have hValW : w.startNs ≤ w.endNs := hValRest w (List.mem_cons_self ..)
    have hValTail : ∀ u ∈ tail, u.startNs ≤ u.endNs := fun u hu => hValRest u (List.mem_cons_of_mem _ hu)
    rcases List.pairwise_cons.mp hPwTail with ⟨hWSepTail, hPwTailOnly⟩
    split
    · rename_i hDoSplit
      have hRemPos : remSplits > 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hDoSplit
        exact hDoSplit.1
      rcases ih (idx + 1) (remSplits - 1) w hValW hValTail hPwTail with
        ⟨hCap, hLen, hV, hP, hMin, hMax, hPos, hSup⟩
      refine ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
              ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hMem
        · exact hValCur
        · exact hV u hMem
      · refine List.pairwise_cons.mpr ⟨?_, hP⟩
        intro u hu
        have hWLe := hMin u hu
        exact ⟨by omega, by omega⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hMem
        · exact Nat.le_refl _
        · have := hMin u hMem; omega
      · intro hi hCurHi hRestHi u hu
        rcases List.mem_cons.mp hu with rfl | hMem
        · exact hCurHi
        · exact hMax hi (hRestHi w (List.mem_cons_self ..))
            (fun x hx => hRestHi x (List.mem_cons_of_mem _ hx)) u hMem
      · intro hPosIn u hu
        rcases List.mem_cons.mp hu with rfl | hMem
        · exact hPosIn.1
        · exact hPos ⟨hPosIn.2 w (List.mem_cons_self ..),
            fun x hx => hPosIn.2 x (List.mem_cons_of_mem _ hx)⟩ u hMem
      · intro t ht
        simp only [List.any_cons, Bool.or_eq_true] at ht ⊢
        rcases ht with hCur | hRest
        · exact Or.inl hCur
        · exact Or.inr (hSup t ((Bool.or_eq_true _ _).mpr hRest))
    · rename_i hNoSplit
      let merged : OffsetWindow := { startNs := cur.startNs, endNs := max cur.endNs w.endNs }
      have hValM : merged.startNs ≤ merged.endNs := by dsimp [merged]; omega
      have hSepM : List.Pairwise (fun a b => a.endNs < b.startNs ∧ a.endNs + minGapNs ≤ b.startNs)
          (merged :: tail) := by
        refine List.pairwise_cons.mpr ⟨?_, hPwTailOnly⟩
        intro u hu
        have h1 := hCurSepAll u (List.mem_cons_of_mem _ hu)
        have h2 := hWSepTail u hu
        dsimp [merged]; omega
      rcases ih (idx + 1) remSplits merged hValM hValTail hSepM with
        ⟨hCap, hLen, hV, hP, hMin, hMax, hPos, hSup⟩
      refine ⟨hCap, Nat.le_trans hLen (by simp only [List.length_cons]; omega), hV, hP, hMin, ?_, ?_, ?_⟩
      · intro hi hCurHi hRestHi
        have hWHi := hRestHi w (List.mem_cons_self ..)
        have hMHi : merged.endNs ≤ hi := by dsimp [merged]; omega
        exact hMax hi hMHi (fun u hu => hRestHi u (List.mem_cons_of_mem _ hu))
      · intro hPosIn
        have hPosM : merged.startNs < merged.endNs := by
          have := hPosIn.1; dsimp [merged]; omega
        exact hPos ⟨hPosM, fun u hu => hPosIn.2 u (List.mem_cons_of_mem _ hu)⟩
      · intro t ht
        refine hSup t ?_
        simp only [List.any_cons, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hTail
        · exact Or.inl ⟨h1, by dsimp [merged]; omega⟩
        · exact Or.inl ⟨by dsimp [merged]; omega, by dsimp [merged]; omega⟩
        · exact Or.inr hTail

private theorem capOffsetWindows_spec (minGapNs maxWindows : Nat) (ws : Array OffsetWindow)
    (hVal : ∀ w ∈ ws.toList, w.startNs ≤ w.endNs)
    (hSep : List.Pairwise (fun a b => a.endNs < b.startNs ∧ a.endNs + minGapNs ≤ b.startNs) ws.toList) :
    (capOffsetWindows maxWindows ws).size ≤ max 1 maxWindows ∧
    (capOffsetWindows maxWindows ws).size ≤ ws.size ∧
    (∀ w ∈ (capOffsetWindows maxWindows ws).toList, w.startNs ≤ w.endNs) ∧
    List.Pairwise (fun a b => a.endNs < b.startNs ∧ a.endNs + minGapNs ≤ b.startNs)
      (capOffsetWindows maxWindows ws).toList ∧
    (∀ lo, (∀ u ∈ ws.toList, lo ≤ u.startNs) →
      ∀ w ∈ (capOffsetWindows maxWindows ws).toList, lo ≤ w.startNs) ∧
    (∀ hi, (∀ u ∈ ws.toList, u.endNs ≤ hi) →
      ∀ w ∈ (capOffsetWindows maxWindows ws).toList, w.endNs ≤ hi) ∧
    ((∀ u ∈ ws.toList, u.startNs < u.endNs) →
      ∀ w ∈ (capOffsetWindows maxWindows ws).toList, w.startNs < w.endNs) ∧
    (∀ t, inOffsetWindows t ws = true → inOffsetWindows t (capOffsetWindows maxWindows ws) = true) := by
  unfold capOffsetWindows
  dsimp only
  split
  · rename_i hLe
    exact ⟨hLe, Nat.le_refl _, hVal, hSep, fun _ h => h, fun _ h => h, fun h => h, fun _ h => h⟩
  · rename_i hGt
    cases hList : ws.toList with
    | nil =>
      have hSz0 : ws.size = 0 := by
        have := congrArg List.length hList
        simpa using this
      omega
    | cons w rest =>
      have hValW : w.startNs ≤ w.endNs := hVal w (by rw [hList]; exact List.mem_cons_self ..)
      have hValRest : ∀ u ∈ rest, u.startNs ≤ u.endNs := fun u hu =>
        hVal u (by rw [hList]; exact List.mem_cons_of_mem _ hu)
      have hSep' : List.Pairwise (fun a b => a.endNs < b.startNs ∧ a.endNs + minGapNs ≤ b.startNs) (w :: rest) := by
        rw [← hList]; exact hSep
      have hWsLen : ws.size = rest.length + 1 := by
        have := congrArg List.length hList
        simpa using this
      rcases mergeBySplitsAux_spec minGapNs _ 0 (max 1 maxWindows - 1) w rest hValW hValRest hSep' with
        ⟨hCap, hLen, hV, hP, hMin, hMax, hPos, hSup⟩
      have hCap1 : max 1 maxWindows - 1 + 1 = max 1 maxWindows := by omega
      refine ⟨by simpa [List.size_toArray, hCap1] using hCap,
              by simpa [List.size_toArray, hWsLen] using hLen,
              by simpa [List.toList_toArray] using hV,
              by simpa [List.toList_toArray] using hP, ?_, ?_, ?_, ?_⟩
      · intro lo hLo u hu
        have hWLo := hLo w (List.mem_cons_self ..)
        have := hMin u (by simpa [List.toList_toArray] using hu)
        omega
      · intro hi hHi u hu
        exact hMax hi (hHi w (List.mem_cons_self ..))
          (fun x hx => hHi x (List.mem_cons_of_mem _ hx)) u (by simpa [List.toList_toArray] using hu)
      · intro hPosIn u hu
        exact hPos ⟨hPosIn w (List.mem_cons_self ..),
          fun x hx => hPosIn x (List.mem_cons_of_mem _ hx)⟩ u (by simpa [List.toList_toArray] using hu)
      · intro t ht
        unfold inOffsetWindows at ht ⊢
        rw [← Array.any_toList] at ht ⊢
        rw [hList, List.any_cons] at ht
        simpa [List.toList_toArray] using hSup t ht

/-- `coalesceOffsetWindowsForXctrace` always produces valid, strictly disjoint, `minGapNs`-separated
    windows bounded by both `max 1 maxWindows` and `(normalizeOffsetWindows ws).size`, preserving
    strict positive widths, convex-hull bounds, superset coverage, and exact `bridgedGaps` meaning. -/
theorem coalesceOffsetWindowsForXctrace_sound (ws : Array OffsetWindow) (minGapNs maxWindows : Nat) :
    let norm := normalizeOffsetWindows ws
    let out := coalesceOffsetWindowsForXctrace ws minGapNs maxWindows
    let res := out.1
    res.size ≤ max 1 maxWindows ∧
    res.size ≤ norm.size ∧
    (∀ w ∈ res.toList, w.startNs ≤ w.endNs) ∧
    List.Pairwise (fun a b => a.endNs < b.startNs ∧ a.endNs + minGapNs ≤ b.startNs) res.toList ∧
    ((∀ w ∈ norm.toList, w.startNs < w.endNs) → ∀ w ∈ res.toList, w.startNs < w.endNs) ∧
    (∀ lo, (∀ w ∈ norm.toList, lo ≤ w.startNs) → ∀ w ∈ res.toList, lo ≤ w.startNs) ∧
    (∀ hi, (∀ w ∈ norm.toList, w.endNs ≤ hi) → ∀ w ∈ res.toList, w.endNs ≤ hi) ∧
    (∀ t, inOffsetWindows t norm = true → inOffsetWindows t res = true) ∧
    out.2 = decide (res.size < norm.size) := by
  dsimp only
  unfold coalesceOffsetWindowsForXctrace
  dsimp only
  let norm := normalizeOffsetWindows ws
  let step1 := (coalesceSmallGapList minGapNs norm.toList).toArray
  let res := capOffsetWindows maxWindows step1
  show res.size ≤ max 1 maxWindows ∧
    res.size ≤ norm.size ∧
    (∀ w ∈ res.toList, w.startNs ≤ w.endNs) ∧
    List.Pairwise (fun a b => a.endNs < b.startNs ∧ a.endNs + minGapNs ≤ b.startNs) res.toList ∧
    ((∀ w ∈ norm.toList, w.startNs < w.endNs) → ∀ w ∈ res.toList, w.startNs < w.endNs) ∧
    (∀ lo, (∀ w ∈ norm.toList, lo ≤ w.startNs) → ∀ w ∈ res.toList, lo ≤ w.startNs) ∧
    (∀ hi, (∀ w ∈ norm.toList, w.endNs ≤ hi) → ∀ w ∈ res.toList, w.endNs ≤ hi) ∧
    (∀ t, inOffsetWindows t norm = true → inOffsetWindows t res = true) ∧
    decide (res.size < norm.size) = decide (res.size < norm.size)
  have hNorm := normalizeOffsetWindows_valid_and_disjoint ws
  have hStep1 :
      step1.size ≤ norm.size ∧
      (∀ w ∈ step1.toList, w.startNs ≤ w.endNs) ∧
      List.Pairwise (fun a b => a.endNs < b.startNs ∧ a.endNs + minGapNs ≤ b.startNs) step1.toList ∧
      ((∀ w ∈ norm.toList, w.startNs < w.endNs) → ∀ w ∈ step1.toList, w.startNs < w.endNs) ∧
      (∀ lo, (∀ w ∈ norm.toList, lo ≤ w.startNs) → ∀ w ∈ step1.toList, lo ≤ w.startNs) ∧
      (∀ hi, (∀ w ∈ norm.toList, w.endNs ≤ hi) → ∀ w ∈ step1.toList, w.endNs ≤ hi) ∧
      (∀ t, inOffsetWindows t norm = true → inOffsetWindows t step1 = true) := by
    cases hEq : norm.toList with
    | nil =>
      refine ⟨by simp [step1, coalesceSmallGapList, hEq],
              fun _ h => by simp [step1, coalesceSmallGapList, hEq] at h,
              by simp [step1, coalesceSmallGapList, hEq],
              fun _ _ h => by simp [step1, coalesceSmallGapList, hEq] at h,
              fun _ _ _ h => by simp [step1, coalesceSmallGapList, hEq] at h,
              fun _ _ _ h => by simp [step1, coalesceSmallGapList, hEq] at h, ?_⟩
      intro t ht
      unfold inOffsetWindows at ht
      rw [← Array.any_toList, hEq] at ht
      simp at ht
    | cons w rest =>
      have hValW : w.startNs ≤ w.endNs := hNorm.1 w (by rw [hEq]; exact List.mem_cons_self ..)
      have hValRest : ∀ u ∈ rest, u.startNs ≤ u.endNs := fun u hu =>
        hNorm.1 u (by rw [hEq]; exact List.mem_cons_of_mem _ hu)
      have hDisj' : List.Pairwise (fun a b => a.endNs < b.startNs) (w :: rest) := by
        rw [← hEq]; exact hNorm.2
      have hNormSz : norm.size = rest.length + 1 := by
        have := congrArg List.length hEq
        simpa using this
      rcases coalesceSmallGapListAux_spec minGapNs w rest hValW hValRest hDisj' with
        ⟨hLen, hV, hP, hMin, hMax, hPos, hSup⟩
      refine ⟨by simpa [step1, coalesceSmallGapList, hEq, List.size_toArray, hNormSz] using hLen,
              by simpa [step1, coalesceSmallGapList, hEq, List.toList_toArray] using hV,
              by simpa [step1, coalesceSmallGapList, hEq, List.toList_toArray] using hP, ?_, ?_, ?_, ?_⟩
      · intro hPosIn u hu
        simp only [step1, coalesceSmallGapList, hEq] at hu
        exact hPos ⟨hPosIn w (List.mem_cons_self ..),
          fun x hx => hPosIn x (List.mem_cons_of_mem _ hx)⟩ u hu
      · intro lo hLo u hu
        simp only [step1, coalesceSmallGapList, hEq] at hu
        have hWLo := hLo w (List.mem_cons_self ..)
        have := hMin u hu
        omega
      · intro hi hHi u hu
        simp only [step1, coalesceSmallGapList, hEq] at hu
        exact hMax hi (hHi w (List.mem_cons_self ..))
          (fun x hx => hHi x (List.mem_cons_of_mem _ hx)) u hu
      · intro t ht
        unfold inOffsetWindows at ht ⊢
        rw [← Array.any_toList]
        simp only [step1, coalesceSmallGapList, hEq]
        rw [← Array.any_toList, hEq, List.any_cons] at ht
        exact hSup t ht
  rcases hStep1 with ⟨hSz1, hV1, hP1, hPos1, hLo1, hHi1, hSup1⟩
  rcases capOffsetWindows_spec minGapNs maxWindows step1 hV1 hP1 with
    ⟨hCap, hSz2, hV2, hP2, hLo2, hHi2, hPos2, hSup2⟩
  exact ⟨hCap, Nat.le_trans hSz2 hSz1, hV2, hP2,
    fun h => hPos2 (hPos1 h),
    fun lo h => hLo2 lo (hLo1 lo h),
    fun hi h => hHi2 hi (hHi1 hi h),
    fun t ht => hSup2 t (hSup1 t ht), rfl⟩

/-- Raw timing lines exceeding the 64-byte protocol cap are always rejected. -/
theorem parseRawTimingLine_rejects_over64 (bs : ByteArray) (h : bs.size > 64) :
    parseRawTimingLine? bs = none := by
  unfold parseRawTimingLine?
  simp [h]

/-- Raw timing lines containing any embedded NUL (`0x00`) byte are always rejected. -/
theorem parseRawTimingLine_rejects_nul (bs : ByteArray) (h : bs.data.any (· == 0) = true) :
    parseRawTimingLine? bs = none := by
  unfold parseRawTimingLine?
  rw [h]
  simp

/-- O(1) bounded-memory invariant for `TimingLineState.feedByte`: feeding any arbitrary byte
    preserves `buf.size ≤ 64`. -/
theorem timingLineState_feedByte_bounded (st : TimingLineState) (b : UInt8)
    (h : st.buf.size ≤ 64) :
    (st.feedByte b).1.buf.size ≤ 64 := by
  unfold TimingLineState.feedByte
  split
  · exact Nat.zero_le 64
  · split
    · exact Nat.zero_le 64
    · split
      · exact h
      · split
        · exact Nat.zero_le 64
        · rename_i hNotGe
          simp only [ByteArray.size_push]
          omega

/-- Once an embedded NUL byte is observed on a line (`st.hasNul = true`), `feedByte` never emits
    a token on `\n` and keeps `hasNul = true` across all non-`\n` bytes. -/
theorem timingLineState_feedByte_nul_suppresses (st : TimingLineState) (b : UInt8)
    (hNul : st.hasNul = true) :
    (st.feedByte b).2 = none ∧ (b ≠ 0x0a → (st.feedByte b).1.hasNul = true) := by
  unfold TimingLineState.feedByte
  by_cases hNl : b == 0x0a
  · simp [hNl, hNul]
    exact beq_iff_eq.mp hNl
  · simp only [hNl, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨rfl, fun _ => rfl⟩
    · simp [hNul]

/-- Once a line exceeds the 64-byte cap (`st.overflow = true`), `feedByte` never emits a token
    on `\n` and keeps `overflow = true` across all non-`\n` bytes. -/
theorem timingLineState_feedByte_overflow_suppresses (st : TimingLineState) (b : UInt8)
    (hOver : st.overflow = true) :
    (st.feedByte b).2 = none ∧ (b ≠ 0x0a → (st.feedByte b).1.overflow = true) := by
  unfold TimingLineState.feedByte
  by_cases hNl : b == 0x0a
  · simp [hNl, hOver]
    exact beq_iff_eq.mp hNl
  · simp only [hNl, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨rfl, fun _ => hOver⟩
    · simp [hOver]

/-- `driftCorrectEpoch` never diverges from the monotonic spawn projection by more than 50 ms
    (`50_000_000` ns), regardless of arbitrarily large NTP wall-clock jumps. -/
theorem driftCorrectEpoch_within_bound (spawnMono : Nat) (spawnEpoch : Int)
    (obsMono : Nat) (obsEpoch : Int) :
    let monoDelta : Int := if obsMono >= spawnMono then Int.ofNat (obsMono - spawnMono) else 0
    (driftCorrectEpoch spawnMono spawnEpoch obsMono obsEpoch - (spawnEpoch + monoDelta)).natAbs ≤ 50_000_000 := by
  dsimp only
  unfold driftCorrectEpoch
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  split <;> split <;> omega

/-- `closeTimingWindow` never produces an inverted window on either UTC epoch or monotonic clocks,
    and preserves the exact monotonic span under backward NTP wall-clock steps. -/
theorem closeTimingWindow_valid (sE : Int) (sM : Nat) (eE : Int) (eM : Nat) :
    (closeTimingWindow sE sM eE eM).startEpochNs ≤ (closeTimingWindow sE sM eE eM).endEpochNs ∧
    (closeTimingWindow sE sM eE eM).startMonoNs ≤ (closeTimingWindow sE sM eE eM).endMonoNs ∧
    (eE < sE → sM ≤ eM →
      (closeTimingWindow sE sM eE eM).endEpochNs - (closeTimingWindow sE sM eE eM).startEpochNs =
      Int.ofNat (eM - sM)) := by
  unfold closeTimingWindow
  dsimp only
  split <;> simp only [Int.ofNat_eq_natCast] <;> refine ⟨by omega, by omega, fun _ _ => by omega⟩

/-! ### 5. Compile-Time Axiom Audit (Zero `sorryAx`) -/

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let attested : List Name := [
    ``kimDeMetsSpend_nonneg,
    ``kimDeMetsSchedule_sum,
    ``kimDeMets_anytime_fwer_bound,
    ``kimDeMets_batch_fwer_bound,
    ``clampRho_bounds,
    ``dfEffFromRho_bounds,
    ``dfEffFromRho_ge_three,
    ``dfEffOpt_ge_three,
    ``guardedRejectLowerWithRhoDf_sound,
    ``guardedRejectUpperWithRhoDf_sound,
    ``guardedRejectLowerWithRho_sound,
    ``guardedRejectUpperWithRho_sound,
    ``guardedRejectLower_sound,
    ``guardedRejectUpper_sound,
    ``marriottPopeRho_scale_pos,
    ``marriottPopeRho_pairedResiduals_eq,
    ``pairedResiduals_common_mode_zero,
    ``ratioJackknifeDiffs_mean_eq_linearPairedDiffs,
    ``ratioJackknifeDiffs_common_mode_zero_var,
    ``johnsonLowerMean_ge_meanRat,
    ``rejectLowerTailWithRho_conservative_vs_studentT,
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
    ``applyMemoryGate_preserves_higher_priority,
    ``applyMemoryGate_promotes_on_exceed,
    ``applyMemoryGate_respects_floor,
    ``applyMemoryGate_zero_floor_promotes,
    ``hasPersistentECoreSkew_iff,
    ``hasCandDisadvantagedECoreSkew_iff,
    ``applyECoreGate_skew_blocks_perf_verdicts,
    ``applyECoreGate_cand_disadvantaged_blocks_regression,
    ``applyECoreGate_preserves_regression_when_cand_advantaged,
    ``applyECoreGate_preserves_inconclusive,
    ``applyECoreGate_preserves_correctness,
    ``applyECoreGateForMetric_ecore_sensitive,
    ``applyECoreGateForMetric_invariant_preserves,
    ``compareMetric_parseNormalized?_asStr,
    ``hasAsymmetricInvolCtxSwitches_symmetric,
    ``hasAsymmetricInvolCtxSwitches_below_peak,
    ``hasAsymmetricInvolCtxSwitches_comm,
    ``hasMissingChildPmuCounters_none,
    ``hasMissingChildPmuCounters_below_min,
    ``hasMissingChildPmuCounters_normal_clock,
    ``hasMissingChildPmuCounters_iff,
    ``effectiveBlockParamsWithOverrides_default_eq,
    ``effectiveBlockParamsWithOverrides_sound,
    ``effectiveBlockParamsWithOverrides_respects_explicit_uMax,
    ``effectiveBlockParamsWithOverrides_respects_explicit_minWin,
    ``effectiveBlockParamsWithOverrides_jit_no_premature_win,
    ``effectiveBlockParams_sound,
    ``earlyStopVerdict_equiv_requires_minWin,
    ``buildLookPlan_reg_fwer_bound,
    ``buildLookPlan_win_none_below_minWin,
    ``holmStepDown_length,
    ``holmStepDown_dominates_bonferroni,
    ``holmStepDown_first_null_threshold,
    ``holmStepDown_fwer_bound,
    ``buildSuiteLookPlan_fwer_budget,
    ``finalizeSuiteDecision_regression_fail_closed,
    ``isSlowUntestable_of_two_se,
    ``finalizeSuiteDecision_drift_blocks_win,
    ``finalizeSuiteDecision_agg_untestable_blocks_win,
    ``finalizeSuiteDecision_slow_untestable_blocks_win,
    ``finalizeSuiteDecision_regWarn_blocks_win,
    ``suiteEarlyStopVerdict_consistent_with_finalize,
    ``earlyStopVerdict_consistent_with_finalize,
    ``roundRat_neg,
    ``roundRat_bounds,
    ``roundRat_intCast,
    ``roundRat_mono,
    ``relDeltaBps_bounds,
    ``relDeltaCeilBps_le_iff,
    ``relDeltaCeilBps_gt_iff,
    ``relDeltaBps_self,
    ``relDeltaBps_nonpos_of_le,
    ``relDeltaBps_nonneg_of_ge,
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
    ``stripCharPrefix_eq_some_iff,
    ``stripCharPrefix_isSome_iff,
    ``hasCharSuffix_iff,
    ``findAfterCharSublist_sound,
    ``findAfterCharSublist_complete,
    ``findAfterCharSublist_isSome_iff,
    ``globMatchChars_no_star,
    ``globMatchChars_prefix_star,
    ``globMatchChars_prefix_star_iff,
    ``globMatchChars_prefix_star_suffix_iff,
    ``globMatchChars_star_mid_star_iff,
    ``globMatchChars_star_all,
    ``globMatchChars_star_star_all,
    ``globMatchChars_self,
    ``globMatch_star_all,
    ``globMatch_self,
    ``symMatchesPrefix_startsWith,
    ``symMatchesPrefix_no_colons,
    ``symMatchesPrefix_rust_impl,
    ``symMatchesPrefix_rust_ref_impl,
    ``symMatchesPrefix_rust_mut_ref_impl,
    ``symMatchesPrefix_rust_ptr_impl,
    ``symMatchesPrefix_rust_slice_impl,
    ``symMatchesPrefix_rust_external_angle_false,
    ``symMatchesPrefix_rust_external_vec_false,
    ``symMatchesOwnedPrefix_startsWith,
    ``symMatchesOwnedPrefix_of_symMatchesPrefix,
    ``symMatchesOwnedPrefix_trait_impl,
    ``classifyScaling_offset_invariant,
    ``normalizeClosedList_valid_and_disjoint,
    ``normalizeClosedList_disjoint_at_most_one,
    ``inClosedList_normalizeClosedList,
    ``normalizeClosedList_endVal_le,
    ``normalizeOffsetWindows_valid_and_disjoint,
    ``normalizeOffsetWindows_disjoint_at_most_one,
    ``inOffsetWindows_normalizeOffsetWindows,
    ``normalizeEpochWindows_valid_and_disjoint,
    ``inEpochWindows_normalizeEpochWindows,
    ``epochWindowsToOffsetWindows_valid_and_disjoint,
    ``epochWindowsToOffsetWindows_cap_sound,
    ``inOffsetWindows_epochWindowsToOffsetWindows,
    ``inSortedEpochWindows_of_valid_disjoint,
    ``inSortedEpochWindows_normalizeEpochWindows,
    ``inSortedOffsetWindows_of_valid_disjoint,
    ``inSortedOffsetWindows_normalizeOffsetWindows,
    ``intervalOverlapEpochWindows_eq_foldl,
    ``coalesceOffsetWindowsForXctrace_sound,
    ``parseRawTimingLine_rejects_over64,
    ``parseRawTimingLine_rejects_nul,
    ``timingLineState_feedByte_bounded,
    ``timingLineState_feedByte_nul_suppresses,
    ``timingLineState_feedByte_overflow_suppresses,
    ``driftCorrectEpoch_within_bound,
    ``closeTimingWindow_valid
  ]
  let env ← getEnv
  for thm in attested do
    if !env.contains thm then throwError "missing theorem {thm}"
    for ax in ← Lean.collectAxioms thm do
      if !allowed.contains ax then throwError "theorem {thm} uses disallowed axiom {ax}"
  logInfo m!"Proofs verified: {attested.length} core theorems checked (standard Lean axioms only, zero sorryAx)."

end Melpomene.Proofs
