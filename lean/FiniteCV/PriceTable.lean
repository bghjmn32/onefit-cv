import FiniteCV.OrderedAlgebra

/-! # The price table from second moments -/
namespace FiniteCV.PriceTable

open Lean.Grind
variable {F : Type} [OrderedField F] {Ω : Type} {K b : Nat}

/-- The double sum `∑_{k<K} ∑_{i<b}`. -/
def gsum (f : Fin K → Fin b → F) : F := finSum K (fun k => finSum b (fun i => f k i))

/-- Whether fold `k'` belongs to the training set of fold `k` (1 if it does, 0 if not). -/
def out (k k' : Fin K) : F := if k' = k then 0 else 1

/-- Sum over the training set of fold `k`. -/
def trainSum (k : Fin K) (f : Fin K → Fin b → F) : F := gsum (fun k' i => out k k' * f k' i)

/-- Size of the training set, `L = (K-1)b`. -/
def trainSize (F : Type) [OrderedField F] (K b : Nat) : F := ((K : F) - 1) * (b : F)

/-- Sample size, `n = Kb`. -/
def sampleSize (F : Type) [OrderedField F] (K b : Nat) : F := (K : F) * (b : F)

theorem gsum_congr {f g : Fin K → Fin b → F} (h : ∀ k i, f k i = g k i) : gsum f = gsum g :=
  finSum_congr (fun k => finSum_congr (h k))

theorem gsum_add (f g : Fin K → Fin b → F) :
    gsum (fun k i => f k i + g k i) = gsum f + gsum g := by
  simp only [gsum, finSum_add]

theorem gsum_mul (a : F) (f : Fin K → Fin b → F) :
    gsum (fun k i => a * f k i) = a * gsum f := by
  simp only [gsum, finSum_mul]

theorem gsum_const (a : F) : gsum (fun (_ : Fin K) (_ : Fin b) => a) = sampleSize F K b * a := by
  simp only [gsum, finSum_const, sampleSize]; grind only

theorem gsum_pick (k : Fin K) (i : Fin b) (f : Fin K → Fin b → F) :
    gsum (fun k' i' => if k = k' ∧ i = i' then f k' i' else 0) = f k i := by
  have inner (k' : Fin K) : finSum b (fun i' => if k = k' ∧ i = i' then f k' i' else 0)
      = if k = k' then f k' i else 0 := by
    by_cases h : k = k'
    · simp only [h, true_and, ite_true, finSum_pick]
    · simp only [h, false_and, ite_false, finSum_const, Semiring.mul_zero]
  simp only [gsum, inner, finSum_pick]

theorem outer_count (k : Fin K) (a : F) : finSum K (fun k' => out k k' * a) = ((K : F) - 1) * a := by
  have e (k' : Fin K) : out k k' * a = a - (if k = k' then a else 0) := by
    unfold out; by_cases h : k' = k
    · subst h; simp only [ite_true]; grind only
    · have h' : ¬ k = k' := fun e => h e.symm
      simp only [h, h', ite_false]; grind only
  simp only [e, finSum_sub, finSum_const, finSum_pick k (fun _ => a)]; grind only

theorem outer_count₂ {k l : Fin K} (h : k ≠ l) (a : F) :
    finSum K (fun k' => out k k' * (out l k' * a)) = ((K : F) - 2) * a := by
  have e (k' : Fin K) : out k k' * (out l k' * a)
      = a - (if k = k' then a else 0) - (if l = k' then a else 0) := by
    unfold out
    by_cases h1 : k = k'
    · subst h1
      have h2 : ¬ l = k := fun e => h e.symm
      simp only [h2, h, ite_true, ite_false]; grind only
    · by_cases h2 : l = k'
      · subst h2
        have h3 : ¬ l = k := fun e => h1 e.symm
        simp only [h1, h3, ite_true, ite_false]; grind only
      · have h3 : ¬ k' = k := fun e => h1 e.symm
        have h4 : ¬ k' = l := fun e => h2 e.symm
        simp only [h1, h2, h3, h4, ite_false]; grind only
  simp only [e, finSum_sub, finSum_const, finSum_pick k (fun _ => a), finSum_pick l (fun _ => a)]
  grind only

theorem trainSum_const (k : Fin K) (a : F) :
    trainSum (b := b) k (fun _ _ => a) = trainSize F K b * a := by
  simp only [trainSum, gsum, finSum_const]
  have e (k' : Fin K) : (b : F) * (out k k' * a) = out k k' * ((b : F) * a) := by grind only
  simp only [e, outer_count, trainSize]; grind only

theorem trainSum_pick (l k : Fin K) (i : Fin b) (x : F) :
    trainSum l (fun k' i' => if k = k' ∧ i = i' then x else 0) = out l k * x := by
  have e (k' : Fin K) (i' : Fin b) : out l k' * (if k = k' ∧ i = i' then x else 0)
      = if k = k' ∧ i = i' then out l k' * x else 0 := by
    split
    · rfl
    · exact Semiring.mul_zero _
  simp only [trainSum, e]
  exact gsum_pick k i (fun k' _ => out l k' * x)

/-- The loss table `e_{ki} = θ + J_{ki} + (average of η over the training set of fold k)`. -/
def loss (θ : F) (J η : Fin K → Fin b → Ω → F) (k : Fin K) (i : Fin b) (ω : Ω) : F :=
  θ + J k i ω + trainSum k (fun k' i' => η k' i' ω) / trainSize F K b

/-- Risk of the fold-`k` model: `θ +` the average of `η` over the training set. -/
def foldRisk (θ : F) (η : Fin K → Fin b → Ω → F) (k : Fin K) (ω : Ω) : F :=
  θ + trainSum k (fun k' i' => η k' i' ω) / trainSize F K b

/-- The cross-validation estimate `R̂`, the average of the whole table. -/
def Rhat (e : Fin K → Fin b → Ω → F) (ω : Ω) : F :=
  gsum (fun k i => e k i ω) / sampleSize F K b

/-- The target `R̄`, the average of the risks of the fold models. -/
def Rbar (R : Fin K → Ω → F) (ω : Ω) : F := finSum K (fun k => R k ω) / (K : F)

/-- Second-moment structure of `(J, η)`: variance `D` at one point, no correlation between
different points of the same fold, covariance `cD/L` across folds; `Cov(J,η)` is `BD` at the same
point and zero elsewhere; `η` is uncorrelated between points with variance `AD`. -/
structure SecondMoments (P : Law Ω F) (J η : Fin K → Fin b → Ω → F) (D c B A : F) : Prop where
  meanJ : ∀ k i, P.E (J k i) = 0
  meanη : ∀ k i, P.E (η k i) = 0
  JJ : ∀ k i l j, P.E (fun ω => J k i ω * J l j ω) =
    if k = l then (if i = j then D else 0) else c * D / trainSize F K b
  Jη : ∀ k i l j, P.E (fun ω => J k i ω * η l j ω) = if k = l ∧ i = j then B * D else 0
  ηη : ∀ k i l j, P.E (fun ω => η k i ω * η l j ω) = if k = l ∧ i = j then A * D else 0

/-- The three second moments of the table in units of `D`: `1 + A/L` for the same entry, `A/L`
for two entries of the same fold, `c/L + 2B/L + A(K-2)b/L²` for two entries of different folds. -/
def tableCov (K b : Nat) (c B A : F) (k : Fin K) (i : Fin b) (l : Fin K) (j : Fin b) : F :=
  if k = l then (if i = j then 1 + A / trainSize F K b else A / trainSize F K b)
  else c / trainSize F K b + 2 * B / trainSize F K b
    + A * (((K : F) - 2) * (b : F)) / trainSize F K b ^ 2

theorem E_gsum (P : Law Ω F) (x : Fin K → Fin b → Ω → F) :
    P.E (fun ω => gsum (fun k i => x k i ω)) = gsum (fun k i => P.E (x k i)) := by
  unfold gsum
  rw [Law.E_sum P (fun k ω => finSum b (fun i => x k i ω))]
  exact finSum_congr (fun k => Law.E_sum P (x k))

theorem E_mul_gsum (P : Law Ω F) (y : Ω → F) (x : Fin K → Fin b → Ω → F) :
    P.E (fun ω => y ω * gsum (fun k i => x k i ω)) = gsum (fun k i => P.E (fun ω => y ω * x k i ω)) := by
  simp only [← gsum_mul]
  exact E_gsum P (fun k i ω => y ω * x k i ω)

theorem E_mul_trainSum (P : Law Ω F) (y : Ω → F) (x : Fin K → Fin b → Ω → F) (l : Fin K) :
    P.E (fun ω => y ω * trainSum l (fun k i => x k i ω))
      = trainSum l (fun k i => P.E (fun ω => y ω * x k i ω)) := by
  unfold trainSum
  rw [E_mul_gsum P y (fun k i ω => out l k * x k i ω)]
  refine gsum_congr (fun k i => ?_)
  have e (ω : Ω) : y ω * (out l k * x k i ω) = out l k * (y ω * x k i ω) := by grind only
  simp only [e, Law.E_mul]

theorem out_self (k : Fin K) : (out k k : F) = 0 := by simp only [out, ite_true]
theorem out_ne {k l : Fin K} (h : l ≠ k) : (out k l : F) = 1 := by simp only [out, h, ite_false]
theorem out_sq (k k' : Fin K) (x : F) : out k k' * (out k k' * x) = out k k' * x := by
  unfold out; split <;> grind only

theorem trainSum_out (k l : Fin K) (x : F) :
    trainSum (b := b) l (fun k' _ => out k k' * x)
      = (if k = l then trainSize F K b else ((K : F) - 2) * (b : F)) * x := by
  have swap (k' : Fin K) : (b : F) * (out l k' * (out k k' * x))
      = out l k' * (out k k' * ((b : F) * x)) := by grind only
  simp only [trainSum, gsum, finSum_const, swap]
  by_cases h : k = l
  · subst h
    simp only [out_sq, outer_count, ite_true, trainSize]; grind only
  · have h' : l ≠ k := fun e => h e.symm
    simp only [outer_count₂ h', h, ite_false]; grind only

theorem trainSize_pos (hK : 2 ≤ K) (hb : 1 ≤ b) : 0 < trainSize F K b := by
  have h1 : 1 < (K : F) := cast_gt_one hK
  have h2 : 0 < (b : F) := cast_pos hb
  exact OrderedRing.mul_pos (by grind only) h2

theorem sampleSize_pos (hK : 2 ≤ K) (hb : 1 ≤ b) : 0 < sampleSize F K b :=
  OrderedRing.mul_pos (cast_pos (by omega)) (cast_pos hb)

section Main
variable {P : Law Ω F} {J η : Fin K → Fin b → Ω → F} {D c B A : F}

theorem E_trainSum (h : SecondMoments P J η D c B A) (k : Fin K) :
    P.E (fun ω => trainSum k (fun k' i' => η k' i' ω)) = 0 := by
  have e : (fun ω => trainSum k (fun k' i' => η k' i' ω))
      = fun ω => 1 * trainSum k (fun k' i' => η k' i' ω) := by
    funext ω; grind only
  rw [e, E_mul_trainSum P (fun _ => 1) η k]
  simp only [Semiring.one_mul, h.meanη, trainSum_const, Semiring.mul_zero]

theorem E_loss (h : SecondMoments P J η D c B A) (θ : F) (k : Fin K) (i : Fin b) :
    P.E (loss θ J η k i) = θ := by
  unfold loss
  rw [Law.E_add, Law.E_add, Law.E_const, h.meanJ, Law.E_div, E_trainSum h k]
  simp only [Field.div_eq_mul_inv, Semiring.zero_mul, Semiring.add_zero]

theorem E_foldRisk (h : SecondMoments P J η D c B A) (θ : F) (k : Fin K) :
    P.E (foldRisk (b := b) θ η k) = θ := by
  unfold foldRisk
  rw [Law.E_add, Law.E_const, Law.E_div, E_trainSum h k]
  simp only [Field.div_eq_mul_inv, Semiring.zero_mul, Semiring.add_zero]

theorem E_J_trainSum (h : SecondMoments P J η D c B A) (k : Fin K) (i : Fin b) (l : Fin K) :
    P.E (fun ω => J k i ω * trainSum l (fun k' i' => η k' i' ω)) = out l k * (B * D) := by
  rw [E_mul_trainSum P (J k i) η l]
  simp only [h.Jη, trainSum_pick]

theorem E_trainSum_trainSum (h : SecondMoments P J η D c B A) (k l : Fin K) :
    P.E (fun ω => trainSum k (fun k' i' => η k' i' ω) * trainSum l (fun k' i' => η k' i' ω))
      = (if k = l then trainSize F K b else ((K : F) - 2) * (b : F)) * (A * D) := by
  rw [E_mul_trainSum P (fun ω => trainSum k (fun k' i' => η k' i' ω)) η l]
  have e (l' : Fin K) (j : Fin b) :
      P.E (fun ω => trainSum k (fun k' i' => η k' i' ω) * η l' j ω) = out k l' * (A * D) := by
    have c (ω : Ω) : trainSum k (fun k' i' => η k' i' ω) * η l' j ω
        = η l' j ω * trainSum k (fun k' i' => η k' i' ω) := CommSemiring.mul_comm _ _
    simp only [c]
    rw [E_mul_trainSum P (η l' j) η k]
    simp only [h.ηη, trainSum_pick]
  simp only [e, trainSum_out]

theorem table_cov (hK : 2 ≤ K) (hb : 1 ≤ b) (h : SecondMoments P J η D c B A) (θ : F)
    (k : Fin K) (i : Fin b) (l : Fin K) (j : Fin b) :
    P.cov (loss θ J η k i) (loss θ J η l j) = D * tableCov K b c B A k i l j := by
  have hL := nz (trainSize_pos (F := F) hK hb)
  have e (ω : Ω) : P.center (loss θ J η k i) ω * P.center (loss θ J η l j) ω
      = J k i ω * J l j ω
        + J k i ω * trainSum l (fun k' i' => η k' i' ω) * (trainSize F K b)⁻¹
        + J l j ω * trainSum k (fun k' i' => η k' i' ω) * (trainSize F K b)⁻¹
        + trainSum k (fun k' i' => η k' i' ω) * trainSum l (fun k' i' => η k' i' ω)
          * ((trainSize F K b)⁻¹ * (trainSize F K b)⁻¹) := by
    simp only [Law.center, E_loss h, loss, Field.div_eq_mul_inv]; grind only
  unfold Law.cov
  simp only [e, Law.E_add, Law.E_mul_right, h.JJ, E_J_trainSum h, E_trainSum_trainSum h, tableCov]
  by_cases hkl : k = l
  · subst hkl
    by_cases hij : i = j
    · simp only [hij, ite_true, out_self]; grind
    · simp only [hij, ite_true, ite_false, out_self]; grind
  · have hlk : l ≠ k := fun e => hkl e.symm
    simp only [hkl, ite_false, out_ne hkl, out_ne hlk]; grind

theorem err_eq (hK : 2 ≤ K) (hb : 1 ≤ b) (θ : F) (J η : Fin K → Fin b → Ω → F) (ω : Ω) :
    Rhat (loss θ J η) ω - Rbar (foldRisk (b := b) θ η) ω
      = gsum (fun k i => J k i ω) / sampleSize F K b := by
  have hK0 : (K : F) ≠ 0 := nz (cast_pos (by omega))
  have hb0 : (b : F) ≠ 0 := nz (cast_pos hb)
  have e (k : Fin K) (i : Fin b) : loss θ J η k i ω = J k i ω + foldRisk (b := b) θ η k ω := by
    unfold loss foldRisk; grind only
  have e2 : gsum (fun (k : Fin K) (_ : Fin b) => foldRisk (b := b) θ η k ω)
      = (b : F) * finSum K (fun k => foldRisk (b := b) θ η k ω) := by
    simp only [gsum, finSum_const, finSum_mul]
  simp only [Rhat, Rbar, e, gsum_add, e2, sampleSize]
  grind

theorem E_gsum_zero (h : SecondMoments P J η D c B A) :
    P.E (fun ω => gsum (fun k i => J k i ω)) = 0 := by
  rw [E_gsum]; simp only [h.meanJ, gsum_const, Semiring.mul_zero]

theorem E_J_gsum (hK : 2 ≤ K) (hb : 1 ≤ b) (h : SecondMoments P J η D c B A) (k : Fin K) (i : Fin b) :
    P.E (fun ω => J k i ω * gsum (fun l j => J l j ω)) = (1 + c) * D := by
  have hL := nz (trainSize_pos (F := F) hK hb)
  rw [E_mul_gsum P (J k i) J]
  have e (l : Fin K) (j : Fin b) : P.E (fun ω => J k i ω * J l j ω)
      = (if k = l ∧ i = j then D else 0) + out k l * (c * D / trainSize F K b) := by
    rw [h.JJ]
    by_cases hkl : k = l
    · subst hkl; by_cases hij : i = j
      · simp only [hij, and_self, ite_true, out_self]; grind only
      · simp only [hij, and_false, ite_true, ite_false, out_self]; grind only
    · have hlk : l ≠ k := fun e => hkl e.symm
      simp only [hkl, false_and, ite_false, out_ne hlk]; grind only
  have t := trainSum_const (b := b) k (c * D / trainSize F K b)
  unfold trainSum at t
  simp only [e, gsum_add, gsum_pick k i (fun _ _ => D), t]
  grind

theorem E_trainSum_gsum (h : SecondMoments P J η D c B A) (k : Fin K) :
    P.E (fun ω => trainSum k (fun k' i' => η k' i' ω) * gsum (fun l j => J l j ω))
      = trainSize F K b * (B * D) := by
  have c0 (ω : Ω) : trainSum k (fun k' i' => η k' i' ω) * gsum (fun l j => J l j ω)
      = gsum (fun l j => J l j ω) * trainSum k (fun k' i' => η k' i' ω) := CommSemiring.mul_comm _ _
  simp only [c0]
  rw [E_mul_trainSum P (fun ω => gsum (fun l j => J l j ω)) η k]
  have e (l' : Fin K) (j' : Fin b) :
      P.E (fun ω => gsum (fun l j => J l j ω) * η l' j' ω) = B * D := by
    have c1 (ω : Ω) : gsum (fun l j => J l j ω) * η l' j' ω
        = η l' j' ω * gsum (fun l j => J l j ω) := CommSemiring.mul_comm _ _
    simp only [c1]
    rw [E_mul_gsum P (η l' j') J]
    have e2 (l : Fin K) (j : Fin b) : P.E (fun ω => η l' j' ω * J l j ω)
        = if l' = l ∧ j' = j then B * D else 0 := by
      have c2 (ω : Ω) : η l' j' ω * J l j ω = J l j ω * η l' j' ω := CommSemiring.mul_comm _ _
      simp only [c2, h.Jη, eq_comm]
    simp only [e2, gsum_pick l' j' (fun _ _ => B * D)]
  simp only [e, trainSum_const]

theorem E_err (hK : 2 ≤ K) (hb : 1 ≤ b) (h : SecondMoments P J η D c B A) (θ : F) :
    P.E (fun ω => Rhat (loss θ J η) ω - Rbar (foldRisk (b := b) θ η) ω) = 0 := by
  have e : (fun ω => Rhat (loss θ J η) ω - Rbar (foldRisk (b := b) θ η) ω)
      = fun ω => gsum (fun k i => J k i ω) / sampleSize F K b := funext (err_eq hK hb θ J η)
  rw [e, Law.E_div, E_gsum_zero h, Field.div_eq_mul_inv, Semiring.zero_mul]

theorem center_err (hK : 2 ≤ K) (hb : 1 ≤ b) (h : SecondMoments P J η D c B A) (θ : F) (ω : Ω) :
    P.center (fun ω => Rhat (loss θ J η) ω - Rbar (foldRisk (b := b) θ η) ω) ω
      = gsum (fun k i => J k i ω) * (sampleSize F K b)⁻¹ := by
  show Rhat (loss θ J η) ω - Rbar (foldRisk (b := b) θ η) ω
    - P.E (fun ω => Rhat (loss θ J η) ω - Rbar (foldRisk (b := b) θ η) ω) = _
  rw [E_err hK hb h, err_eq hK hb, Field.div_eq_mul_inv]; grind only

theorem cov_err (hK : 2 ≤ K) (hb : 1 ≤ b) (h : SecondMoments P J η D c B A) (θ : F)
    (k : Fin K) (i : Fin b) :
    P.cov (loss θ J η k i) (fun ω => Rhat (loss θ J η) ω - Rbar (foldRisk (b := b) θ η) ω)
      = (1 + c + B) * D / sampleSize F K b := by
  have hL := nz (trainSize_pos (F := F) hK hb)
  have hn := nz (sampleSize_pos (F := F) hK hb)
  have e (ω : Ω) : P.center (loss θ J η k i) ω
        * P.center (fun ω => Rhat (loss θ J η) ω - Rbar (foldRisk (b := b) θ η) ω) ω
      = J k i ω * gsum (fun l j => J l j ω) * (sampleSize F K b)⁻¹
        + trainSum k (fun k' i' => η k' i' ω) * gsum (fun l j => J l j ω)
          * ((trainSize F K b)⁻¹ * (sampleSize F K b)⁻¹) := by
    rw [center_err hK hb h]
    simp only [Law.center, E_loss h, loss, Field.div_eq_mul_inv]
    grind only
  unfold Law.cov
  simp only [e, Law.E_add, Law.E_mul_right, E_J_gsum hK hb h, E_trainSum_gsum h]
  grind

theorem var_err (hK : 2 ≤ K) (hb : 1 ≤ b) (h : SecondMoments P J η D c B A) (θ : F) :
    P.var (fun ω => Rhat (loss θ J η) ω - Rbar (foldRisk (b := b) θ η) ω)
      = (1 + c) * D / sampleSize F K b := by
  have hn := nz (sampleSize_pos (F := F) hK hb)
  have e (ω : Ω) : P.center (fun ω => Rhat (loss θ J η) ω - Rbar (foldRisk (b := b) θ η) ω) ω ^ 2
      = gsum (fun k i => J k i ω) * gsum (fun k i => J k i ω)
        * ((sampleSize F K b)⁻¹ * (sampleSize F K b)⁻¹) := by
    rw [center_err hK hb h, Semiring.pow_two]
    grind only
  unfold Law.var
  simp only [e, Law.E_mul_right]
  rw [E_mul_gsum P (fun ω => gsum (fun k i => J k i ω)) J]
  have e2 (l : Fin K) (j : Fin b) : P.E (fun ω => gsum (fun k i => J k i ω) * J l j ω)
      = (1 + c) * D := by
    have c1 (ω : Ω) : gsum (fun k i => J k i ω) * J l j ω
        = J l j ω * gsum (fun k i => J k i ω) := CommSemiring.mul_comm _ _
    simp only [c1, E_J_gsum hK hb h]
  simp only [e2, gsum_const]
  grind

theorem var_Rhat (hK : 2 ≤ K) (hb : 1 ≤ b) (h : SecondMoments P J η D c B A) (θ : F) :
    sampleSize F K b * P.var (Rhat (loss θ J η)) = (1 + (c + 2 * B) + A) * D := by
  have hL := nz (trainSize_pos (F := F) hK hb)
  have hn := nz (sampleSize_pos (F := F) hK hb)
  have hnθ : (gsum (fun (_ : Fin K) (_ : Fin b) => θ)) = sampleSize F K b * θ := gsum_const θ
  have mean : P.E (Rhat (loss θ J η)) = θ := by
    unfold Rhat
    rw [Law.E_div, E_gsum]
    have (k : Fin K) (i : Fin b) : P.E (fun ω => loss θ J η k i ω) = θ := E_loss h θ k i
    simp only [this, gsum_const]; grind
  have ctr (ω : Ω) : P.center (Rhat (loss θ J η)) ω
      = gsum (fun k i => P.center (loss θ J η k i) ω) * (sampleSize F K b)⁻¹ := by
    have e (k : Fin K) (i : Fin b) : P.center (loss θ J η k i) ω
        = loss θ J η k i ω + (-1) * θ := by simp only [Law.center, E_loss h]; grind only
    simp only [e, gsum_add, gsum_mul, gsum_const]
    simp only [Law.center, mean, Rhat, Field.div_eq_mul_inv]; grind
  have sq (ω : Ω) : P.center (Rhat (loss θ J η)) ω ^ 2
      = gsum (fun k i => P.center (loss θ J η k i) ω)
          * gsum (fun k i => P.center (loss θ J η k i) ω)
        * ((sampleSize F K b)⁻¹ * (sampleSize F K b)⁻¹) := by
    rw [ctr, Semiring.pow_two]; grind only
  have row (k : Fin K) (i : Fin b) : gsum (fun l j => D * tableCov K b c B A k i l j)
      = (1 + (c + 2 * B) + A) * D := by
    have e (l : Fin K) (j : Fin b) : D * tableCov K b c B A k i l j
        = (if k = l ∧ i = j then D else 0) + ((if k = l then D * (A * (trainSize F K b)⁻¹) else 0)
          + out k l * (D * (c / trainSize F K b + 2 * B / trainSize F K b
              + A * (((K : F) - 2) * (b : F)) / trainSize F K b ^ 2))) := by
      unfold tableCov
      by_cases hkl : k = l
      · subst hkl; by_cases hij : i = j
        · simp only [hij, and_self, ite_true, out_self, Field.div_eq_mul_inv]; grind only
        · simp only [hij, and_false, ite_true, ite_false, out_self, Field.div_eq_mul_inv]; grind only
      · have hlk : l ≠ k := fun e => hkl e.symm
        simp only [hkl, false_and, ite_false, out_ne hlk]; grind only
    have t := trainSum_const (b := b) k (D * (c / trainSize F K b + 2 * B / trainSize F K b
              + A * (((K : F) - 2) * (b : F)) / trainSize F K b ^ 2))
    unfold trainSum at t
    have u : gsum (fun (l : Fin K) (_ : Fin b) => if k = l then D * (A * (trainSize F K b)⁻¹) else 0)
        = (b : F) * (D * (A * (trainSize F K b)⁻¹)) := by
      simp only [gsum, finSum_const]
      have m (l : Fin K) : (b : F) * (if k = l then D * (A * (trainSize F K b)⁻¹) else 0)
          = if k = l then (b : F) * (D * (A * (trainSize F K b)⁻¹)) else 0 := by
        split
        · rfl
        · exact Semiring.mul_zero _
      simp only [m, finSum_pick k (fun _ => (b : F) * (D * (A * (trainSize F K b)⁻¹)))]
    simp only [e, gsum_add, gsum_pick k i (fun _ _ => D), t, u]
    have hdef : trainSize F K b = ((K : F) - 1) * (b : F) := rfl
    grind
  unfold Law.var
  simp only [sq, Law.E_mul_right]
  rw [E_mul_gsum P (fun ω => gsum (fun k i => P.center (loss θ J η k i) ω))
    (fun k i => P.center (loss θ J η k i))]
  have e2 (l : Fin K) (j : Fin b) :
      P.E (fun ω => gsum (fun k i => P.center (loss θ J η k i) ω) * P.center (loss θ J η l j) ω)
      = (1 + (c + 2 * B) + A) * D := by
    have c1 (ω : Ω) : gsum (fun k i => P.center (loss θ J η k i) ω) * P.center (loss θ J η l j) ω
        = P.center (loss θ J η l j) ω * gsum (fun k i => P.center (loss θ J η k i) ω) :=
      CommSemiring.mul_comm _ _
    simp only [c1]
    rw [E_mul_gsum P (P.center (loss θ J η l j)) (fun k i => P.center (loss θ J η k i))]
    have e3 (k : Fin K) (i : Fin b) :
        P.E (fun ω => P.center (loss θ J η l j) ω * P.center (loss θ J η k i) ω)
          = D * tableCov K b c B A l j k i := table_cov hK hb h θ l j k i
    simp only [e3, row]
  simp only [e2, gsum_const]
  grind

end Main

/-- The compensation `B(c) = (t - c)/2`. -/
def shift (t c : F) : F := (t - c) / 2

theorem two_ne_zero' : (2 : F) ≠ 0 := by
  have h := cast_pos (F := F) (show 0 < 2 by omega)
  have e : ((2 : Nat) : F) = 2 := (Semiring.ofNat_eq_natCast 2).symm
  rw [e] at h; exact nz h

theorem shift_sum (t c : F) : c + 2 * shift t c = t := by
  have := two_ne_zero' (F := F); unfold shift; grind

theorem shift_hard (cs : F) : shift (-(2 + cs)) cs = -(1 + cs) := by
  have := two_ne_zero' (F := F); unfold shift; grind

theorem same_table (K b : Nat) (t A c c' : F) (k : Fin K) (i : Fin b) (l : Fin K) (j : Fin b) :
    tableCov K b c (shift t c) A k i l j = tableCov K b c' (shift t c') A k i l j := by
  have h := shift_sum t c
  have h' := shift_sum t c'
  unfold tableCov
  by_cases hkl : k = l
  · simp only [hkl, ite_true]
  · simp only [hkl, ite_false, Field.div_eq_mul_inv]; grind only

theorem D_eq (hK : 2 ≤ K) (hb : 1 ≤ b) {P : Law Ω F} {J η : Fin K → Fin b → Ω → F} {D c B A : F}
    (h : SecondMoments P J η D c B A) :
    gsum (fun k i => P.E (fun ω => J k i ω * J k i ω)) / sampleSize F K b = D := by
  have hn := nz (sampleSize_pos (F := F) hK hb)
  simp only [h.JJ, ite_true, gsum_const]; grind

theorem C_eq (hK : 2 ≤ K) (hb : 1 ≤ b) {P : Law Ω F} {J η : Fin K → Fin b → Ω → F} {D c B A : F}
    (h : SecondMoments P J η D c B A) :
    gsum (fun k i => gsum (fun l j => if k = l then 0 else P.E (fun ω => J k i ω * J l j ω)))
      / sampleSize F K b = c * D := by
  have hL := nz (trainSize_pos (F := F) hK hb)
  have hn := nz (sampleSize_pos (F := F) hK hb)
  have row (k : Fin K) : gsum (fun (l : Fin K) (j : Fin b) =>
      if k = l then (0 : F) else if k = l then 0 else c * D / trainSize F K b) = c * D := by
    have e (l : Fin K) : (if k = l then (0 : F) else if k = l then 0 else c * D / trainSize F K b)
        = out k l * (c * D / trainSize F K b) := by
      by_cases hkl : k = l
      · subst hkl; simp only [ite_true, out_self]; grind only
      · have hlk : l ≠ k := fun e => hkl e.symm
        simp only [hkl, ite_false, out_ne hlk]; grind only
    have t := trainSum_const (b := b) k (c * D / trainSize F K b)
    unfold trainSum at t
    simp only [e, t]; grind
  have e (k : Fin K) (i : Fin b) (l : Fin K) (j : Fin b) :
      (if k = l then 0 else P.E (fun ω => J k i ω * J l j ω))
        = if k = l then (0 : F) else if k = l then 0 else c * D / trainSize F K b := by
    rw [h.JJ]; by_cases hkl : k = l
    · simp only [hkl, ite_true]
    · simp only [hkl, ite_false]
  have e' (k : Fin K) (i : Fin b) : gsum (fun l j => if k = l then 0 else
      P.E (fun ω => J k i ω * J l j ω)) = c * D := (gsum_congr (e k i)).trans (row k)
  simp only [e', gsum_const]; grind

theorem price_construction (hK : 2 ≤ K) (hb : 1 ≤ b) {Ω' : Type}
    {P : Law Ω F} {P' : Law Ω' F} {J η : Fin K → Fin b → Ω → F} {J' η' : Fin K → Fin b → Ω' → F}
    {D c cs A : F} (θ : F)
    (h : SecondMoments P J η D c (shift (-(2 + cs)) c) A)
    (h' : SecondMoments P' J' η' D cs (shift (-(2 + cs)) cs) A) :
    (∀ k i l j, P.cov (loss θ J η k i) (loss θ J η l j)
        = P'.cov (loss θ J' η' k i) (loss θ J' η' l j)) ∧
    (∀ k i, P'.cov (loss θ J' η' k i)
        (fun ω => Rhat (loss θ J' η') ω - Rbar (foldRisk (b := b) θ η') ω) = 0) ∧
    P'.var (fun ω => Rhat (loss θ J' η') ω - Rbar (foldRisk (b := b) θ η') ω)
        = (1 + cs) * D / sampleSize F K b ∧
    P.var (fun ω => Rhat (loss θ J η) ω - Rbar (foldRisk (b := b) θ η) ω)
        = (1 + c) * D / sampleSize F K b ∧
    sampleSize F K b * P.var (Rhat (loss θ J η)) = (A - 1 - cs) * D ∧
    sampleSize F K b * P'.var (Rhat (loss θ J' η')) = (A - 1 - cs) * D := by
  refine ⟨fun k i l j => ?_, fun k i => ?_, var_err hK hb h' θ, var_err hK hb h θ, ?_, ?_⟩
  · rw [table_cov hK hb h, table_cov hK hb h', same_table K b (-(2 + cs)) A c cs]
  · rw [cov_err hK hb h', shift_hard]
    simp only [Field.div_eq_mul_inv]; grind only
  · rw [var_Rhat hK hb h, shift_sum]; grind only
  · rw [var_Rhat hK hb h', shift_sum]; grind only

#print axioms price_construction
#print axioms D_eq
#print axioms C_eq
end FiniteCV.PriceTable
