import Ladder.AnySharpLabels
/-! # Leave-one-out with the misclassification loss: the bound is attained at every rate of disagreement up to one half

Labels are fair coins, there is no input. With probability `β` (a seed shared by all folds) the classifier predicts the product of the
signs of the training labels, otherwise it predicts `true`. With one observation per fold the cross-fold part is `(K-1) β / 4`, and two
fold models predict differently with probability `β / 2`: equality in `envelope_zero_one`. -/

open MeasureTheory ProbabilityTheory Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Ladder

/-- No input; the label is a fair coin. -/
noncomputable def coinLabel : Measure (Unit × Bool) := (Measure.dirac ()).prod coin

instance : IsProbabilityMeasure coinLabel := by unfold coinLabel; infer_instance

lemma integral_coinLabel (f : Unit × Bool → ℝ) : ∫ z, f z ∂coinLabel = (f ((), true) + f ((), false)) / 2 := by
  have h : MeasurePreserving (Prod.snd : Unit × Bool → Bool) coinLabel coin := measurePreserving_snd (μ := Measure.dirac ()) (ν := coin)
  rw [← integral_coin fun y => f ((), y)]
  exact mp_integral (f := fun y : Bool => f ((), y)) h (measurable_of_finite _).aestronglyMeasurable

/-- A seed that is `true` with probability `β`. -/
noncomputable def seedLaw (β : ℝ) : Measure Bool := (rareLaw β).fst

lemma seedLaw_prob {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) : IsProbabilityMeasure (seedLaw β) := by
  have := rareLaw_prob h0 h1
  unfold seedLaw; infer_instance

lemma integral_seed {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (f : Bool → ℝ) : ∫ w, f w ∂seedLaw β = β * f true + (1 - β) * f false := by
  rw [← integral_rare h0 h1 fun z => f z.1]
  exact (mp_integral (f := f) (φ := Prod.fst) (μ := rareLaw β) (ν := (rareLaw β).fst) ⟨measurable_fst, rfl⟩
    (measurable_of_finite _).aestronglyMeasurable).symm

/-- The sign of a label. -/
def sg (z : Unit × Bool) : ℝ := sgn z.2

lemma sg_cases (z : Unit × Bool) : sg z = 1 ∨ sg z = -1 := by unfold sg sgn; cases z.2 <;> simp
lemma sg_sq (z : Unit × Bool) : sg z * sg z = 1 := by rcases sg_cases z with h | h <;> rw [h] <;> norm_num

open Classical in
/-- With seed `true`: `true` if the product of the signs of the training labels is `1`, `false` otherwise. With seed `false`: `true`. -/
noncomputable def signRule (w : Bool) (S : Multiset (Unit × Bool)) (_ : Unit) : Bool := if w = true then decide ((S.map sg).prod = 1) else true

section
variable {K : ℕ}

/-- The predictions of the fold models, one observation per fold. -/
noncomputable def signPred (K : ℕ) (k : Fin K) (x : Pt K 1 → Unit × Bool) (w : Bool) (u : Unit) : Bool := signRule w (trainBag x k) u

/-- The rule under leave-one-out, scored by the misclassification loss. -/
noncomputable def signFold (K : ℕ) : KPred Unit Bool Bool Bool K 1 :=
  zeroOne (signPred K) (fun _ => measurable_of_finite _) fun k x x' _ h => by unfold signPred; rw [trainBag_congr h]

/-- The product of all signs. -/
noncomputable def allSg (x : Pt K 1 → Unit × Bool) : ℝ := ∏ a, sg (x a)

lemma prod_sg_cases (S : Finset (Pt K 1)) (x : Pt K 1 → Unit × Bool) : ∏ a ∈ S, sg (x a) = 1 ∨ ∏ a ∈ S, sg (x a) = -1 := by
  induction S using Finset.induction_on with
  | empty => left; simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    rcases sg_cases (x a) with e | e <;> rcases ih with e' | e' <;> rw [e, e'] <;> norm_num

lemma allSg_sq (x : Pt K 1 → Unit × Bool) : allSg x * allSg x = 1 := by
  rcases prod_sg_cases univ x with h | h <;> · unfold allSg; rw [h]; norm_num

/-- The sign of the prediction, times the sign of the held-out label, is the product of all signs. -/
lemma bag_prod (k : Fin K) (x : Pt K 1 → Unit × Bool) : ((trainBag x k).map sg).prod = allSg x * sg (x (k, 0)) := by
  have h2 : ((trainBag x k).map sg).prod = ∏ a ∈ univ.filter (fun p : Pt K 1 => p.1 ≠ k), sg (x a) := by
    unfold trainBag; rw [Multiset.map_map]; rfl
  have h3 : (univ : Finset (Pt K 1)) = insert (k, 0) (univ.filter fun p : Pt K 1 => p.1 ≠ k) := by
    ext ⟨a, i⟩
    have : i = 0 := Subsingleton.elim _ _
    subst this
    by_cases h : a = k <;> simp [h]
  rw [h2]
  unfold allSg
  rw [h3, Finset.prod_insert (by simp), ← h3]
  rw [mul_comm (sg (x (k, 0))), mul_assoc, sg_sq, mul_one]

lemma sgn_pred (k : Fin K) (x : Pt K 1 → Unit × Bool) (w : Bool) (u : Unit) :
    sgn (signPred K k x w u) = if w = true then allSg x * sg (x (k, 0)) else 1 := by
  unfold signPred signRule
  cases w
  · simp [sgn]
  · rw [ite_eq_left rfl, ite_eq_left rfl, bag_prod]
    have h : allSg x * sg (x (k, 0)) = 1 ∨ allSg x * sg (x (k, 0)) = -1 := by
      rcases prod_sg_cases univ x with e | e <;> rcases sg_cases (x (k, 0)) with e' | e' <;> · unfold allSg; rw [e, e']; norm_num
    rcases h with e | e
    · rw [e]; simp [sgn]
    · rw [e]
      have : ¬ (-1 : ℝ) = 1 := by norm_num
      simp [sgn, this]

lemma sign_cent (k : Fin K) (x : Pt K 1 → Unit × Bool) (w : Bool) (z : Unit × Bool) :
    (signFold K).toKFold.cent coinLabel k x w z = -(1 / 2) * (sgn (signPred K k x w ()) * sg z) := by
  have l : ∀ z : Unit × Bool, (signFold K).toKFold.loss k x w z = 1 / 2 - 1 / 2 * (sgn (signPred K k x w ()) * sg z) := fun z => by
    show (if signPred K k x w z.1 = z.2 then (0 : ℝ) else 1) = _
    obtain ⟨u, y⟩ := z
    have : u = () := rfl
    subst this
    unfold sg
    cases h : signPred K k x w () <;> cases y <;> norm_num [sgn, h]
  unfold KFold.cent KFold.risk
  simp only [l]
  rw [integral_coinLabel]
  have a1 : sg ((), true) = 1 := by simp [sg, sgn]
  have a2 : sg ((), false) = -1 := by simp [sg, sgn]
  rw [a1, a2]; ring

lemma sg_orth {p q : Pt K 1} (h : p ≠ q) : ∫ x, sg (x p) * sg (x q) ∂dataLaw K 1 coinLabel = 0 := by
  have hm := mp_update coinLabel p
  have hI : Integrable (fun x : Pt K 1 → Unit × Bool => sg (x p) * sg (x q)) (dataLaw K 1 coinLabel) := Integrable.of_finite
  have hI' : Integrable (fun a : (Pt K 1 → Unit × Bool) × (Unit × Bool) => sg (Function.update a.1 p a.2 p) * sg (Function.update a.1 p a.2 q))
      ((dataLaw K 1 coinLabel).prod coinLabel) := hm.integrable_comp_of_integrable hI
  rw [← mp_integral hm hI.aestronglyMeasurable, integral_prod _ hI']
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.update_self, Function.update_of_ne (Ne.symm h), Pi.zero_apply]
  rw [integral_mul_const, integral_coinLabel]
  simp [sg, sgn]

variable {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
include h0 h1

/-- Integrate the seed. -/
lemma integral_data_seed (f : (Pt K 1 → Unit × Bool) → Bool → ℝ) : ∫ s, f s.1 s.2 ∂(dataLaw K 1 coinLabel).prod (seedLaw β)
    = β * ∫ x, f x true ∂dataLaw K 1 coinLabel + (1 - β) * ∫ x, f x false ∂dataLaw K 1 coinLabel := by
  have := seedLaw_prob h0 h1
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_seed h0 h1]
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const_mul]

lemma sign_cross {k l : Fin K} (hkl : k ≠ l) (i j : Fin 1) :
    ∫ s, (signFold K).toKFold.J coinLabel s.1 s.2 (k, i) * (signFold K).toKFold.J coinLabel s.1 s.2 (l, j) ∂(dataLaw K 1 coinLabel).prod (seedLaw β)
      = β / 4 := by
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi; subst hj
  have hne : ((k, 0) : Pt K 1) ≠ (l, 0) := fun h => hkl (congrArg Prod.fst h)
  rw [integral_data_seed h0 h1 fun x w => (signFold K).toKFold.J coinLabel x w (k, 0) * (signFold K).toKFold.J coinLabel x w (l, 0)]
  have a : ∀ x : Pt K 1 → Unit × Bool, (signFold K).toKFold.J coinLabel x true (k, 0) * (signFold K).toKFold.J coinLabel x true (l, 0) = 1 / 4 := fun x => by
    unfold KFold.J
    rw [sign_cent, sign_cent, sgn_pred, sgn_pred, ite_eq_left rfl, ite_eq_left rfl]
    linear_combination (1 / 4 : ℝ) * (allSg x * allSg x) * (sg (x (k, 0)) * sg (x (k, 0))) * sg_sq (x (l, 0))
      + (1 / 4 : ℝ) * (allSg x * allSg x) * sg_sq (x (k, 0)) + (1 / 4 : ℝ) * allSg_sq x
  have c : ∀ x : Pt K 1 → Unit × Bool, (signFold K).toKFold.J coinLabel x false (k, 0) * (signFold K).toKFold.J coinLabel x false (l, 0)
      = 1 / 4 * (sg (x (k, 0)) * sg (x (l, 0))) := fun x => by
    unfold KFold.J
    rw [sign_cent, sign_cent, sgn_pred, sgn_pred, ite_eq_right (by simp), ite_eq_right (by simp)]
    ring
  simp only [a, c]
  rw [integral_const_mul, sg_orth hne]
  simp; ring

lemma sign_C (hK : 2 ≤ K) : (signFold K).toKFold.C coinLabel (seedLaw β) = ((K : ℝ) - 1) * (β / 4) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  rw [KFold.C_eq_folds]
  have e : ∀ k l : Fin K, (if k = l then (0 : ℝ) else ∑ i : Fin 1, ∑ j : Fin 1, ∫ s, (signFold K).toKFold.J coinLabel s.1 s.2 (k, i)
        * (signFold K).toKFold.J coinLabel s.1 s.2 (l, j) ∂(dataLaw K 1 coinLabel).prod (seedLaw β)) = β / 4 - if k = l then β / 4 else 0 := fun k l => by
    by_cases h : k = l
    · simp [h]
    · simp only [h, ite_false]
      simp only [sign_cross h0 h1 h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero]
      norm_num
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  push_cast
  field_simp

lemma sign_disagree {k l : Fin K} (hkl : k ≠ l) : disagree (signPred K) coinLabel (seedLaw β) k l = β / 2 := by
  have := seedLaw_prob h0 h1
  have hne : ((k, 0) : Pt K 1) ≠ (l, 0) := fun h => hkl (congrArg Prod.fst h)
  have pt : ∀ q : (Pt K 1 → Unit × Bool) × (Bool × Unit), Set.indicator {q : (Pt K 1 → Unit × Bool) × (Bool × Unit) |
        signPred K k q.1 q.2.1 q.2.2 ≠ signPred K l q.1 q.2.1 q.2.2} (fun _ => (1 : ℝ)) q
      = 1 / 2 - 1 / 2 * (sgn (signPred K k q.1 q.2.1 ()) * sgn (signPred K l q.1 q.2.1 ())) := fun q => by
    obtain ⟨x, w, u⟩ := q
    simp only [Set.indicator, Set.mem_ofPred_eq]
    cases h : signPred K k x w u <;> cases h' : signPred K l x w u <;> norm_num [sgn, h, h']
  have e : disagree (signPred K) coinLabel (seedLaw β) k l
      = ∫ q, Set.indicator {q : (Pt K 1 → Unit × Bool) × (Bool × Unit) | signPred K k q.1 q.2.1 q.2.2 ≠ signPred K l q.1 q.2.1 q.2.2}
          (fun _ => (1 : ℝ)) q ∂(dataLaw K 1 coinLabel).prod ((seedLaw β).prod coinLabel.fst) := by
    rw [integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one]; rfl
  rw [e]
  simp only [pt]
  have hm : MeasurePreserving (fun q : (Pt K 1 → Unit × Bool) × (Bool × Unit) => (q.1, q.2.1))
      ((dataLaw K 1 coinLabel).prod ((seedLaw β).prod coinLabel.fst)) ((dataLaw K 1 coinLabel).prod (seedLaw β)) :=
    (MeasurePreserving.id _).prod measurePreserving_fst
  rw [mp_integral (f := fun s : (Pt K 1 → Unit × Bool) × Bool => 1 / 2 - 1 / 2 * (sgn (signPred K k s.1 s.2 ()) * sgn (signPred K l s.1 s.2 ()))) hm
    (measurable_of_finite _).aestronglyMeasurable,
    integral_data_seed h0 h1 fun x w => 1 / 2 - 1 / 2 * (sgn (signPred K k x w ()) * sgn (signPred K l x w ()))]
  have a : ∀ x : Pt K 1 → Unit × Bool, (1 : ℝ) / 2 - 1 / 2 * (sgn (signPred K k x true ()) * sgn (signPred K l x true ()))
      = 1 / 2 - 1 / 2 * (sg (x (k, 0)) * sg (x (l, 0))) := fun x => by
    rw [sgn_pred, sgn_pred, ite_eq_left rfl, ite_eq_left rfl]
    linear_combination -(1 / 2 : ℝ) * (sg (x (k, 0)) * sg (x (l, 0))) * allSg_sq x
  have c : ∀ x : Pt K 1 → Unit × Bool, (1 : ℝ) / 2 - 1 / 2 * (sgn (signPred K k x false ()) * sgn (signPred K l x false ())) = 0 := fun x => by
    rw [sgn_pred, sgn_pred, ite_eq_right (by simp), ite_eq_right (by simp)]; norm_num
  simp only [a, c]
  rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const_mul, sg_orth hne]
  simp; ring

end

/-- **Leave-one-out, misclassification loss: equality.** For every `K ≥ 2` and every rate `β/2 ∈ [0, 1/2]` there is a classifier, a function
of a shared seed and of the multiset of training observations, for which two fold models predict differently with probability `β/2` and the
cross-fold part equals `(K-1)/2` times that probability. -/
theorem envelope_zero_one_attained {K : ℕ} (hK : 2 ≤ K) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    ∃ (P : Measure (Unit × Bool)) (_ : IsProbabilityMeasure P) (ν : Measure Bool) (_ : IsProbabilityMeasure ν)
      (rule : Bool → Multiset (Unit × Bool) → Unit → Bool)
      (meas : ∀ k : Fin K, Measurable fun q : (Pt K 1 → Unit × Bool) × (Bool × Unit) => rule q.2.1 (trainBag q.1 k) q.2.2)
      (blind : ∀ (k : Fin K) (x x' : Pt K 1 → Unit × Bool) (w : Bool), (∀ p : Pt K 1, p.1 ≠ k → x p = x' p) →
        rule w (trainBag x k) = rule w (trainBag x' k)),
      (∀ k l : Fin K, k ≠ l → disagree (fun (k : Fin K) (x : Pt K 1 → Unit × Bool) w u => rule w (trainBag x k) u) P ν k l = β / 2) ∧
      (zeroOne (fun (k : Fin K) (x : Pt K 1 → Unit × Bool) w u => rule w (trainBag x k) u) meas blind).toKFold.C P ν = ((K : ℝ) - 1) / 2 * (β / 2) := by
  refine ⟨coinLabel, inferInstance, seedLaw β, seedLaw_prob h0 h1, signRule, fun _ => measurable_of_finite _,
    fun k x x' w h => by rw [trainBag_congr h], fun k l h => sign_disagree h0 h1 h, ?_⟩
  show (signFold K).toKFold.C coinLabel (seedLaw β) = _
  rw [sign_C h0 h1 hK]; ring

end Ladder
