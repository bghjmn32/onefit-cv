import Ladder.AnySharp
import Ladder.AnyNoLabels
/-! # For the misclassification loss the constant `(K-1)/2` cannot be improved

An input carries a rare feature with probability `ρ`; its label is always `true`. The classifier predicts `true`, except that at an input
with the feature it predicts `false` as soon as the training set contains an observation with the feature. It is deterministic and looks
only at the multiset of training observations. The cross-fold part is `(K-1) b ρ² (1-ρ)^n`, and two fold models predict differently at a
fresh input with probability `2 ρ (1-ρ)^((K-1)b) (1 - (1-ρ)^b)`; for small `ρ` the ratio in `envelope_zero_one` tends to `1`. -/

open MeasureTheory ProbabilityTheory Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Ladder

/-- An observation has the feature with probability `ρ`; its label is `true`. -/
noncomputable def rareLaw (ρ : ℝ) : Measure (Bool × Bool) :=
  ENNReal.ofReal ρ • Measure.dirac (true, true) + ENNReal.ofReal (1 - ρ) • Measure.dirac (false, true)

lemma rareLaw_prob {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : IsProbabilityMeasure (rareLaw ρ) := ⟨by
  simp only [rareLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]; simp⟩

lemma integral_rare {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (f : Bool × Bool → ℝ) :
    ∫ z, f z ∂rareLaw ρ = ρ * f (true, true) + (1 - ρ) * f (false, true) := by
  have hf : ∀ z : Bool × Bool, Integrable f (Measure.dirac z) := fun z => integrable_dirac (by simp)
  unfold rareLaw
  rw [integral_add_measure ((hf _).smul_measure ENNReal.ofReal_ne_top) ((hf _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul]

/-- `0` at an observation with the feature, `1` at one without. -/
def bare (z : Bool × Bool) : ℝ := if z = (true, true) then 0 else 1

lemma bare_cases (z : Bool × Bool) : bare z = 0 ∨ bare z = 1 := by unfold bare; split_ifs <;> simp

/-- Predict `true`, except at an input with the feature when the training set contains an observation with the feature. -/
def rareRule (S : Multiset (Bool × Bool)) (u : Bool) : Bool := !(u && decide ((true, true) ∈ S))

section
variable {K b : ℕ}

/-- The predictions of the fold models. -/
def rarePred (K b : ℕ) (k : Fin K) (x : Pt K b → Bool × Bool) (_ : Unit) (u : Bool) : Bool := rareRule (trainBag x k) u

/-- The rule under `K`-fold cross-validation, scored by the misclassification loss. -/
def rareFold (K b : ℕ) : KPred Bool Bool Bool Unit K b :=
  zeroOne (rarePred K b) (fun _ => measurable_of_finite _) fun k x x' _ h => by unfold rarePred; rw [trainBag_congr h]

/-- `1` if no observation of `S` has the feature, `0` otherwise. -/
noncomputable def none (S : Finset (Pt K b)) (x : Pt K b → Bool × Bool) : ℝ := ∏ a ∈ S, bare (x a)

/-- The observations outside fold `k`. -/
def outF (K b : ℕ) (k : Fin K) : Finset (Pt K b) := univ.filter fun p => p.1 ≠ k

lemma none_out (k : Fin K) (x : Pt K b → Bool × Bool) : none (outF K b k) x = if (true, true) ∈ trainBag x k then 0 else 1 := by
  unfold none trainBag outF
  by_cases h : (true, true) ∈ Multiset.map x (univ.filter fun p : Pt K b => p.1 ≠ k).val
  · rw [ite_eq_left h]
    obtain ⟨p, hp, e⟩ := Multiset.mem_map.1 h
    exact Finset.prod_eq_zero (i := p) hp (by unfold bare; rw [e]; simp)
  · rw [ite_eq_right h]
    refine Finset.prod_eq_one fun p hp => ?_
    unfold bare
    rw [ite_eq_right fun e => h (Multiset.mem_map.2 ⟨p, hp, e⟩)]

lemma none_mul {k l : Fin K} (hkl : k ≠ l) (x : Pt K b → Bool × Bool) : none (outF K b k) x * none (outF K b l) x = none univ x := by
  have h : ∀ (S : Finset (Pt K b)), none S x = 0 ∨ none S x = 1 := fun S => by
    unfold none
    induction S using Finset.induction_on with
    | empty => right; simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha]
      rcases bare_cases (x a) with e | e <;> rcases ih with e' | e' <;> rw [e, e'] <;> simp
  by_cases h0 : ∃ a, bare (x a) = 0
  · obtain ⟨a, ha⟩ := h0
    have e1 : none univ x = 0 := Finset.prod_eq_zero (Finset.mem_univ a) ha
    rw [e1]
    by_cases hk : a.1 = k
    · have : none (outF K b l) x = 0 := Finset.prod_eq_zero (i := a) (by unfold outF; simp [hk, hkl]) ha
      rw [this, mul_zero]
    · have : none (outF K b k) x = 0 := Finset.prod_eq_zero (i := a) (by unfold outF; simp [hk]) ha
      rw [this, zero_mul]
  · have h1 : ∀ a, bare (x a) = 1 := fun a => (bare_cases (x a)).resolve_left fun e => h0 ⟨a, e⟩
    unfold none
    simp [h1]

lemma rare_loss (k : Fin K) (x : Pt K b → Bool × Bool) (ω : Unit) {z : Bool × Bool} (hz : z.2 = true) :
    (rareFold K b).toKFold.loss k x ω z = (1 - bare z) * (1 - none (outF K b k) x) := by
  obtain ⟨u, y⟩ := z
  subst hz
  rw [none_out]
  show (if rareRule (trainBag x k) u = true then (0 : ℝ) else 1) = _
  unfold rareRule bare
  by_cases h : (true, true) ∈ trainBag x k <;> cases u <;> simp [h]

variable {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
include h0 h1

lemma rare_cent (k : Fin K) (x : Pt K b → Bool × Bool) (ω : Unit) {z : Bool × Bool} (hz : z.2 = true) :
    (rareFold K b).toKFold.cent (rareLaw ρ) k x ω z = (1 - ρ - bare z) * (1 - none (outF K b k) x) := by
  unfold KFold.cent KFold.risk
  rw [integral_rare h0 h1, rare_loss k x ω hz, rare_loss k x ω (z := (true, true)) rfl, rare_loss k x ω (z := (false, true)) rfl]
  have e1 : bare (true, true) = 0 := by simp [bare]
  have e2 : bare (false, true) = 1 := by simp [bare]
  rw [e1, e2]; ring

lemma integral_bare : ∫ z, bare z ∂rareLaw ρ = 1 - ρ := by
  rw [integral_rare h0 h1]; simp [bare]

lemma integral_none (S : Finset (Pt K b)) : ∫ x, none S x ∂dataLaw K b (rareLaw ρ) = (1 - ρ) ^ S.card := by
  have := rareLaw_prob h0 h1
  have e : ∀ x : Pt K b → Bool × Bool, none S x = ∏ a, (fun (a : Pt K b) (z : Bool × Bool) => if a ∈ S then bare z else 1) a (x a) := fun x => by
    unfold none
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [integral_congr_ae (Filter.Eventually.of_forall e)]
  refine (integral_fintype_prod_eq_prod (μ := fun _ : Pt K b => rareLaw ρ)
    (f := fun (a : Pt K b) (z : Bool × Bool) => if a ∈ S then bare z else 1)).trans ?_
  have f : ∀ a : Pt K b, ∫ z, (if a ∈ S then bare z else 1) ∂rareLaw ρ = if a ∈ S then 1 - ρ else 1 := fun a => by
    by_cases h : a ∈ S
    · simp only [h, ite_true]; exact integral_bare h0 h1
    · simp [h]
  simp only [f]
  rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]

/-- An observation that the other factor ignores averages out. -/
lemma rare_orth (p : Pt K b) (G : (Pt K b → Bool × Bool) → ℝ) (hG : ∀ x z, G (Function.update x p z) = G x) :
    ∫ x, (1 - ρ - bare (x p)) * G x ∂dataLaw K b (rareLaw ρ) = 0 := by
  have := rareLaw_prob h0 h1
  have hm := mp_update (rareLaw ρ) p
  have hI : Integrable (fun x : Pt K b → Bool × Bool => (1 - ρ - bare (x p)) * G x) (dataLaw K b (rareLaw ρ)) := Integrable.of_finite
  have hI' : Integrable (fun a : (Pt K b → Bool × Bool) × (Bool × Bool) => (1 - ρ - bare (Function.update a.1 p a.2 p)) * G (Function.update a.1 p a.2))
      ((dataLaw K b (rareLaw ρ)).prod (rareLaw ρ)) := hm.integrable_comp_of_integrable hI
  rw [← mp_integral hm hI.aestronglyMeasurable, integral_prod _ hI']
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.update_self, hG, Pi.zero_apply]
  rw [integral_mul_const, integral_sub (integrable_const _) Integrable.of_finite, integral_bare h0 h1]
  simp

lemma rare_labels : ∀ᵐ x ∂dataLaw K b (rareLaw ρ), ∀ p : Pt K b, (x p).2 = true := by
  have := rareLaw_prob h0 h1
  refine ae_all_iff.2 fun p => ?_
  have h : ∀ᵐ z ∂rareLaw ρ, z.2 = true := by
    unfold rareLaw
    refine ae_add_measure_iff.2 ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩ <;>
      exact (ae_dirac_iff (measurableSet_eq_fun measurable_snd measurable_const)).2 rfl
  exact (measurePreserving_eval (fun _ : Pt K b => rareLaw ρ) p).quasiMeasurePreserving.ae h

lemma rare_cross {p q : Pt K b} (hpq : p.1 ≠ q.1) :
    ∫ s, (rareFold K b).toKFold.J (rareLaw ρ) s.1 s.2 p * (rareFold K b).toKFold.J (rareLaw ρ) s.1 s.2 q ∂(dataLaw K b (rareLaw ρ)).prod (Measure.dirac ())
      = ρ ^ 2 * (1 - ρ) ^ (K * b) := by
  have := rareLaw_prob h0 h1
  have hne : p ≠ q := fun h => hpq (congrArg Prod.fst h)
  have e1 : ∫ s, (rareFold K b).toKFold.J (rareLaw ρ) s.1 s.2 p * (rareFold K b).toKFold.J (rareLaw ρ) s.1 s.2 q ∂(dataLaw K b (rareLaw ρ)).prod (Measure.dirac ())
      = ∫ x, (rareFold K b).toKFold.J (rareLaw ρ) x () p * (rareFold K b).toKFold.J (rareLaw ρ) x () q ∂dataLaw K b (rareLaw ρ) :=
    mp_integral (f := fun x => (rareFold K b).toKFold.J (rareLaw ρ) x () p * (rareFold K b).toKFold.J (rareLaw ρ) x () q)
      (measurePreserving_fst (μ := dataLaw K b (rareLaw ρ)) (ν := Measure.dirac ())) (measurable_of_finite _).aestronglyMeasurable
  have pt : ∀ x : Pt K b → Bool × Bool, (1 - ρ - bare (x p)) * (1 - ρ - bare (x q)) * none univ x = ρ ^ 2 * none univ x := fun x => by
    rcases bare_cases (x p) with e | e
    · have : none univ x = 0 := Finset.prod_eq_zero (Finset.mem_univ p) e
      rw [this]; ring
    · rcases bare_cases (x q) with e' | e'
      · have : none univ x = 0 := Finset.prod_eq_zero (Finset.mem_univ q) e'
        rw [this]; ring
      · rw [e, e']; ring
  have e2 : ∀ᵐ x ∂dataLaw K b (rareLaw ρ), (rareFold K b).toKFold.J (rareLaw ρ) x () p * (rareFold K b).toKFold.J (rareLaw ρ) x () q
      = (1 - ρ - bare (x p)) * ((1 - ρ - bare (x q)) * (1 - none (outF K b p.1) x))
        - (1 - ρ - bare (x q)) * ((1 - ρ - bare (x p)) * none (outF K b q.1) x) + ρ ^ 2 * none univ x := by
    filter_upwards [rare_labels (K := K) (b := b) h0 h1] with x hx
    unfold KFold.J
    rw [rare_cent h0 h1 p.1 x () (hx p), rare_cent h0 h1 q.1 x () (hx q), ← pt x, ← none_mul hpq x]
    ring
  have u1 : ∀ (k : Fin K) (a : Pt K b), a.1 = k → ∀ (x : Pt K b → Bool × Bool) z, none (outF K b k) (Function.update x a z) = none (outF K b k) x :=
    fun k a ha x z => Finset.prod_congr rfl fun c hc => by
      have : c ≠ a := fun h => (Finset.mem_filter.1 hc).2 (h ▸ ha)
      rw [Function.update_of_ne this]
  have o1 := rare_orth (K := K) (b := b) h0 h1 p (fun x => (1 - ρ - bare (x q)) * (1 - none (outF K b p.1) x)) fun x z => by
    simp only [Function.update_of_ne hne.symm, u1 p.1 p rfl]
  have o2 := rare_orth (K := K) (b := b) h0 h1 q (fun x => (1 - ρ - bare (x p)) * none (outF K b q.1) x) fun x z => by
    simp only [Function.update_of_ne hne, u1 q.1 q rfl]
  rw [e1, integral_congr_ae e2, integral_add Integrable.of_finite Integrable.of_finite, integral_sub Integrable.of_finite Integrable.of_finite, o1, o2,
    integral_const_mul, integral_none h0 h1]
  simp [Pt]

omit h0 h1 in
lemma card_outF (k : Fin K) : (outF K b k).card = (K - 1) * b := card_out k

/-- The cross-fold part. -/
lemma rare_C (hK : 2 ≤ K) (hb : 1 ≤ b) :
    (rareFold K b).toKFold.C (rareLaw ρ) (Measure.dirac ()) = ((K : ℝ) - 1) * b * (ρ ^ 2 * (1 - ρ) ^ (K * b)) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [KFold.C_eq_folds]
  have e : ∀ k l : Fin K, (if k = l then (0 : ℝ) else ∑ i : Fin b, ∑ j : Fin b, ∫ s, (rareFold K b).toKFold.J (rareLaw ρ) s.1 s.2 (k, i)
        * (rareFold K b).toKFold.J (rareLaw ρ) s.1 s.2 (l, j) ∂(dataLaw K b (rareLaw ρ)).prod (Measure.dirac ()))
      = (b : ℝ) * (b * (ρ ^ 2 * (1 - ρ) ^ (K * b))) - if k = l then (b : ℝ) * (b * (ρ ^ 2 * (1 - ρ) ^ (K * b))) else 0 := fun k l => by
    by_cases h : k = l
    · simp [h]
    · simp only [h, ite_false]
      have h2 : ∀ i j : Fin b, ∫ s, (rareFold K b).toKFold.J (rareLaw ρ) s.1 s.2 (k, i)
          * (rareFold K b).toKFold.J (rareLaw ρ) s.1 s.2 (l, j) ∂(dataLaw K b (rareLaw ρ)).prod (Measure.dirac ()) = ρ ^ 2 * (1 - ρ) ^ (K * b) :=
        fun i j => rare_cross h0 h1 h
      simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  field_simp

/-- The disagreement of two fold models. -/
lemma rare_disagree {k l : Fin K} (hkl : k ≠ l) :
    disagree (rarePred K b) (rareLaw ρ) (Measure.dirac ()) k l = ρ * (2 * (1 - ρ) ^ ((K - 1) * b) - 2 * (1 - ρ) ^ (K * b)) := by
  have := rareLaw_prob h0 h1
  have pt : ∀ q : (Pt K b → Bool × Bool) × (Unit × Bool), Set.indicator {q : (Pt K b → Bool × Bool) × (Unit × Bool) |
        rarePred K b k q.1 q.2.1 q.2.2 ≠ rarePred K b l q.1 q.2.1 q.2.2} (fun _ => (1 : ℝ)) q
      = (none (outF K b k) q.1 + none (outF K b l) q.1 - 2 * none univ q.1) * (if q.2.2 then 1 else 0) := fun q => by
    rw [← none_mul hkl q.1, none_out, none_out]
    obtain ⟨x, ω, u⟩ := q
    simp only [Set.indicator, Set.mem_ofPred_eq, rarePred, rareRule]
    by_cases a : (true, true) ∈ trainBag x k <;> by_cases c : (true, true) ∈ trainBag x l <;> cases u <;> simp [a, c]; norm_num
  have e : disagree (rarePred K b) (rareLaw ρ) (Measure.dirac ()) k l
      = ∫ q, Set.indicator {q : (Pt K b → Bool × Bool) × (Unit × Bool) | rarePred K b k q.1 q.2.1 q.2.2 ≠ rarePred K b l q.1 q.2.1 q.2.2}
          (fun _ => (1 : ℝ)) q ∂(dataLaw K b (rareLaw ρ)).prod ((Measure.dirac ()).prod (rareLaw ρ).fst) := by
    rw [integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one]; rfl
  rw [e]
  simp only [pt]
  rw [integral_prod_mul (μ := dataLaw K b (rareLaw ρ)) (ν := (Measure.dirac ()).prod (rareLaw ρ).fst)
    (fun x => none (outF K b k) x + none (outF K b l) x - 2 * none univ x) (fun w : Unit × Bool => if w.2 then (1 : ℝ) else 0)]
  have a1 : ∫ w : Unit × Bool, (if w.2 then (1 : ℝ) else 0) ∂(Measure.dirac ()).prod (rareLaw ρ).fst = ρ := by
    rw [mp_integral (f := fun u : Bool => if u then (1 : ℝ) else 0) (measurePreserving_snd (μ := Measure.dirac ()) (ν := (rareLaw ρ).fst))
      (measurable_of_finite _).aestronglyMeasurable,
      ← mp_integral (f := fun u : Bool => if u then (1 : ℝ) else 0) (φ := Prod.fst) (μ := rareLaw ρ) (ν := (rareLaw ρ).fst) ⟨measurable_fst, rfl⟩
        (measurable_of_finite _).aestronglyMeasurable, integral_rare h0 h1]
    simp
  have a2 : ∫ x, (none (outF K b k) x + none (outF K b l) x - 2 * none univ x) ∂dataLaw K b (rareLaw ρ)
      = 2 * (1 - ρ) ^ ((K - 1) * b) - 2 * (1 - ρ) ^ (K * b) := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_none h0 h1, integral_none h0 h1, integral_none h0 h1, card_outF, card_outF]
    simp only [Finset.card_univ, Pt, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [a1, a2]; ring

end

/-- **For the misclassification loss, read without labels, the constant `(K-1)/2` cannot be improved**, whatever the number of folds
`K ≥ 2` and the fold size `b ≥ 1`: for every `η > 0` there is a distribution of labelled inputs and a deterministic binary classifier that
looks only at the multiset of training observations, such that the cross-fold part is positive and at least `(1 - η) (K-1)/2` times the
probability that two fold models predict differently at a fresh input, which is positive too. -/
theorem envelope_zero_one_sharp {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {η : ℝ} (hη : 0 < η) :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P) (rule : Multiset (Bool × Bool) → Bool → Bool)
      (meas : ∀ k : Fin K, Measurable fun q : (Pt K b → Bool × Bool) × (Unit × Bool) => rule (trainBag q.1 k) q.2.2)
      (blind : ∀ (k : Fin K) (x x' : Pt K b → Bool × Bool) (_ : Unit), (∀ p : Pt K b, p.1 ≠ k → x p = x' p) →
        rule (trainBag x k) = rule (trainBag x' k)),
      0 < pairMean (disagree (fun (k : Fin K) (x : Pt K b → Bool × Bool) (_ : Unit) u => rule (trainBag x k) u) P (Measure.dirac ())) ∧
      (1 - η) * (((K : ℝ) - 1) / 2 * pairMean (disagree (fun (k : Fin K) (x : Pt K b → Bool × Bool) (_ : Unit) u => rule (trainBag x k) u) P (Measure.dirac ())))
        ≤ (zeroOne (fun (k : Fin K) (x : Pt K b → Bool × Bool) (_ : Unit) u => rule (trainBag x k) u) meas blind).toKFold.C P (Measure.dirac ()) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min (1 / 2) (η / b) := ⟨_, rfl⟩
  have p0 : 0 < ρ := by rw [hρ]; exact lt_min (by norm_num) (by positivity)
  have p1 : ρ ≤ 1 / 2 := by rw [hρ]; exact min_le_left _ _
  have p2 : b * ρ ≤ η := by
    have : ρ ≤ η / b := by rw [hρ]; exact min_le_right _ _
    rw [le_div_iff₀ hb0] at this; linarith
  have h0 : 0 ≤ ρ := p0.le
  have h1 : ρ ≤ 1 := by linarith
  have hs : 0 < 1 - ρ := by linarith
  have bern : 1 - b * ρ ≤ (1 - ρ) ^ b := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -ρ by linarith) b
    have e : (1 : ℝ) + -ρ = 1 - ρ := by ring
    rw [e] at this
    linarith
  have hpow : (1 - ρ) ^ (K * b) = (1 - ρ) ^ ((K - 1) * b) * (1 - ρ) ^ b := by
    rw [← pow_add]; congr 1
    obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hq : (1 - ρ) ^ b < 1 := pow_lt_one₀ hs.le (by linarith) (by omega)
  have hqL : 0 < (1 - ρ) ^ ((K - 1) * b) := pow_pos hs _
  have mean : pairMean (disagree (rarePred K b) (rareLaw ρ) (Measure.dirac ())) = 2 * ρ * (1 - ρ) ^ ((K - 1) * b) * (1 - (1 - ρ) ^ b) := by
    have e : pairMean (disagree (rarePred K b) (rareLaw ρ) (Measure.dirac ()))
        = pairMean (K := K) fun _ _ => 2 * ρ * (1 - ρ) ^ ((K - 1) * b) * (1 - (1 - ρ) ^ b) := by
      unfold pairMean
      congr 1
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      by_cases h : k = l
      · simp [h]
      · simp only [h, ite_false]
        rw [rare_disagree h0 h1 h, hpow]; ring
    rw [e, pairMean_const hK]
  refine ⟨rareLaw ρ, rareLaw_prob h0 h1, rareRule, fun _ => measurable_of_finite _, fun k x x' _ h => by rw [trainBag_congr h], ?_, ?_⟩
  · show 0 < pairMean (disagree (rarePred K b) (rareLaw ρ) (Measure.dirac ()))
    rw [mean]
    have : 0 < 1 - (1 - ρ) ^ b := by linarith
    positivity
  · show (1 - η) * (((K : ℝ) - 1) / 2 * pairMean (disagree (rarePred K b) (rareLaw ρ) (Measure.dirac ())))
      ≤ (rareFold K b).toKFold.C (rareLaw ρ) (Measure.dirac ())
    rw [mean, rare_C h0 h1 hK hb, hpow]
    have hA : 0 ≤ ((K : ℝ) - 1) * ρ * (1 - ρ) ^ ((K - 1) * b) := mul_nonneg (mul_nonneg (by linarith) h0) hqL.le
    have key : (1 - η) * (1 - (1 - ρ) ^ b) ≤ b * ρ * (1 - ρ) ^ b := by
      have t : 0 < (1 - ρ) ^ b := pow_pos hs _
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ b * ρ - (1 - (1 - ρ) ^ b)) t.le, mul_nonneg (by linarith : (0 : ℝ) ≤ η - (1 - (1 - ρ) ^ b)) (by linarith : (0 : ℝ) ≤ 1 - (1 - ρ) ^ b)]
    calc _ = ((K : ℝ) - 1) * ρ * (1 - ρ) ^ ((K - 1) * b) * ((1 - η) * (1 - (1 - ρ) ^ b)) := by ring
      _ ≤ ((K : ℝ) - 1) * ρ * (1 - ρ) ^ ((K - 1) * b) * (b * ρ * (1 - ρ) ^ b) := mul_le_mul_of_nonneg_left key hA
      _ = _ := by ring

end Ladder
