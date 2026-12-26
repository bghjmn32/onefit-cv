import BB.Cover
import PriceLean.Dhat
/-! # The residual table is close to a normal table -/
open MeasureTheory ProbabilityTheory Set Matrix Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BB

theorem indep_dot {κ τ τ' : Type*} [Fintype κ] [Fintype τ] [Fintype τ'] (u : τ → κ → ℝ)
    (u' : τ' → κ → ℝ) (h : ∀ s t, u s ⬝ᵥ u' t = 0) :
    IndepFun (fun γ t => u t ⬝ᵥ γ) (fun γ t => u' t ⬝ᵥ γ) (stdG κ) := by
  have hj : HasGaussianLaw (fun γ => ((fun t => u t ⬝ᵥ γ), (fun t => u' t ⬝ᵥ γ))) (stdG κ) := by
    let L : (τ ⊕ τ' → ℝ) →ₗ[ℝ] (τ → ℝ) × (τ' → ℝ) :=
      { toFun := fun x => (fun t => x (Sum.inl t), fun t => x (Sum.inr t))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (hasGaussianLaw_dot (Sum.elim u u')).map_fun L.toContinuousLinearMap
  exact hj.indepFun_of_covariance_eval (X := fun t γ => u t ⬝ᵥ γ) (Y := fun t γ => u' t ⬝ᵥ γ)
    (fun s t => by rw [← h s t]; exact covariance_dot (u s) (u' t))

section Ideal
variable {N K b : ℕ}

/-- Law of the ideal table of residuals. It involves neither `N` nor the identifiers. -/
noncomputable def idealLaw (π : HPar) (K b : ℕ) : Measure (Pt K b → ℝ) :=
  (stdG (Crd (K * b))).map fun γ p => jV π (finProdFinEquiv : Pt K b → Fin (K * b)) p ⬝ᵥ γ

lemma measurable_jdot (π : HPar) (i : Pt K b → Fin N) :
    Measurable fun (γ : Crd N → ℝ) p => jV π i p ⬝ᵥ γ := Measurable.of_eval fun _ => measurable_dot _

instance (π : HPar) : IsProbabilityMeasure (idealLaw π K b) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_jdot π _).aemeasurable).2 inferInstance

lemma ideal_eq (π : HPar) {i : Pt K b → Fin N} (hi : Function.Injective i) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    (stdG (Crd N)).map (fun γ p => jV π i p ⬝ᵥ γ) = idealLaw π K b :=
  map_dot_eq_of_gram _ _ fun s t => by
    rw [jV_jV hi hK hb, jV_jV finProdFinEquiv.injective hK hb]

/-- Indicator of the event that the identifiers are distinct and the ideal table of residuals
lies in `S`. -/
noncomputable def indS (π : HPar) (S : Set (Pt K b → ℝ)) (i : Pt K b → Fin N) (γ : Crd N → ℝ) : ℝ :=
  open Classical in if Function.Injective i ∧ (fun p => jV π i p ⬝ᵥ γ) ∈ S then 1 else 0

lemma indS_mem (π : HPar) (S : Set (Pt K b → ℝ)) (i : Pt K b → Fin N) (γ : Crd N → ℝ) :
    0 ≤ indS π S i γ ∧ indS π S i γ ≤ 1 := by unfold indS; split_ifs <;> norm_num

lemma measurable_indS (π : HPar) {S : Set (Pt K b → ℝ)} (hS : MeasurableSet S) (i : Pt K b → Fin N) :
    Measurable (indS π S i) := by
  classical
  unfold indS
  by_cases hi : Function.Injective i
  · simp only [hi, true_and]
    exact Measurable.ite (measurable_jdot π i hS) measurable_const measurable_const
  · simp only [hi, false_and, ite_false]; exact measurable_const

/-- The ideal probability. -/
noncomputable def qS (π : HPar) (S : Set (Pt K b → ℝ)) : ℝ := (idealLaw π K b).real S

lemma qS_mem (π : HPar) (S : Set (Pt K b → ℝ)) : 0 ≤ qS π S ∧ qS π S ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

lemma indS_cross (π : HPar) (hK : 2 ≤ K) (hb : 1 ≤ b) {S : Set (Pt K b → ℝ)} (hS : MeasurableSet S)
    {i j : Pt K b → Fin N} (hi : Function.Injective i) (hj : Function.Injective j)
    (hd : ∀ p q, i p ≠ j q) :
    ∫ γ, (indS π S i γ - qS π S) * (indS π S j γ - qS π S) ∂stdG (Crd N) = 0 := by
  classical
  let f : (Pt K b → ℝ) → ℝ := fun t => S.indicator (fun _ => (1 : ℝ)) t - qS π S
  have mf : Measurable f := (measurable_const.indicator hS).sub_const _
  have e : ∀ {i : Pt K b → Fin N}, Function.Injective i → ∀ γ : Crd N → ℝ,
      indS π S i γ - qS π S = f fun p => jV π i p ⬝ᵥ γ := fun {i} hi γ => by
    simp only [f, indS, hi, true_and]
    by_cases h : (fun p => jV π i p ⬝ᵥ γ) ∈ S
    · rw [Set.indicator_of_mem h, ite_eq_left h]
    · rw [Set.indicator_of_notMem h, ite_eq_right h]
  have ind := (indep_dot (jV π i) (jV π j) fun p q => jV_cross π hd p q).comp mf mf
  have hz : ∫ γ, f (fun p => jV π j p ⬝ᵥ γ) ∂stdG (Crd N) = 0 := by
    have h1 : ∫ γ, f (fun p => jV π j p ⬝ᵥ γ) ∂stdG (Crd N) = ∫ t, f t ∂idealLaw π K b := by
      rw [← ideal_eq π hj hK hb]
      exact (integral_map (measurable_jdot π j).aemeasurable mf.aestronglyMeasurable).symm
    rw [h1]
    show ∫ t, (S.indicator (fun _ => (1 : ℝ)) t - qS π S) ∂idealLaw π K b = 0
    rw [integral_sub ((integrable_const _).indicator hS) (integrable_const _), integral_indicator_const _ hS]
    simp [qS]
  simp only [e hi, e hj]
  have h := ind.integral_mul_eq_mul_integral (mf.comp (measurable_jdot π i)).aestronglyMeasurable
    (mf.comp (measurable_jdot π j)).aestronglyMeasurable
  have h2 : ∫ γ, f (fun p => jV π i p ⬝ᵥ γ) * f (fun p => jV π j p ⬝ᵥ γ) ∂stdG (Crd N)
      = (∫ γ, f (fun p => jV π i p ⬝ᵥ γ) ∂stdG (Crd N)) * ∫ γ, f (fun p => jV π j p ⬝ᵥ γ) ∂stdG (Crd N) := h
  rw [h2, hz, mul_zero]

variable [NeZero N]

lemma indS_var (π : HPar) (hK : 2 ≤ K) (hb : 1 ≤ b) {S : Set (Pt K b → ℝ)} (hS : MeasurableSet S) :
    ∫ γ, (∑ i, wI K b N i * indS π S i γ - qS π S) ^ 2 ∂stdG (Crd N)
      ≤ 2 * dltN K b N + ((K : ℝ) * b) ^ 2 / N := by
  have hw := wI_nonneg (K := K) (b := b) (N := N)
  have hs := wI_sum (K := K) (b := b) (N := N)
  refine le_trans ?_ (bad_sum (K := K) (b := b) (N := N))
  set w := wI K b N with hwd
  set q := qS π S with hq
  have h3 := qS_mem π S
  have hb1 : ∀ (i j : Pt K b → Fin N) (γ : Crd N → ℝ), |(indS π S i γ - q) * (indS π S j γ - q)| ≤ 1 :=
    fun i j γ => by
    have h1 := indS_mem π S i γ
    have h2 := indS_mem π S j γ
    have a1 : |indS π S i γ - q| ≤ 1 := abs_le.2 ⟨by linarith [h1.1, h3.2], by linarith [h1.2, h3.1]⟩
    have a2 : |indS π S j γ - q| ≤ 1 := abs_le.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
    rw [abs_mul]
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul a1 a2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hint0 : ∀ i j : Pt K b → Fin N, Integrable (fun γ => (indS π S i γ - q) * (indS π S j γ - q))
      (stdG (Crd N)) := fun i j => by
    have hm : Measurable fun γ => (indS π S i γ - q) * (indS π S j γ - q) :=
      ((measurable_indS π hS i).sub_const _).mul ((measurable_indS π hS j).sub_const _)
    exact Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun γ => by rw [Real.norm_eq_abs]; exact hb1 i j γ)
  have hint : ∀ i j : Pt K b → Fin N,
      Integrable (fun γ => w i * w j * ((indS π S i γ - q) * (indS π S j γ - q))) (stdG (Crd N)) :=
    fun i j => (hint0 i j).const_mul _
  have e : ∀ γ, (∑ i, w i * indS π S i γ - q) ^ 2
      = ∑ i, ∑ j, w i * w j * ((indS π S i γ - q) * (indS π S j γ - q)) := fun γ => by
    have h1 : ∑ i, w i * indS π S i γ - q = ∑ i, w i * (indS π S i γ - q) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hs, one_mul]
    rw [h1, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw i) (hw j))
  by_cases hg : Function.Injective i ∧ Function.Injective j ∧ ∀ r s, i r ≠ j s
  · rw [indS_cross π hK hb hS hg.1 hg.2.1 hg.2.2]; exact badI_nonneg i j
  · refine le_trans ?_ (one_le_badI hg)
    calc _ ≤ ∫ _γ, (1 : ℝ) ∂stdG (Crd N) := by
          exact integral_mono (hint0 i j) (integrable_const _)
            fun γ => (le_abs_self _).trans (hb1 i j γ)
      _ = 1 := by simp

theorem freq_prob (π : HPar) (hK : 2 ≤ K) (hb : 1 ≤ b) {S : Set (Pt K b → ℝ)} (hS : MeasurableSet S)
    {t : ℝ} (ht : 0 < t) :
    (stdG (Crd N)) {γ | t ≤ |∑ i, wI K b N i * indS π S i γ - qS π S|}
      ≤ ENNReal.ofReal ((2 * dltN K b N + ((K : ℝ) * b) ^ 2 / N) / t ^ 2) := by
  have hw := wI_nonneg (K := K) (b := b) (N := N)
  have hs := wI_sum (K := K) (b := b) (N := N)
  let Y : (Crd N → ℝ) → ℝ := fun γ => (∑ i, wI K b N i * indS π S i γ - qS π S) ^ 2
  have mY : Measurable Y := ((Finset.measurable_fun_sum _ fun i _ =>
    (measurable_indS π hS i).const_mul _).sub_const _).pow_const 2
  have iY : Integrable Y (stdG (Crd N)) := by
    refine Integrable.of_bound mY.aestronglyMeasurable 1 (ae_of_all _ fun γ => ?_)
    have h1 : 0 ≤ ∑ i, wI K b N i * indS π S i γ ∧ ∑ i, wI K b N i * indS π S i γ ≤ 1 := by
      refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (indS_mem π S i γ).1, ?_⟩
      rw [← hs]
      exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (indS_mem π S i γ).2
    have h2 := qS_mem π S
    have h3 : |∑ i, wI K b N i * indS π S i γ - qS π S| ≤ 1 :=
      abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    show ‖(∑ i, wI K b N i * indS π S i γ - qS π S) ^ 2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h3
  have ht2 : 0 < t ^ 2 := by positivity
  have pY : (stdG (Crd N)).real {γ | t ^ 2 ≤ Y γ} ≤ (2 * dltN K b N + ((K : ℝ) * b) ^ 2 / N) / t ^ 2 := by
    rw [le_div_iff₀ ht2, mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun γ => sq_nonneg _) iY _).trans
      (indS_var π hK hb hS)
  have sub : {γ | t ≤ |∑ i, wI K b N i * indS π S i γ - qS π S|} ⊆ {γ | t ^ 2 ≤ Y γ} := by
    intro γ hγ
    simp only [mem_ofPred_eq] at hγ ⊢
    show t ^ 2 ≤ (∑ i, wI K b N i * indS π S i γ - qS π S) ^ 2
    rw [← sq_abs (∑ i, wI K b N i * indS π S i γ - qS π S)]
    exact pow_le_pow_left₀ ht.le hγ 2
  refine (measure_mono sub).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal pY

end Ideal
end PriceOfTable.BB
