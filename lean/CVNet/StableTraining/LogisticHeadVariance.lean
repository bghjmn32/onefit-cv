import CVNet.StableTraining.LogisticHead
import CVNet.Nondeg.Nonvacuous
/-! # A lower bound for the true variance: symmetric features, noisy labels, unequal costs

Suppose the predicted probability of label `1` is the sigmoid of a logit that is odd in the features, as for a linear head or
for a two-layer `tanh` network without biases. With label noise, features whose law is symmetric about zero, and unequal costs
of the two kinds of error, the true variance is bounded below for every training rule, initial value, schedule and number of
steps. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

section variance
variable {d K b : ℕ}

/-- A law of features that is invariant under `x ↦ -x`. -/
def SymmetricLaw (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop := μ.map (fun x => -x) = μ

theorem bm_sigmoid {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) : BM fun ξ => Real.sigmoid (f ξ) :=
  ⟨continuous_sigmoid.measurable.comp hf, 1, fun ξ => by
    rw [abs_of_nonneg (Real.sigmoid_nonneg _)]; exact Real.sigmoid_le_one _⟩

theorem SymmetricLaw.integral_neg {μ : Measure (EuclideanSpace ℝ (Fin d))} (h : SymmetricLaw μ) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Measurable g) : ∫ ξ, g (-ξ) ∂μ = ∫ ξ, g ξ ∂μ := by
  conv_rhs => rw [← h]
  rw [integral_map (by fun_prop) hg.aestronglyMeasurable]

/-- For symmetric features and an odd logit the mean predicted probability is one half. -/
theorem SymmetricLaw.integral_sigmoid {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (h : SymmetricLaw μ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (ho : ∀ ξ, f (-ξ) = -f ξ) : ∫ ξ, Real.sigmoid (f ξ) ∂μ = 1 / 2 := by
  have bs := bm_sigmoid hf
  have h1 := h.integral_neg bs.1
  have h2 : ∀ ξ : EuclideanSpace ℝ (Fin d), Real.sigmoid (f (-ξ)) = 1 - Real.sigmoid (f ξ) := by
    intro ξ; rw [ho, Real.sigmoid_neg]
  simp only [h2] at h1
  rw [integral_sub (integrable_const _) bs.integrable] at h1
  simp at h1
  linarith

/-- The mean gap between the scores of the two labels is `(cost - 1) E σ²`. -/
theorem SymmetricLaw.integral_costGap {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (h : SymmetricLaw μ)
    (cost : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (ho : ∀ ξ, f (-ξ) = -f ξ) :
    ∫ ξ, (costBrier cost true (f ξ) - costBrier cost false (f ξ)) ∂μ = (cost - 1) * ∫ ξ, Real.sigmoid (f ξ) ^ 2 ∂μ := by
  have bs := bm_sigmoid hf
  have h1 := h.integral_neg (bs.pow 2).1
  have h2 : ∀ ξ : EuclideanSpace ℝ (Fin d), Real.sigmoid (f (-ξ)) ^ 2 = (Real.sigmoid (f ξ) - 1) ^ 2 := by
    intro ξ; rw [ho, Real.sigmoid_neg]; ring
  simp only [h2] at h1
  have h3 : ∀ ξ : EuclideanSpace ℝ (Fin d), costBrier cost true (f ξ) - costBrier cost false (f ξ)
      = cost * (Real.sigmoid (f ξ) - 1) ^ 2 - Real.sigmoid (f ξ) ^ 2 := by
    intro ξ; simp [costBrier, lab]
  simp only [h3]
  rw [integral_sub (((bs.sub (BM.const 1)).pow 2).const_mul cost).integrable (bs.pow 2).integrable, integral_const_mul, h1]
  ring

theorem SymmetricLaw.quarter_le {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (h : SymmetricLaw μ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (ho : ∀ ξ, f (-ξ) = -f ξ) : 1 / 4 ≤ ∫ ξ, Real.sigmoid (f ξ) ^ 2 ∂μ := by
  have bs := bm_sigmoid hf
  have h1 : 0 ≤ ∫ ξ, (Real.sigmoid (f ξ) - 1 / 2) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h2 : ∀ ξ : EuclideanSpace ℝ (Fin d), (Real.sigmoid (f ξ) - 1 / 2) ^ 2
      = (Real.sigmoid (f ξ) ^ 2 - Real.sigmoid (f ξ)) + 1 / 4 := by intro ξ; ring
  simp only [h2] at h1
  rw [integral_add ((bs.pow 2).sub bs).integrable (integrable_const _), integral_sub (bs.pow 2).integrable bs.integrable,
    h.integral_sigmoid hf ho] at h1
  simp at h1
  linarith

theorem costBrier_abs_le {cost : ℝ} (hcost : 0 ≤ cost) (y : Bool) (e : ℝ) : |costBrier cost y e| ≤ max cost 1 := by
  have h1 := Real.sigmoid_nonneg e
  have h2 := Real.sigmoid_le_one e
  have h3 : (Real.sigmoid e - lab y) ^ 2 ≤ 1 := by
    cases y <;> simp only [lab, ite_true, Bool.false_eq_true, ite_false] <;> nlinarith
  have h4 : 0 ≤ (if y then cost else 1 : ℝ) ∧ (if y then cost else 1 : ℝ) ≤ max cost 1 := by
    cases y
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simpa using hcost, by simp⟩
  unfold costBrier
  rw [abs_of_nonneg (mul_nonneg h4.1 (sq_nonneg _))]
  calc _ ≤ max cost 1 * 1 := mul_le_mul h4.2 h3 (sq_nonneg _) (h4.1.trans h4.2)
    _ = _ := mul_one _

/-- **Lower bound for the true variance**: `γ (cost - 1)² / 16`, for noisy labels, symmetric features and any training rule whose
score is the cost-weighted Brier score of a logit that is odd in the features. -/
theorem oddLogit_s2_ge {Θ E : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : GDSpec (Smp d) Θ E K b) {F : EuclideanSpace ℝ (Fin d) → Θ → ℝ} {cost γ : ℝ} (hcost : 0 ≤ cost)
    (hF : Measurable fun p : EuclideanSpace ℝ (Fin d) × Θ => F p.1 p.2) (ho : ∀ ξ θ, F (-ξ) θ = -F ξ θ)
    (hs : ∀ (z : Smp d) (θ : Θ), S.score z (S.read z θ) = costBrier cost z.2 (F z.1 θ)) {P : Measure (Smp d)} [IsProbabilityMeasure P]
    (hsym : SymmetricLaw (P.map Prod.fst)) (hγ : 0 ≤ γ) (hn : NoisyLabel γ P) (hK : K ≠ 0) (hb : b ≠ 0) (T : ℕ) :
    γ * ((cost - 1) / 4) ^ 2 ≤ (S.toCV T).s2 P := by
  set A := S.toCV T with hA
  have hφ : ∀ x k B ζ, A.φ x k B ζ = costBrier cost ζ.2 (F ζ.1 (S.par x k B T)) := fun x k B ζ => hs _ _
  have hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ max cost 1 := fun x k B ζ => by rw [hφ]; exact costBrier_abs_le hcost _ _
  have hF1 : ∀ θ, Measurable fun ξ => F ξ θ := fun θ => hF.comp (measurable_id.prodMk measurable_const)
  obtain ⟨π, hπ, hπγ⟩ := hn
  refine le_trans ?_ (A.s2_ge_label hM hK hb hπ)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  rw [le_div_iff₀ hK0]
  have hμ : IsProbabilityMeasure (P.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have key : ∀ k ∈ (univ : Finset (Fin K)), γ * ((cost - 1) / 4) ^ 2 ≤ ∫ z, π z.1 * (1 - π z.1) * A.labGap P k z.1 ^ 2 ∂P := by
    intro k _
    have bg : BM (A.labGap P k) := A.nd_bm_labGap hM k
    have bg1 : BM fun z : Smp d => A.labGap P k z.1 := bg.comp measurable_fst
    -- the mean of the gap
    have hmean : ((cost - 1) / 4) ^ 2 ≤ (∫ z, A.labGap P k z.1 ∂P) ^ 2 := by
      have e1 : ∫ z, A.labGap P k z.1 ∂P = ∫ ξ, A.labGap P k ξ ∂(P.map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable bg.1.aestronglyMeasurable).symm
      have e2 : ∀ ξ, A.labGap P k ξ = ∫ x, (costBrier cost true (F ξ (S.par x k ∅ T))
          - costBrier cost false (F ξ (S.par x k ∅ T))) ∂sampleLaw K b P := by
        intro ξ
        have h := (integral_sub (A.nd_bm_phi_left hM k ∅ (ξ, true)).integrable (A.nd_bm_phi_left hM k ∅ (ξ, false)).integrable
          (μ := sampleLaw K b P)).symm
        simp only [hφ] at h
        refine Eq.trans ?_ h
        simp only [CVArray.labGap, CVArray.meanLoss, hφ]
      have hjm : ∀ y : Bool, BM fun p : EuclideanSpace ℝ (Fin d) × (Pt K b → Smp d) =>
          costBrier cost y (F p.1 (S.par p.2 k ∅ T)) := by
        intro y
        refine ⟨?_, max cost 1, fun p => costBrier_abs_le hcost _ _⟩
        exact (continuous_costBrier cost y).measurable.comp
          (hF.comp (measurable_fst.prodMk ((S.measurable_par k ∅ T).comp measurable_snd)))
      have e3 : ∫ z, A.labGap P k z.1 ∂P = (cost - 1) * ∫ x, (∫ ξ, Real.sigmoid (F ξ (S.par x k ∅ T)) ^ 2
          ∂(P.map Prod.fst)) ∂sampleLaw K b P := by
        rw [e1]
        simp only [e2]
        rw [integral_integral_swap (f := fun ξ x => costBrier cost true (F ξ (S.par x k ∅ T))
          - costBrier cost false (F ξ (S.par x k ∅ T))) ((hjm true).sub (hjm false)).integrable]
        have e4 : ∀ x, ∫ ξ, (costBrier cost true (F ξ (S.par x k ∅ T)) - costBrier cost false (F ξ (S.par x k ∅ T))) ∂(P.map Prod.fst)
            = (cost - 1) * ∫ ξ, Real.sigmoid (F ξ (S.par x k ∅ T)) ^ 2 ∂(P.map Prod.fst) :=
          fun x => hsym.integral_costGap cost (hF1 _) (fun ξ => ho ξ _)
        simp only [e4]
        rw [integral_const_mul]
      have e4 : 1 / 4 ≤ ∫ x, (∫ ξ, Real.sigmoid (F ξ (S.par x k ∅ T)) ^ 2 ∂(P.map Prod.fst)) ∂sampleLaw K b P := by
        have bI : BM fun x : Pt K b → Smp d => ∫ ξ, Real.sigmoid (F ξ (S.par x k ∅ T)) ^ 2 ∂(P.map Prod.fst) := by
          refine BM.integral_right (F := fun p : (Pt K b → Smp d) × EuclideanSpace ℝ (Fin d) =>
            Real.sigmoid (F p.2 (S.par p.1 k ∅ T)) ^ 2) (BM.pow ⟨?_, 1, fun p => ?_⟩ 2) _
          · exact continuous_sigmoid.measurable.comp
              (hF.comp (measurable_snd.prodMk ((S.measurable_par k ∅ T).comp measurable_fst)))
          · rw [abs_of_nonneg (Real.sigmoid_nonneg _)]; exact Real.sigmoid_le_one _
        have h := integral_mono (μ := sampleLaw K b P) (integrable_const (1 / 4 : ℝ)) bI.integrable
          fun x => hsym.quarter_le (hF1 _) (fun ξ => ho ξ _)
        simpa using h
      rw [e3, mul_pow, div_pow]
      have h1 : (1 / 4 : ℝ) ^ 2 ≤ (∫ x, (∫ ξ, Real.sigmoid (F ξ (S.par x k ∅ T)) ^ 2
          ∂(P.map Prod.fst)) ∂sampleLaw K b P) ^ 2 := pow_le_pow_left₀ (by norm_num) e4 2
      calc (cost - 1) ^ 2 / 4 ^ 2 = (cost - 1) ^ 2 * (1 / 4) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    -- the mean square dominates the squared mean
    have hvar : (∫ z, A.labGap P k z.1 ∂P) ^ 2 ≤ ∫ z, A.labGap P k z.1 ^ 2 ∂P := by
      set m := ∫ z, A.labGap P k z.1 ∂P with hm
      have h0 : 0 ≤ ∫ z, (A.labGap P k z.1 - m) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
      have h1 : ∀ z : Smp d, (A.labGap P k z.1 - m) ^ 2 = (A.labGap P k z.1 ^ 2 - (2 * m) * A.labGap P k z.1) + m ^ 2 := by
        intro z; ring
      simp only [h1] at h0
      rw [integral_add ((bg1.pow 2).sub (bg1.const_mul _)).integrable (integrable_const _),
        integral_sub (bg1.pow 2).integrable (bg1.const_mul _).integrable, integral_const_mul, ← hm] at h0
      simp at h0
      nlinarith
    have bπ : BM fun z : Smp d => π z.1 := ⟨hπ.meas.comp measurable_fst, 1, fun z => abs_le.mpr ⟨by linarith [hπ.nonneg z.1], hπ.le_one z.1⟩⟩
    have h5 : γ * ∫ z, A.labGap P k z.1 ^ 2 ∂P ≤ ∫ z, π z.1 * (1 - π z.1) * A.labGap P k z.1 ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine integral_mono_ae ((bg1.pow 2).const_mul γ).integrable
        ((bπ.mul ((BM.const 1).sub bπ)).mul (bg1.pow 2)).integrable ?_
      filter_upwards [hπγ] with z hz
      exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left (hmean.trans hvar) hγ).trans h5
  calc γ * ((cost - 1) / 4) ^ 2 * K = ∑ _k : Fin K, γ * ((cost - 1) / 4) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum key

/-- **Lower bound for the true variance** of the logistic head: `γ (cost - 1)² / 16`, whatever the initial value, the schedule
and the number of steps. -/
theorem logisticHead_s2_ge {q : HeadSchedule d K b} {lam cost γ : ℝ} (hcost : 0 ≤ cost) {P : Measure (Smp d)} [IsProbabilityMeasure P]
    (hsym : SymmetricLaw (P.map Prod.fst)) (hγ : 0 ≤ γ) (hn : NoisyLabel γ P) (hK : K ≠ 0) (hb : b ≠ 0) (T : ℕ) :
    γ * ((cost - 1) / 4) ^ 2 ≤ ((logisticHead q lam cost).toCV T).s2 P :=
  oddLogit_s2_ge (logisticHead q lam cost) (F := fun ξ θ => inner ℝ ξ θ) hcost (measurable_fst.inner measurable_snd)
    (fun ξ θ => inner_neg_left ξ θ) (fun _ _ => rfl) hsym hγ hn hK hb T

theorem gaussFeat_symmetric (d : ℕ) (r : ℝ) : SymmetricLaw (gaussFeat d r) := by
  unfold SymmetricLaw gaussFeat
  have h1 : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x => -x) = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d)))
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp

theorem gaussTeacher_map_fst {d : ℕ} {C₁ ρ : ℝ} {y₀ : EuclideanSpace ℝ (Fin d) → Bool} (hy : Measurable y₀) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    (gaussTeacher d C₁ y₀ ρ).map Prod.fst = gaussFeat d (C₁ / 2) := by
  have := nd_isProb_flip h0 h1
  unfold gaussTeacher teacherLaw
  rw [Measure.map_map measurable_fst (nd_measurable_teacher hy)]
  have : (Prod.fst ∘ fun p : EuclideanSpace ℝ (Fin d) × Bool => ((p.1, xor (y₀ p.1) p.2) : Smp d)) = Prod.fst := rfl
  rw [this, Measure.map_fst_prod, measure_univ, one_smul]

end variance

end CVNet
