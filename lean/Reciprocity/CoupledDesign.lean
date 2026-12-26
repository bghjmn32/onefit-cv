import Reciprocity.CoupledReadings
/-! # The average over a random design

The design may take infinitely many values: the folds are finite sets of rows, but the weights are real numbers. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

section Average
variable {Z Ω 𝒱 ι : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] [MeasurableSpace 𝒱] {m : ℕ}

/-- The design is integrated out last. -/
lemma lintegral_design {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {ρ : Measure 𝒱} [IsProbabilityMeasure ρ]
    {κ : Kernel 𝒱 Ω} [IsMarkovKernel κ] {F G : α × 𝒱 × Ω → ENNReal} (hF : Measurable F) (hG : Measurable G)
    (h : ∀ v, ∫⁻ q : α × Ω, F (q.1, v, q.2) ∂μ.prod (κ v) ≤ ∫⁻ q : α × Ω, G (q.1, v, q.2) ∂μ.prod (κ v)) :
    ∫⁻ ω, F ω ∂μ.prod (ρ ⊗ₘ κ) ≤ ∫⁻ ω, G ω ∂μ.prod (ρ ⊗ₘ κ) := by
  have e : ∀ {F : α × 𝒱 × Ω → ENNReal}, Measurable F →
      ∫⁻ ω, F ω ∂μ.prod (ρ ⊗ₘ κ) = ∫⁻ v, ∫⁻ q : α × Ω, F (q.1, v, q.2) ∂μ.prod (κ v) ∂ρ := fun {F} hF => by
    rw [lintegral_prod_symm' _ hF, Measure.lintegral_compProd hF.lintegral_prod_left']
    refine lintegral_congr fun v => ?_
    exact (lintegral_prod_symm' (fun q : α × Ω => F (q.1, v, q.2))
      (hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).symm
  rw [e hF, e hG]
  exact lintegral_mono h

/-- A quantity that depends on the design through one of finitely many values. -/
lemma measurable_design {α σ : Type*} [MeasurableSpace α] [Finite σ] {D : 𝒱 → σ} (hD : ∀ s, MeasurableSet {v | D v = s})
    {F : σ → α × Ω → ℝ} (hF : ∀ s, Measurable (F s)) : Measurable fun ω : α × 𝒱 × Ω => F (D ω.2.1) (ω.1, ω.2.2) := fun A hA => by
  have e : (fun ω : α × 𝒱 × Ω => F (D ω.2.1) (ω.1, ω.2.2)) ⁻¹' A
      = ⋃ s, (fun ω : α × 𝒱 × Ω => ω.2.1) ⁻¹' {v | D v = s} ∩ (fun ω : α × 𝒱 × Ω => (ω.1, ω.2.2)) ⁻¹' (F s ⁻¹' A) := by
    ext ω; simp
  rw [e]
  exact MeasurableSet.iUnion fun s => ((measurable_fst.comp measurable_snd) (hD s)).inter
    ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) (hF s hA))

lemma svar_nonneg (B : Finset ι) (d : ι → ℝ) : 0 ≤ svar B d := by
  unfold svar
  rcases Finset.eq_empty_or_nonempty B with rfl | hB
  · simp
  · have : (1 : ℝ) ≤ B.card := by exact_mod_cast hB.card_pos
    exact div_nonneg (Finset.sum_nonneg fun p _ => sq_nonneg _) (by linarith)

lemma cellRead_nonneg (B : Finset ι) (d : ι → ℝ) : 0 ≤ cellRead B d := by
  unfold cellRead
  split_ifs
  · exact div_nonneg (Finset.sum_nonneg fun p _ => sq_nonneg _) (by norm_num)
  · exact div_nonneg (svar_nonneg B d) (by norm_num)

lemma measurable_svar {X : Type*} [MeasurableSpace X] (B : Finset ι) {d : ι → X → ℝ} (hd : ∀ p, Measurable (d p)) :
    Measurable fun x => svar B fun p => d p x :=
  (Finset.measurable_fun_sum _ fun p _ => ((hd p).sub ((Finset.measurable_fun_sum _ fun q _ => hd q).div_const _)).pow_const 2).div_const _

lemma measurable_cellRead {X : Type*} [MeasurableSpace X] (B : Finset ι) {d : ι → X → ℝ} (hd : ∀ p, Measurable (d p)) :
    Measurable fun x => cellRead B fun p => d p x := by
  unfold cellRead
  split_ifs
  · exact (Finset.measurable_fun_sum _ fun p _ => (hd p).pow_const 2).div_const _
  · exact (measurable_svar B hd).div_const _

variable {f : Ω → (Fin m → Z) → Z → ℝ} (hf : Measurable fun q : Ω × (Fin m → Z) × Z => f q.1 q.2.1 q.2.2)
include hf

lemma measurable_at (o : Fin m → ι) (p : ι) : Measurable fun q : (ι → Z) × Ω => f q.2 (q.1 ∘ o) (q.1 p) :=
  hf.comp (measurable_snd.prodMk ((Measurable.of_eval fun j => (measurable_pi_apply (o j)).comp measurable_fst).prodMk
    ((measurable_pi_apply p).comp measurable_fst)))

lemma measurable_risk {P : Measure Z} [IsProbabilityMeasure P] (o : Fin m → ι) :
    Measurable fun q : (ι → Z) × Ω => ∫ ζ, f q.2 (q.1 ∘ o) ζ ∂P := by
  have c : Measurable fun q : ((ι → Z) × Ω) × Z => q.1.1 ∘ o :=
    Measurable.of_eval fun j => (measurable_pi_apply (o j)).comp (measurable_fst.comp measurable_fst)
  have M : Measurable fun q : ((ι → Z) × Ω) × Z => f q.1.2 (q.1.1 ∘ o) q.2 :=
    hf.comp ((measurable_snd.comp measurable_fst).prodMk (c.prodMk measurable_snd))
  exact (M.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

end Average

section Reads
variable {Z Ω 𝒱 ι : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] [MeasurableSpace 𝒱] {m K b : ℕ} [DecidableEq ι]
  {I : 𝒱 → Fin K → Finset ι}

omit [DecidableEq ι] in
/-- An average over the folds, when the design is random. -/
lemma measurable_folds [Fintype ι] (hIm : ∀ k s, MeasurableSet {v | I v k = s}) {F : Fin K → Finset ι → (ι → Z) × Ω → ℝ}
    (hF : ∀ k s, Measurable (F k s)) (c : ℝ) :
    Measurable fun ω : (ι → Z) × 𝒱 × Ω => (∑ k, F k (I ω.2.1 k) (ω.1, ω.2.2)) / c :=
  (Finset.measurable_fun_sum _ fun k _ => measurable_design (hIm k) (F := F k) (hF k)).div_const c

variable [Fintype ι] {P : Measure Z} [IsProbabilityMeasure P] {fit : Option (Fin K) → Ω → (Fin m → Z) → Z → ℝ}
  (hmeas : ∀ t, Measurable fun q : Ω × (Fin m → Z) × Z => fit t q.1 q.2.1 q.2.2) (ord : Finset ι → Fin m → ι)
  {N : 𝒱 → Finset ι} {w : 𝒱 → Fin K → ℝ} (hIm : ∀ k s, MeasurableSet {v | I v k = s})
include hmeas

lemma measurable_outLoss (t : Option (Fin K)) (S : Finset ι) (p : ι) : Measurable (outLoss fit ord t S p) :=
  measurable_at (hmeas t) (ord (univ \ S)) p

include hIm

lemma measurable_dev : Measurable fun ω : (ι → Z) × 𝒱 × Ω => devOf fit ord P b (I ω.2.1) (ω.1, ω.2.2) :=
  (measurable_folds hIm (F := fun k s q => ∑ p ∈ s, outLoss fit ord (some k) s p q)
    (fun k s => Finset.measurable_fun_sum _ fun p _ => measurable_outLoss hmeas ord (some k) s p) (K * b)).sub
  (measurable_folds hIm (F := fun k s q => ∫ ζ, fit (some k) q.2 (q.1 ∘ ord (univ \ s)) ζ ∂P)
    (fun k s => measurable_risk (hmeas (some k)) (ord (univ \ s))) K)

lemma measurable_dhat : Measurable fun ω : (ι → Z) × 𝒱 × Ω => dhatOf fit ord (I ω.2.1) (ω.1, ω.2.2) :=
  measurable_folds hIm (F := fun k s q => svar s fun p => outLoss fit ord (some k) s p q)
    (fun k s => measurable_svar s fun p => measurable_outLoss hmeas ord (some k) s p) K

lemma measurable_shat (hNm : ∀ s, MeasurableSet {v | N v = s}) (hwm : ∀ k, Measurable fun v => w v k) :
    Measurable fun ω : (ι → Z) × 𝒱 × Ω => shatOf fit ord (I ω.2.1) (N ω.2.1) (w ω.2.1) (ω.1, ω.2.2) := by
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  have h : ∀ s : Finset ι × Finset ι, MeasurableSet {v | (I v k, N v) = s} := fun s => by
    have : {v | (I v k, N v) = s} = {v | I v k = s.1} ∩ {v | N v = s.2} := by ext v; simp [Prod.ext_iff]
    rw [this]; exact (hIm k s.1).inter (hNm s.2)
  have x := measurable_design (D := fun v => (I v k, N v)) h
    (F := fun s q => cellRead (s.1 ∩ s.2) fun p => outLoss fit ord (some k) s.1 p q - outLoss fit ord none s.2 p q)
    fun s => measurable_cellRead _ fun p => (measurable_outLoss hmeas ord (some k) s.1 p).sub (measurable_outLoss hmeas ord none s.2 p)
  have y : Measurable fun ω : (ι → Z) × 𝒱 × Ω => w ω.2.1 k := (hwm k).comp (measurable_fst.comp measurable_snd)
  exact y.mul x

end Reads

/-- **A random design.** -/
theorem design_average {Z Ω 𝒱 ι : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] [MeasurableSpace 𝒱] {m K b r : ℕ} [Fintype ι]
    [DecidableEq ι] {P : Measure Z} [IsProbabilityMeasure P] {ρ : Measure 𝒱} [IsProbabilityMeasure ρ] {κ : Kernel 𝒱 Ω} [IsMarkovKernel κ]
    {fit : Option (Fin K) → Ω → (Fin m → Z) → Z → ℝ}
    (hmeas : ∀ t, Measurable fun q : Ω × (Fin m → Z) × Z => fit t q.1 q.2.1 q.2.2) {ord : Finset ι → Fin m → ι}
    {I : 𝒱 → Fin K → Finset ι} {N : 𝒱 → Finset ι} {w : 𝒱 → Fin K → ℝ}
    (hIm : ∀ k s, MeasurableSet {v | I v k = s}) (hNm : ∀ s, MeasurableSet {v | N v = s}) (hwm : ∀ k, Measurable fun v => w v k)
    (hw0 : ∀ v k, 0 ≤ w v k) (h : ∀ v, ∃ R, Design fit ord P (κ v) b r (I v) R)
    (x : ∀ v, Integrable (fun q => dhatOf fit ord (I v) q + shatOf fit ord (I v) (N v) (w v) q) ((Measure.pi fun _ : ι => P).prod (κ v)) ∧
      K * b * ∫ q, devOf fit ord P b (I v) q ^ 2 ∂(Measure.pi fun _ : ι => P).prod (κ v)
        ≤ ∫ q, (dhatOf fit ord (I v) q + shatOf fit ord (I v) (N v) (w v) q) ∂(Measure.pi fun _ : ι => P).prod (κ v)) :
    ∫⁻ ω : (ι → Z) × 𝒱 × Ω, ENNReal.ofReal (K * b * devOf fit ord P b (I ω.2.1) (ω.1, ω.2.2) ^ 2) ∂(Measure.pi fun _ => P).prod (ρ ⊗ₘ κ)
      ≤ ∫⁻ ω : (ι → Z) × 𝒱 × Ω, ENNReal.ofReal (dhatOf fit ord (I ω.2.1) (ω.1, ω.2.2)
        + shatOf fit ord (I ω.2.1) (N ω.2.1) (w ω.2.1) (ω.1, ω.2.2)) ∂(Measure.pi fun _ => P).prod (ρ ⊗ₘ κ) := by
  refine lintegral_design (((measurable_dev hmeas ord hIm).pow_const 2).const_mul _).ennreal_ofReal
    ((measurable_dhat hmeas ord hIm).add (measurable_shat hmeas ord hIm hNm hwm)).ennreal_ofReal fun v => ?_
  obtain ⟨R, hR⟩ := h v
  have K0 : (0 : ℝ) ≤ K * b := by positivity
  have n1 : 0 ≤ᵐ[(Measure.pi fun _ : ι => P).prod (κ v)] fun q => (K : ℝ) * b * devOf fit ord P b (I v) q ^ 2 :=
    Filter.Eventually.of_forall fun q => mul_nonneg K0 (sq_nonneg _)
  have n2 : 0 ≤ᵐ[(Measure.pi fun _ : ι => P).prod (κ v)] fun q => dhatOf fit ord (I v) q + shatOf fit ord (I v) (N v) (w v) q :=
    Filter.Eventually.of_forall fun q => add_nonneg (div_nonneg (Finset.sum_nonneg fun k _ => svar_nonneg _ _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun k _ => mul_nonneg (hw0 v k) (cellRead_nonneg _ _))
  have l1 := ofReal_integral_eq_lintegral_ofReal (hR.dev.1.const_mul ((K : ℝ) * b)) n1
  have l2 := ofReal_integral_eq_lintegral_ofReal (x v).1 n2
  refine l1.symm.le.trans (le_trans (ENNReal.ofReal_le_ofReal ?_) l2.le)
  rw [integral_const_mul]
  exact (x v).2

end Reciprocity
