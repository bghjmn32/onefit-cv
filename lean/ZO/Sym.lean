import ZO.World
/-! # Permutations inside the folds -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

/-- One permutation for every fold. -/
abbrev Shuf (K b : ℕ) := Fin K → Equiv.Perm (Fin b)

/-- Action of the within-fold permutations on the indices of the points. -/
def act {K b : ℕ} (σ : Shuf K b) : Equiv.Perm (Pt K b) where
  toFun i := (i.1, σ i.1 i.2)
  invFun i := (i.1, (σ i.1).symm i.2)
  left_inv i := by simp
  right_inv i := by simp

@[simp] lemma act_fst {K b : ℕ} (σ : Shuf K b) (i : Pt K b) : (act σ i).1 = i.1 := rfl
@[simp] lemma act_mk {K b : ℕ} (σ : Shuf K b) (t : Fin K) (i : Fin b) : act σ (t, i) = (t, σ t i) := rfl

section real
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

lemma trainSet_act (x : Pt K b → Z) (σ : Shuf K b) (k : Fin K) : trainSet (x ∘ act σ) k = trainSet x k := by
  unfold trainSet
  have h : (outFold K b k).val.map (act σ) = (outFold K b k).val := by
    have : (outFold K b k).map (act σ).toEmbedding = outFold K b k := by
      ext i
      simp only [Finset.mem_map_equiv, outFold, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have h2 := congrArg Finset.val this
    simpa using h2
  rw [← Multiset.map_map, h]

lemma lossTable_act (ℓ : Rule Z) (x : Pt K b → Z) (σ : Shuf K b) :
    lossTable ℓ (x ∘ act σ) = lossTable ℓ x ∘ act σ := by
  funext i
  simp only [lossTable, Function.comp, act_fst]
  rw [trainSet_act]

lemma Rbar_act (ℓ : Rule Z) (P : Measure Z) (x : Pt K b → Z) (σ : Shuf K b) : Rbar ℓ P (x ∘ act σ) = Rbar ℓ P x := by
  unfold Rbar foldRisk
  simp_rw [trainSet_act]

lemma sampleLaw_act (P : Measure Z) [IsProbabilityMeasure P] (σ : Shuf K b) :
    MeasurePreserving (fun x : Pt K b → Z => x ∘ act σ) (sampleLaw K b P) (sampleLaw K b P) := by
  have := measurePreserving_piCongrLeft (fun _ : Pt K b => P) (act σ).symm
  unfold sampleLaw
  refine ⟨Measurable.of_eval fun i => measurable_pi_apply _, ?_⟩
  have e : (fun x : Pt K b → Z => x ∘ act σ) = MeasurableEquiv.piCongrLeft (fun _ => Z) (act σ).symm := by
    funext x i
    have := Equiv.piCongrLeft_apply_apply (P := fun _ : Pt K b => Z) (act σ).symm x (act σ i)
    simp only [Equiv.symm_apply_apply] at this
    rw [MeasurableEquiv.coe_piCongrLeft]
    exact this.symm
  rw [e]
  exact this.map_eq

lemma lintegral_act (ℓ : Rule Z) (P : Measure Z) [IsProbabilityMeasure P]
    (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (hR : Measurable (Rbar (K := K) (b := b) ℓ P))
    {F : (Pt K b → ℝ) × ℝ → ℝ≥0∞} (hF : Measurable F) (σ : Shuf K b) :
    ∫⁻ x, F (lossTable ℓ x, Rbar ℓ P x) ∂sampleLaw K b P
      = ∫⁻ x, F (lossTable ℓ x ∘ act σ, Rbar ℓ P x) ∂sampleLaw K b P := by
  have h := (sampleLaw_act (b := b) P σ).lintegral_comp (f := fun x => F (lossTable ℓ x, Rbar ℓ P x))
    (hF.comp (hℓ.prodMk hR))
  rw [← h]
  exact lintegral_congr fun x => by rw [lossTable_act, Rbar_act]

end real

/-- The standard arrangement: the first `N t` points of fold `t` are errors. -/
noncomputable def std {K b : ℕ} (N : Fin K → ℕ) : Pt K b → ℝ := fun i => if (i.2 : ℕ) < N i.1 then 1 else 0

lemma card_std {b n : ℕ} (h : n ≤ b) : (Finset.univ.filter fun i : Fin b => (i : ℕ) < n).card = n := by
  rw [Fin.card_filter_val_lt]; omega

lemma exists_shuf {K b : ℕ} {T : Pt K b → ℝ} (h : ∀ i, T i = 0 ∨ T i = 1) :
    ∃ τ : Shuf K b, T = std (Nct T) ∘ act τ := by
  classical
  have key : ∀ t : Fin K, ∃ e : Equiv.Perm (Fin b), ∀ i, T (t, i) = 1 ↔ ((e i : Fin b) : ℕ) < Nct T t := fun t => by
    have c1 : (Finset.univ.filter fun i : Fin b => T (t, i) = 1).card = Nct T t := by
      unfold Nct; rw [Finset.card_filter]
    have le : Nct T t ≤ b := by
      rw [← c1]; exact (Finset.card_filter_le _ _).trans (by simp)
    have c2 := card_std (b := b) le
    have cc : Fintype.card {i : Fin b // T (t, i) = 1} = Fintype.card {i : Fin b // (i : ℕ) < Nct T t} := by
      rw [Fintype.card_subtype, Fintype.card_subtype, c1, c2]
    let e₀ := Fintype.equivOfCardEq cc
    refine ⟨e₀.extendSubtype, fun i => ?_⟩
    by_cases hi : T (t, i) = 1
    · exact ⟨fun _ => e₀.extendSubtype_mem i hi, fun _ => hi⟩
    · exact ⟨fun h => absurd h hi, fun h => absurd h (e₀.extendSubtype_not_mem i hi)⟩
  choose e he using key
  refine ⟨e, ?_⟩
  funext i
  obtain ⟨t, i⟩ := i
  show T (t, i) = if ((e t i : Fin b) : ℕ) < Nct T t then 1 else 0
  by_cases hi : T (t, i) = 1
  · rw [ite_eq_left ((he t i).1 hi), hi]
  · rw [ite_eq_right fun h => hi ((he t i).2 h)]
    exact (h (t, i)).resolve_right hi

lemma sum_shuf {K b : ℕ} {T : Pt K b → ℝ} (h : ∀ i, T i = 0 ∨ T i = 1) (F : (Pt K b → ℝ) → ℝ≥0∞) :
    ∑ σ : Shuf K b, F (T ∘ act σ) = ∑ σ : Shuf K b, F (std (Nct T) ∘ act σ) := by
  obtain ⟨τ, hτ⟩ := exists_shuf h
  have e : ∀ σ : Shuf K b, T ∘ act σ = std (Nct T) ∘ act (τ * σ) := fun σ => by
    conv_lhs => rw [hτ]
    funext i
    simp only [Function.comp, act, Equiv.coe_fn_mk, Pi.mul_apply, Equiv.Perm.coe_mul]
  simp_rw [e]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl

theorem symm_avg {Z : Type*} [MeasurableSpace Z] {K b : ℕ} (ℓ : Rule Z) (P : Measure Z) [IsProbabilityMeasure P]
    (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (h01 : ∀ x i, lossTable (K := K) (b := b) ℓ x i = 0 ∨ lossTable ℓ x i = 1)
    (hR : Measurable (Rbar (K := K) (b := b) ℓ P)) {F : (Pt K b → ℝ) × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (Fintype.card (Shuf K b) : ℝ≥0∞) * ∫⁻ x, F (lossTable ℓ x, Rbar ℓ P x) ∂sampleLaw K b P
      = ∑ σ : Shuf K b, ∫⁻ x, F (std (Nct (lossTable ℓ x)) ∘ act σ, Rbar ℓ P x) ∂sampleLaw K b P := by
  have mc : ∀ σ : Shuf K b, Measurable fun T : Pt K b → ℝ => T ∘ act σ := fun σ =>
    Measurable.of_eval fun i => measurable_pi_apply _
  have mstd : Measurable fun T : Pt K b → ℝ => (std (Nct T) : Pt K b → ℝ) :=
    (Measurable.of_discrete (f := fun N : Fin K → ℕ => (std N : Pt K b → ℝ))).comp measurable_Nct
  calc (Fintype.card (Shuf K b) : ℝ≥0∞) * ∫⁻ x, F (lossTable ℓ x, Rbar ℓ P x) ∂sampleLaw K b P
      = ∑ σ : Shuf K b, ∫⁻ x, F (lossTable ℓ x ∘ act σ, Rbar ℓ P x) ∂sampleLaw K b P := by
        simp_rw [← lintegral_act ℓ P hℓ hR hF]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∫⁻ x, ∑ σ : Shuf K b, F (lossTable ℓ x ∘ act σ, Rbar ℓ P x) ∂sampleLaw K b P := by
        rw [lintegral_finsetSum]
        exact fun σ _ => hF.comp (((mc σ).comp hℓ).prodMk hR)
    _ = ∫⁻ x, ∑ σ : Shuf K b, F (std (Nct (lossTable ℓ x)) ∘ act σ, Rbar ℓ P x) ∂sampleLaw K b P := by
        refine lintegral_congr fun x => ?_
        exact sum_shuf (h01 x) fun T => F (T, Rbar ℓ P x)
    _ = _ := by
        rw [lintegral_finsetSum]
        exact fun σ _ => hF.comp (((mc σ).comp (mstd.comp hℓ)).prodMk hR)

end PriceOfTable.ZO
