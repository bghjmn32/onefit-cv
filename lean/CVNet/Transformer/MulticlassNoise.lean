import CVNet.Nondeg.Chance
import CVNet.Transformer.Multiclass
/-! # Multiclass classification: better than chance and noisy labels -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

/-- `π ξ a` is a version of the conditional probability of class `a` given `ξ`. -/
structure ClassProb {X : Type*} [MeasurableSpace X] {C : ℕ} (π : X → Fin C → ℝ) (P : Measure (X × Fin C)) : Prop where
  meas : ∀ a, Measurable fun x => π x a
  nonneg : ∀ x a, 0 ≤ π x a
  le_one : ∀ x a, π x a ≤ 1
  cond : ∀ (a : Fin C) (h : X → ℝ), BM h → ∫ z, h z.1 * (if z.2 = a then 1 else 0) ∂P = ∫ z, h z.1 * π z.1 a ∂P

/-- Label noise: given the input, the conditional probability of every class is almost everywhere
at least `γ`. -/
def NoisyClass {X : Type*} [MeasurableSpace X] {C : ℕ} (γ : ℝ) (P : Measure (X × Fin C)) : Prop :=
  ∃ π : X → Fin C → ℝ, ClassProb π P ∧ ∀ᵐ z ∂P, ∀ a, γ ≤ π z.1 a

section
variable {X : Type*} [MeasurableSpace X] {C : ℕ} {P : Measure (X × Fin C)}

theorem tok_nonempty_class [IsProbabilityMeasure P] : Nonempty (Fin C) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : (Set.univ : Set (X × Fin C)) = ∅ := by ext z; exact (h.false z.2).elim
  have h2 : P Set.univ = 0 := by rw [h1, measure_empty]
  rw [measure_univ] at h2
  exact one_ne_zero h2

theorem tok_bm_ind (a : Fin C) : BM fun z : X × Fin C => if z.2 = a then (1 : ℝ) else 0 :=
  ⟨(measurable_of_countable fun y : Fin C => if y = a then (1 : ℝ) else 0).comp measurable_snd, 1, fun z => by
    show |(if z.2 = a then (1 : ℝ) else 0)| ≤ 1
    split_ifs <;> simp⟩

theorem exists_classProb (P : Measure (X × Fin C)) [IsProbabilityMeasure P] : ∃ π : X → Fin C → ℝ, ClassProb π P := by
  have hne : Nonempty (Fin C) := tok_nonempty_class (P := P)
  have hπm : ∀ a, Measurable fun x => (P.condKernel x).real {a} := fun a =>
    (Kernel.measurable_coe _ (measurableSet_singleton a)).ennreal_toReal
  refine ⟨fun x a => (P.condKernel x).real {a}, hπm, fun _ _ => measureReal_nonneg, fun _ _ => measureReal_le_one, fun a h hh => ?_⟩
  have b1 : BM fun z : X × Fin C => h z.1 * (if z.2 = a then (1 : ℝ) else 0) := (hh.comp measurable_fst).mul (tok_bm_ind a)
  have b2 : BM fun z : X × Fin C => h z.1 * (P.condKernel z.1).real {a} :=
    (hh.comp measurable_fst).mul ⟨(hπm a).comp measurable_fst, 1, fun z => by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one⟩
  rw [← Measure.integral_condKernel b1.integrable, ← Measure.integral_condKernel b2.integrable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show ∫ y, h x * (if y = a then (1 : ℝ) else 0) ∂P.condKernel x = ∫ _y, h x * (P.condKernel x).real {a} ∂P.condKernel x
  rw [integral_const_mul, integral_const]
  have h3 : (fun y : Fin C => if y = a then (1 : ℝ) else 0) = Set.indicator {a} (fun _ => (1 : ℝ)) := by
    funext y; by_cases hy : y = a <;> simp [hy]
  rw [h3, integral_indicator (measurableSet_singleton a), setIntegral_const, probReal_univ, smul_eq_mul, mul_one, one_smul]

variable [IsProbabilityMeasure P] {π : X → Fin C → ℝ}

theorem ClassProb.integral_eq (h : ClassProb π P) {G : X × Fin C → ℝ} (hG : BM G) :
    ∫ z, G z ∂P = ∫ z, ∑ a, π z.1 a * G (z.1, a) ∂P := by
  have hGa : ∀ a, BM fun x : X => G (x, a) := fun a => hG.comp (measurable_id.prodMk measurable_const)
  have hπ : ∀ a, BM fun x => π x a := fun a => ⟨h.meas a, 1, fun x => abs_le.mpr ⟨by linarith [h.nonneg x a], h.le_one x a⟩⟩
  have h1 : ∀ z : X × Fin C, G z = ∑ a, G (z.1, a) * (if z.2 = a then (1 : ℝ) else 0) := fun z => by
    rw [Finset.sum_eq_single z.2]
    · simp
    · intro a _ ha
      rw [ite_eq_right (Ne.symm ha), mul_zero]
    · intro h
      exact absurd (mem_univ _) h
  have h2 : ∫ z, G z ∂P = ∫ z, ∑ a, G (z.1, a) * (if z.2 = a then (1 : ℝ) else 0) ∂P := integral_congr_ae (ae_of_all _ h1)
  have i1 : ∀ a ∈ (univ : Finset (Fin C)), Integrable (fun z : X × Fin C => G (z.1, a) * (if z.2 = a then (1 : ℝ) else 0)) P := fun a _ =>
    (((hGa a).comp measurable_fst).mul (tok_bm_ind a)).integrable
  have i2 : ∀ a ∈ (univ : Finset (Fin C)), Integrable (fun z : X × Fin C => π z.1 a * G (z.1, a)) P := fun a _ =>
    (((hπ a).comp measurable_fst).mul ((hGa a).comp measurable_fst)).integrable
  rw [h2, integral_finsetSum _ i1, integral_finsetSum _ i2]
  refine sum_congr rfl fun a _ => ?_
  rw [h.cond a _ (hGa a)]
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

theorem tok_sum_sq_center {C : ℕ} (hC : 0 < C) (m : Fin C → ℝ) (c : ℝ) :
    ∑ a, (m a - (∑ i, m i) / C) ^ 2 ≤ ∑ a, (m a - c) ^ 2 := by
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  set M := (∑ i, m i) / C with hM
  have hS : ∑ i, m i = C * M := by rw [hM]; field_simp
  have h1 : ∑ a, (m a - c) ^ 2 = ∑ a, (m a - M) ^ 2 + C * (M - c) ^ 2 := by
    have h2 : ∀ a, (m a - c) ^ 2 = (m a - M) ^ 2 + (2 * (M - c) * m a + ((M - c) ^ 2 - 2 * (M - c) * M)) := fun a => by ring
    simp only [h2]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hS, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h1]
  have : 0 ≤ (C : ℝ) * (M - c) ^ 2 := by positivity
  linarith

namespace CVArray
variable {K b : ℕ} (A : CVArray (X × Fin C) K b)

/-- Spread of the mean loss of fold `k` over the classes. -/
noncomputable def classGap (P : Measure (X × Fin C)) (k : Fin K) (ξ : X) : ℝ :=
  ∑ a, (A.meanLoss P k (ξ, a) - (∑ i, A.meanLoss P k (ξ, i)) / C) ^ 2

theorem s2_ge_of_beats_chance_class {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hK : K ≠ 0) (hb : b ≠ 0)
    (h : ClassProb π P) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : ∀ᵐ z ∂P, ∀ a, γ ≤ π z.1 a) {r₀ κ₀ : ℝ}
    (hr : ∀ x k ξ, C * r₀ ≤ ∑ a, A.φ x k ∅ (ξ, a)) (hκ : 0 ≤ κ₀) (hbeat : ∫ x, A.Rhat x ∂sampleLaw K b P ≤ r₀ - κ₀) :
    γ * κ₀ ^ 2 ≤ A.s2 P := by
  rcases hκ.eq_or_lt with rfl | hκ
  · have h0 : 0 ≤ A.s2 P := by
      unfold CVArray.s2
      exact mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
    simpa using h0
  have hne : Nonempty (Fin C) := tok_nonempty_class (P := P)
  have hC : 0 < C := Fin.pos_iff_nonempty.mpr hne
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hKr : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hπ : ∀ a, BM fun x => π x a := fun a => ⟨h.meas a, 1, fun x => abs_le.mpr ⟨by linarith [h.nonneg x a], h.le_one x a⟩⟩
  have bm : ∀ k, BM (A.meanLoss P k) := fun k => A.nd_bm_meanLoss P hM k
  have bma : ∀ k a, BM fun ξ : X => A.meanLoss P k (ξ, a) := fun k a => (bm k).comp (measurable_id.prodMk measurable_const)
  have bS : ∀ k, BM (A.classGap P k) := fun k => BM.sum _ fun a _ => ((bma k a).sub ((BM.sum _ fun i _ => bma k i).div_const _)).pow 2
  have hmean : ∀ k ξ, r₀ ≤ (∑ i, A.meanLoss P k (ξ, i)) / C := fun k ξ => by
    rw [le_div_iff₀ hCr, mul_comm]
    have hx : ∀ a, BM fun x : Pt K b → X × Fin C => A.φ x k ∅ (ξ, a) := fun a => A.nd_bm_phi_left hM k ∅ (ξ, a)
    unfold meanLoss
    rw [← integral_finsetSum _ fun a _ => (hx a).integrable]
    have h1 := integral_mono (μ := sampleLaw K b P) (BM.const (C * r₀)).integrable (BM.sum _ fun a _ => hx a).integrable fun x => hr x k ξ
    simpa using h1
  have h1 : ∀ k, γ * ∫ z, A.classGap P k z.1 ∂P ≤ A.varMean P k := by
    intro k
    unfold varMean
    set c := ∫ u, A.meanLoss P k u ∂P with hc
    have bG : BM fun ζ : X × Fin C => (A.meanLoss P k ζ - c) ^ 2 := ((bm k).sub (BM.const c)).pow 2
    rw [h.integral_eq bG, ← integral_const_mul]
    refine integral_mono_ae (((bS k).comp measurable_fst).const_mul γ).integrable
      (BM.sum _ fun a _ => ((hπ a).comp measurable_fst).mul (((bma k a).comp measurable_fst).sub (BM.const c) |>.pow 2)).integrable ?_
    filter_upwards [hγ] with z hz
    show γ * A.classGap P k z.1 ≤ ∑ a, π z.1 a * (A.meanLoss P k (z.1, a) - c) ^ 2
    refine (mul_le_mul_of_nonneg_left (tok_sum_sq_center hC (fun a => A.meanLoss P k (z.1, a)) c) hγ0).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hz a) (sq_nonneg _)
  have h2 : ∀ k (z : X × Fin C), r₀ - A.meanLoss P k z ≤ A.classGap P k z.1 / (2 * κ₀) + κ₀ / 2 := by
    rintro k ⟨ξ, y⟩
    set m := (∑ i, A.meanLoss P k (ξ, i)) / C with hm
    have e1 : (A.meanLoss P k (ξ, y) - m) ^ 2 ≤ A.classGap P k ξ :=
      single_le_sum (f := fun a => (A.meanLoss P k (ξ, a) - m) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ y)
    have e2 : r₀ ≤ m := hmean k ξ
    show r₀ - A.meanLoss P k (ξ, y) ≤ A.classGap P k ξ / (2 * κ₀) + κ₀ / 2
    have e3 : A.classGap P k ξ / (2 * κ₀) + κ₀ / 2 = (A.classGap P k ξ + κ₀ ^ 2) / (2 * κ₀) := by field_simp
    rw [e3, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (A.meanLoss P k (ξ, y) - m + κ₀)]
  have h3 : ∀ k, r₀ - ∫ ζ, A.meanLoss P k ζ ∂P ≤ (∫ z, A.classGap P k z.1 ∂P) / (2 * κ₀) + κ₀ / 2 := fun k => by
    have h4 := integral_mono (μ := P) ((BM.const r₀).sub (bm k)).integrable
      ((((bS k).comp measurable_fst).div_const (2 * κ₀)).add (BM.const (κ₀ / 2))).integrable (h2 k)
    rw [integral_sub (BM.const r₀).integrable (bm k).integrable,
      integral_add (((bS k).comp measurable_fst).div_const (2 * κ₀)).integrable (BM.const _).integrable, integral_div] at h4
    simpa using h4
  have h5 : κ₀ ^ 2 * K ≤ ∑ k, ∫ z, A.classGap P k z.1 ∂P := by
    rw [A.nd_integral_Rhat P hM hb, div_le_iff₀ hKr] at hbeat
    have h6 := Finset.sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin K))) => h3 k
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div] at h6
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    have h7 : (K : ℝ) * κ₀ / 2 ≤ (∑ k, ∫ z, A.classGap P k z.1 ∂P) / (2 * κ₀) := by linarith
    rw [le_div_iff₀ (by linarith)] at h7
    nlinarith
  refine le_trans ?_ (A.s2_ge_varMean P hM hK hb)
  rw [le_div_iff₀ hKr]
  calc γ * κ₀ ^ 2 * K = γ * (κ₀ ^ 2 * K) := by ring
    _ ≤ γ * ∑ k, ∫ z, A.classGap P k z.1 ∂P := mul_le_mul_of_nonneg_left h5 hγ0
    _ = ∑ k, γ * ∫ z, A.classGap P k z.1 ∂P := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun k _ => h1 k

end CVArray
end

theorem brierC_chance {C : ℕ} (hC : 0 < C) (f : Fin C → ℝ) : (C : ℝ) * (1 - 1 / C) ≤ ∑ y, brierC y f := by
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  have h1 : ∑ a, smax univ f a = 1 := tok_sum_smax ⟨⟨0, hC⟩, mem_univ _⟩ f
  set S := ∑ a, smax univ f a ^ 2 with hS
  have h2 : ∀ y, brierC y f = S + (1 - 2 * smax univ f y) := fun y => by
    unfold brierC
    have h3 : ∀ a, (smax univ f a - if a = y then 1 else 0) ^ 2 = smax univ f a ^ 2 + (if a = y then 1 - 2 * smax univ f a else 0) := fun a => by
      split_ifs <;> ring
    simp only [h3]
    rw [sum_add_distrib, sum_ite_eq' univ y, ite_eq_left (mem_univ y)]
  have h4 : (1 : ℝ) ≤ C * S := by
    have h5 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin C))) (f := fun a => smax univ f a)
    rw [h1, card_univ, Fintype.card_fin] at h5
    linarith
  simp only [h2]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  have h6 : (C : ℝ) * (1 - 1 / C) = C - 1 := by field_simp
  rw [h6]
  linarith

end CVNet
