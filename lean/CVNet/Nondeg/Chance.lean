import CVNet.Nondeg.LabelNoise
/-! # Better than chance implies non-degeneracy -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
namespace CVArray
variable {X : Type*} [MeasurableSpace X] {P : Measure (X × Bool)} [IsProbabilityMeasure P] {K b : ℕ}
  (A : CVArray (X × Bool) K b)

omit [IsProbabilityMeasure P] in
theorem nd_s2_nonneg {Z : Type*} [MeasurableSpace Z] (A : CVArray Z K b) (P : Measure Z) : 0 ≤ A.s2 P := by
  unfold CVArray.s2
  exact mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)

theorem nd_bm_labGap {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (k : Fin K) : BM (A.labGap P k) :=
  ((A.nd_bm_meanLoss P hM k).comp (measurable_id.prodMk measurable_const)).sub
    ((A.nd_bm_meanLoss P hM k).comp (measurable_id.prodMk measurable_const))

theorem nd_meanLoss_add_ge {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) {r₀ : ℝ}
    (hr : ∀ x k ξ, 2 * r₀ ≤ A.φ x k ∅ (ξ, true) + A.φ x k ∅ (ξ, false)) (k : Fin K) (ξ : X) :
    2 * r₀ ≤ A.meanLoss P k (ξ, true) + A.meanLoss P k (ξ, false) := by
  have hb : ∀ ζ : X × Bool, BM fun x : Pt K b → X × Bool => A.φ x k ∅ ζ := fun ζ =>
    ⟨(A.meas k ∅).comp (measurable_id.prodMk measurable_const), M, fun x => hM x k ∅ ζ⟩
  unfold meanLoss
  rw [← integral_add (hb _).integrable (hb _).integrable]
  have h := integral_mono (μ := sampleLaw K b P) (BM.const (2 * r₀)).integrable
    ((hb (ξ, true)).add (hb (ξ, false))).integrable fun x => hr x k ξ
  simpa using h

theorem nd_chance_sub_le {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) {r₀ κ₀ : ℝ} (hκ : 0 < κ₀)
    (hr : ∀ x k ξ, 2 * r₀ ≤ A.φ x k ∅ (ξ, true) + A.φ x k ∅ (ξ, false)) (k : Fin K) :
    r₀ - ∫ ζ, A.meanLoss P k ζ ∂P ≤ (∫ z, A.labGap P k z.1 ^ 2 ∂P) / (8 * κ₀) + κ₀ / 2 := by
  have bg : BM fun z : X × Bool => A.labGap P k z.1 ^ 2 := ((A.nd_bm_labGap hM k).comp measurable_fst).pow 2
  have bm := A.nd_bm_meanLoss P hM k
  have hpt : ∀ z : X × Bool, r₀ - A.meanLoss P k z ≤ A.labGap P k z.1 ^ 2 / (8 * κ₀) + κ₀ / 2 := by
    rintro ⟨ξ, y⟩
    have hs := A.nd_meanLoss_add_ge (P := P) hM hr k ξ
    have h8 : 0 < 8 * κ₀ := by linarith
    have e1 : A.labGap P k ξ ^ 2 / (8 * κ₀) + κ₀ / 2 + A.labGap P k ξ / 2
        = (A.labGap P k ξ + 2 * κ₀) ^ 2 / (8 * κ₀) := by field_simp; ring
    have e2 : A.labGap P k ξ ^ 2 / (8 * κ₀) + κ₀ / 2 - A.labGap P k ξ / 2
        = (A.labGap P k ξ - 2 * κ₀) ^ 2 / (8 * κ₀) := by field_simp; ring
    have p1 : 0 ≤ (A.labGap P k ξ + 2 * κ₀) ^ 2 / (8 * κ₀) := by positivity
    have p2 : 0 ≤ (A.labGap P k ξ - 2 * κ₀) ^ 2 / (8 * κ₀) := by positivity
    have hg : A.labGap P k ξ = A.meanLoss P k (ξ, true) - A.meanLoss P k (ξ, false) := rfl
    show r₀ - A.meanLoss P k (ξ, y) ≤ A.labGap P k ξ ^ 2 / (8 * κ₀) + κ₀ / 2
    cases y
    · linarith
    · linarith
  have h := integral_mono (μ := P) ((BM.const r₀).sub bm).integrable
    ((bg.div_const (8 * κ₀)).add (BM.const (κ₀ / 2))).integrable hpt
  rw [integral_sub (BM.const r₀).integrable bm.integrable,
    integral_add (bg.div_const (8 * κ₀)).integrable (BM.const _).integrable, integral_div] at h
  simpa using h

theorem s2_ge_of_beats_chance {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hK : K ≠ 0) (hb : b ≠ 0)
    {π : X → ℝ} (h : LabelProb π P) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : ∀ᵐ z ∂P, γ ≤ π z.1 * (1 - π z.1)) {r₀ κ₀ : ℝ}
    (hr : ∀ x k ξ, 2 * r₀ ≤ A.φ x k ∅ (ξ, true) + A.φ x k ∅ (ξ, false)) (hκ : 0 ≤ κ₀)
    (hbeat : ∫ x, A.Rhat x ∂sampleLaw K b P ≤ r₀ - κ₀) : 4 * γ * κ₀ ^ 2 ≤ A.s2 P := by
  rcases hκ.eq_or_lt with rfl | hκ
  · simpa using A.nd_s2_nonneg P
  have hKr : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  refine le_trans ?_ (A.s2_ge_label hM hK hb h)
  rw [le_div_iff₀ hKr]
  have hπ : BM π := ⟨h.meas, 1, fun x => abs_le.mpr ⟨by linarith [h.nonneg x], h.le_one x⟩⟩
  have bg : ∀ k, BM fun z : X × Bool => A.labGap P k z.1 ^ 2 := fun k =>
    ((A.nd_bm_labGap hM k).comp measurable_fst).pow 2
  have bn : BM fun z : X × Bool => π z.1 * (1 - π z.1) :=
    (hπ.comp measurable_fst).mul ((BM.const 1).sub (hπ.comp measurable_fst))
  have h1 : ∀ k, γ * ∫ z, A.labGap P k z.1 ^ 2 ∂P ≤ ∫ z, π z.1 * (1 - π z.1) * A.labGap P k z.1 ^ 2 ∂P := by
    intro k
    rw [← integral_const_mul]
    refine integral_mono_ae ((bg k).const_mul γ).integrable (bn.mul (bg k)).integrable ?_
    filter_upwards [hγ] with z hz
    exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
  have h2 : 4 * κ₀ ^ 2 * K ≤ ∑ k, ∫ z, A.labGap P k z.1 ^ 2 ∂P := by
    rw [A.nd_integral_Rhat P hM hb, div_le_iff₀ hKr] at hbeat
    have h3 := Finset.sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin K))) => A.nd_chance_sub_le (P := P) hM hκ hr k
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div] at h3
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    have h4 : (K : ℝ) * κ₀ / 2 ≤ (∑ k, ∫ z, A.labGap P k z.1 ^ 2 ∂P) / (8 * κ₀) := by linarith
    rw [le_div_iff₀ (by linarith)] at h4
    nlinarith
  calc 4 * γ * κ₀ ^ 2 * K = γ * (4 * κ₀ ^ 2 * K) := by ring
    _ ≤ γ * ∑ k, ∫ z, A.labGap P k z.1 ^ 2 ∂P := mul_le_mul_of_nonneg_left h2 hγ0
    _ = ∑ k, γ * ∫ z, A.labGap P k z.1 ^ 2 ∂P := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun k _ => h1 k

end CVArray
end CVNet
