import PriceLean.Sharp
import Reciprocity.Mix
import Reciprocity.Envelope
/-! # Variance estimates that read only the loss table

For symmetric learners in general, an estimate that reads only the loss table and is not too small in the mean has to be widened by the factor
`1 + μ_{K,b}` (`table_mean_floor`), and this factor is always enough (`widened_mean`). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

section Bounded
variable {α : Type*} [MeasurableSpace α] {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε B : ℝ} {f : α → ℝ}

lemma integrable_of_bounds (μ : Measure α) [IsProbabilityMeasure μ] (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)

/-- The means of a function with values in `[0, B]` under two laws that are `ε`-close in total variation differ by at most `B ε`. -/
theorem TVLe.integral_le (h : TVLe P Q ε) (hB : 0 < B) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ B) :
    ∫ x, f x ∂P ≤ ∫ x, f x ∂Q + B * ε := by
  have g0 : ∀ x, 0 ≤ f x / B := fun x => div_nonneg (h0 x) hB.le
  have g1 : ∀ x, f x / B ≤ 1 := fun x => (div_le_one hB).2 (h1 x)
  have mg : Measurable fun x => f x / B := hf.div_const B
  have e : ∀ (μ : Measure α) [IsProbabilityMeasure μ], ENNReal.ofReal (∫ x, f x / B ∂μ) = ∫⁻ x, ENNReal.ofReal (f x / B) ∂μ := fun μ _ =>
    ofReal_integral_eq_lintegral_ofReal (integrable_of_bounds μ mg g0 g1) (Filter.Eventually.of_forall g0)
  have k := h.lintegral_le (f := fun x => ENNReal.ofReal (f x / B)) mg.ennreal_ofReal fun x => by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (g1 x)
  rw [← e P, ← e Q, ← ENNReal.ofReal_add (integral_nonneg g0) h.nonneg,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_nonneg g0) h.nonneg), integral_div, integral_div, div_add' _ _ _ hB.ne',
    div_le_div_iff_of_pos_right hB] at k
  linarith

end Bounded

section Floor
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- The mean of a reader of the loss table is an integral over the law of the table. -/
lemma integral_reader (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (P : Measure Z) [IsProbabilityMeasure P] (ρ : Measure 𝒰)
    [IsProbabilityMeasure ρ] {V : (Pt K b → ℝ) × 𝒰 → ℝ} (hV : Measurable V) :
    ∫ q, V (lossTable ℓ q.1, q.2) ∂(sampleLaw K b P).prod ρ = ∫ y, V y ∂(tableLaw K b ℓ P).prod ρ := by
  have h1 := Measure.map_prod_map (sampleLaw K b P) ρ hℓ measurable_id
  rw [Measure.map_id] at h1
  unfold tableLaw
  rw [h1, integral_map (hℓ.prodMap measurable_id).aemeasurable hV.aestronglyMeasurable]
  rfl

/-- **The mean of a variance estimate that reads only the loss table.** For `K ≥ 2`, `b ≥ 1` and `η, M > 0` there is a learner, symmetric in
its training rows, such that for every `D > 0` there are two populations with within part `D`, the first without omitted covariance, whose
loss tables are `η`-close in total variation, and every estimate with values in `[0, M D]` that is not too small in the mean for the second
population has mean at least `(1 + μ_{K,b} - η) D` for the first. -/
theorem table_mean_floor {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {η M : ℝ} (hη : 0 < η) (hM : 0 < M) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z), Measurable (lossTable (K := K) (b := b) ℓ) ∧ ∀ D : ℝ, 0 < D →
      ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
        Regular K b ℓ P₀ ∧ Regular K b ℓ P₁ ∧ Dn K b ℓ P₀ = D ∧ Dn K b ℓ P₁ = D ∧ Cn K b ℓ P₀ = 0 ∧
        TVLe (tableLaw K b ℓ P₀) (tableLaw K b ℓ P₁) η ∧
        ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ρ : Measure 𝒰), IsProbabilityMeasure ρ →
          ∀ V : (Pt K b → ℝ) × 𝒰 → ℝ, Measurable V → (∀ t, 0 ≤ V t) → (∀ t, V t ≤ M * D) →
            (K : ℝ) * b * ∫ x, (Rhat (lossTable ℓ x) - Rbar ℓ P₁ x) ^ 2 ∂sampleLaw K b P₁
              ≤ ∫ q, V (lossTable ℓ q.1, q.2) ∂(sampleLaw K b P₁).prod ρ →
            (1 + mu K b - η) * D ≤ ∫ q, V (lossTable ℓ q.1, q.2) ∂(sampleLaw K b P₀).prod ρ := by
  have hμ := mu_pos hK hb
  have hε : 0 < min η (η / (2 * M)) := lt_min hη (by positivity)
  obtain ⟨Z, mZ, ℓ, hℓ, H⟩ := price_of_table_only hK hb hε
  refine ⟨Z, mZ, ℓ, hℓ, fun D hD => ?_⟩
  obtain ⟨cs, hcs⟩ : ∃ cs : ℝ, cs = max 0 (mu K b - η / 2) := ⟨_, rfl⟩
  have a3 : 0 ≤ cs := hcs ▸ le_max_left _ _
  have a4 : cs < mu K b := hcs ▸ max_lt hμ (by linarith)
  have a5 : mu K b - η / 2 ≤ cs := hcs ▸ le_max_right _ _
  obtain ⟨P, hP, HP⟩ := H 0 cs D (by norm_num) le_rfl a3 a4 hD
  obtain ⟨h1, h2, -⟩ := HP 0
  have i0 : (0 : ℝ) ∈ Icc 0 cs := ⟨le_rfl, a3⟩
  have i1 : cs ∈ Icc 0 cs := ⟨a3, le_rfl⟩
  have := hP 0 0
  have := hP cs 0
  obtain ⟨r0, d0, c0, -⟩ := h1 0 i0
  obtain ⟨r1, d1, c1, -⟩ := h1 cs i1
  refine ⟨P 0 0, P cs 0, inferInstance, inferInstance, r0, r1, d0, d1, by rw [c0, zero_mul], (h2 0 i0 cs i1).mono (min_le_left _ _),
    fun 𝒰 m𝒰 ρ hρ V hV V0 V1 hval => ?_⟩
  have pT : ∀ c, IsProbabilityMeasure (tableLaw K b ℓ (P c 0)) := fun c =>
    have := hP c 0
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).2 inferInstance
  have := pT 0; have := pT cs
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) hb
    exact_mod_cast this
  have k := ((h2 cs i1 0 i0).prod_right ρ).integral_le (mul_pos hM hD) hV V0 V1
  rw [mse_eq (by omega) hb hℓ r1.loss, d1, c1, mul_div_cancel₀ _ hn.ne', integral_reader hℓ _ ρ hV] at hval
  rw [integral_reader hℓ _ ρ hV]
  have e : M * D * min η (η / (2 * M)) ≤ η / 2 * D := by
    have := mul_le_mul_of_nonneg_left (min_le_right η (η / (2 * M))) (mul_pos hM hD).le
    refine this.trans (le_of_eq ?_)
    field_simp
  nlinarith

end Floor

section Ceiling
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {K b : ℕ}

lemma ordWt_le_mu (hK : 2 ≤ K) (hb : 1 ≤ b) {r : ℕ} (hr : r ≤ (K - 1) * b) :
    Reciprocity.ordWt ((K - 1) * b) ((K - 2) * b) r ≤ mu K b := by
  have e : Reciprocity.ordWt ((K - 1) * b) ((K - 2) * b) r = wt K b r := by
    unfold Reciprocity.ordWt wt
    have hf : (((r - 1).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul,
      ← mul_assoc, mul_comm (r : ℝ), mul_assoc, mul_div_mul_left _ _ hf]
  rw [e]
  rcases Nat.eq_zero_or_pos r with rfl | h0
  · have : wt K b 0 = 0 := by unfold wt; simp
    rw [this]; exact (mu_pos hK hb).le
  · exact (mu_isGreatest hK hb).2 ⟨r, ⟨h0, hr⟩, rfl⟩

/-- **The factor `1 + μ_{K,b}` is enough** for every symmetric learner, with a seed shared by all fits: `D + C ≤ (1 + μ) D`. -/
theorem widened_mean (h : Reciprocity.SqAt T P ν ((K - 1) * b)) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    Reciprocity.ov T P ν ((K - 1) * b) ((K - 1) * b)
        + ((K - 1) * b : ℕ) * Reciprocity.recip T P ν ((K - 1) * b) ((K - 2) * b)
      ≤ (1 + mu K b) * Reciprocity.ov T P ν ((K - 1) * b) ((K - 1) * b) := by
  have hmL : (K - 2) * b + b = (K - 1) * b := m0_add hK b
  have h1 := (le_abs_self _).trans (Reciprocity.abs_recip_le h (c := (K - 2) * b) (by omega))
  have h2 := Reciprocity.envelope_le h (Nat.zero_le _) (m := (K - 2) * b) (by omega) (A := fun _ => mu K b)
    (concaveOn_const _ (convex_Icc 0 1)) fun r hr => ordWt_le_mu hK hb hr
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) ((K - 1) * b))
  linarith

end Ceiling

end PriceOfTable
