import EchoFit.DataMoment
/-! # Probability estimates used in the assembly -/

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit
universe u

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

theorem markov_lt {f : X → ℝ} (hf : CVNet.BM f) (h0 : ∀ x, 0 ≤ f x) {u : ℝ} (hu : 0 < u) :
    μ.real {x | u < f x} ≤ (∫ x, f x ∂μ) / u := by
  rw [le_div_iff₀ hu, mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun x (hx : u < f x) => le_of_lt hx) hu.le)
    (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall h0) hf.integrable u)

omit [IsProbabilityMeasure μ] in
theorem prod_real_fst (S : Set X) : (μ.prod ν).real {s | s.1 ∈ S} = μ.real S := by
  have e : {s : X × Y | s.1 ∈ S} = S ×ˢ Set.univ := by ext; simp
  rw [e, measureReal_prod_prod, probReal_univ, mul_one]

/-- First moment from a second moment at the rate `a`. -/
theorem integral_abs_le_rate {f : X → ℝ} (hf : CVNet.BM f) {c a : ℝ} (ha : 0 < a) (h : ∫ x, f x ^ 2 ∂μ ≤ c * a ^ 2) :
    ∫ x, |f x| ∂μ ≤ (c + 1) / 2 * a := by
  refine (CVNet.integral_abs_le_of_sq hf (one_div_pos.mpr ha)).trans ?_
  have h1 : 1 / a * ∫ x, f x ^ 2 ∂μ ≤ 1 / a * (c * a ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
  have h2 : 1 / a * (c * a ^ 2) = c * a := by field_simp
  have h3 : 1 / (1 / a) = a := by simp
  rw [h3]; linarith

end

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P]
  {A₀ c₀ Cω ℓ : ℝ}

omit [IsProbabilityMeasure P] in
theorem rate_sq (T : A.DeletionTables P A₀ c₀ Cω ℓ) (hK : 2 ≤ K) (hb : 2 ≤ b) :
    0 < ℓ ^ 2 / √((K : ℝ) * b) ∧ (ℓ ^ 2 / √((K : ℝ) * b)) ^ 2 = ℓ ^ 4 / ((K : ℝ) * b) := by
  have hn := CVNet.four_le_size hK hb
  have hn0 : 0 < (K : ℝ) * b := by linarith
  have hs := Real.sqrt_pos.mpr hn0
  have hℓ : 0 < ℓ := by linarith [T.one_le]
  refine ⟨by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt hn0.le]; ring

/-- The within-fold part in mean. -/
theorem integral_abs_Dhat_sub_Dn (T : A.DeletionTables P A₀ c₀ Cω ℓ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hC : 0 ≤ Cω) :
    ∫ x, |A.Dhat x - A.Dn P| ∂CVNet.sampleLaw K b P ≤ (cD K A₀ Cω + 1) / 2 * (ℓ ^ 2 / √((K : ℝ) * b)) := by
  obtain ⟨ha, ha2⟩ := rate_sq T hK hb
  refine integral_abs_le_rate ((A.bm_Dhat T.bdd).sub (CVNet.BM.const _)) ha ?_
  rw [ha2, ← mul_div_assoc]; exact integral_Dhat_sub_Dn_sq T hK hb hC

/-- The two-sided form of one pair in mean. -/
theorem integral_abs_Qkeep_sub_Cn (T : A.DeletionTables P A₀ c₀ Cω ℓ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hC : 0 ≤ Cω)
    (k q : Fin K) :
    ∫ x, |CVNet.Qform (CVNet.center ((keep A k q).delTable x)) - (keep A k q).Cn P| ∂CVNet.sampleLaw K b P
      ≤ (cQ K A₀ Cω + 1) / 2 * (ℓ ^ 2 / √((K : ℝ) * b)) := by
  obtain ⟨ha, ha2⟩ := rate_sq T hK hb
  have T' := keepTables T (T.A₀_nonneg hK hb) k q
  refine integral_abs_le_rate (((keep A k q).bm_Qcenter T'.bdd).sub (CVNet.BM.const _)) ha ?_
  rw [ha2, ← mul_div_assoc]; exact integral_Qkeep_sub_Cn_sq T hK hb hC k q

/-- `D̂` falls below `c₀ / (2K)` with small probability. -/
theorem prob_small_Dhat (T : A.DeletionTables P A₀ c₀ Cω ℓ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hC : 0 ≤ Cω) (hc : 0 < c₀) :
    (CVNet.sampleLaw K b P).real {x | A.Dhat x < c₀ / (2 * K)}
      ≤ 4 * (K : ℝ) ^ 2 * cD K A₀ Cω / c₀ ^ 2 * (ℓ ^ 4 / ((K : ℝ) * b)) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h1 := (CVNet.s2_decomp hK (by omega) P A T.bdd).2
  have h2 := T.nondeg
  have h3 : c₀ / K ≤ A.Dn P := by rw [div_le_iff₀ hK0]; linarith
  have h4 : c₀ / (2 * K) = c₀ / K / 2 := by field_simp
  have h5 : 0 < c₀ / K := by positivity
  have b1 : CVNet.BM fun x => (A.Dhat x - A.Dn P) ^ 2 := ((A.bm_Dhat T.bdd).sub (CVNet.BM.const _)).pow 2
  have h6 := markov_lt (μ := CVNet.sampleLaw K b P) b1 (fun x => sq_nonneg _) (u := (c₀ / (2 * K)) ^ 2) (by positivity)
  have hsub : {x : CVNet.Pt K b → Z | A.Dhat x < c₀ / (2 * K)} ⊆ {x | (c₀ / (2 * K)) ^ 2 < (A.Dhat x - A.Dn P) ^ 2} := by
    intro x hx
    have hx' : A.Dhat x < c₀ / (2 * K) := hx
    show (c₀ / (2 * K)) ^ 2 < (A.Dhat x - A.Dn P) ^ 2
    rw [h4] at hx' ⊢
    nlinarith
  refine (measureReal_mono hsub).trans (h6.trans ?_)
  refine (div_le_div_of_nonneg_right (integral_Dhat_sub_Dn_sq T hK hb hC) (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

end

end EchoFit
