import Stein.Remainder

/-! # Conditional form of the normal approximation -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace Chatterjee
variable {n : ℕ} {E : Type*} [MeasurableSpace E]
variable {μ : I n → Measure E} [∀ i, IsProbabilityMeasure (μ i)]
variable {f g : (I n → E) → ℝ}

lemma T_lp (hf : MemLp f 4 (Measure.pi μ)) : MemLp (T f) 2 (P μ) := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4:ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
      ← div_eq_mul_inv, ENNReal.add_halves]⟩
  apply MemLp.const_mul
  apply memLp_finsetSum
  intro σ _
  apply memLp_finsetSum
  intro i _
  exact (D_lp hf ∅ (σ i)).mul (D_lp hf (past σ i) (σ i))

lemma deviation {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X Y : Ω → ℝ} (hx : MemLp X 2 ν) (hx1 : (∫ x, X x ∂ν) = 1)
    (hy : AEStronglyMeasurable Y ν) {L : ℝ} (hL : 0 ≤ L) (hb : ∀ x, |Y x| ≤ L) :
    |(∫ x, Y x ∂ν) - ∫ x, Y x * X x ∂ν| ≤ L * Real.sqrt (variance X ν) := by
  have hh : MemLp (fun x => |1 - X x|) 2 ν := ((memLp_const (1:ℝ)).sub hx).abs
  have hs : (∫ x, |1 - X x| ∂ν) ≤ Real.sqrt (variance X ν) := by
    apply Real.le_sqrt_of_sq_le
    have hv := variance_nonneg (fun x => |1 - X x|) ν
    rw [variance_eq_sub hh] at hv
    rw [variance_eq_integral hx.aemeasurable, hx1]
    simp only [Pi.pow_apply, sq_abs, sub_sq_comm (1:ℝ)] at hv
    exact sub_nonneg.mp hv
  have hby : ∀ᵐ x ∂ν, ‖Y x‖ ≤ L :=
    Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x)
  have hyi : Integrable Y ν := (MemLp.of_bound (p := 1) hy L hby).integrable le_rfl
  have hi := (hx.integrable (by norm_num)).bdd_mul hy hby
  rw [← integral_sub hyi hi]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hyi.sub hi).abs
    ((hh.integrable (by norm_num)).const_mul L) ?_).trans ?_)
  · intro x
    change |Y x - Y x * X x| ≤ L * |1 - X x|
    rw [← mul_one_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hs hL

def projected (μ : I n → Measure E) (f : (I n → E) → ℝ) :=
  (P μ)[T f | MeasurableSpace.comap (W f) inferInstance]

lemma conditional_term_projected (hf : MemLp f 2 (Measure.pi μ))
    (hp : MemLp (projected μ f) 2 (P μ)) (hfm : Measurable f)
    (h0 : (∫ x, f x ∂Measure.pi μ) = 0) (h1 : variance f (Measure.pi μ) = 1)
    {ψ : ℝ → ℝ} (hd : Measurable ψ) {L : ℝ} (hL : 0 ≤ L) (hl : ∀ x, |ψ x| ≤ L) :
    |(∫ x, ψ (f x) ∂Measure.pi μ) - ∫ z, ψ (W f z) * T f z ∂P μ| ≤
      L * Real.sqrt (variance (projected μ f) (P μ)) := by
  have hW : Measurable (W f) := hfm.comp (mix_pres μ ∅).measurable
  have hm : MeasurableSpace.comap (W f) inferInstance ≤ (inferInstance : MeasurableSpace (Pair n E)) := hW.comap_le
  have hY : StronglyMeasurable[MeasurableSpace.comap (W f) inferInstance] (fun z => ψ (W f z)) :=
    (hd.comp (show Measurable[MeasurableSpace.comap (W f) inferInstance] (W f) from measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hh : AEStronglyMeasurable (ψ ∘ W f) (P μ) := (hd.comp hW).aestronglyMeasurable
  have hi : Integrable (T f) (P μ) := B_int hf hf
  have hb : ∀ᵐ z ∂P μ, ‖(ψ ∘ W f) z‖ ≤ L :=
    Filter.Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hl _)
  have hEq : (∫ z, ψ (W f z) * T f z ∂P μ) =
      ∫ z, ψ (W f z) * projected μ f z ∂P μ :=
    (integral_condExp (f := (ψ ∘ W f) * T f) (μ := P μ) hm).symm.trans
      (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hY (hi.bdd_mul hh hb) hi))
  have hm0 : (∫ x, ψ (f x) ∂Measure.pi μ) = ∫ z, ψ (W f z) ∂P μ := by
    conv_lhs => rw [← (mix_pres μ ∅).map_eq]
    exact integral_map (mix_pres μ ∅).measurable.aemeasurable
      (hd.comp hfm).aestronglyMeasurable
  rw [hm0, hEq]
  exact deviation (X := projected μ f) hp
    ((integral_condExp hm).trans (T_mean hf h0 h1))
    hh hL (fun z => hl _)

lemma conditional_term (hf : MemLp f 4 (Measure.pi μ)) (hfm : Measurable f)
    (h0 : (∫ x, f x ∂Measure.pi μ) = 0) (h1 : variance f (Measure.pi μ) = 1)
    {ψ : ℝ → ℝ} (hd : Measurable ψ) {L : ℝ} (hL : 0 ≤ L) (hl : ∀ x, |ψ x| ≤ L) :
    |(∫ x, ψ (f x) ∂Measure.pi μ) - ∫ z, ψ (W f z) * T f z ∂P μ| ≤
      L * Real.sqrt (variance (projected μ f) (P μ)) := by
  exact conditional_term_projected (hf.mono_exponent (by norm_num))
    ((T_lp hf).condExp (by norm_num)) hfm h0 h1 hd hL hl

end Chatterjee
