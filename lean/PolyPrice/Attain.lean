import PolyPrice.ReadSide
/-! # Reading only the loss table: an interval that attains the factor on the hard pair -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PolyPrice
open PriceOfTable CVNet
universe u v

/-- Average of the loss table. -/
noncomputable def meanT {K b : ℕ} (e : Pt K b → ℝ) : ℝ := (∑ p, e p) / ((K : ℝ) * b)

lemma measurable_meanT {K b : ℕ} : Measurable (meanT : (Pt K b → ℝ) → ℝ) := by unfold meanT; fun_prop

section
variable {κ : Const} (I : Inst.{u} κ) {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]

/-- Endpoints of the interval with fixed half-width `c`. -/
noncomputable def fixLo {K b : ℕ} (𝒰 : Type v) (c : ℝ) (r : (Pt K b → ℝ) × 𝒰) : ℝ := meanT r.1 - c
noncomputable def fixHi {K b : ℕ} (𝒰 : Type v) (c : ℝ) (r : (Pt K b → ℝ) × 𝒰) : ℝ := meanT r.1 + c

lemma measurable_fixLo {K b : ℕ} (c : ℝ) : Measurable (fixLo 𝒰 c : (Pt K b → ℝ) × 𝒰 → ℝ) :=
  (measurable_meanT.comp measurable_fst).sub_const c
lemma measurable_fixHi {K b : ℕ} (c : ℝ) : Measurable (fixHi 𝒰 c : (Pt K b → ℝ) × 𝒰 → ℝ) :=
  (measurable_meanT.comp measurable_fst).add_const c

lemma measurable_RhatI : Measurable I.cv.Rhat := by
  unfold CVArray.Rhat
  exact (Finset.measurable_fun_sum _ fun p _ => I.cv.measurable_loss p ∅).div_const _
lemma measurable_RbarI : Measurable (I.cv.Rbar I.P) := by
  unfold CVArray.Rbar
  exact (Finset.measurable_fun_sum _ fun k _ => I.cv.measurable_risk I.P k ∅).div_const _

lemma tableCover_fix (c : ℝ) :
    tableCover I ν (fixLo 𝒰 c) (fixHi 𝒰 c) = I.law.real {x | |I.cv.Rhat x - I.cv.Rbar I.P x| ≤ c} := by
  have mS : MeasurableSet {x | |I.cv.Rhat x - I.cv.Rbar I.P x| ≤ c} :=
    measurableSet_le ((measurable_RhatI I).sub (measurable_RbarI I)).abs measurable_const
  have h := (measurePreserving_fst (μ := I.law) (ν := ν)).measureReal_preimage mS.nullMeasurableSet
  rw [← h]
  unfold tableCover
  congr 1
  ext q
  show (I.cv.Rhat q.1 - c ≤ I.cv.Rbar I.P q.1 ∧ I.cv.Rbar I.P q.1 ≤ I.cv.Rhat q.1 + c) ↔ |I.cv.Rhat q.1 - I.cv.Rbar I.P q.1| ≤ c
  rw [abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma tableWidth_fix (c : ℝ) : tableWidth I ν (fixLo 𝒰 c) (fixHi 𝒰 c) = ENNReal.ofReal (2 * c) := by
  unfold tableWidth fixLo fixHi
  have h : ∀ q : (Pt κ.K I.b → I.Z) × 𝒰, ENNReal.ofReal (meanT (tbl I q.1) + c - (meanT (tbl I q.1) - c)) = ENNReal.ofReal (2 * c) :=
    fun q => by congr 1; ring
  simp only [h, lintegral_const, measure_univ, mul_one]

theorem cheb_cover {α : ℝ} (hα : 0 < α) (hs : 0 < I.cv.s2 I.P) :
    1 - α ≤ tableCover I ν (fixLo 𝒰 √(I.cv.s2 I.P / (α * I.n))) (fixHi 𝒰 √(I.cv.s2 I.P / (α * I.n))) := by
  rw [tableCover_fix]
  have hn := I.n_pos
  obtain ⟨s, hsd⟩ : ∃ s, s = I.cv.s2 I.P := ⟨_, rfl⟩
  rw [← hsd] at hs ⊢
  have mS : MeasurableSet {x | |I.cv.Rhat x - I.cv.Rbar I.P x| ≤ √(s / (α * I.n))} :=
    measurableSet_le ((measurable_RhatI I).sub (measurable_RbarI I)).abs measurable_const
  have hd : s = I.n * ∫ x, (I.cv.Rhat x - I.cv.Rbar I.P x) ^ 2 ∂I.law := hsd
  have hi : Integrable (fun x => (I.cv.Rhat x - I.cv.Rbar I.P x) ^ 2) I.law := by
    by_contra h
    rw [integral_undef h, mul_zero] at hd
    exact hs.ne' hd
  obtain ⟨t, ht⟩ : ∃ t, t = s / (α * I.n) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := I.law) (f := fun x => (I.cv.Rhat x - I.cv.Rbar I.P x) ^ 2)
    (ae_of_all _ fun x => sq_nonneg _) hi t
  have h2 : ∫ x, (I.cv.Rhat x - I.cv.Rbar I.P x) ^ 2 ∂I.law = t * α := by
    rw [ht]; rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (by positivity)]; rw [hd]; ring
  rw [h2] at h1
  have h3 : I.law.real {x | t ≤ (I.cv.Rhat x - I.cv.Rbar I.P x) ^ 2} ≤ α := le_of_mul_le_mul_left h1 ht0
  have h4 : {x | |I.cv.Rhat x - I.cv.Rbar I.P x| ≤ √(s / (α * I.n))}ᶜ ⊆ {x | t ≤ (I.cv.Rhat x - I.cv.Rbar I.P x) ^ 2} := by
    intro x hx
    have hx' : √t < |I.cv.Rhat x - I.cv.Rbar I.P x| := by rw [ht]; exact not_le.1 hx
    show t ≤ _
    rw [← sq_abs, ← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq (abs_nonneg _)]
    exact hx'.le
  have h5 := (measureReal_mono (μ := I.law) h4).trans h3
  rw [measureReal_compl mS, probReal_univ] at h5
  linarith

end

lemma exists_tight {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ α', 0 < α' ∧ α' < α ∧ zq (α' / 2) ≤ (1 + η) * zq (α / 2) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have c1 : ContinuousAt (fun x : ℝ => zq ((α - x) / 2)) 0 := by
    refine ContinuousAt.comp (g := zq) (f := fun x : ℝ => (α - x) / 2) ?_ (by fun_prop)
    simp only [sub_zero]
    exact zq_continuousAt (by linarith) (by linarith)
  have t1 : ∀ᶠ x in 𝓝 (0 : ℝ), zq ((α - x) / 2) < (1 + η) * zq (α / 2) := by
    refine c1.eventually (gt_mem_nhds ?_)
    simp only [sub_zero]; nlinarith
  have t2 : ∀ᶠ x in 𝓝 (0 : ℝ), x < α := gt_mem_nhds h0
  obtain ⟨x, ⟨a1, a2⟩, a3⟩ := (((t1.and t2).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  have a4 : 0 < x := a3
  exact ⟨α - x, by linarith, by linarith, a1.le⟩

theorem fixed_cover (κ : Const) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (I : Inst.{u} κ), N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P → ∀ V, I.cv.s2 I.P ≤ V →
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
        1 - α ≤ tableCover I ν (fixLo 𝒰 ((1 + η) * (zq (α / 2) * √(V / I.n)))) (fixHi 𝒰 ((1 + η) * (zq (α / 2) * √(V / I.n)))) := by
  obtain ⟨α', ha0, ha1, hz⟩ := exists_tight h0 h1 hη
  have hz' : 0 < zq (α' / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ, H⟩ := cover_of_L1.{u} κ.K κ.two_le_K κ.M σ hσ (isTwoSided_zq ha0 (ha1.trans h1)) (α - α') (by linarith)
  obtain ⟨C₁, hC₁1, hS⟩ := stab_of_training.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨N, hN⟩ := Pooled.exists_nat_rpow_le C₁ (y := 1 / 4) (by norm_num) hδ
  refine ⟨N, fun I hNb hs V hV 𝒰 _ ν _ => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hsn : 0 < √(I.n) := Real.sqrt_pos.2 hn
  have hb1 : (1 : ℝ) ≤ I.b := by exact_mod_cast le_trans one_le_two I.two_le_b
  have hb0 : (0 : ℝ) < I.b := by linarith
  have hbn : (I.b : ℝ) ≤ I.n := by
    have hK : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
    unfold Inst.n; nlinarith
  have hΛ : C₁ * I.n ^ (1 / 4 : ℝ) / √((κ.K : ℝ) * I.b) ≤ δ := by
    refine le_trans ?_ (hN I.b hNb)
    change C₁ * I.n ^ (1 / 4 : ℝ) / √(I.n) ≤ _
    have e : I.n ^ (1 / 4 : ℝ) / √(I.n) = I.n ^ (-(1 / 4) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn]; norm_num
    rw [mul_div_assoc, e]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact Real.rpow_le_rpow_of_nonpos hb0 hbn (by norm_num)
  have h := H I.b I.Z I.P I.cv (C₁ * I.n ^ (1 / 4 : ℝ)) I.two_le_b (hS I) hs hΛ (fun _ => I.cv.s2 I.P) (integrable_const _)
  simp only [sub_self, abs_zero, integral_zero, zero_div, add_zero] at h
  rw [tableCover_fix]
  have h2 := (abs_le.1 h).1
  have h3 : {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ zq (α' / 2) * √(I.cv.s2 I.P)}
      ⊆ {x | |I.cv.Rhat x - I.cv.Rbar I.P x| ≤ (1 + η) * (zq (α / 2) * √(V / I.n))} := by
    intro x hx
    have hx' : |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ zq (α' / 2) * √(I.cv.s2 I.P) := hx
    rw [abs_mul, abs_of_pos hsn, mul_comm, ← le_div_iff₀ hsn] at hx'
    refine hx'.trans ?_
    have h4 : zq (α' / 2) * √(I.cv.s2 I.P) ≤ (1 + η) * zq (α / 2) * √V :=
      mul_le_mul hz (Real.sqrt_le_sqrt hV) (Real.sqrt_nonneg _) (hz'.le.trans hz)
    rw [Real.sqrt_div' _ hn.le]
    refine (div_le_div_of_nonneg_right h4 hsn.le).trans (le_of_eq ?_)
    ring
  have h5 := measureReal_mono (μ := I.law) h3
  linarith

end PolyPrice
