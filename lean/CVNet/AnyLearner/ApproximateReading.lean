import CVNet.AnyLearner.SampledMain
/-! # Coverage when the variance estimate is replaced by an approximate reading

The deletion differences inside the variance estimate may be read off approximately, instead of being
computed by refitting. If the number `V` used in the interval is within `θ` of the variance estimate
outside an event of probability `δ`, the coverage error grows by at most a constant times `θ`, plus `δ`,
uniformly over the levels. `V` may be any function of the data (and of the sampled sources). -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

/-- The standard normal mass of an interval at distance at least `w` from zero. -/
theorem gauss_Icc_le {u v w : ℝ} (hw : 0 < w) (huv : u ≤ v) (h : ∀ x ∈ Set.Icc u v, w ≤ |x|) :
    (gaussianReal 0 1).real (Set.Icc u v) ≤ (v - u) / (2 * w) := by
  have hpdf : ∀ x ∈ Set.Icc u v, gaussianPDFReal 0 1 x ≤ 1 / (2 * w) := by
    intro x hx
    have h1 := h x hx
    have h2 : |x| ≤ Real.exp (x ^ 2 / 2) := by
      have := Real.add_one_le_exp (x ^ 2 / 2)
      nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    have h3 : Real.exp (-(x ^ 2 / 2)) ≤ 1 / w := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le hw (h1.trans h2)
    have h4 : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      refine one_div_le_one_div_of_le zero_lt_two ?_
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [Real.pi_gt_three]
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ 1 / 2 * (1 / w) := by
          rw [show -x ^ 2 / 2 = -(x ^ 2 / 2) by ring]
          exact mul_le_mul h4 h3 (Real.exp_pos _).le (by norm_num)
      _ = 1 / (2 * w) := by field_simp
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
    (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)]
  have h5 : ∫ x in Set.Icc u v, gaussianPDFReal 0 1 x ≤ ∫ _x in Set.Icc u v, 1 / (2 * w) :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn continuousOn_const.integrableOn_Icc measurableSet_Icc hpdf
  refine h5.trans (le_of_eq ?_)
  rw [setIntegral_const, Real.volume_real_Icc_of_le huv, smul_eq_mul]
  ring

/-- Two-sided normal probabilities are Lipschitz in the relative width, uniformly in the width. -/
theorem gauss_two_sided_le {z w : ℝ} (hz : 0 < z) (hzw : z ≤ w) :
    (gaussianReal 0 1).real (Set.Icc (-w) w) ≤ (gaussianReal 0 1).real (Set.Icc (-z) z) + (w - z) / z := by
  have hsub : Set.Icc (-w) w ⊆ Set.Icc (-z) z ∪ (Set.Icc z w ∪ Set.Icc (-w) (-z)) := by
    intro x hx
    rcases lt_or_ge x (-z) with h1 | h1
    · exact Or.inr (Or.inr ⟨hx.1, h1.le⟩)
    · rcases lt_or_ge z x with h2 | h2
      · exact Or.inr (Or.inl ⟨h2.le, hx.2⟩)
      · exact Or.inl ⟨h1, h2⟩
  have h1 := gauss_Icc_le hz hzw fun x hx => hx.1.trans (le_abs_self x)
  have h2 := gauss_Icc_le hz (neg_le_neg hzw) fun x hx => by
    have := neg_le_abs x; linarith [hx.2]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add le_rfl ((measureReal_union_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_)))
  field_simp; ring

section
variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

/-- **Perturbing the variance estimate.** If the interval built with `v` has coverage error at most `ε`
at every level, `v` is below `c / 2` with probability at most `ε'`, and `w` is within `θ` of `v` outside an
event of probability `δ`, then the interval built with `w` has coverage error at most
`ε + ε' + δ + 4 θ / c` at every level. No measurability of `w` is needed. -/
theorem coverage_perturb {F v w : X → ℝ} {c ε ε' δ θ : ℝ} (hc : 0 < c) (hθ : 0 ≤ θ)
    (hcov : ∀ z α : ℝ, IsTwoSided z α → |ν.real {x | |F x| ≤ z * √(v x)} - (1 - α)| ≤ ε)
    (hsmall : ν.real {x | v x < c / 2} ≤ ε') (hclose : ν.real {x | θ < |w x - v x|} ≤ δ)
    {z α : ℝ} (hz : IsTwoSided z α) :
    |ν.real {x | |F x| ≤ z * √(w x)} - (1 - α)| ≤ ε + ε' + δ + 4 / c * θ := by
  have e0 : 0 ≤ ε := (abs_nonneg _).trans (hcov z α hz)
  have e1 : 0 ≤ ε' := measureReal_nonneg.trans hsmall
  have e2 : 0 ≤ δ := measureReal_nonneg.trans hclose
  have p1 : 0 ≤ 1 - α ∧ 1 - α ≤ 1 := by rw [← hz.2]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  rcases le_or_gt (c / 4) θ with hbig | hlt
  · have h1 : 1 ≤ 4 / c * θ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    have h2 : 0 ≤ ν.real {x | |F x| ≤ z * √(w x)} := measureReal_nonneg
    have h3 : ν.real {x | |F x| ≤ z * √(w x)} ≤ 1 := measureReal_le_one
    rw [abs_le]; constructor <;> linarith [p1.1, p1.2]
  obtain ⟨hz0, hzα⟩ := hz
  set a := 2 * θ / c with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 / 2 := by rw [ha, div_lt_iff₀ hc]; linarith
  have hac : a * (c / 2) = θ := by rw [ha]; field_simp
  -- outside the two rare events the two half-widths agree up to a factor `1 ± a`
  have key : ∀ x, c / 2 ≤ v x → |w x - v x| ≤ θ →
      (1 - a) * √(v x) ≤ √(w x) ∧ √(w x) ≤ (1 + a) * √(v x) := by
    intro x h1 h2
    have hv0 : 0 ≤ v x := (by positivity : (0 : ℝ) ≤ c / 2).trans h1
    have h3 : θ ≤ a * v x := by rw [← hac]; exact mul_le_mul_of_nonneg_left h1 ha0
    obtain ⟨h4, h5⟩ := abs_le.mp h2
    have h6 := mul_nonneg ha0 hv0
    have h7 := mul_nonneg ha0 h6
    constructor
    · refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hv0]
      nlinarith
    · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hv0]
      nlinarith
  have two : ∀ y, 0 < y →
      |ν.real {x | |F x| ≤ y * √(v x)} - (gaussianReal 0 1).real (Set.Icc (-y) y)| ≤ ε := by
    intro y hy
    have := hcov y (1 - (gaussianReal 0 1).real (Set.Icc (-y) y)) ⟨hy, by ring⟩
    rwa [sub_sub_cancel] at this
  have bad : ν.real ({x | v x < c / 2} ∪ {x | θ < |w x - v x|}) ≤ ε' + δ :=
    (measureReal_union_le _ _).trans (add_le_add hsmall hclose)
  have up : ν.real {x | |F x| ≤ z * √(w x)} ≤ ν.real {x | |F x| ≤ z * (1 + a) * √(v x)} + (ε' + δ) := by
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl bad))
    intro x hx
    by_cases h1 : v x < c / 2
    · exact Or.inr (Or.inl h1)
    by_cases h2 : θ < |w x - v x|
    · exact Or.inr (Or.inr h2)
    refine Or.inl ?_
    have h3 := (key x (not_lt.mp h1) (not_lt.mp h2)).2
    have hx' : |F x| ≤ z * √(w x) := hx
    show |F x| ≤ z * (1 + a) * √(v x)
    calc |F x| ≤ z * √(w x) := hx'
      _ ≤ z * ((1 + a) * √(v x)) := mul_le_mul_of_nonneg_left h3 hz0.le
      _ = _ := by ring
  have lo : ν.real {x | |F x| ≤ z * (1 - a) * √(v x)} ≤ ν.real {x | |F x| ≤ z * √(w x)} + (ε' + δ) := by
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl bad))
    intro x hx
    by_cases h1 : v x < c / 2
    · exact Or.inr (Or.inl h1)
    by_cases h2 : θ < |w x - v x|
    · exact Or.inr (Or.inr h2)
    refine Or.inl ?_
    have h3 := (key x (not_lt.mp h1) (not_lt.mp h2)).1
    have hx' : |F x| ≤ z * (1 - a) * √(v x) := hx
    show |F x| ≤ z * √(w x)
    calc |F x| ≤ z * (1 - a) * √(v x) := hx'
      _ = z * ((1 - a) * √(v x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hz0.le
  have ha2 : 0 < 1 - a := by linarith
  have hza := mul_nonneg hz0.le ha0
  have g1 := gauss_two_sided_le hz0 (show z ≤ z * (1 + a) by linarith)
  have g2 := gauss_two_sided_le (mul_pos hz0 ha2) (show z * (1 - a) ≤ z by linarith)
  have t1 := abs_le.mp (two (z * (1 + a)) (by positivity))
  have t2 := abs_le.mp (two (z * (1 - a)) (mul_pos hz0 ha2))
  have r1 : (z * (1 + a) - z) / z = a := by field_simp; ring
  have r2 : (z - z * (1 - a)) / (z * (1 - a)) ≤ 2 * a := by
    rw [div_le_iff₀ (mul_pos hz0 ha2)]; nlinarith
  have r3 : 4 / c * θ = 2 * a := by rw [ha]; ring
  rw [r1] at g1
  rw [← hzα, r3, abs_le]
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]

end

/-- The variance estimate falls below half the lower bound of the true variance with small probability. -/
theorem any_learner_small_variance (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ)
      (A : CVArray Z K b) (ℓ : ℝ), 2 ≤ b → A.DeletionTables P A₀ c₀ Cω ℓ →
        (sampleLaw K b P).real {x | A.Vhat x < c₀ / 2} ≤ C * (ℓ ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨C, hC0, hC⟩ := any_learner_variance.{u} K hK A₀ c₀ Cω
  refine ⟨4 / c₀ ^ 2 * C, by positivity, ?_⟩
  intro Z _ P _ b A ℓ hb T
  have hn4 := four_le_size hK hb
  have hn := T.size_pos hK hb
  have hs := Real.sqrt_pos.mpr hn
  have hs1 : 1 ≤ √((K : ℝ) * b) := Real.one_le_sqrt.mpr (by linarith)
  have hs2 := Real.sq_sqrt hn.le
  have h1 := hC Z P b A ℓ hb T
  have bV : BM fun x => (A.Vhat x - A.s2 P) ^ 2 :=
    (((A.bm_Dhat T.bdd).add (A.bm_Qcenter T.bdd)).sub (BM.const _)).pow 2
  have h2 := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw K b P)
    (ae_of_all _ fun x => sq_nonneg (A.Vhat x - A.s2 P)) bV.integrable ((c₀ / 2) ^ 2)
  have h3 : (sampleLaw K b P).real {x | A.Vhat x < c₀ / 2}
      ≤ (sampleLaw K b P).real {x | (c₀ / 2) ^ 2 ≤ (A.Vhat x - A.s2 P) ^ 2} := by
    refine measureReal_mono fun x hx => ?_
    have h4 : A.Vhat x < c₀ / 2 := hx
    have h5 := T.nondeg
    show (c₀ / 2) ^ 2 ≤ (A.Vhat x - A.s2 P) ^ 2
    nlinarith
  have h6 : ℓ ^ 4 / ((K : ℝ) * b) ≤ ℓ ^ 4 / √((K : ℝ) * b) :=
    div_le_div_of_nonneg_left (by positivity) hs (by nlinarith)
  have h7 : C * ℓ ^ 4 / ((K : ℝ) * b) ≤ C * (ℓ ^ 4 / √((K : ℝ) * b)) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h6 hC0
  have h8 : (c₀ / 2) ^ 2 * (sampleLaw K b P).real {x | A.Vhat x < c₀ / 2} ≤ C * (ℓ ^ 4 / √((K : ℝ) * b)) :=
    (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (h2.trans (h1.trans h7))
  have h9 : 4 / c₀ ^ 2 * (c₀ / 2) ^ 2 = 1 := by
    rw [div_pow]; field_simp; norm_num
  calc (sampleLaw K b P).real {x | A.Vhat x < c₀ / 2}
      = 4 / c₀ ^ 2 * ((c₀ / 2) ^ 2 * (sampleLaw K b P).real {x | A.Vhat x < c₀ / 2}) := by
        rw [← mul_assoc, h9, one_mul]
    _ ≤ 4 / c₀ ^ 2 * (C * (ℓ ^ 4 / √((K : ℝ) * b))) := mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = _ := by ring

/-- The same for the variance estimate computed from sampled sources. -/
theorem any_learner_small_sampled_variance (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ)
      (A : CVArray Z K b) (ℓ : ℝ), 2 ≤ b → A.DeletionTables P A₀ c₀ Cω ℓ →
      ∀ (signed : Bool) (h R : ℕ), 1 ≤ h → h ≤ b → 1 ≤ R →
        ((sampleLaw K b P).prod (Round.lawR K b h R)).real {q | A.sampledVhat signed h q.1 q.2 < c₀ / 2}
          ≤ C * (ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 8 / ((R : ℝ) * h)) := by
  set A₁ := max A₀ 1 with hA₁
  set C₁ := max Cω 0 with hC₁
  have hA1 : 1 ≤ A₁ := le_max_right _ _
  set Rc := radiusConst K A₁ C₁ with hRc
  have hNC := noiseConst_nonneg K
  have hR1 : 1 ≤ Rc := (radiusConst_bounds (K := K) (zero_le_one.trans hA1) (le_max_right Cω 0)).1
  refine ⟨Rc + 8 / c₀ ^ 2 * (noiseConst K + Rc ^ 2), by positivity, ?_⟩
  intro Z _ P _ b A ℓ hb T₀ signed h R hh hhb hR
  have T := T₀.weaken (le_max_left A₀ 1) (le_max_left Cω 0)
  have := Round.isProbabilityMeasure_lawR (K := K) hhb R
  have hn4 := four_le_size hK hb
  have hn := T.size_pos hK hb
  have hs := Real.sqrt_pos.mpr hn
  have hs1 : 1 ≤ √((K : ℝ) * b) := Real.one_le_sqrt.mpr (by linarith)
  have hℓ := T.one_le
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hE := AnyLearner.prob_small_variance (T.leaveOneOut hK hb hc hA1) (T.varianceEstimate signed hK hb hA1 hh hhb hR)
  rw [Real.sq_sqrt (by positivity)] at hE
  refine (show _ ≤ _ from hE).trans ?_
  set s := √((K : ℝ) * b) with hsd
  set u := ℓ ^ 4 / s with hu
  set w := ℓ ^ 8 / ((R : ℝ) * h) with hw
  have hu0 : 0 ≤ u := by positivity
  have hw0 : 0 ≤ w := by positivity
  have l24 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
  have l48 : ℓ ^ 4 ≤ ℓ ^ 8 := pow_le_pow_right₀ hℓ (by norm_num)
  have a1 : Rc * ℓ ^ 2 / s ≤ Rc * u := by
    rw [hu, ← mul_div_assoc]; gcongr
  have a2 : noiseConst K * ℓ ^ 4 / h / R ≤ noiseConst K * w := by
    rw [hw, ← mul_div_assoc, div_div, mul_comm (h : ℝ) R]; gcongr
  have a3 : (Rc * ℓ ^ 2 / s) ^ 2 ≤ Rc ^ 2 * u := by
    have : (Rc * ℓ ^ 2 / s) ^ 2 = Rc ^ 2 * u / s := by rw [hu]; field_simp
    rw [this]; exact div_le_self (by positivity) hs1
  have h8 : 0 ≤ 8 / c₀ ^ 2 := by positivity
  calc Rc * ℓ ^ 2 / s + 8 / c₀ ^ 2 * (noiseConst K * ℓ ^ 4 / h / R + (Rc * ℓ ^ 2 / s) ^ 2)
      ≤ Rc * u + 8 / c₀ ^ 2 * (noiseConst K * w + Rc ^ 2 * u) := by gcongr
    _ ≤ Rc * (u + w) + 8 / c₀ ^ 2 * ((noiseConst K + Rc ^ 2) * (u + w)) := by
        have b1 : 0 ≤ Rc * w := by positivity
        have b2 : noiseConst K * w + Rc ^ 2 * u ≤ (noiseConst K + Rc ^ 2) * (u + w) := by
          have : 0 ≤ noiseConst K * u + Rc ^ 2 * w := by positivity
          linarith
        have b3 := mul_le_mul_of_nonneg_left b2 h8
        linarith
    _ = _ := by ring

/-- **Coverage with an approximate reading, full table.** `V` is any function of the data that is within `θ`
of the variance estimate outside an event of probability `δ`. The interval built with `V` has coverage error
at most `C (ℓ⁴ / √n + θ) + δ`, uniformly over the levels. -/
theorem any_learner_interval_approx (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ)
      (A : CVArray Z K b) (ℓ : ℝ), 2 ≤ b → A.DeletionTables P A₀ c₀ Cω ℓ →
      ∀ (V : (Pt K b → Z) → ℝ) (θ δ : ℝ), 0 ≤ θ → (sampleLaw K b P).real {x | θ < |V x - A.Vhat x|} ≤ δ →
      ∀ z α : ℝ, IsTwoSided z α →
        |(sampleLaw K b P).real {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(V x)} - (1 - α)|
          ≤ C * (ℓ ^ 4 / √((K : ℝ) * b) + θ) + δ := by
  obtain ⟨C₁, h10, h1⟩ := any_learner_interval.{u} K hK A₀ c₀ Cω hc
  obtain ⟨C₂, h20, h2⟩ := any_learner_small_variance.{u} K hK A₀ c₀ Cω hc
  refine ⟨C₁ + C₂ + 4 / c₀, by positivity, ?_⟩
  intro Z _ P _ b A ℓ hb T V θ δ hθ hclose z α hz
  have h3 := coverage_perturb (sampleLaw K b P) (F := fun x => √((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)) hc hθ
    (fun z α hz => show |A.cover P z - (1 - α)| ≤ _ from h1 Z P b A ℓ hb T z α hz) (h2 Z P b A ℓ hb T) hclose hz
  refine h3.trans ?_
  have hu : 0 ≤ ℓ ^ 4 / √((K : ℝ) * b) := by positivity
  rw [mul_div_assoc]
  set u := ℓ ^ 4 / √((K : ℝ) * b)
  have h4 : 0 ≤ 4 / c₀ := by positivity
  have h5 := mul_nonneg h4 hu
  have h6 := mul_nonneg h10 hθ
  have h7 := mul_nonneg h20 hθ
  linarith

/-- **Coverage with an approximate reading, sampled sources.** `V` is any function of the data and of the sampled
sources that is within `θ` of the sampled variance estimate outside an event of probability `δ`. -/
theorem any_learner_sampled_interval_approx (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ)
      (A : CVArray Z K b) (ℓ : ℝ), 2 ≤ b → A.DeletionTables P A₀ c₀ Cω ℓ →
      ∀ (signed : Bool) (h R : ℕ), 1 ≤ h → h ≤ b → 1 ≤ R →
      ∀ (V : (Pt K b → Z) × (Fin R → Round K b) → ℝ) (θ δ : ℝ), 0 ≤ θ →
        ((sampleLaw K b P).prod (Round.lawR K b h R)).real {q | θ < |V q - A.sampledVhat signed h q.1 q.2|} ≤ δ →
      ∀ z α : ℝ, IsTwoSided z α →
        |((sampleLaw K b P).prod (Round.lawR K b h R)).real
            {q | |√((K : ℝ) * b) * (A.Rhat q.1 - A.Rbar P q.1)| ≤ z * √(V q)} - (1 - α)|
          ≤ C * (ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 8 / ((R : ℝ) * h) + θ) + δ := by
  obtain ⟨C₁, h10, h1⟩ := any_learner_sampled_interval.{u} K hK A₀ c₀ Cω hc
  obtain ⟨C₂, h20, h2⟩ := any_learner_small_sampled_variance.{u} K hK A₀ c₀ Cω hc
  refine ⟨C₁ + C₂ + 4 / c₀, by positivity, ?_⟩
  intro Z _ P _ b A ℓ hb T signed h R hh hhb hR V θ δ hθ hclose z α hz
  have := Round.isProbabilityMeasure_lawR (K := K) hhb R
  have h3 := coverage_perturb ((sampleLaw K b P).prod (Round.lawR K b h R))
    (F := fun q => √((K : ℝ) * b) * (A.Rhat q.1 - A.Rbar P q.1))
    (v := fun q => A.sampledVhat signed h q.1 q.2) hc hθ
    (fun z α hz => h1 Z P b A ℓ hb T signed h R hh hhb hR z α hz) (h2 Z P b A ℓ hb T signed h R hh hhb hR) hclose hz
  refine h3.trans ?_
  have hu : 0 ≤ ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 8 / ((R : ℝ) * h) := by positivity
  set u := ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 8 / ((R : ℝ) * h)
  have h4 : 0 ≤ 4 / c₀ := by positivity
  have h5 := mul_nonneg h4 hu
  have h6 := mul_nonneg h10 hθ
  have h7 := mul_nonneg h20 hθ
  linarith

/-- The bilinear form of the centred table moves little when the table is read with a small total squared error.
Entries of pairs in the same fold are not used. -/
theorem abs_Qform_center_sub_le {K b : ℕ} (hn : 0 < (K : ℝ) * b) (hb : 2 ≤ b) (T S : Pt K b → Pt K b → ℝ) {τ υ : ℝ}
    (hτ : 0 ≤ τ) (hυ : 0 ≤ υ) (hT : ∑ s : Pt K b × Pt K b, T s.1 s.2 ^ 2 ≤ τ ^ 2 * ((K : ℝ) * b))
    (hS : ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else (S p q - T p q) ^ 2) ≤ υ ^ 2 * ((K : ℝ) * b)) :
    |Qform (center S) - Qform (center T)| ≤ 8 * τ * υ + 4 * υ ^ 2 := by
  set t : Pt K b × Pt K b → ℝ := fun s => T s.1 s.2 with ht
  set e : Pt K b × Pt K b → ℝ := fun s => if s.1.1 = s.2.1 then 0 else S s.1 s.2 - T s.1 s.2 with he
  have he2 : ∑ s, e s ^ 2 ≤ υ ^ 2 * ((K : ℝ) * b) := by
    refine le_trans (le_of_eq ?_) hS
    rw [Fintype.sum_prod_type (γ := ℝ) (α₁ := Pt K b) (α₂ := Pt K b)]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p.1 = q.1 <;> simp [he, h]
  have dec : tableCenter (fun s => S s.1 s.2) = tableCenter t + tableCenter e := by
    ext s
    by_cases h : s.1.1 = s.2.1
    · simp [tableCenter, h]
    · simp only [tableCenter, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, h, ite_false, center, ht, he,
        Finset.sum_sub_distrib]
      ring
  have decT : tableCenterT (fun s => S s.1 s.2) = tableCenterT t + tableCenterT e := by
    ext s
    show tableCenter (fun s => S s.1 s.2) (s.2, s.1) = tableCenter t (s.2, s.1) + tableCenter e (s.2, s.1)
    rw [dec]; rfl
  -- Cauchy–Schwarz for the two centred tables
  have cs : ∀ (u v : Pt K b × Pt K b → ℝ) {α β : ℝ}, 0 ≤ α → 0 ≤ β → ∑ s, u s ^ 2 ≤ α ^ 2 * ((K : ℝ) * b) →
      ∑ s, v s ^ 2 ≤ β ^ 2 * ((K : ℝ) * b) →
      |∑ s, tableCenter u s * tableCenterT v s| ≤ 4 * α * β * ((K : ℝ) * b) := by
    intro u v α β hα hβ hu hv
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine (Finset.sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_
    have h1 := (tableCenter_sq_le hb u).trans (mul_le_mul_of_nonneg_left hu (by norm_num))
    have h2 := (tableCenterT_sq_le hb v).trans (mul_le_mul_of_nonneg_left hv (by norm_num))
    refine (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  have c1 := cs t e hτ hυ hT he2
  have c2 := cs e t hυ hτ he2 hT
  have c3 := cs e e hυ hυ he2 he2
  have expand : Qform (center S) - Qform (center T)
      = (∑ s, tableCenter t s * tableCenterT e s + ∑ s, tableCenter e s * tableCenterT t s
        + ∑ s, tableCenter e s * tableCenterT e s) / ((K : ℝ) * b) := by
    rw [Qform_center_eq, Qform_center_eq, dec, decT, ← sub_div]
    congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Pi.add_apply]; ring
  rw [expand, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  linarith

/-- **Coverage when the deletion table is read off approximately.** `D` is any table computed from the data: the
model used at `(p, q)` need not be the refitted one. If, outside an event of probability `δ`, the total squared
reading error over the pairs in different folds is at most `υ² n`, the interval built with `D` in place of the
true deletion differences has coverage error at most `C (ℓ⁴ / √n + ℓ υ + υ²) + δ`. With root mean square error
`ℓ / n` per entry (`υ = ℓ / √n`) the rate `ℓ⁴ / √n` is unchanged. -/
theorem any_learner_interval_read (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ)
      (A : CVArray Z K b) (ℓ : ℝ), 2 ≤ b → A.DeletionTables P A₀ c₀ Cω ℓ →
      ∀ (D : (Pt K b → Z) → Pt K b → Pt K b → ℝ) (υ δ : ℝ), 0 ≤ υ →
        (sampleLaw K b P).real {x | υ ^ 2 * ((K : ℝ) * b)
          < ∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else (D x p q - A.delTable x p q) ^ 2} ≤ δ →
      ∀ z α : ℝ, IsTwoSided z α →
        |(sampleLaw K b P).real {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)|
            ≤ z * √(A.Dhat x + Qform (center (D x)))} - (1 - α)|
          ≤ C * (ℓ ^ 4 / √((K : ℝ) * b) + ℓ * υ + υ ^ 2) + δ := by
  obtain ⟨C, hC0, hC⟩ := any_learner_interval_approx.{u} K hK A₀ c₀ Cω hc
  refine ⟨8 * C + |Cω|, by positivity, ?_⟩
  intro Z _ P _ b A ℓ hb T D υ δ hυ hread z α hz
  have hn4 := four_le_size hK hb
  have hn := T.size_pos hK hb
  have hs := Real.sqrt_pos.mpr hn
  have hℓ := T.one_le
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hclose : (sampleLaw K b P).real {x | 8 * ℓ * υ + 4 * υ ^ 2
      < |A.Dhat x + Qform (center (D x)) - A.Vhat x|} ≤ Cω / ((K : ℝ) * b) ^ 8 + δ := by
    refine (measureReal_mono ?_).trans ((measureReal_union_le T.goodᶜ _).trans (add_le_add T.prob hread))
    intro x hx
    by_cases hg : x ∈ T.good
    swap
    · exact Or.inl hg
    refine Or.inr ?_
    by_contra hr
    have hr' : ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else (D x p q - A.delTable x p q) ^ 2)
        ≤ υ ^ 2 * ((K : ℝ) * b) := le_of_not_gt hr
    have h1 := abs_Qform_center_sub_le hn hb (A.delTable x) (D x) hℓ0 hυ (T.sum_delTable_sq_le hK hb hg) hr'
    have h2 : 8 * ℓ * υ + 4 * υ ^ 2 < |A.Dhat x + Qform (center (D x)) - A.Vhat x| := hx
    rw [CVArray.Vhat, add_sub_add_left_eq_sub] at h2
    exact absurd h1 (not_le.mpr h2)
  refine (hC Z P b A ℓ hb T _ _ _ (by positivity) hclose z α hz).trans ?_
  have h3 : Cω / ((K : ℝ) * b) ^ 8 ≤ |Cω| * (ℓ ^ 4 / √((K : ℝ) * b)) := by
    have h4 : √((K : ℝ) * b) ≤ ((K : ℝ) * b) ^ 8 := by
      have h5 : √((K : ℝ) * b) ≤ (K : ℝ) * b := by
        rw [Real.sqrt_le_left hn.le]; nlinarith
      exact h5.trans (le_self_pow₀ (by linarith) (by norm_num))
    have h6 : (1 : ℝ) ≤ ℓ ^ 4 := one_le_pow₀ hℓ
    calc Cω / ((K : ℝ) * b) ^ 8 ≤ |Cω| / ((K : ℝ) * b) ^ 8 := by gcongr; exact le_abs_self _
      _ ≤ |Cω| / √((K : ℝ) * b) := div_le_div_of_nonneg_left (abs_nonneg _) hs h4
      _ ≤ |Cω| * ℓ ^ 4 / √((K : ℝ) * b) := by
          refine div_le_div_of_nonneg_right ?_ hs.le
          exact le_mul_of_one_le_right (abs_nonneg _) h6
      _ = _ := by ring
  have hu : 0 ≤ ℓ ^ 4 / √((K : ℝ) * b) := by positivity
  set u := ℓ ^ 4 / √((K : ℝ) * b)
  have hv : 0 ≤ ℓ * υ := by positivity
  have hw : 0 ≤ υ ^ 2 := by positivity
  have h7 := mul_nonneg hC0 hu
  have h8 := mul_nonneg hC0 hw
  have h9 := mul_nonneg (abs_nonneg Cω) hv
  have h10 := mul_nonneg (abs_nonneg Cω) hw
  calc C * (u + (8 * ℓ * υ + 4 * υ ^ 2)) + (Cω / ((K : ℝ) * b) ^ 8 + δ)
      ≤ C * (u + (8 * ℓ * υ + 4 * υ ^ 2)) + (|Cω| * u + δ) := by gcongr
    _ ≤ _ := by linarith

end CVNet
