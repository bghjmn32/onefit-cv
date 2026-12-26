import NetPrice.Full
/-! # Methods that see the whole sample cannot be shorter -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace NetPrice
open CVNet
universe u v

/-- The evaluation score, which looks at the sample only. -/
noncomputable def psi (δ x : ℝ) (z : ℝ × Bool) : ℝ := δ * (sl x z.1 + x * Witness.sgn z.2)

lemma measurable_psi (δ x : ℝ) : Measurable (psi δ x) :=
  (((measurable_sl x).comp measurable_fst).add ((measurable_sgn.comp measurable_snd).const_mul x)).const_mul δ

lemma abs_psi_le {δ x : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) (h : δ * (1 / x + x) ≤ 1) (z : ℝ × Bool) : |psi δ x z| ≤ 1 := by
  unfold psi
  rw [abs_mul, abs_of_nonneg hδ]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (abs_sl_le hx _) ?_)) hδ).trans h
  rw [abs_mul, abs_of_pos hx]; exact mul_le_of_le_one_right hx.le (abs_sgn_le _)

/-- A training that learns nothing: readout and gradient are identically zero, the step size is
`1/T` at every step, all folds share the initial value, and all weights are 1. -/
noncomputable def nullSpec (T : ℕ) (δ x : ℝ) (K b : ℕ) : GDSpec (ℝ × Bool) ℝ ℝ K b where
  read := fun _ => 0
  grad := fun _ _ => 0
  score := fun z _ => psi δ x z
  init := fun _ => 0
  keep := fun _ => 1
  mom := fun _ => 0
  lr := fun _ => (T : ℝ)⁻¹
  ext := fun _ => 0
  wt := fun _ _ _ => 1
  meas_read := fun _ => measurable_const
  meas_grad := measurable_const
  meas_score := (measurable_psi δ x).comp measurable_fst

lemma stack_zero {K b : ℕ} (y : Pt K b → ℝ × Bool) :
    stackNorm (fun _ : ℝ × Bool => (0 : ℝ →L[ℝ] ℝ)) y = 0 := by
  have h := stack_smul (r := 0) le_rfl (fun _ : ℝ × Bool => (0 : ℝ →L[ℝ] ℝ)) y
  rw [zero_mul] at h
  rw [← h]; congr 1; funext z; rw [zero_smul]

lemma zero_pow_le' {c a : ℝ} (hc : 1 ≤ c) (ha : 0 ≤ a) (q : ℕ) : (0 : ℝ) ^ q ≤ c * a ^ q := by
  rcases Nat.eq_zero_or_pos q with rfl | h
  · simpa using hc
  · rw [zero_pow h.ne']; positivity

lemma null_hyp (κ : Const) (b : ℕ) {δ x : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) (h : δ * (1 / x + x) ≤ 1)
    (P : Measure (ℝ × Bool)) [IsProbabilityMeasure P] :
    GDHyp (nullSpec κ.T δ x κ.K b) P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp := by
  have hA := κ.one_le_A
  have hC := κ.one_le_C
  have pw : ∀ e : ℝ, 1 ≤ κ.C * (1 + ‖e‖) ^ κ.c := fun e =>
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith [norm_nonneg e]))
  exact
    { init_le := fun k => by
        change ‖(0 : ℝ)‖ ≤ _
        rw [norm_zero]; linarith [κ.one_le_C₀]
      keep_le := fun t _ => by change |(1 : ℝ)| ≤ _; rwa [abs_one]
      mom_le := fun t _ => by change |(0 : ℝ)| ≤ _; rw [abs_zero]; linarith
      lr_le := fun t ht => by
        change |((κ.T : ℕ) : ℝ)⁻¹| ≤ _
        have h1 : (1 : ℝ) ≤ κ.T := by exact_mod_cast (by omega : 1 ≤ κ.T)
        rw [abs_of_nonneg (by positivity)]; exact (inv_le_one_of_one_le₀ h1).trans hA
      ext_le := fun t _ => by change |(0 : ℝ)| ≤ _; rw [abs_zero]; linarith
      wt_le := fun k t _ s => by change |(1 : ℝ)| ≤ _; rwa [abs_one]
      grad_smooth := fun z => contDiff_const
      grad_le := fun z e i _ => by
        have e1 : (nullSpec κ.T δ x κ.K b).grad z = fun _ : ℝ => (0 : ℝ) := rfl
        rw [e1]
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [norm_iteratedFDeriv_zero, norm_zero]; linarith [pw e]
        · rw [iteratedFDeriv_const_of_ne h0.ne']; simp only [Pi.zero_apply, norm_zero]; linarith [pw e]
      score_smooth := fun z => contDiff_const
      score_le := fun z e i _ => by
        have e1 : (nullSpec κ.T δ x κ.K b).score z = fun _ : ℝ => psi δ x z := rfl
        rw [e1]
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact (abs_psi_le hx hδ h z).trans (pw e)
        · rw [iteratedFDeriv_const_of_ne h0.ne']; simp only [Pi.zero_apply, norm_zero]; linarith [pw e]
      score_bdd := fun z e => (abs_psi_le hx hδ h z).trans κ.one_le_M
      dir_int := fun q ϑ => by
        change Integrable (fun _ : ℝ × Bool => ‖(0 : ℝ)‖ ^ q) P
        exact integrable_const _
      dir_mom := fun q ϑ => by
        change ∫ _ : ℝ × Bool, ‖(0 : ℝ)‖ ^ q ∂P ≤ _
        rw [integral_const, probReal_univ, one_smul, norm_zero]
        exact zero_pow_le' (κ.one_le_Cp q) (norm_nonneg _) q
      op_int := fun q => by
        change Integrable (fun y : Pt κ.K b → ℝ × Bool => stackNorm (fun _ : ℝ × Bool => (0 : ℝ →L[ℝ] ℝ)) y ^ q) _
        simp only [stack_zero]; exact integrable_const _
      op_mom := fun q => by
        change ∫ y : Pt κ.K b → ℝ × Bool, stackNorm (fun _ : ℝ × Bool => (0 : ℝ →L[ℝ] ℝ)) y ^ q ∂_ ≤ _
        simp only [stack_zero]
        rw [integral_const, probReal_univ, one_smul]
        exact zero_pow_le' (κ.one_le_Cp q) (Real.sqrt_nonneg _) q }

/-- The translation of a new point. -/
def shf (m : ℝ) (q : ℝ × Bool) : ℝ × Bool := (q.1 + m, q.2)

lemma measurable_shf (m : ℝ) : Measurable (shf m) := (measurable_fst.add_const m).prodMk measurable_snd

/-- The population: `y ~ N(m, 1)`, and `v` is an independent fair sign. -/
noncomputable def Pn (m : ℝ) : Measure (ℝ × Bool) := ((gaussianReal 0 1).prod coin).map (shf m)

instance (m : ℝ) : IsProbabilityMeasure (Pn m) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_shf m).aemeasurable).2 inferInstance

/-- The hard instance: the population is translated by `m`, and the training procedure does not
depend on `m`. -/
noncomputable def nullInst (κ : Const) (b : ℕ) (hb : 2 ≤ b) {δ x : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) (h : δ * (1 / x + x) ≤ 1)
    (m : ℝ) : Inst.{0} κ where
  b := b
  two_le_b := hb
  Z := ℝ × Bool
  Θ := ℝ
  E := ℝ
  P := Pn m
  S := nullSpec κ.T δ x κ.K b
  hyp := null_hyp κ b hx hδ h _

lemma integral_Pn (m : ℝ) {F : ℝ × Bool → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ z, |F z| ≤ C) :
    ∫ z, F z ∂Pn m = ∫ y, (F (y + m, true) + F (y + m, false)) / 2 ∂gaussianReal 0 1 := by
  have i1 : Integrable (fun q : ℝ × Bool => F (shf m q)) ((gaussianReal 0 1).prod coin) :=
    Integrable.of_bound (C := C) (hF.comp (measurable_shf m)).aestronglyMeasurable (ae_of_all _ fun q => hC _)
  unfold Pn
  rw [integral_map (measurable_shf m).aemeasurable hF.aestronglyMeasurable, integral_prod _ i1]
  exact integral_congr_ae (ae_of_all _ fun y => integral_coin fun v => F (y + m, v))

/-- The value of the target. -/
noncomputable def tg (δ x m : ℝ) : ℝ := δ * Real.exp (-(x ^ 2 / 2)) * sl x m

lemma integral_psi {δ x : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) (h : δ * (1 / x + x) ≤ 1) (m : ℝ) :
    ∫ z, psi δ x z ∂Pn m = tg δ x m := by
  rw [integral_Pn m (measurable_psi δ x) (abs_psi_le hx hδ h)]
  have e : ∀ y : ℝ, (psi δ x (y + m, true) + psi δ x (y + m, false)) / 2 = δ / x * Real.sin (x * (y + m)) := fun y => by
    simp only [psi, sl, Witness.sgn]; simp; ring
  simp only [e]
  rw [integral_const_mul, gauss_sin, NNReal.coe_one]
  unfold tg sl
  rw [mul_one]; ring

lemma var_psi {δ x : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) (h : δ * (1 / x + x) ≤ 1) (m : ℝ) :
    δ ^ 2 * x ^ 2 ≤ ∫ z, (psi δ x z - tg δ x m) ^ 2 ∂Pn m ∧
      ∫ z, (psi δ x z - tg δ x m) ^ 2 ∂Pn m ≤ δ ^ 2 * (1 + x ^ 2) := by
  obtain ⟨r, hr⟩ : ∃ r, r = tg δ x m := ⟨_, rfl⟩
  rw [← hr]
  let f : ℝ → ℝ := fun y => δ * sl x (y + m)
  have mf : Measurable f := ((measurable_sl x).comp (measurable_id.add_const m)).const_mul δ
  have bf : ∀ y, |f y| ≤ δ * (1 / x) := fun y => by
    change |δ * sl x (y + m)| ≤ _
    rw [abs_mul, abs_of_nonneg hδ]; exact mul_le_mul_of_nonneg_left (abs_sl_le hx _) hδ
  have If : Integrable f (gaussianReal 0 1) :=
    Integrable.of_bound (C := δ * (1 / x)) mf.aestronglyMeasurable (ae_of_all _ bf)
  have If2 : ∀ c : ℝ, Integrable (fun y => (f y - c) ^ 2) (gaussianReal 0 1) := fun c =>
    Integrable.of_bound (C := (δ * (1 / x) + |c|) ^ 2) ((mf.sub_const c).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left (bf y) _)) 2)
  have er : ∫ y, f y ∂gaussianReal 0 1 = r := by
    have e1 : ∀ y, f y = δ / x * Real.sin (x * (y + m)) := fun y => by
      change δ * (Real.sin (x * (y + m)) / x) = _; ring
    simp only [e1]
    rw [integral_const_mul, gauss_sin, NNReal.coe_one, hr]
    unfold tg sl; rw [mul_one]; ring
  have e0 : ∫ z, (psi δ x z - r) ^ 2 ∂Pn m = ∫ y, (f y - r) ^ 2 ∂gaussianReal 0 1 + δ ^ 2 * x ^ 2 := by
    rw [integral_Pn m (F := fun z => (psi δ x z - r) ^ 2) (((measurable_psi δ x).sub_const r).pow_const 2)
      (C := (1 + |r|) ^ 2) fun z => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left (abs_psi_le hx hδ h z) _)) 2]
    have e1 : ∀ y, ((psi δ x (y + m, true) - r) ^ 2 + (psi δ x (y + m, false) - r) ^ 2) / 2
        = (f y - r) ^ 2 + δ ^ 2 * x ^ 2 := fun y => by
      change ((δ * (sl x (y + m) + x * Witness.sgn true) - r) ^ 2 + (δ * (sl x (y + m) + x * Witness.sgn false) - r) ^ 2) / 2
        = (δ * sl x (y + m) - r) ^ 2 + δ ^ 2 * x ^ 2
      simp only [Witness.sgn]; simp; ring
    simp only [e1]
    rw [integral_add (If2 r) (integrable_const _), integral_const, probReal_univ, one_smul]
  have h1 : 0 ≤ ∫ y, (f y - r) ^ 2 ∂gaussianReal 0 1 := integral_nonneg fun y => sq_nonneg _
  have h2 : ∫ y, (f y - r) ^ 2 ∂gaussianReal 0 1 ≤ δ ^ 2 := by
    obtain ⟨c, hc⟩ : ∃ c, c = δ * sl x m := ⟨_, rfl⟩
    have e2 : ∫ y, (f y - c) ^ 2 ∂gaussianReal 0 1 = ∫ y, (f y - r) ^ 2 ∂gaussianReal 0 1 + (r - c) ^ 2 := by
      have e3 : ∀ y, (f y - c) ^ 2 = (f y - r) ^ 2 + (2 * (r - c) * f y + (-(2 * (r - c) * r) + (r - c) ^ 2)) :=
        fun y => by ring
      have i3 : Integrable (fun y => 2 * (r - c) * f y) (gaussianReal 0 1) := If.const_mul _
      have i4 : Integrable (fun y => 2 * (r - c) * f y + (-(2 * (r - c) * r) + (r - c) ^ 2)) (gaussianReal 0 1) :=
        i3.add (integrable_const _)
      simp only [e3]
      rw [integral_add (If2 r) i4, integral_add i3 (integrable_const _), integral_const_mul, er, integral_const,
        probReal_univ, one_smul]
      ring
    have h3 : ∫ y, (f y - c) ^ 2 ∂gaussianReal 0 1 ≤ ∫ y, δ ^ 2 * (y + 0) ^ 2 ∂gaussianReal 0 1 := by
      refine integral_mono (If2 c) ((gauss_sq 1 0).1.const_mul _) fun y => ?_
      change (δ * sl x (y + m) - c) ^ 2 ≤ δ ^ 2 * (y + 0) ^ 2
      have h4 : |sl x (y + m) - sl x m| ≤ |y| := by
        unfold sl
        rw [← sub_div, abs_div, abs_of_pos hx, div_le_iff₀ hx]
        refine (Real.abs_sin_sub_sin_le _ _).trans (le_of_eq ?_)
        rw [← mul_sub, add_sub_cancel_right, abs_mul, abs_of_pos hx, mul_comm]
      rw [hc, ← mul_sub, mul_pow, add_zero]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.2 h4) (sq_nonneg _)
    rw [integral_const_mul, (gauss_sq 1 0).2, NNReal.coe_one] at h3
    nlinarith [sq_nonneg (r - c)]
  rw [e0]
  constructor <;> nlinarith

section cv
variable {T K b : ℕ} {δ x : ℝ}

lemma null_Rbar (hK : 0 < K) (hx : 0 < x) (hδ : 0 ≤ δ) (h : δ * (1 / x + x) ≤ 1) (m : ℝ) (y : Pt K b → ℝ × Bool) :
    ((nullSpec T δ x K b).toCV T).Rbar (Pn m) y = tg δ x m := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  change (∑ _k : Fin K, ∫ ζ, psi δ x ζ ∂Pn m) / K = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_psi hx hδ h]
  field_simp

lemma null_Dn (hK : 0 < K) (hx : 0 < x) (hδ : 0 ≤ δ) (h : δ * (1 / x + x) ≤ 1) (m : ℝ) :
    ((nullSpec T δ x K b).toCV T).Dn (Pn m) = ∫ z, (psi δ x z - tg δ x m) ^ 2 ∂Pn m := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  change (∑ _k : Fin K, ∫ _y : Pt K b → ℝ × Bool, ∫ ζ, (psi δ x ζ - ∫ ζ', psi δ x ζ' ∂Pn m) ^ 2 ∂Pn m
    ∂sampleLaw K b (Pn m)) / K = _
  rw [integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    integral_psi hx hδ h]
  field_simp

lemma null_Cn (m : ℝ) : ((nullSpec T δ x K b).toCV T).Cn (Pn m) = 0 := by
  have e : ∀ (y : Pt K b → ℝ × Bool) (p q : Pt K b), ((nullSpec T δ x K b).toCV T).dJ (Pn m) y p q ∅ = 0 := by
    intro y p q
    change (psi δ x (y p) - ∫ ζ, psi δ x ζ ∂Pn m) - (psi δ x (y p) - ∫ ζ, psi δ x ζ ∂Pn m) = 0
    ring
  unfold CVArray.Cn Qform
  simp only [e]
  simp

end cv

section mix
variable {K b : ℕ} {𝒰 : Type v} [MeasurableSpace 𝒰]

/-- Builds the whole sample from (noise, signs) and the translation `m`. -/
def dat (m : ℝ) (q : (Pt K b → ℝ) × (Pt K b → Bool)) : Pt K b → ℝ × Bool := fun p => (q.1 p + m, q.2 p)

lemma measurable_dat (m : ℝ) : Measurable (dat m : (Pt K b → ℝ) × (Pt K b → Bool) → Pt K b → ℝ × Bool) :=
  Measurable.of_eval fun p => by
    have m1 : Measurable fun q : (Pt K b → ℝ) × (Pt K b → Bool) => q.1 p := (measurable_pi_apply p).comp measurable_fst
    have m2 : Measurable fun q : (Pt K b → ℝ) × (Pt K b → Bool) => q.2 p := (measurable_pi_apply p).comp measurable_snd
    exact (m1.add_const m).prodMk m2

lemma map_dat (m : ℝ) : ((gs (Pt K b)).prod (coins K b)).map (dat m) = sampleLaw K b (Pn m) := by
  have h1 : sampleLaw K b (Pn m)
      = (Measure.pi fun _ : Pt K b => (gaussianReal 0 1).prod coin).map (fun r p => shf m (r p)) := by
    unfold sampleLaw Pn
    have s1 : ∀ _ : Pt K b, SigmaFinite (((gaussianReal 0 1).prod coin).map (shf m)) := fun _ => by
      have : IsProbabilityMeasure (((gaussianReal 0 1).prod coin).map (shf m)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_shf m).aemeasurable).2 inferInstance
      infer_instance
    exact (Measure.pi_map_pi (μ := fun _ : Pt K b => (gaussianReal 0 1).prod coin) (f := fun _ => shf m)
      fun _ => (measurable_shf m).aemeasurable).symm
  have mz : Measurable fun G : Pt K b → ℝ × Bool => ((fun i => (G i).1), fun i => (G i).2) :=
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  have h2 := map_unzip (ι := Pt K b) (gaussianReal 0 1) coin
  rw [h1]
  change ((Measure.pi fun _ : Pt K b => gaussianReal 0 1).prod (Measure.pi fun _ : Pt K b => coin)).map (dat m) = _
  rw [← h2, Measure.map_map (measurable_dat m) mz]
  rfl

lemma mp_inst (m : ℝ) (ν : Measure 𝒰) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun r : (Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰) => (dat m (r.1, r.2.1), r.2.2))
      ((gs (Pt K b)).prod ((coins K b).prod ν)) ((sampleLaw K b (Pn m)).prod ν) := by
  have h1 := (measurePreserving_prodAssoc (gs (Pt K b)) (coins K b) ν).symm _
  have h2 : MeasurePreserving (dat m) ((gs (Pt K b)).prod (coins K b)) (sampleLaw K b (Pn m)) :=
    ⟨measurable_dat m, map_dat m⟩
  exact (h2.prod (MeasurePreserving.id ν)).comp h1

/-- (all readings, translation), with translation `m = β ζ`. -/
def jn (β : ℝ) (q : (Pt K b → ℝ) × (Unit → ℝ)) : (Pt K b → ℝ) × ℝ := ((fun p => q.1 p + β * q.2 ()), β * q.2 ())

lemma measurable_jn (β : ℝ) : Measurable (jn β : (Pt K b → ℝ) × (Unit → ℝ) → (Pt K b → ℝ) × ℝ) := by
  have m0 : Measurable fun q : (Pt K b → ℝ) × (Unit → ℝ) => q.2 () := (measurable_pi_apply ()).comp measurable_snd
  have m1 : Measurable fun q : (Pt K b → ℝ) × (Unit → ℝ) => β * q.2 () := m0.const_mul β
  have m2 : ∀ p, Measurable fun q : (Pt K b → ℝ) × (Unit → ℝ) => q.1 p := fun p => (measurable_pi_apply p).comp measurable_fst
  exact (Measurable.of_eval fun p => (m2 p).add m1).prodMk m1

/-- The joint law of (all readings, translation). -/
noncomputable def Jm (K b : ℕ) (β : ℝ) : Measure ((Pt K b → ℝ) × ℝ) := ((gs (Pt K b)).prod (gs Unit)).map (jn β)

instance (β : ℝ) : IsProbabilityMeasure (Jm K b β) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_jn β).aemeasurable).2 inferInstance

lemma mp_shift (β : ℝ) {𝒱 : Type*} [MeasurableSpace 𝒱] (ν' : Measure 𝒱) [IsProbabilityMeasure ν'] :
    MeasurePreserving (fun r : (Unit → ℝ) × ((Pt K b → ℝ) × 𝒱) => (jn β (r.2.1, r.1), r.2.2))
      ((gs Unit).prod ((gs (Pt K b)).prod ν')) ((Jm K b β).prod ν') := by
  have h1 := (measurePreserving_prodAssoc (gs Unit) (gs (Pt K b)) ν').symm _
  have h2 : MeasurePreserving Prod.swap ((gs Unit).prod (gs (Pt K b))) ((gs (Pt K b)).prod (gs Unit)) :=
    Measure.measurePreserving_swap
  have h3 : MeasurePreserving (jn β) ((gs (Pt K b)).prod (gs Unit)) (Jm K b β) := ⟨measurable_jn β, rfl⟩
  exact ((h3.comp h2).prod (MeasurePreserving.id ν')).comp h1

lemma Jm_gauss {n : ℝ} (hn : n = (K : ℝ) * b) (hn0 : 0 < n) {x : ℝ} (hx : 0 < x) {β : ℝ} (hβ : β ^ 2 = 1 / (x * n)) :
    Jm K b β = PriceOfTable.gaussTarget ((Jm K b β).map Prod.fst) (fun y => 1 / (1 + x) * ((∑ p, y p) / n))
      (Real.toNNReal (1 / (n * (1 + x)))) := by
  let u : Pt K b → (Pt K b ⊕ Unit → ℝ) := fun p => Sum.elim (fun q => if q = p then 1 else 0) (fun _ => β)
  let w : Pt K b ⊕ Unit → ℝ := Sum.elim (fun _ => -(1 / (1 + x) / n)) (fun _ => β * (x / (1 + x)))
  have h1x : (1 + x) ≠ 0 := by positivity
  have hcard : ∑ _q : Pt K b, (1 : ℝ) = n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one, hn]
    push_cast; ring
  have du : ∀ (p : Pt K b) (z : Pt K b ⊕ Unit → ℝ), dot (u p) z = z (Sum.inl p) + β * z (Sum.inr ()) := by
    intro p z
    unfold dot
    rw [Fintype.sum_sum_type]
    simp [u]
  have dw : ∀ z : Pt K b ⊕ Unit → ℝ, dot w z = -(1 / (1 + x) / n) * (∑ q, z (Sum.inl q)) + β * (x / (1 + x)) * z (Sum.inr ()) := by
    intro z
    unfold dot
    rw [Fintype.sum_sum_type, Finset.mul_sum]
    simp [w]
  have huw : ∀ p, dot (u p) w = 0 := by
    intro p
    rw [du]
    change -(1 / (1 + x) / n) + β * (β * (x / (1 + x))) = 0
    have : β * (β * (x / (1 + x))) = β ^ 2 * (x / (1 + x)) := by ring
    rw [this, hβ]; field_simp; ring
  have hww : dot w w = 1 / (n * (1 + x)) := by
    rw [dw]
    change -(1 / (1 + x) / n) * (∑ _q : Pt K b, -(1 / (1 + x) / n)) + β * (x / (1 + x)) * (β * (x / (1 + x))) = _
    have e1 : ∑ _q : Pt K b, -(1 / (1 + x) / n) = -(1 / (1 + x) / n) * n := by
      rw [← hcard, Finset.mul_sum]; simp
    have e2 : β * (x / (1 + x)) * (β * (x / (1 + x))) = β ^ 2 * (x / (1 + x)) ^ 2 := by ring
    rw [e1, e2, hβ]; field_simp
  have mu : Measurable fun z : Pt K b ⊕ Unit → ℝ => fun p => dot (u p) z := Measurable.of_eval fun p => measurable_dot _
  have ms : Measurable fun z : Pt K b ⊕ Unit → ℝ => ((fun i => z (Sum.inl i)), fun j => z (Sum.inr j)) := by fun_prop
  have hJ : Jm K b β = (gs (Pt K b ⊕ Unit)).map (fun z => ((fun p => dot (u p) z), β * z (Sum.inr ()))) := by
    unfold Jm
    rw [← gs_sum, Measure.map_map (measurable_jn β) ms]
    congr 1; funext z
    simp only [du]; rfl
  have m0 : Measurable fun z : Pt K b ⊕ Unit → ℝ => z (Sum.inr ()) := measurable_pi_apply _
  have m3 : Measurable fun z : Pt K b ⊕ Unit → ℝ => β * z (Sum.inr ()) := m0.const_mul β
  have mJ : Measurable fun z : Pt K b ⊕ Unit → ℝ => ((fun p => dot (u p) z), β * z (Sum.inr ())) :=
    mu.prodMk m3
  have hQ : (Jm K b β).map Prod.fst = (gs (Pt K b ⊕ Unit)).map (fun z p => dot (u p) z) := by
    rw [hJ, Measure.map_map measurable_fst mJ]; rfl
  have mg : Measurable fun q : (Pt K b → ℝ) × ℝ => (q.1, 1 / (1 + x) * ((∑ p, q.1 p) / n) + q.2) := by fun_prop
  rw [hQ]
  unfold PriceOfTable.gaussTarget
  rw [← hww, ← map_dot_prod_eq u w huw, Measure.map_map mg (mu.prodMk (measurable_dot w)), hJ]
  congr 1; funext z
  refine Prod.ext rfl ?_
  change β * z (Sum.inr ()) = 1 / (1 + x) * ((∑ p, dot (u p) z) / n) + dot w z
  have e3 : ∑ p, dot (u p) z = ∑ p, z (Sum.inl p) + n * (β * z (Sum.inr ())) := by
    simp only [du]
    rw [Finset.sum_add_distrib, ← hcard, Finset.sum_mul]; simp
  rw [e3, dw]; field_simp; ring

lemma lintegral_shift (β x : ℝ) (hx : 0 ≤ x) {𝒱 : Type*} [MeasurableSpace 𝒱] (ν' : Measure 𝒱) [IsProbabilityMeasure ν'] :
    ∫⁻ r, ENNReal.ofReal (x * r.1.2 ^ 2) ∂(Jm K b β).prod ν' = ENNReal.ofReal (x * β ^ 2) := by
  have mf : Measurable fun r : ((Pt K b → ℝ) × ℝ) × 𝒱 => ENNReal.ofReal (x * r.1.2 ^ 2) :=
    (((measurable_snd.comp measurable_fst).pow_const 2).const_mul x).ennreal_ofReal
  have mt : Measurable fun t : ℝ => ENNReal.ofReal (x * β ^ 2 * (t + 0) ^ 2) := by fun_prop
  have h1 := (mp_shift (K := K) (b := b) β ν').lintegral_comp mf
  have h2 := ((measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).comp
    (measurePreserving_fst (μ := gs Unit) (ν := (gs (Pt K b)).prod ν'))).lintegral_comp mt
  have h3 : ∀ t : ℝ, 0 ≤ x * β ^ 2 * (t + 0) ^ 2 := fun t => by positivity
  rw [← h1]
  refine Eq.trans (lintegral_congr fun r => congrArg ENNReal.ofReal ?_) (h2.trans ?_)
  · change x * (β * r.1 ()) ^ 2 = x * β ^ 2 * (r.1 () + 0) ^ 2
    ring
  · rw [← ofReal_integral_eq_lintegral_ofReal ((gauss_sq 1 0).1.const_mul _) (ae_of_all _ h3), integral_const_mul,
      (gauss_sq 1 0).2, NNReal.coe_one]
    congr 1; ring

end mix

section core
variable {K b : ℕ} {𝒰 : Type v} [MeasurableSpace 𝒰]

/-- Assembles a sample from readings and signs. -/
def zp (r : (Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰)) : (Pt K b → ℝ × Bool) × 𝒰 := ((fun p => (r.1 p, r.2.1 p)), r.2.2)

lemma measurable_zp : Measurable (zp : (Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰) → (Pt K b → ℝ × Bool) × 𝒰) := by
  have m1 : ∀ p, Measurable fun r : (Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰) => r.1 p := fun p =>
    (measurable_pi_apply p).comp measurable_fst
  have m2 : ∀ p, Measurable fun r : (Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰) => r.2.1 p := fun p =>
    (measurable_pi_apply p).comp (measurable_fst.comp measurable_snd)
  exact (Measurable.of_eval fun p => (m1 p).prodMk (m2 p)).prodMk (measurable_snd.comp measurable_snd)

lemma abs_sl_sub_le {x : ℝ} (hx : 0 < x) (m : ℝ) : |sl x m - m| ≤ x * m ^ 2 := by
  have h := abs_sin_sub_le (x * m)
  have e : sl x m - m = (Real.sin (x * m) - x * m) / x := by unfold sl; field_simp
  rw [e, abs_div, abs_of_pos hx, div_le_iff₀ hx]
  refine h.trans (le_of_eq ?_); ring

theorem width_core {n : ℝ} (hn : n = (K : ℝ) * b) (hn0 : 0 < n) {δ x : ℝ} (hx : 0 < x) (hδ : 0 < δ) {α W e₀ : ℝ}
    (hW : 0 ≤ W) (he : 0 < e₀) (ν : Measure 𝒰) [IsProbabilityMeasure ν] {A B : (Pt K b → ℝ × Bool) × 𝒰 → ℝ}
    (hA : Measurable A) (hB : Measurable B)
    (hcov : ∀ m : ℝ, 1 - α ≤ ((sampleLaw K b (Pn m)).prod ν).real {q | A q ≤ tg δ x m ∧ tg δ x m ≤ B q})
    (hwid : ∀ m : ℝ, ∫⁻ q, ENNReal.ofReal (B q - A q) ∂(sampleLaw K b (Pn m)).prod ν ≤ ENNReal.ofReal W) :
    2 * √(1 / (n * (1 + x))) * PriceOfTable.zq ((α + 1 / (n * e₀)) / 2)
      ≤ (δ * Real.exp (-(x ^ 2 / 2)))⁻¹ * W + 2 * e₀ := by
  obtain ⟨c, hc⟩ : ∃ c, c = δ * Real.exp (-(x ^ 2 / 2)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; have := Real.exp_pos (-(x ^ 2 / 2)); positivity
  have htg : ∀ m, tg δ x m = c * sl x m := fun m => by rw [hc]; rfl
  rw [← hc]
  obtain ⟨β, hβd⟩ : ∃ β, β = √(1 / (x * n)) := ⟨_, rfl⟩
  have hβ : β ^ 2 = 1 / (x * n) := by rw [hβd]; exact Real.sq_sqrt (by positivity)
  let ν' : Measure ((Pt K b → Bool) × 𝒰) := (coins K b).prod ν
  let S : Set (((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰)) :=
    {r | A (zp (r.1.1, r.2)) ≤ tg δ x r.1.2 ∧ tg δ x r.1.2 ≤ B (zp (r.1.1, r.2))}
  let A₁ : (Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰) → ℝ := fun r => c⁻¹ * A (zp r) - e₀
  let B₁ : (Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰) → ℝ := fun r => c⁻¹ * B (zp r) + e₀
  let S₁ : Set (((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰)) := {r | A₁ (r.1.1, r.2) ≤ r.1.2 ∧ r.1.2 ≤ B₁ (r.1.1, r.2)}
  let Bad : Set (((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰)) :=
    {r | ENNReal.ofReal e₀ ≤ ENNReal.ofReal (x * r.1.2 ^ 2)}
  have mpr : Measurable fun r : ((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰) => (r.1.1, r.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have mA : Measurable fun r : ((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰) => A (zp (r.1.1, r.2)) :=
    hA.comp (measurable_zp.comp mpr)
  have mB : Measurable fun r : ((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰) => B (zp (r.1.1, r.2)) :=
    hB.comp (measurable_zp.comp mpr)
  have mm : Measurable fun r : ((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰) => r.1.2 := measurable_snd.comp measurable_fst
  have mt : Measurable (tg δ x) := (measurable_sl x).const_mul _
  have mt' : Measurable fun r : ((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰) => tg δ x r.1.2 := mt.comp mm
  have hS : MeasurableSet S := (measurableSet_le mA mt').inter (measurableSet_le mt' mB)
  have mA₁ : Measurable A₁ := ((hA.comp measurable_zp).const_mul _).sub_const _
  have mB₁ : Measurable B₁ := ((hB.comp measurable_zp).const_mul _).add_const _
  have hmp := mp_shift (K := K) (b := b) β ν'
  have h1 : ENNReal.ofReal (1 - α) ≤ ((Jm K b β).prod ν') S := by
    rw [← hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply (hmp.measurable hS)]
    have e1 : ENNReal.ofReal (1 - α) = ∫⁻ _ζ : Unit → ℝ, ENNReal.ofReal (1 - α) ∂gs Unit := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [e1]
    refine lintegral_mono fun ζ => ?_
    have mT : MeasurableSet {q : (Pt K b → ℝ × Bool) × 𝒰 | A q ≤ tg δ x (β * ζ ()) ∧ tg δ x (β * ζ ()) ≤ B q} :=
      (measurableSet_le hA measurable_const).inter (measurableSet_le measurable_const hB)
    have h2 := (mp_inst (K := K) (b := b) (β * ζ ()) ν).measure_preimage mT.nullMeasurableSet
    have h3 : ENNReal.ofReal (1 - α) ≤ ((sampleLaw K b (Pn (β * ζ ()))).prod ν)
        {q | A q ≤ tg δ x (β * ζ ()) ∧ tg δ x (β * ζ ()) ≤ B q} := ENNReal.ofReal_le_of_le_toReal (hcov _)
    rw [← h2] at h3
    exact h3
  have h4 : ((Jm K b β).prod ν') Bad ≤ ENNReal.ofReal (1 / (n * e₀)) := by
    have mf : Measurable fun r : ((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰) => ENNReal.ofReal (x * r.1.2 ^ 2) :=
      ((mm.pow_const 2).const_mul x).ennreal_ofReal
    have h5 := meas_ge_le_lintegral_div (μ := (Jm K b β).prod ν') mf.aemeasurable
      (ε := ENNReal.ofReal e₀) (by simpa using he) ENNReal.ofReal_ne_top
    refine h5.trans ?_
    rw [lintegral_shift β x hx.le ν', ← ENNReal.ofReal_div_of_pos he, hβ]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
  have h6 : S ⊆ S₁ ∪ Bad := by
    rintro r ⟨a1, a2⟩
    by_cases hb : ENNReal.ofReal e₀ ≤ ENNReal.ofReal (x * r.1.2 ^ 2)
    · exact Or.inr hb
    · refine Or.inl ?_
      have h7 : x * r.1.2 ^ 2 < e₀ := by
        by_contra hge
        exact hb (ENNReal.ofReal_le_ofReal (not_lt.1 hge))
      have h8 := abs_le.1 ((abs_sl_sub_le hx r.1.2).trans h7.le)
      rw [htg] at a1 a2
      have a3 : c⁻¹ * A (zp (r.1.1, r.2)) ≤ sl x r.1.2 := by
        rw [inv_mul_le_iff₀ hc0]; exact a1
      have a4 : sl x r.1.2 ≤ c⁻¹ * B (zp (r.1.1, r.2)) := by
        rw [le_inv_mul_iff₀ hc0]; exact a2
      exact ⟨by change c⁻¹ * A (zp (r.1.1, r.2)) - e₀ ≤ _; linarith [h8.1, h8.2],
        by change _ ≤ c⁻¹ * B (zp (r.1.1, r.2)) + e₀; linarith [h8.1, h8.2]⟩
  have h9 : 1 - (α + 1 / (n * e₀)) ≤ ((Jm K b β).prod ν').real S₁ := by
    have k1 : 1 - α ≤ ((Jm K b β).prod ν').real S := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h1
    have k2 : ((Jm K b β).prod ν').real Bad ≤ 1 / (n * e₀) := ENNReal.toReal_le_of_le_ofReal (by positivity) h4
    have k3 := (measureReal_mono (μ := (Jm K b β).prod ν') h6 (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    linarith
  have hv : Real.toNNReal (1 / (n * (1 + x))) ≠ 0 := by
    have : 0 < 1 / (n * (1 + x)) := by positivity
    exact (Real.toNNReal_pos.2 this).ne'
  have iQ : IsProbabilityMeasure ((Jm K b β).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have mg : Measurable fun y : Pt K b → ℝ => 1 / (1 + x) * ((∑ p, y p) / n) := by fun_prop
  have hG : PriceOfTable.TVLe (Jm K b β) (PriceOfTable.gaussTarget ((Jm K b β).map Prod.fst)
      (fun y => 1 / (1 + x) * ((∑ p, y p) / n)) (Real.toNNReal (1 / (n * (1 + x))))) 0 := by
    rw [← Jm_gauss hn hn0 hx hβ]; exact PriceOfTable.TVLe.refl _ le_rfl
  have h10 := PriceOfTable.interval_width_lower_bound ((Jm K b β).map Prod.fst) ((Jm K b β).map Prod.fst) (Jm K b β) ν' mg hv
    (PriceOfTable.TVLe.refl _ le_rfl) hG mA₁ mB₁ h9
  rw [Real.coe_toNNReal _ (by positivity), add_zero, add_zero] at h10
  have h11 : ∫⁻ p, ENNReal.ofReal (B₁ p - A₁ p) ∂((Jm K b β).map Prod.fst).prod ν' ≤ ENNReal.ofReal (c⁻¹ * W + 2 * e₀) := by
    have mW : Measurable fun p => ENNReal.ofReal (B₁ p - A₁ p) := (mB₁.sub mA₁).ennreal_ofReal
    have p1 : MeasurePreserving (Prod.map Prod.fst id : ((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰) → _)
        ((Jm K b β).prod ν') (((Jm K b β).map Prod.fst).prod ν') :=
      MeasurePreserving.prod ⟨measurable_fst, rfl⟩ (MeasurePreserving.id ν')
    let G : (Unit → ℝ) × ((Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰)) → ℝ≥0∞ := fun a =>
      ENNReal.ofReal (B₁ ((fun p => a.2.1 p + β * a.1 ()), a.2.2) - A₁ ((fun p => a.2.1 p + β * a.1 ()), a.2.2))
    have mG : Measurable G := mW.comp (p1.comp hmp).measurable
    have p2 : ∫⁻ a, G a ∂(gs Unit).prod ((gs (Pt K b)).prod ν')
        = ∫⁻ p, ENNReal.ofReal (B₁ p - A₁ p) ∂((Jm K b β).map Prod.fst).prod ν' := (p1.comp hmp).lintegral_comp mW
    rw [← p2, lintegral_prod _ mG.aemeasurable]
    have e1 : ENNReal.ofReal (c⁻¹ * W + 2 * e₀) = ∫⁻ _ζ : Unit → ℝ, ENNReal.ofReal (c⁻¹ * W + 2 * e₀) ∂gs Unit := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [e1]
    refine lintegral_mono fun ζ => ?_
    have mBA : Measurable fun q : (Pt K b → ℝ × Bool) × 𝒰 => ENNReal.ofReal (B q - A q) := (hB.sub hA).ennreal_ofReal
    have q1 := (mp_inst (K := K) (b := b) (β * ζ ()) ν).lintegral_comp mBA
    have q2 := hwid (β * ζ ())
    rw [← q1] at q2
    have q3 : ∀ r : (Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰),
        ENNReal.ofReal (B₁ ((fun p => r.1 p + β * ζ ()), r.2) - A₁ ((fun p => r.1 p + β * ζ ()), r.2))
          ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (B (dat (β * ζ ()) (r.1, r.2.1), r.2.2) - A (dat (β * ζ ()) (r.1, r.2.1), r.2.2))
            + ENNReal.ofReal (2 * e₀) := by
      intro r
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) ENNReal.ofReal_add_le
      change (c⁻¹ * B (dat (β * ζ ()) (r.1, r.2.1), r.2.2) + e₀) - (c⁻¹ * A (dat (β * ζ ()) (r.1, r.2.1), r.2.2) - e₀) = _
      ring
    have q4 : ENNReal.ofReal (c⁻¹ * W + 2 * e₀) = ENNReal.ofReal c⁻¹ * ENNReal.ofReal W + ENNReal.ofReal (2 * e₀) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (inv_nonneg.2 hc0.le)]
    refine (lintegral_mono q3).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, q4]
    gcongr
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h10.trans h11)

end core

lemma exists_small {α ρ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hρ : ρ < 1) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ α + x < 1 ∧
      ρ * PriceOfTable.zq (α / 2) * √(1 + x ^ 2) * Real.exp (x ^ 2 / 2) + x < PriceOfTable.zq ((α + x) / 2) / √(1 + x) := by
  have hz : 0 < PriceOfTable.zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  let G : ℝ → ℝ := fun x => PriceOfTable.zq ((α + x) / 2) / √(1 + x)
    - (ρ * PriceOfTable.zq (α / 2) * √(1 + x ^ 2) * Real.exp (x ^ 2 / 2) + x)
  have c1 : ContinuousAt (fun x : ℝ => PriceOfTable.zq ((α + x) / 2)) 0 := by
    refine ContinuousAt.comp (g := PriceOfTable.zq) (f := fun x : ℝ => (α + x) / 2) ?_ (by fun_prop)
    simp only [add_zero]
    exact PriceOfTable.zq_continuousAt (by linarith) (by linarith)
  have hG : ContinuousAt G 0 := by
    refine (c1.div (by fun_prop) ?_).sub (by fun_prop)
    simp
  have hG0 : 0 < G 0 := by
    change 0 < PriceOfTable.zq ((α + 0) / 2) / √(1 + 0)
      - (ρ * PriceOfTable.zq (α / 2) * √(1 + 0 ^ 2) * Real.exp (0 ^ 2 / 2) + 0)
    norm_num
    nlinarith
  obtain ⟨d, hd, H⟩ := Metric.continuousAt_iff.1 hG (G 0) hG0
  obtain ⟨x, hx⟩ : ∃ x, x = min (d / 2) (min (1 / 2) ((1 - α) / 2)) := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  have x1 : x ≤ d / 2 := by rw [hx]; exact min_le_left _ _
  have x2 : x ≤ 1 / 2 := by rw [hx]; exact (min_le_right _ _).trans (min_le_left _ _)
  have x3 : x ≤ (1 - α) / 2 := by rw [hx]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨x, x0, by linarith, by linarith, ?_⟩
  have h2 := H (x := x) (by rw [Real.dist_eq, sub_zero, abs_of_pos x0]; linarith)
  rw [Real.dist_eq] at h2
  have h3 := (abs_lt.1 h2).1
  have h4 : 0 < G x := by linarith
  change 0 < PriceOfTable.zq ((α + x) / 2) / √(1 + x)
    - (ρ * PriceOfTable.zq (α / 2) * √(1 + x ^ 2) * Real.exp (x ^ 2 / 2) + x) at h4
  linarith

theorem not_fullOn {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ N : ℕ, ∀ κ : Const, ∀ σ : ℝ, 0 ≤ σ → σ ≤ σ₀ → ∀ b, N ≤ b → ¬ FullOn κ Plain σ α ρ b := by
  obtain ⟨ρ', hρd⟩ : ∃ ρ', ρ' = max ρ 0 := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ' := by rw [hρd]; exact le_max_right _ _
  have hρ1 : ρ' < 1 := by rw [hρd]; exact max_lt hρ one_pos
  have hρρ : ρ ≤ ρ' := by rw [hρd]; exact le_max_left _ _
  have hz : 0 < PriceOfTable.zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, hx1, hαx, hxx⟩ := exists_small h0 h1 hρ1
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = (1 / x + x)⁻¹ := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδd]; positivity
  have hδ1 : δ * (1 / x + x) ≤ 1 := by rw [hδd]; exact (inv_mul_cancel₀ (by positivity)).le
  refine ⟨δ * x, by positivity, max 2 ⌈1 / x ^ 4⌉₊, fun κ σ hσ0 hσ b hb H => ?_⟩
  have hb2 : 2 ≤ b := (le_max_left _ _).trans hb
  have hbx : 1 / x ^ 4 ≤ (b : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hb)
  obtain ⟨𝒰, _, ν, _, A, B, mA, mB, G₀⟩ := H (nullInst κ b hb2 hx hδ.le hδ1 0) rfl
  have G : ∀ m : ℝ, Plain (nullInst κ b hb2 hx hδ.le hδ1 m) → σ ^ 2 ≤ ((nullSpec κ.T δ x κ.K b).toCV κ.T).s2 (Pn m) →
      1 - α ≤ fullCover (nullInst κ b hb2 hx hδ.le hδ1 m) ν A B ∧ fullWidth (nullInst κ b hb2 hx hδ.le hδ1 m) ν A B
        ≤ ENNReal.ofReal (ρ * ruler (nullInst κ b hb2 hx hδ.le hδ1 m) α) := fun m =>
    @G₀ (Pn m) (inferInstanceAs (IsProbabilityMeasure (Pn m))) (null_hyp κ b hx hδ.le hδ1 (Pn m))
  have hK : 0 < κ.K := lt_of_lt_of_le two_pos κ.two_le_K
  have hK1 : (1 : ℝ) ≤ κ.K := by exact_mod_cast hK
  obtain ⟨n, hn⟩ : ∃ n, n = (κ.K : ℝ) * b := ⟨_, rfl⟩
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hn0 : 0 < n := by rw [hn]; positivity
  have hnb : (b : ℝ) ≤ n := by rw [hn]; nlinarith
  obtain ⟨s, hs⟩ : ∃ s, s = √n := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 hn0
  have hsn : s ^ 2 = n := by rw [hs]; exact Real.sq_sqrt hn0.le
  have hsx : 1 / x ^ 2 ≤ s := by
    rw [hs]
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) (hbx.trans hnb))
    rw [div_pow, one_pow, ← pow_mul]
  have key : ∀ m : ℝ,
      1 - α ≤ ((sampleLaw κ.K b (Pn m)).prod ν).real {q | A q ≤ tg δ x m ∧ tg δ x m ≤ B q} ∧
      ∫⁻ q, ENNReal.ofReal (B q - A q) ∂(sampleLaw κ.K b (Pn m)).prod ν
        ≤ ENNReal.ofReal (ρ' * (2 * PriceOfTable.zq (α / 2) * (δ * √(1 + x ^ 2) / s))) := by
    intro m
    obtain ⟨v1, v2⟩ := var_psi hx hδ.le hδ1 m
    have dD := null_Dn (T := κ.T) (b := b) hK hx hδ.le hδ1 m
    have dC := null_Cn (T := κ.T) (K := κ.K) (b := b) (δ := δ) (x := x) m
    have dS : ((nullSpec κ.T δ x κ.K b).toCV κ.T).s2 (Pn m) = ∫ z, (psi δ x z - tg δ x m) ^ 2 ∂Pn m := by
      have h2 := (s2_decomp κ.two_le_K (by omega : 1 ≤ b) (Pn m) ((nullSpec κ.T δ x κ.K b).toCV κ.T)
        (cond_bdd κ (nullInst κ b hb2 hx hδ.le hδ1 m))).1
      rw [h2, dC, dD, add_zero]
    have hpl : Plain (nullInst κ b hb2 hx hδ.le hδ1 m) :=
      ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    obtain ⟨g1, g2⟩ := G m hpl (by
      rw [dS]
      refine (pow_le_pow_left₀ hσ0 hσ 2).trans (le_trans (le_of_eq ?_) v1)
      ring)
    constructor
    · have e1 : fullCover (nullInst κ b hb2 hx hδ.le hδ1 m) ν A B
          = ((sampleLaw κ.K b (Pn m)).prod ν).real {q | A q ≤ tg δ x m ∧ tg δ x m ≤ B q} := by
        change ((sampleLaw κ.K b (Pn m)).prod ν).real
          {q | A q ≤ ((nullSpec κ.T δ x κ.K b).toCV κ.T).Rbar (Pn m) q.1
            ∧ ((nullSpec κ.T δ x κ.K b).toCV κ.T).Rbar (Pn m) q.1 ≤ B q} = _
        simp only [null_Rbar hK hx hδ.le hδ1 m]
      rw [← e1]; exact g1
    · refine le_trans g2 (ENNReal.ofReal_le_ofReal ?_)
      have e2 : ruler (nullInst κ b hb2 hx hδ.le hδ1 m) α
          = 2 * PriceOfTable.zq (α / 2) * √((∫ z, (psi δ x z - tg δ x m) ^ 2 ∂Pn m) / n) := by
        change 2 * PriceOfTable.zq (α / 2) * √(max (((nullSpec κ.T δ x κ.K b).toCV κ.T).Dn (Pn m))
          (((nullSpec κ.T δ x κ.K b).toCV κ.T).s2 (Pn m)) / ((κ.K : ℝ) * b)) = _
        rw [dS, dD, max_self, hn]
      rw [e2]
      have e3 : √((∫ z, (psi δ x z - tg δ x m) ^ 2 ∂Pn m) / n) ≤ δ * √(1 + x ^ 2) / s := by
        rw [Real.sqrt_div' _ hn0.le, ← hs]
        refine div_le_div_of_nonneg_right ?_ hs0.le
        refine (Real.sqrt_le_sqrt v2).trans (le_of_eq ?_)
        rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
      have e4 := Real.sqrt_nonneg ((∫ z, (psi δ x z - tg δ x m) ^ 2 ∂Pn m) / n)
      gcongr
  have hW : 0 ≤ ρ' * (2 * PriceOfTable.zq (α / 2) * (δ * √(1 + x ^ 2) / s)) := by positivity
  have hcore := width_core hn hn0 hx hδ hW (e₀ := x / s) (by positivity) ν mA mB (fun m => (key m).1) fun m => (key m).2
  have t1 : 1 / (n * (x / s)) ≤ x := by
    have e1 : n * (x / s) = s * x := by rw [← hsn]; field_simp
    rw [e1, div_le_iff₀ (by positivity)]
    have : 1 ≤ s * x ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hsx
    nlinarith
  have t2 : PriceOfTable.zq ((α + x) / 2) ≤ PriceOfTable.zq ((α + 1 / (n * (x / s))) / 2) :=
    zq_anti (by have : 0 < 1 / (n * (x / s)) := by positivity
                linarith) (by linarith) (by linarith)
  obtain ⟨q, hq⟩ : ∃ q, q = √(1 + x) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact Real.sqrt_pos.2 (by linarith)
  have t3 : √(1 / (n * (1 + x))) = 1 / (s * q) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_mul hn0.le, ← hs, ← hq]
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (x ^ 2 / 2) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have t4 : Real.exp (-(x ^ 2 / 2)) = E⁻¹ := by rw [hE, Real.exp_neg]
  rw [t3, t4] at hcore
  have t5 : 2 * (1 / (s * q)) * PriceOfTable.zq ((α + x) / 2)
      ≤ (δ * E⁻¹)⁻¹ * (ρ' * (2 * PriceOfTable.zq (α / 2) * (δ * √(1 + x ^ 2) / s))) + 2 * (x / s) :=
    (mul_le_mul_of_nonneg_left t2 (by positivity)).trans hcore
  have t6 : 2 * (1 / (s * q)) * PriceOfTable.zq ((α + x) / 2) = 2 / s * (PriceOfTable.zq ((α + x) / 2) / q) := by
    field_simp
  have t7 : (δ * E⁻¹)⁻¹ * (ρ' * (2 * PriceOfTable.zq (α / 2) * (δ * √(1 + x ^ 2) / s))) + 2 * (x / s)
      = 2 / s * (ρ' * PriceOfTable.zq (α / 2) * √(1 + x ^ 2) * E + x) := by
    field_simp
  rw [t6, t7] at t5
  have t8 := le_of_mul_le_mul_left t5 (by positivity)
  rw [← hq, ← hE] at hxx
  linarith

lemma sInf_eq_of {S : ℝ → Prop} {m : ℝ} (hlo : ∀ ρ : ℝ, S ρ → m ≤ ρ) (hup : ∀ ρ : ℝ, m < ρ → S ρ) : sInf {ρ : ℝ | S ρ} = m := by
  refine le_antisymm (le_of_forall_pos_le_add fun e he => ?_) (le_csInf ⟨m + 1, hup _ (by linarith)⟩ hlo)
  exact csInf_le ⟨m, hlo⟩ (hup (m + e) (by linarith))

theorem price_full (κ : Const) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {𝒞 : Inst.{0} κ → Prop} (hP : ∀ I, Plain I → 𝒞 I) :
    priceFull κ 𝒞 α = 1 := by
  refine sInf_eq_of (fun ρ hρ => ?_) fun ρ hρ σ hσ => ?_
  · by_contra hlt
    obtain ⟨σ₀, hσ₀, N₁, H₁⟩ := not_fullOn h0 h1 (not_le.1 hlt)
    obtain ⟨N₂, H₂⟩ := hρ σ₀ hσ₀
    exact H₁ κ σ₀ hσ₀.le le_rfl (max N₁ N₂) (le_max_left _ _) (fullOn_sub hP (H₂ _ (le_max_right _ _)))
  · obtain ⟨N, H⟩ := fullOn_upper κ hσ h0 h1 hρ
    exact ⟨N, fun b hb => fullOn_sub (fun _ _ => trivial) (H b hb)⟩

end NetPrice
