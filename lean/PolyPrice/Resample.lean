import PolyPrice.Defs
import NetPrice.Law
import Mathlib.MeasureTheory.Function.Jacobian
/-! # Replacing the target by a Gaussian approximation, for measurable confidence sets -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice

section

/-- Pointwise remainder of the change of variables. -/
noncomputable def pushErr (t d z : ℝ) : ℝ := (1 - t) + min 1 (|z| * |d| + d ^ 2 / 2)

lemma pushErr_nonneg {t : ℝ} (ht : t ≤ 1) (d z : ℝ) : 0 ≤ pushErr t d z := by
  unfold pushErr
  have : 0 ≤ min 1 (|z| * |d| + d ^ 2 / 2) := le_min zero_le_one (by positivity)
  linarith

lemma pushErr_le {t : ℝ} {M : ℝ} (hM : 1 ≤ M) (d z : ℝ) :
    pushErr t d z ≤ (1 - t) + z ^ 2 / M ^ 2 + (M + 1) * |d| := by
  have hM0 : 0 < M := by linarith
  have h1 : 0 ≤ z ^ 2 / M ^ 2 := by positivity
  have h2 : 0 ≤ (M + 1) * |d| := by positivity
  have key : min 1 (|z| * |d| + d ^ 2 / 2) ≤ z ^ 2 / M ^ 2 + (M + 1) * |d| := by
    by_cases hz : M ≤ |z|
    · refine (min_le_left _ _).trans ?_
      have : 1 ≤ z ^ 2 / M ^ 2 := by
        rw [le_div_iff₀ (by positivity), one_mul, ← sq_abs z]
        exact pow_le_pow_left₀ hM0.le hz 2
      linarith
    · by_cases hd : |d| ≤ 2
      · refine (min_le_right _ _).trans ?_
        have h3 : |z| * |d| ≤ M * |d| := mul_le_mul_of_nonneg_right (not_le.1 hz).le (abs_nonneg _)
        have h4 : d ^ 2 / 2 ≤ |d| := by rw [← sq_abs]; nlinarith [abs_nonneg d]
        have h5 : (M + 1) * |d| = M * |d| + |d| := by ring
        linarith
      · refine (min_le_left _ _).trans ?_
        have h3 : 2 * 2 ≤ (M + 1) * |d| := mul_le_mul (by linarith) (not_le.1 hd).le (by norm_num) (by linarith)
        linarith
  unfold pushErr
  linarith

lemma pdf_push {t z y : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    gaussianPDFReal 0 1 z ≤ t * gaussianPDFReal 0 1 y + pushErr t (y - z) z * gaussianPDFReal 0 1 z := by
  have hp : 0 < gaussianPDFReal 0 1 z := gaussianPDFReal_pos _ _ _ one_ne_zero
  have e : gaussianPDFReal 0 1 y = gaussianPDFReal 0 1 z * Real.exp (-((y ^ 2 - z ^ 2) / 2)) := by
    unfold gaussianPDFReal
    have h : -(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) = -(z - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) + -((y ^ 2 - z ^ 2) / 2) := by
      simp only [NNReal.coe_one]; ring
    rw [h, Real.exp_add]; ring
  obtain ⟨w, hw⟩ : ∃ w, w = |z| * |y - z| + (y - z) ^ 2 / 2 := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have h2 : (y ^ 2 - z ^ 2) / 2 ≤ w := by
    have h3 : (y ^ 2 - z ^ 2) / 2 = z * (y - z) + (y - z) ^ 2 / 2 := by ring
    rw [h3, hw]
    have h4 := le_abs_self (z * (y - z))
    rw [abs_mul] at h4
    linarith
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-((y ^ 2 - z ^ 2) / 2)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hE1 : 1 - w ≤ E := by
    have := Real.add_one_le_exp (-((y ^ 2 - z ^ 2) / 2))
    rw [← hE] at this
    linarith
  have key : 1 ≤ t * E + pushErr t (y - z) z := by
    unfold pushErr
    rw [← hw]
    by_cases hw1 : 1 ≤ w
    · rw [min_eq_left hw1]
      have := mul_nonneg h0 hE0.le
      linarith
    · rw [min_eq_right (not_le.1 hw1).le]
      have h5 := mul_le_mul_of_nonneg_left hE1 h0
      have h6 : t * w ≤ w := mul_le_of_le_one_left hw0 h1
      nlinarith
  rw [e, ← hE]
  have := mul_le_mul_of_nonneg_left key hp.le
  nlinarith

theorem gaussianReal_push_le {T T' : ℝ → ℝ} (hd : ∀ z, HasDerivAt T (T' z) z) (hi : Function.Injective T)
    (h0 : ∀ z, 0 ≤ T' z) (h1 : ∀ z, T' z ≤ 1) (mT' : Measurable T') {B : Set ℝ} (hB : MeasurableSet B) :
    gaussianReal 0 1 (T ⁻¹' B)
      ≤ gaussianReal 0 1 B + ∫⁻ z, ENNReal.ofReal (pushErr (T' z) (T z - z) z) ∂gaussianReal 0 1 := by
  have cT : Continuous T := continuous_iff_continuousAt.2 fun z => (hd z).continuousAt
  have mS : MeasurableSet (T ⁻¹' B) := cT.measurable hB
  have mpdf : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF 0 1
  have merr : Measurable fun z => ENNReal.ofReal (pushErr (T' z) (T z - z) z) := by
    have : Measurable fun z => pushErr (T' z) (T z - z) z := by
      unfold pushErr
      have m1 : Measurable T := cT.measurable
      fun_prop
    exact this.ennreal_ofReal
  have e1 : ∫⁻ y in T '' (T ⁻¹' B), gaussianPDF 0 1 y
      = ∫⁻ z in T ⁻¹' B, ENNReal.ofReal |T' z| * gaussianPDF 0 1 (T z) :=
    lintegral_image_eq_lintegral_abs_deriv_mul mS (fun z _ => (hd z).hasDerivWithinAt) hi.injOn _
  have e2 : ∫⁻ z, ENNReal.ofReal (pushErr (T' z) (T z - z) z) ∂gaussianReal 0 1
      = ∫⁻ z, gaussianPDF 0 1 z * ENNReal.ofReal (pushErr (T' z) (T z - z) z) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ mpdf merr]
    rfl
  have hpt : ∀ z, gaussianPDF 0 1 z ≤ ENNReal.ofReal |T' z| * gaussianPDF 0 1 (T z)
      + gaussianPDF 0 1 z * ENNReal.ofReal (pushErr (T' z) (T z - z) z) := by
    intro z
    unfold gaussianPDF
    rw [abs_of_nonneg (h0 z), ← ENNReal.ofReal_mul (h0 z), ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_add (mul_nonneg (h0 z) (gaussianPDFReal_nonneg _ _ _))
        (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (pushErr_nonneg (h1 z) _ _))]
    refine ENNReal.ofReal_le_ofReal ((pdf_push (y := T z) (h0 z) (h1 z)).trans (le_of_eq ?_))
    ring
  rw [gaussianReal_apply _ one_ne_zero, gaussianReal_apply _ one_ne_zero, e2]
  calc ∫⁻ z in T ⁻¹' B, gaussianPDF 0 1 z
      ≤ ∫⁻ z in T ⁻¹' B, (ENNReal.ofReal |T' z| * gaussianPDF 0 1 (T z)
          + gaussianPDF 0 1 z * ENNReal.ofReal (pushErr (T' z) (T z - z) z)) := lintegral_mono hpt
    _ = (∫⁻ z in T ⁻¹' B, ENNReal.ofReal |T' z| * gaussianPDF 0 1 (T z))
          + ∫⁻ z in T ⁻¹' B, gaussianPDF 0 1 z * ENNReal.ofReal (pushErr (T' z) (T z - z) z) :=
        lintegral_add_right _ (mpdf.mul merr)
    _ ≤ _ := by
        refine add_le_add ?_ (setLIntegral_le_lintegral _ _)
        rw [← e1]
        exact lintegral_mono_set (Set.image_preimage_subset T B)

end

section
variable {ι : Type*} [Fintype ι]

/-- Replaces the component of `X` along the unit direction `u` by a new value `z`. -/
noncomputable def rsp (u : ι → ℝ) (q : (ι → ℝ) × ℝ) : ι → ℝ := fun i => q.1 i + (q.2 - dot u q.1) * u i

lemma measurable_rsp (u : ι → ℝ) : Measurable (rsp u) := by
  refine Measurable.of_eval fun i => ?_
  unfold rsp
  have m1 : Measurable fun q : (ι → ℝ) × ℝ => dot u q.1 := (measurable_dot u).comp measurable_fst
  fun_prop

theorem mp_rsp {u : ι → ℝ} (hu : dot u u = 1) :
    MeasurePreserving (rsp u) ((gs ι).prod (gaussianReal 0 1)) (gs ι) := by
  classical
  refine ⟨measurable_rsp u, ?_⟩
  have hu1 : (gs Unit).map (fun z => z ()) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).map_eq
  have mu : Measurable fun z : Unit → ℝ => z () := measurable_pi_apply ()
  have ms : Measurable fun x : ι ⊕ Unit → ℝ => ((fun i => x (Sum.inl i)), fun j => x (Sum.inr j)) := by fun_prop
  have h1 : (gs ι).prod (gaussianReal 0 1) = (gs (ι ⊕ Unit)).map (fun x => ((fun i => x (Sum.inl i)), x (Sum.inr ()))) := by
    have h2 := Measure.map_prod_map (gs ι) (gs Unit) measurable_id mu
    rw [Measure.map_id, hu1, ← gs_sum, Measure.map_map (measurable_id.prodMap mu) ms] at h2
    exact h2
  have mh : Measurable fun x : ι ⊕ Unit → ℝ => ((fun i => x (Sum.inl i)), x (Sum.inr ())) := by fun_prop
  let R : ι → ι ⊕ Unit → ℝ := fun i => Sum.elim (fun j => (if j = i then 1 else 0) + (-u i) * u j) (fun _ => u i)
  have h3 := map_dot_eq R (fun i j => if j = i then (1 : ℝ) else 0) (fun s t => by
    show dot (R s) (R t) = _
    rw [dot_sum_type]
    simp only [R, Sum.elim_inl, Sum.elim_inr]
    rw [dot_add_left, dot_single, dot_smul_left, dot_add_right, dot_smul_right, hu, dot_comm u, dot_single, dot_single]
    simp only [dot, univ_unique, sum_singleton]
    ring)
  have e1 : (fun x : ι ⊕ Unit → ℝ => fun t => dot (R t) x)
      = rsp u ∘ fun x => ((fun i => x (Sum.inl i)), x (Sum.inr ())) := by
    funext x i
    show dot (R i) x = x (Sum.inl i) + (x (Sum.inr ()) - dot u fun i => x (Sum.inl i)) * u i
    rw [dot_sum_type]
    simp only [R, Sum.elim_inl, Sum.elim_inr]
    rw [dot_add_left, dot_single, dot_smul_left]
    simp only [dot, univ_unique, sum_singleton]
    ring
  have e2 : (fun (x : ι → ℝ) t => dot (fun j => if j = t then (1 : ℝ) else 0) x) = id := by
    funext x t; exact dot_single t x
  rw [h1, Measure.map_map (measurable_rsp u) mh, ← e1, h3, e2, Measure.map_id]

end

section
variable {Ω X 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace 𝒰]

lemma set_move_one {μ : Measure Ω} [IsProbabilityMeasure μ] {R : Ω × ℝ → Ω}
    (hR : MeasurePreserving R (μ.prod (gaussianReal 0 1)) μ) {t : Ω → X} (mt : Measurable t) {g RH q : Ω → ℝ}
    (mg : Measurable g) (mRH : Measurable RH) (mq : Measurable q) (ht : ∀ f z, t (R (f, z)) = t f)
    {a : Ω → ℝ} {c : ℝ} (hc : c ≠ 0) (hg : ∀ f z, g (R (f, z)) = a f + c * z)
    (hd : ∀ f z, HasDerivAt (fun z => RH (R (f, z))) (c * q (R (f, z))) z)
    (hi : ∀ f, Function.Injective fun z => RH (R (f, z))) (q0 : ∀ f, 0 ≤ q f) (q1 : ∀ f, q f ≤ 1)
    {M : ℝ} (hM : 1 ≤ M) {C : Set (X × ℝ)} (hC : MeasurableSet C) :
    μ {f | (t f, RH f) ∈ C} ≤ μ {f | (t f, g f) ∈ C}
      + (∫⁻ f, ENNReal.ofReal (1 - q f) ∂μ + ENNReal.ofReal (1 / M ^ 2)
        + ENNReal.ofReal ((M + 1) / |c|) * ∫⁻ f, ENNReal.ofReal |RH f - g f| ∂μ) := by
  have hc0 : 0 < |c| := abs_pos.2 hc
  have mS1 : MeasurableSet {f | (t f, RH f) ∈ C} := (mt.prodMk mRH) hC
  have mS2 : MeasurableSet {f | (t f, g f) ∈ C} := (mt.prodMk mg) hC
  have s1 := hR.measure_preimage mS1.nullMeasurableSet
  have s2 := hR.measure_preimage mS2.nullMeasurableSet
  rw [← s1, ← s2, Measure.prod_apply (hR.measurable mS1), Measure.prod_apply (hR.measurable mS2)]
  have hpt : ∀ f, gaussianReal 0 1 (Prod.mk f ⁻¹' (R ⁻¹' {f | (t f, RH f) ∈ C}))
      ≤ gaussianReal 0 1 (Prod.mk f ⁻¹' (R ⁻¹' {f | (t f, g f) ∈ C}))
        + ∫⁻ z, ENNReal.ofReal (pushErr (q (R (f, z))) ((RH (R (f, z)) - g (R (f, z))) / c) z) ∂gaussianReal 0 1 := by
    intro f
    let T : ℝ → ℝ := fun z => (RH (R (f, z)) - a f) / c
    have hT : ∀ z, HasDerivAt T (q (R (f, z))) z := fun z => by
      have h := ((hd f z).sub_const (a f)).div_const c
      rwa [mul_div_cancel_left₀ _ hc] at h
    have hTi : Function.Injective T := fun z z' h => hi f (by
      have h1 : (RH (R (f, z)) - a f) / c = (RH (R (f, z')) - a f) / c := h
      have h2 := (div_left_inj₀ hc).1 h1
      show RH (R (f, z)) = RH (R (f, z'))
      linarith)
    have mfz : Measurable fun z : ℝ => R (f, z) := hR.measurable.comp measurable_prodMk_left
    have mB : MeasurableSet {y : ℝ | (t f, a f + c * y) ∈ C} := by
      have : Measurable fun y : ℝ => (t f, a f + c * y) := by fun_prop
      exact this hC
    have h := gaussianReal_push_le hT hTi (fun z => q0 _) (fun z => q1 _) (mq.comp mfz) mB
    have a1 : T ⁻¹' {y : ℝ | (t f, a f + c * y) ∈ C} = Prod.mk f ⁻¹' (R ⁻¹' {f | (t f, RH f) ∈ C}) := by
      ext z
      show (t f, a f + c * ((RH (R (f, z)) - a f) / c)) ∈ C ↔ (t (R (f, z)), RH (R (f, z))) ∈ C
      rw [ht, mul_div_cancel₀ _ hc, add_sub_cancel]
    have a2 : {y : ℝ | (t f, a f + c * y) ∈ C} = Prod.mk f ⁻¹' (R ⁻¹' {f | (t f, g f) ∈ C}) := by
      ext z
      show (t f, a f + c * z) ∈ C ↔ (t (R (f, z)), g (R (f, z))) ∈ C
      rw [ht, hg]
    have a3 : ∀ z, T z - z = (RH (R (f, z)) - g (R (f, z))) / c := fun z => by
      show (RH (R (f, z)) - a f) / c - z = _
      rw [hg]
      field_simp
      ring
    rw [a1, a2] at h
    simp only [a3] at h
    exact h
  have mer : Measurable fun w : Ω × ℝ => ENNReal.ofReal (pushErr (q (R w)) ((RH (R w) - g (R w)) / c) w.2) := by
    have m1 := mq.comp hR.measurable
    have m2 := (mRH.sub mg).comp hR.measurable
    have : Measurable fun w : Ω × ℝ => pushErr (q (R w)) ((RH (R w) - g (R w)) / c) w.2 := by
      unfold pushErr
      have m3 : Measurable fun w : Ω × ℝ => (RH (R w) - g (R w)) / c := m2.div_const c
      exact ((measurable_const.sub m1).add (measurable_const.min ((measurable_snd.abs.mul m3.abs).add
        ((m3.pow_const 2).div_const 2))))
    exact this.ennreal_ofReal
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (measurable_measure_prodMk_left (hR.measurable mS2))]
  refine add_le_add le_rfl ?_
  rw [← lintegral_prod _ mer.aemeasurable]
  have m1 : Measurable fun f => ENNReal.ofReal (1 - q f) := (measurable_const.sub mq).ennreal_ofReal
  have m2 : Measurable fun f => ENNReal.ofReal |RH f - g f| := (mRH.sub mg).abs.ennreal_ofReal
  have hpt2 : ∀ w : Ω × ℝ, ENNReal.ofReal (pushErr (q (R w)) ((RH (R w) - g (R w)) / c) w.2)
      ≤ ENNReal.ofReal (1 - q (R w)) + ENNReal.ofReal (w.2 ^ 2 / M ^ 2)
        + ENNReal.ofReal ((M + 1) / |c|) * ENNReal.ofReal |RH (R w) - g (R w)| := by
    intro w
    have b1 : 0 ≤ 1 - q (R w) := by linarith [q1 (R w)]
    have b2 : 0 ≤ w.2 ^ 2 / M ^ 2 := by positivity
    have b3 : 0 ≤ (M + 1) / |c| := by positivity
    rw [← ENNReal.ofReal_mul b3, ← ENNReal.ofReal_add b1 b2, ← ENNReal.ofReal_add (add_nonneg b1 b2) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((pushErr_le hM _ _).trans (le_of_eq ?_))
    rw [abs_div]
    ring
  refine (lintegral_mono hpt2).trans (le_of_eq ?_)
  have m1' : Measurable fun w : Ω × ℝ => ENNReal.ofReal (1 - q (R w)) := m1.comp hR.measurable
  have m2' : Measurable fun w : Ω × ℝ => ENNReal.ofReal |RH (R w) - g (R w)| := m2.comp hR.measurable
  have m3' : Measurable fun w : Ω × ℝ => ENNReal.ofReal (w.2 ^ 2 / M ^ 2) := by fun_prop
  have j1 : ∫⁻ w : Ω × ℝ, (ENNReal.ofReal (1 - q (R w)) + ENNReal.ofReal (w.2 ^ 2 / M ^ 2)
        + ENNReal.ofReal ((M + 1) / |c|) * ENNReal.ofReal |RH (R w) - g (R w)|) ∂μ.prod (gaussianReal 0 1)
      = ∫⁻ w : Ω × ℝ, (ENNReal.ofReal (1 - q (R w)) + ENNReal.ofReal (w.2 ^ 2 / M ^ 2)) ∂μ.prod (gaussianReal 0 1)
        + ∫⁻ w : Ω × ℝ, ENNReal.ofReal ((M + 1) / |c|) * ENNReal.ofReal |RH (R w) - g (R w)| ∂μ.prod (gaussianReal 0 1) :=
    lintegral_add_left (m1'.add m3') _
  have j2 : ∫⁻ w : Ω × ℝ, (ENNReal.ofReal (1 - q (R w)) + ENNReal.ofReal (w.2 ^ 2 / M ^ 2)) ∂μ.prod (gaussianReal 0 1)
      = ∫⁻ w : Ω × ℝ, ENNReal.ofReal (1 - q (R w)) ∂μ.prod (gaussianReal 0 1)
        + ∫⁻ w : Ω × ℝ, ENNReal.ofReal (w.2 ^ 2 / M ^ 2) ∂μ.prod (gaussianReal 0 1) := lintegral_add_left m1' _
  have j3 : ∫⁻ w : Ω × ℝ, ENNReal.ofReal (1 - q (R w)) ∂μ.prod (gaussianReal 0 1) = ∫⁻ f, ENNReal.ofReal (1 - q f) ∂μ :=
    hR.lintegral_comp m1
  have j4 : ∫⁻ w : Ω × ℝ, ENNReal.ofReal |RH (R w) - g (R w)| ∂μ.prod (gaussianReal 0 1) = ∫⁻ f, ENNReal.ofReal |RH f - g f| ∂μ :=
    hR.lintegral_comp m2
  rw [j1, j2, lintegral_const_mul _ m2', j3, j4]
  congr 2
  -- `E ζ²/M² = 1/M²`
  have e1 : ∫⁻ w : Ω × ℝ, ENNReal.ofReal (w.2 ^ 2 / M ^ 2) ∂μ.prod (gaussianReal 0 1)
      = ∫⁻ z, ENNReal.ofReal (z ^ 2 / M ^ 2) ∂gaussianReal 0 1 :=
    measurePreserving_snd.lintegral_comp (f := fun z : ℝ => ENNReal.ofReal (z ^ 2 / M ^ 2)) (by fun_prop)
  have hsq : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have i1 : Integrable (fun z : ℝ => z ^ 2 / M ^ 2) (gaussianReal 0 1) := (hsq.integrable_sq).div_const _
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun z => by positivity), integral_div]
  congr 2
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa using h

theorem set_move {μ : Measure Ω} [IsProbabilityMeasure μ] {R : Ω × ℝ → Ω}
    (hR : MeasurePreserving R (μ.prod (gaussianReal 0 1)) μ) {t : Ω → X} (mt : Measurable t) {g RH q : Ω → ℝ}
    (mg : Measurable g) (mRH : Measurable RH) (mq : Measurable q) (ht : ∀ f z, t (R (f, z)) = t f)
    {a : Ω → ℝ} {c : ℝ} (hc : c ≠ 0) (hg : ∀ f z, g (R (f, z)) = a f + c * z)
    (hd : ∀ f z, HasDerivAt (fun z => RH (R (f, z))) (c * q (R (f, z))) z)
    (hi : ∀ f, Function.Injective fun z => RH (R (f, z))) (q0 : ∀ f, 0 ≤ q f) (q1 : ∀ f, q f ≤ 1)
    {M : ℝ} (hM : 1 ≤ M) (ν : Measure 𝒰) [IsProbabilityMeasure ν] {C : Set ((X × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    (μ.prod ν) {w | ((t w.1, w.2), RH w.1) ∈ C} ≤ (μ.prod ν) {w | ((t w.1, w.2), g w.1) ∈ C}
      + (∫⁻ f, ENNReal.ofReal (1 - q f) ∂μ + ENNReal.ofReal (1 / M ^ 2)
        + ENNReal.ofReal ((M + 1) / |c|) * ∫⁻ f, ENNReal.ofReal |RH f - g f| ∂μ) := by
  obtain ⟨E, hE⟩ : ∃ E, E = ∫⁻ f, ENNReal.ofReal (1 - q f) ∂μ + ENNReal.ofReal (1 / M ^ 2)
        + ENNReal.ofReal ((M + 1) / |c|) * ∫⁻ f, ENNReal.ofReal |RH f - g f| ∂μ := ⟨_, rfl⟩
  have m1 : Measurable fun w : Ω × 𝒰 => ((t w.1, w.2), RH w.1) :=
    ((mt.comp measurable_fst).prodMk measurable_snd).prodMk (mRH.comp measurable_fst)
  have m2 : Measurable fun w : Ω × 𝒰 => ((t w.1, w.2), g w.1) :=
    ((mt.comp measurable_fst).prodMk measurable_snd).prodMk (mg.comp measurable_fst)
  rw [← hE]
  have e1 := Measure.prod_apply_symm (μ := μ) (ν := ν) (m1 hC)
  have e2 := Measure.prod_apply_symm (μ := μ) (ν := ν) (m2 hC)
  refine (le_of_eq e1).trans (le_trans ?_ (add_le_add (le_of_eq e2.symm) le_rfl))
  have hu : ∀ u : 𝒰, μ ((fun f => (f, u)) ⁻¹' ((fun w : Ω × 𝒰 => ((t w.1, w.2), RH w.1)) ⁻¹' C))
      ≤ μ ((fun f => (f, u)) ⁻¹' ((fun w : Ω × 𝒰 => ((t w.1, w.2), g w.1)) ⁻¹' C)) + E := by
    intro u
    have mC : MeasurableSet {p : X × ℝ | ((p.1, u), p.2) ∈ C} := by
      have : Measurable fun p : X × ℝ => ((p.1, u), p.2) := by fun_prop
      exact this hC
    rw [hE]
    exact set_move_one hR mt mg mRH mq ht hc hg hd hi q0 q1 hM mC
  refine (lintegral_mono hu).trans (le_of_eq ?_)
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

end
end PolyPrice
