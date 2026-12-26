import Secret.RecGrad
import Secret.Main
/-! # The class block from two independent pieces: growth of derivatives and moments of the read-out

The training objective of step `t` is one polynomial `pot` of a linear read-out `readC` of the
parameters. `DerivBlock` bounds the derivatives of the polynomial free of the dimension;
`ReadMomentBlock` bounds the moments of the read-out. `classBlock_of` derives the class block for
the linear margin loss. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec LSpec LHypP stackNorm)
open NetPrice (gs dot)
open scoped ENNReal NNReal

namespace Secret
variable {K b d : ℕ}

/-- Read-out space: all parameters and three numbers. -/
abbrev RE (d : ℕ) := EuclideanSpace ℝ ((Fin d ⊕ Fin d) ⊕ Fin 3)

theorem fst_add (v : Fin d → ℝ) (θ η : Par d) : dot v (fstP (θ + η)) = dot v (fstP θ) + dot v (fstP η) :=
  NetPrice.dot_add_right v (fstP θ) (fstP η)

theorem snd_add (v : Fin d → ℝ) (θ η : Par d) : dot v (sndP (θ + η)) = dot v (sndP θ) + dot v (sndP η) :=
  NetPrice.dot_add_right v (sndP θ) (sndP η)

theorem fst_smul (v : Fin d → ℝ) (c : ℝ) (θ : Par d) : dot v (fstP (c • θ)) = c * dot v (fstP θ) :=
  NetPrice.dot_smul_right c v (fstP θ)

theorem snd_smul (v : Fin d → ℝ) (c : ℝ) (θ : Par d) : dot v (sndP (c • θ)) = c * dot v (sndP θ) :=
  NetPrice.dot_smul_right c v (sndP θ)

theorem form1_add (y : Hid K d → ℝ) (v : Fin d → ℝ) (θ η : Par d) :
    form1 y v (fstP (θ + η)) = form1 y v (fstP θ) + form1 y v (fstP η) := by
  have e : ∀ j, fstP (θ + η) j = fstP θ j + fstP η j := fun j => rfl
  unfold form1
  simp only [e, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem form1_smul (y : Hid K d → ℝ) (v : Fin d → ℝ) (c : ℝ) (θ : Par d) :
    form1 y v (fstP (c • θ)) = c * form1 y v (fstP θ) := by
  have e : ∀ j, fstP (c • θ) j = c * fstP θ j := fun j => rfl
  unfold form1
  simp only [e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The linear read-out `θ = (a, w) ↦ (a, w, ⟨x, a⟩, ⟨x, w⟩, form1 y x' a)`. -/
noncomputable def readL (y : Hid K d → ℝ) (z : Raw d) : Par d →ₗ[ℝ] RE d where
  toFun θ := WithLp.toLp 2 (Sum.elim (fun i => θ i) ![dot z.1 (fstP θ), dot z.1 (sndP θ), form1 y z.2 (fstP θ)])
  map_add' θ η := by
    ext i
    rcases i with i | i
    · rfl
    · fin_cases i
      · exact fst_add z.1 θ η
      · exact snd_add z.1 θ η
      · exact form1_add y z.2 θ η
  map_smul' c θ := by
    ext i
    rcases i with i | i
    · rfl
    · fin_cases i
      · exact fst_smul z.1 c θ
      · exact snd_smul z.1 c θ
      · exact form1_smul y z.2 c θ

/-- The read-out as a continuous linear map. -/
noncomputable def readC (y : Hid K d → ℝ) (z : Raw d) : Par d →L[ℝ] RE d := LinearMap.toContinuousLinearMap (readL y z)

theorem readC_apply (y : Hid K d → ℝ) (z : Raw d) (θ : Par d) :
    readC y z θ = WithLp.toLp 2 (Sum.elim (fun i => θ i) ![dot z.1 (fstP θ), dot z.1 (sndP θ), form1 y z.2 (fstP θ)]) := rfl

/-- First block of a read-out. -/
def eA (e : RE d) : Fin d → ℝ := fun i => e (Sum.inl (Sum.inl i))
/-- Output block of a read-out. -/
def eW (e : RE d) : Fin d → ℝ := fun i => e (Sum.inl (Sum.inr i))

/-- The training objective of step `t` as a polynomial of the read-out; it does not depend on the
example. -/
noncomputable def pot (hard : Bool) (tstar : ℕ) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (t : ℕ) (e : RE d) : ℝ :=
  -((√(κ : ℝ) * tstar)⁻¹ * e (Sum.inr 0)) - if t = tstar then
    √(1 - e0) * ((√(K : ℝ))⁻¹ * ∑ s, tform h.1 (tagOf hard s) (slot (eA e) (eW e) s)) + √e0 * form0 h.1 (eW e) (eA e)
      + (κ : ℝ) ^ (-(3 / 4) : ℝ) * (e (Sum.inr 2) * e (Sum.inr 1))
      + (κ : ℝ) ^ (3 / 4 : ℝ) * (dot (sig h.1) (eA e) * dot (meanOf h.2) (eW e)) else 0

theorem pot_read (hard : Bool) (tstar : ℕ) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (t : ℕ) (z : Raw d) (θ : Par d) :
    pot hard tstar e0 κ h t (readC h.1 z θ) = (member hard tstar e0 κ h).obj t z θ := rfl

/-- **Derivatives.** Under the norm bounds, the gradient of the polynomial and its first three
derivatives grow at most polynomially, with constants free of the dimension. -/
def DerivBlock : Prop :=
  ∀ K tstar κ : ℕ, 2 ≤ K → 1 ≤ tstar → 1 ≤ κ → ∀ e0 B : ℝ, 0 < e0 → e0 ≤ 1 → ∃ (c : ℕ) (C : ℝ), ∀ (d : ℕ) (hard : Bool) (h : Secrets K d),
    NormGood B h → ∀ t : ℕ, ContDiff ℝ 4 (pot hard tstar e0 κ h t) ∧
      ∀ e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (gradient (pot hard tstar e0 κ h t)) e‖ ≤ C * (1 + ‖e‖) ^ c

/-- **Moments of the read-out.** Directional moments at one example, and moments of the operator
norm of the stacked read-outs of the whole sample, with constants free of `b`. -/
def ReadMomentBlock : Prop :=
  ∀ K κ : ℕ, 2 ≤ K → 1 ≤ κ → ∀ B : ℝ, ∃ Cp : ℕ → ℝ, ∀ b : ℕ, 2 ≤ b → ∀ h : Secrets K (dim K b κ), NormGood B h → ∀ q : ℕ,
    (∀ ϑ : Par (dim K b κ), Integrable (fun z => ‖readC h.1 z ϑ‖ ^ q) (pop (meanOf h.2)) ∧
      ∫ z, ‖readC h.1 z ϑ‖ ^ q ∂pop (meanOf h.2) ≤ Cp q * ‖ϑ‖ ^ q) ∧
    Integrable (fun x : Pt K b → Raw (dim K b κ) => stackNorm (readC h.1) x ^ q) (sampleLaw K b (pop (meanOf h.2))) ∧
      ∫ x : Pt K b → Raw (dim K b κ), stackNorm (readC h.1) x ^ q ∂sampleLaw K b (pop (meanOf h.2)) ≤ Cp q * √((K : ℝ) * b) ^ q

theorem measurable_readC (y : Hid K d → ℝ) (θ : Par d) : Measurable fun z : Raw d => readC y z θ := by
  simp only [readC_apply]
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => ?_)
  rcases i with i | i
  · exact measurable_const
  · fin_cases i
    · exact NetPrice.measurable_dot₂ measurable_fst measurable_const
    · exact NetPrice.measurable_dot₂ measurable_fst measurable_const
    · change Measurable fun z : Raw d => form1 y z.2 (fstP θ)
      unfold form1
      fun_prop

/-- Growth of the derivatives of one coordinate. -/
theorem coord_growth {ι : Type} [Fintype ι] (k : ι) (e : EuclideanSpace ℝ ι) {i : ℕ} (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun e : EuclideanSpace ℝ ι => e k) e‖ ≤ 1 * (1 + ‖e‖) ^ 1 := by
  classical
  have h0 : (0 : ℝ) ≤ ‖e‖ := norm_nonneg e
  have hn : ‖(EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ ι →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact PiLp.norm_apply_le v k
  have he : (fun e : EuclideanSpace ℝ ι => e k) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ ι →L[ℝ] ℝ) := rfl
  rw [he, one_mul, pow_one]
  rcases i with _ | _ | i
  · rw [norm_iteratedFDeriv_zero]
    exact (PiLp.norm_apply_le e k).trans (by linarith)
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, ContinuousLinearMap.fderiv]
    linarith
  · rw [← norm_iteratedFDeriv_fderiv]
    have hf : fderiv ℝ ⇑(EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ ι →L[ℝ] ℝ)
        = fun _ => (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ ι →L[ℝ] ℝ) := by
      funext x; exact ContinuousLinearMap.fderiv _
    rw [hf, iteratedFDeriv_const_of_ne (by omega)]
    simp only [Pi.zero_apply, norm_zero]
    linarith

/-- **The class block for the linear margin loss from its two pieces.** -/
theorem classBlock_of (hD : DerivBlock) (hM : ReadMomentBlock) : ClassBlock fun _ x => x := by
  intro K T tstar κ hK h1 h2 hκ e0 B he0 he1
  obtain ⟨c, C, hC⟩ := hD K tstar κ hK h1 hκ e0 B he0 he1
  obtain ⟨Cp, hCp⟩ := hM K κ hK hκ B
  refine ⟨⟨max c 1, 1, 1, max C 1, fun q => max (Cp q) 1, le_rfl, le_rfl, le_max_right _ _, fun q => le_max_right _ _⟩, fun b hb hard h hh => ?_⟩
  have hp := fun t => hC (dim K b κ) hard h hh t
  have hg : ∀ t, ContDiff ℝ 3 (gradient (pot hard tstar e0 κ h t)) := fun t => by
    have h3 : ContDiff ℝ 3 (fderiv ℝ (pot hard tstar e0 κ h t)) := (hp t).1.fderiv_right (by norm_num)
    exact (InnerProductSpace.toDual ℝ (RE (dim K b κ))).symm.contDiff.comp h3
  let S : LSpec (Raw (dim K b κ)) (Par (dim K b κ)) (RE (dim K b κ)) K b :=
    { read := readC h.1
      grad := fun t _ => gradient (pot hard tstar e0 κ h t)
      score := fun _ e => e (Sum.inr 1)
      init := fun _ => 0
      α := fun t τ => if τ = t then 1 else 0
      β := fun t τ => if τ = t then 1 else 0
      γ := fun t τ => if τ = t then 1 else 0
      wt := fun _ _ _ => 1
      meas_read := measurable_readC h.1
      meas_grad := fun t => (hg t).continuous.measurable.comp measurable_snd
      meas_score := by
        have : Continuous fun e : RE (dim K b κ) => e (Sum.inr 1) := by fun_prop
        exact this.measurable.comp measurable_snd }
  have ite_le : ∀ t τ : ℕ, |if τ = t then (1 : ℝ) else 0| ≤ 1 := fun t τ => by split_ifs <;> norm_num
  have grow : ∀ (r : ℝ), 0 ≤ r → C * (1 + r) ^ c ≤ max C 1 * (1 + r) ^ max c 1 := fun r hr => by
    have h3 : (1 + r) ^ c ≤ (1 + r) ^ max c 1 := pow_le_pow_right₀ (by linarith) (le_max_left _ _)
    exact mul_le_mul (le_max_left _ _) h3 (by positivity) (le_trans zero_le_one (le_max_right _ _))
  have hm := fun q => hCp b hb h hh q
  refine ⟨RE (dim K b κ), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, S, ?_, ?_⟩
  · refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun t z θ => ?_, fun z θ => rfl⟩
    exact (S.pgrad_eq_gradient ((hp t).1.differentiable (by norm_num)) rfl θ)
  · refine ⟨fun k => ?_, fun t _ τ _ => ite_le t τ, fun t _ τ _ => ite_le t τ, fun t _ τ _ => ite_le t τ, fun _ _ _ _ => ?_, fun t _ => hg t,
      fun t _ _ e i hi => ((hp t).2 e i hi).trans (grow _ (norm_nonneg e)), fun _ => ?_, fun _ e i hi => ?_,
      fun q ϑ => ((hm q).1 ϑ).1, fun q ϑ => ((hm q).1 ϑ).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      fun q => (hm q).2.1, fun q => (hm q).2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
    · change ‖(0 : Par (dim K b κ))‖ ≤ 1
      rw [norm_zero]; exact zero_le_one
    · change |(1 : ℝ)| ≤ 1
      simp
    · change ContDiff ℝ 3 fun e : RE (dim K b κ) => e (Sum.inr 1)
      fun_prop
    · refine (coord_growth (Sum.inr 1) e hi).trans ?_
      have h3 : (1 + ‖e‖) ^ 1 ≤ (1 + ‖e‖) ^ max c 1 := pow_le_pow_right₀ (by linarith [norm_nonneg e]) (le_max_right _ _)
      exact mul_le_mul (le_max_right _ _) h3 (by positivity) (le_trans zero_le_one (le_max_right _ _))

end Secret
