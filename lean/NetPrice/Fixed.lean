import NetPrice.Robust
/-! # A fixed table of constants: the price is exactly `√2` -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace NetPrice
open CVNet
universe u v

section scale
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

/-- The loss of `B` is everywhere `c` times the loss of `A`. -/
def Scl (A B : CVArray Z K b) (c : ℝ) : Prop := ∀ x k D ζ, B.φ x k D ζ = c * A.φ x k D ζ

variable {A B : CVArray Z K b} {c : ℝ}

lemma scl_loss (h : Scl A B c) (x : Pt K b → Z) (p : Pt K b) (D : Finset (Pt K b)) :
    B.loss x p D = c * A.loss x p D := h _ _ _ _

lemma scl_risk (h : Scl A B c) (P : Measure Z) (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) :
    B.risk P x k D = c * A.risk P x k D := by
  unfold CVArray.risk
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ζ => h x k D ζ)

lemma scl_dJ (h : Scl A B c) (P : Measure Z) (x : Pt K b → Z) (p j : Pt K b) (D : Finset (Pt K b)) :
    B.dJ P x p j D = c * A.dJ P x p j D := by
  unfold CVArray.dJ CVArray.J
  rw [scl_loss h, scl_loss h, scl_risk h, scl_risk h]; ring

lemma scl_condVar (h : Scl A B c) (P : Measure Z) (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) :
    B.condVar P x k D = c ^ 2 * A.condVar P x k D := by
  unfold CVArray.condVar
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  change (B.φ x k D ζ - B.risk P x k D) ^ 2 = c ^ 2 * (A.φ x k D ζ - A.risk P x k D) ^ 2
  rw [h x k D ζ, scl_risk h]; ring

lemma scl_Rbar (h : Scl A B c) (P : Measure Z) (x : Pt K b → Z) : B.Rbar P x = c * A.Rbar P x := by
  unfold CVArray.Rbar
  simp only [scl_risk h]
  rw [← Finset.mul_sum, mul_div_assoc]

lemma scl_Rhat (h : Scl A B c) (x : Pt K b → Z) : B.Rhat x = c * A.Rhat x := by
  unfold CVArray.Rhat
  simp only [scl_loss h]
  rw [← Finset.mul_sum, mul_div_assoc]

lemma scl_s2 (h : Scl A B c) (P : Measure Z) : B.s2 P = c ^ 2 * A.s2 P := by
  unfold CVArray.s2
  have e : ∀ x, (B.Rhat x - B.Rbar P x) ^ 2 = c ^ 2 * (A.Rhat x - A.Rbar P x) ^ 2 := fun x => by
    rw [scl_Rhat h, scl_Rbar h]; ring
  simp only [e]
  rw [integral_const_mul]; ring

lemma scl_Dn (h : Scl A B c) (P : Measure Z) : B.Dn P = c ^ 2 * A.Dn P := by
  unfold CVArray.Dn
  simp only [scl_condVar h, integral_const_mul]
  rw [← Finset.mul_sum, mul_div_assoc]

lemma scl_Cn (h : Scl A B c) (P : Measure Z) : B.Cn P = c ^ 2 * A.Cn P := by
  unfold CVArray.Cn
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Qform, scl_dJ h]
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hpq : p.1 = q.1
  · simp [hpq]
  · simp only [hpq, Ne.symm hpq, ite_false]; ring

theorem scl_lower (h : Scl A B c) (hc : 0 < c) {P₀ P₁ : Measure Z} {α W : ℝ}
    (H : ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (L U : (Pt K b → ℝ) × 𝒰 → ℝ),
      Measurable L → Measurable U →
        1 - α ≤ ((sampleLaw K b P₁).prod ν).real
          {q | L ((fun p => A.loss q.1 p ∅), q.2) ≤ A.Rbar P₁ q.1 ∧ A.Rbar P₁ q.1 ≤ U ((fun p => A.loss q.1 p ∅), q.2)} →
        ENNReal.ofReal W ≤ ∫⁻ q, ENNReal.ofReal (U ((fun p => A.loss q.1 p ∅), q.2) - L ((fun p => A.loss q.1 p ∅), q.2))
          ∂(sampleLaw K b P₀).prod ν)
    (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (L U : (Pt K b → ℝ) × 𝒰 → ℝ)
    (mL : Measurable L) (mU : Measurable U)
    (hcov : 1 - α ≤ ((sampleLaw K b P₁).prod ν).real
      {q | L ((fun p => B.loss q.1 p ∅), q.2) ≤ B.Rbar P₁ q.1 ∧ B.Rbar P₁ q.1 ≤ U ((fun p => B.loss q.1 p ∅), q.2)}) :
    ENNReal.ofReal (c * W) ≤ ∫⁻ q, ENNReal.ofReal (U ((fun p => B.loss q.1 p ∅), q.2) - L ((fun p => B.loss q.1 p ∅), q.2))
      ∂(sampleLaw K b P₀).prod ν := by
  have m0 : Measurable fun q : (Pt K b → ℝ) × 𝒰 => ((fun p => c * q.1 p), q.2) :=
    (Measurable.of_eval fun p => ((measurable_pi_apply p).comp measurable_fst).const_mul c).prodMk measurable_snd
  have eT : ∀ x : Pt K b → Z, (fun p => B.loss x p ∅) = fun p => c * A.loss x p ∅ := fun x =>
    funext fun p => scl_loss h _ _ _
  have k := H 𝒰 ν (fun q => c⁻¹ * L ((fun p => c * q.1 p), q.2)) (fun q => c⁻¹ * U ((fun p => c * q.1 p), q.2))
    ((mL.comp m0).const_mul _) ((mU.comp m0).const_mul _) (by
      refine hcov.trans (le_of_eq ?_)
      congr 1
      ext q
      simp only [Set.mem_ofPred_eq]
      rw [eT, scl_Rbar h, inv_mul_le_iff₀ hc, le_inv_mul_iff₀ hc])
  have e : ∀ q : (Pt K b → Z) × 𝒰,
      ENNReal.ofReal (c⁻¹ * U ((fun p => c * A.loss q.1 p ∅), q.2) - c⁻¹ * L ((fun p => c * A.loss q.1 p ∅), q.2))
        = ENNReal.ofReal c⁻¹ * ENNReal.ofReal (U ((fun p => B.loss q.1 p ∅), q.2) - L ((fun p => B.loss q.1 p ∅), q.2)) := by
    intro q
    rw [eT, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), mul_sub]
  have k2 : ENNReal.ofReal W ≤ ENNReal.ofReal c⁻¹ * ∫⁻ q, ENNReal.ofReal (U ((fun p => B.loss q.1 p ∅), q.2)
      - L ((fun p => B.loss q.1 p ∅), q.2)) ∂(sampleLaw K b P₀).prod ν := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact k.trans (le_of_eq (lintegral_congr e))
  rw [ENNReal.ofReal_mul hc.le]
  calc ENNReal.ofReal c * ENNReal.ofReal W
      ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * ∫⁻ q, ENNReal.ofReal (U ((fun p => B.loss q.1 p ∅), q.2)
          - L ((fun p => B.loss q.1 p ∅), q.2)) ∂(sampleLaw K b P₀).prod ν) := by gcongr
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

end scale

section readscale
variable {Z Θ E : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K b : ℕ}

lemma sm_ap (r : ℝ) (f : Θ →L[ℝ] E) (v : Θ) : (r • f) v = r • f v := rfl

lemma stack_smul {r : ℝ} (hr : 0 ≤ r) (read : Z → Θ →L[ℝ] E) (x : Pt K b → Z) :
    stackNorm (fun z => r • read z) x = r * stackNorm read x := by
  have e : ∀ ϑ : Θ, √(∑ s, ‖(r • read (x s)) ϑ‖ ^ 2) = r • √(∑ s, ‖read (x s) ϑ‖ ^ 2) := by
    intro ϑ
    have h1 : ∑ s, ‖(r • read (x s)) ϑ‖ ^ 2 = r ^ 2 * ∑ s, ‖read (x s) ϑ‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [sm_ap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [h1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr, smul_eq_mul]
  unfold stackNorm
  simp only [e]
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hr, ← Set.image_smul, Set.image_image]

end readscale

/-- Fixed moment constants: the sequence of numbers given by the library lemma for variance 1 and
dimension ratio 0. -/
noncomputable def CpU (q : ℕ) : ℝ := Cpf 1 0 q

lemma one_le_CpU (q : ℕ) : 1 ≤ CpU q := by
  have h1 := Cdir_nonneg 1 q
  have h2 : 0 ≤ Cop 1 0 q := by unfold Cop Mop; positivity
  unfold CpU Cpf; linarith

lemma pow_Cpf_le {r V C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hV : 1 ≤ V) (hC : 0 ≤ C) (h : r * (V * (2 * C + 1)) ≤ 1) (q : ℕ) :
    r ^ q * Cpf V C q ≤ CpU q := by
  have hV0 : 0 ≤ V := by linarith
  have a1 : r ^ q ≤ 1 := pow_le_one₀ hr.le hr1
  have s1 : (2 * √V) ^ 2 = 4 * V := by rw [mul_pow, Real.sq_sqrt hV0]; ring
  have s2 : (2 * √(1 : ℝ)) ^ 2 = 4 := by rw [Real.sqrt_one]; norm_num
  have h2 : r * V ≤ 1 := by
    have : r * V ≤ r * (V * (2 * C + 1)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hV0 (by linarith)) hr.le
    linarith
  have a2 : (r * V) ^ q ≤ 1 := pow_le_one₀ (by positivity) h2
  have a3 : (r * (V * (2 * C + 1))) ^ q ≤ 1 := pow_le_one₀ (by positivity) h
  have f2 : (0 : ℝ) ≤ 2 ^ q := by positivity
  have f4 := mul_le_of_le_one_right f2 a1
  have d1 : r ^ q * Cdir V q ≤ Cdir 1 q := by
    unfold Cdir; rw [s1, s2]
    have e : r ^ q * (1 + 3 ^ q * ((1 + 2 ^ q) * ((4 * V) ^ q * (q.factorial * 2)) + 2 ^ q))
        = r ^ q + 3 ^ q * ((1 + 2 ^ q) * (4 ^ q * (q.factorial * 2)) * (r * V) ^ q + 2 ^ q * r ^ q) := by
      rw [mul_pow 4 V, mul_pow r V]; ring
    rw [e]
    have f1 : (0 : ℝ) ≤ (1 + 2 ^ q) * (4 ^ q * (q.factorial * 2)) := by positivity
    have f5 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_right f1 a2) f4) (by positivity : (0 : ℝ) ≤ 3 ^ q)
    linarith
  have d2 : r ^ q * Cop V C q ≤ Cop 1 0 q := by
    unfold Cop Mop; rw [s1, s2]
    have e : r ^ q * (1 + 3 ^ q * ((1 + 2 ^ q) * ((4 * (4 * V)) ^ q * (2 ^ q * (1 + q.factorial) * (2 * C + 1) ^ q)) + 2 ^ q))
        = r ^ q + 3 ^ q * ((1 + 2 ^ q) * ((4 * 4) ^ q * (2 ^ q * (1 + q.factorial) * (2 * 0 + 1) ^ q))
            * (r * (V * (2 * C + 1))) ^ q + 2 ^ q * r ^ q) := by
      rw [show (4 * (4 * V) : ℝ) = (4 * 4) * V by ring, mul_pow (4 * 4) V, mul_pow r, mul_pow V, mul_zero, zero_add, one_pow]
      ring
    rw [e]
    have f1 : (0 : ℝ) ≤ (1 + 2 ^ q) * ((4 * 4) ^ q * (2 ^ q * (1 + q.factorial) * (2 * 0 + 1) ^ q)) := by positivity
    have f5 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_right f1 a3) f4) (by positivity : (0 : ℝ) ≤ 3 ^ q)
    linarith
  have e : r ^ q * Cpf V C q = r ^ q + (r ^ q * Cdir V q + r ^ q * Cop V C q) := by unfold Cpf; ring
  rw [e]
  unfold CpU Cpf
  linarith

section fixspec
variable {K b d : ℕ}

/-- The evaluation score: the readout is first divided by `r²` and the result multiplied by `δ`. -/
noncomputable def fscr (r δ x : ℝ) (z : Zs d) (e : Eo) : ℝ := δ * scr x x z ((r ^ 2)⁻¹ • e)

lemma measurable_fscr (r δ x : ℝ) : Measurable (Function.uncurry (fscr r δ x : Zs d → Eo → ℝ)) := by
  have h : Measurable fun q : Zs d × Eo => (q.1, (r ^ 2)⁻¹ • q.2) :=
    measurable_fst.prodMk (by fun_prop)
  exact ((measurable_scr x x).comp h).const_mul δ

/-- `T` steps of full-batch gradient descent with step size `1/T` at every step; compared with
`evenSpec`, the readout is multiplied by `r` and the evaluation score rescaled by `fscr`. -/
noncomputable def fixSpec (T : ℕ) (r δ x : ℝ) (d K b : ℕ) : GDSpec (Zs d) (Th d) Eo K b :=
  { evenSpec T x x d K b with
    read := fun z => r • rd z
    score := fscr r δ x
    meas_read := fun ϑ => (measurable_rd ϑ).const_smul r
    meas_score := measurable_fscr r δ x }

theorem fix_par (T : ℕ) (r δ x : ℝ) (s : Pt K b → Zs d) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    (fixSpec T r δ x d K b).par s k B t = r • (evenSpec T x x d K b).par s k B t := by
  have ha : ∀ z : Zs d, ContinuousLinearMap.adjoint (r • rd z) gv = r • ContinuousLinearMap.adjoint (rd z) gv := fun z => by
    rw [map_smulₛₗ, sm_ap, conj_trivial]
  have hg : ∀ (t : ℕ) (θ θ' : Th d), (fixSpec T r δ x d K b).gsum s k B t θ = r • (evenSpec T x x d K b).gsum s k B t θ' := by
    intro t θ θ'
    change (((K : ℝ) - 1) * b)⁻¹ • ∑ p ∈ GDSpec.trainPts k B, (1 : ℝ) • ContinuousLinearMap.adjoint (r • rd (s p)) gv
      = r • ((((K : ℝ) - 1) * b)⁻¹ • ∑ p ∈ GDSpec.trainPts k B, (1 : ℝ) • ContinuousLinearMap.adjoint (rd (s p)) gv)
    simp only [ha, one_smul]
    rw [← Finset.smul_sum, smul_comm]
  induction t with
  | zero =>
    change (0 : Th d) = r • (0 : Th d)
    rw [smul_zero]
  | succ t ih =>
    have h1 : (fixSpec T r δ x d K b).par s k B (t + 1)
        = (1 : ℝ) • (fixSpec T r δ x d K b).par s k B t
          - (T : ℝ)⁻¹ • ((0 : ℝ) • ((fixSpec T r δ x d K b).run s k B t).2
              + (fixSpec T r δ x d K b).gsum s k B t ((fixSpec T r δ x d K b).par s k B t))
          - (0 : ℝ) • (fixSpec T r δ x d K b).gsum s k B t ((fixSpec T r δ x d K b).par s k B t) := rfl
    have h2 : (evenSpec T x x d K b).par s k B (t + 1)
        = (1 : ℝ) • (evenSpec T x x d K b).par s k B t
          - (T : ℝ)⁻¹ • ((0 : ℝ) • ((evenSpec T x x d K b).run s k B t).2
              + (evenSpec T x x d K b).gsum s k B t ((evenSpec T x x d K b).par s k B t))
          - (0 : ℝ) • (evenSpec T x x d K b).gsum s k B t ((evenSpec T x x d K b).par s k B t) := rfl
    rw [h1, h2, hg t _ ((evenSpec T x x d K b).par s k B t), ih]
    simp only [one_smul, zero_smul, zero_add, sub_zero]
    rw [smul_sub, smul_comm r]

theorem fix_scl {T t : ℕ} (ht : T = t + 1) {r : ℝ} (hr : r ≠ 0) (δ x : ℝ) :
    Scl (cvA x x d K b t) ((fixSpec T r δ x d K b).toCV T) δ := by
  have h0 : cvA x x d K b t = (evenSpec T x x d K b).toCV T := by
    rw [even_toCV T (by omega) x x, ht]
  rw [h0]
  intro s k B ζ
  change δ * scr x x ζ ((r ^ 2)⁻¹ • (r • rd ζ) ((fixSpec T r δ x d K b).par s k B T))
    = δ * scr x x ζ (rd ζ ((evenSpec T x x d K b).par s k B T))
  have e : (r ^ 2)⁻¹ * (r * r) = 1 := by field_simp
  rw [fix_par, sm_ap, map_smul, smul_smul r r, smul_smul, e, one_smul]

theorem fix_hyp {T : ℕ} (hT : 1 ≤ T) {r δ x G V C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hδ : 0 < δ) (hG : 0 ≤ G) (hV : 1 ≤ V)
    (hC : 0 ≤ C) (h1 : r * (V * (2 * C + 1)) ≤ 1) (h2 : δ * (((r ^ 2)⁻¹) ^ 3 * G) ≤ 1) {P : Measure (Zs d)}
    (h : GDHyp (oneSpec x x d K b) P T 1 1 G G 0 (Cpf V C)) :
    GDHyp (fixSpec T r δ x d K b) P T 1 1 1 1 0 CpU := by
  have h' := even_hyp hT h
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (r ^ 2)⁻¹ := ⟨_, rfl⟩
  have hρ1 : 1 ≤ ρ := by
    rw [hρ]; exact (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hr.le hr1)
  have hρ0 : 0 ≤ ρ := by linarith
  rw [← hρ] at h2
  have eN : ∀ (q : ℕ) (ϑ : Th d) (z : Zs d), ‖(r • rd z) ϑ‖ ^ q = r ^ q * ‖rd z ϑ‖ ^ q := fun q ϑ z => by
    rw [sm_ap, norm_smul, mul_pow, Real.norm_of_nonneg hr.le]
  have eS : ∀ (q : ℕ) (y : Pt K b → Zs d), stackNorm (fun z : Zs d => r • rd z) y ^ q
      = r ^ q * stackNorm (rd : Zs d → Th d →L[ℝ] Eo) y ^ q := fun q y => by
    rw [stack_smul hr.le, mul_pow]
  have hc := fun q => pow_Cpf_le hr hr1 hV hC h1 q
  have hD : ∀ (z : Zs d) (e : Eo) (i : ℕ), i ≤ 3 → ‖iteratedFDeriv ℝ i (fscr r δ x z) e‖ ≤ 1 := by
    intro z e i hi
    let Lm : Eo →L[ℝ] Eo := ρ • ContinuousLinearMap.id ℝ Eo
    have hf : ContDiff ℝ 3 (scr x x z) := h.score_smooth z
    have e1 : fscr r δ x z = δ • (scr x x z ∘ Lm) := by
      funext y
      change δ * scr x x z ((r ^ 2)⁻¹ • y) = δ * scr x x z (ρ • y)
      rw [hρ]
    have hi' : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
    have hcomp : ContDiffAt ℝ i (scr x x z ∘ Lm) e := ((hf.comp Lm.contDiff).of_le hi').contDiffAt
    rw [e1, iteratedFDeriv_const_smul_apply hcomp, norm_smul, Real.norm_of_nonneg hδ.le,
      ContinuousLinearMap.iteratedFDeriv_comp_right Lm hf e hi']
    have n1 : ‖Lm‖ ≤ ρ := by
      change ‖ρ • ContinuousLinearMap.id ℝ Eo‖ ≤ ρ
      rw [norm_smul, Real.norm_of_nonneg hρ0]
      exact mul_le_of_le_one_right hρ0 ContinuousLinearMap.norm_id_le
    have n2 : ‖iteratedFDeriv ℝ i (scr x x z) (Lm e)‖ ≤ G := by
      have := h.score_le z (Lm e) i hi
      rwa [pow_zero, mul_one] at this
    have n3 : ∏ _j : Fin i, ‖Lm‖ ≤ ρ ^ 3 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (pow_le_pow_left₀ (norm_nonneg _) n1 i).trans (pow_le_pow_right₀ hρ1 hi)
    refine (mul_le_mul_of_nonneg_left ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (mul_le_mul n2 n3 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hG)) hδ.le).trans ?_
    rw [mul_comm G]; exact h2
  exact
    { init_le := h'.init_le
      keep_le := h'.keep_le
      mom_le := h'.mom_le
      lr_le := h'.lr_le
      ext_le := h'.ext_le
      wt_le := h'.wt_le
      grad_smooth := h'.grad_smooth
      grad_le := fun z e i _ => by
        have e1 : (fixSpec T r δ x d K b).grad z = fun _ : Eo => gv := rfl
        rw [e1, pow_zero, mul_one]
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [norm_iteratedFDeriv_zero, norm_gv]
        · rw [iteratedFDeriv_const_of_ne h0.ne']; simp only [Pi.zero_apply, norm_zero]; exact zero_le_one
      score_smooth := fun z => by
        change ContDiff ℝ 3 (fun e : Eo => δ * scr x x z ((r ^ 2)⁻¹ • e))
        have hL : ContDiff ℝ 3 (fun e : Eo => (r ^ 2)⁻¹ • e) := by fun_prop
        exact contDiff_const.mul (ContDiff.comp (g := scr x x z) (h.score_smooth z) hL)
      score_le := fun z e i hi => by rw [pow_zero, mul_one]; exact hD z e i hi
      score_bdd := fun z e => by
        have := hD z e 0 (by norm_num)
        rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      dir_int := fun q ϑ => by
        change Integrable (fun z => ‖(r • rd z) ϑ‖ ^ q) P
        simp only [eN]
        exact (h.dir_int q ϑ).const_mul _
      dir_mom := fun q ϑ => by
        change ∫ z, ‖(r • rd z) ϑ‖ ^ q ∂P ≤ _
        simp only [eN]
        rw [integral_const_mul]
        refine (mul_le_mul_of_nonneg_left (h.dir_mom q ϑ) (by positivity)).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hc q) (by positivity)
      op_int := fun q => by
        change Integrable (fun y : Pt K b → Zs d => stackNorm (fun z : Zs d => r • rd z) y ^ q) (sampleLaw K b P)
        simp only [eS]
        exact (h.op_int q).const_mul _
      op_mom := fun q => by
        change ∫ y : Pt K b → Zs d, stackNorm (fun z : Zs d => r • rd z) y ^ q ∂sampleLaw K b P ≤ _
        simp only [eS]
        rw [integral_const_mul]
        refine (mul_le_mul_of_nonneg_left (h.op_mom q) (by positivity)).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hc q) (by positivity) }

end fixspec

/-- A fixed table of constants: the bounds for step size, momentum, weights, initial values,
gradient and score (with their derivatives of orders one to three) are all 1, the growth exponent
is 0 and the moment constants are `CpU`. There is no parameter besides the number of folds and
the number of steps. -/
noncomputable def κU (K T : ℕ) (hK : 2 ≤ K) : Const where
  K := K
  T := T
  c := 0
  A := 1
  C₀ := 1
  C := 1
  M := 1
  Cp := CpU
  two_le_K := hK
  one_le_A := le_rfl
  one_le_C₀ := le_rfl
  one_le_C := le_rfl
  one_le_M := le_rfl
  one_le_Cp := one_le_CpU

/-- The scale of the readout. -/
noncomputable def rU (x : ℝ) (Λ : ℕ) : ℝ := ((1 + Ae x) * (2 * ((Λ : ℝ) + 1) + 1))⁻¹

/-- The scale of the loss. -/
noncomputable def dU (x : ℝ) (Λ : ℕ) : ℝ := (((rU x Λ ^ 2)⁻¹) ^ 3 * (1 + 1 / x + |x|))⁻¹

lemma rU_pos {x : ℝ} (hx : 0 < x) (Λ : ℕ) : 0 < rU x Λ := by
  have := Ae_pos hx
  unfold rU; positivity

lemma dU_pos {x : ℝ} (hx : 0 < x) (Λ : ℕ) : 0 < dU x Λ := by
  have := rU_pos hx Λ
  unfold dU; positivity

lemma fixU_hyp {K T Λ b : ℕ} {x : ℝ} (hK : 2 ≤ K) (hT : 1 ≤ T) (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) (hx : 0 < x) (hx1 : x < 1) (h : Bool) :
    GDHyp (fixSpec T (rU x Λ) (dU x Λ) x (dm Λ K b) K b) (popn (pmx x Λ) h (dm Λ K b)) T 1 1 1 1 0 CpU := by
  have hA := Ae_pos hx
  have hr := rU_pos hx Λ
  have hG : 0 < 1 + 1 / x + |x| := by positivity
  have hW : 1 ≤ (1 + Ae x) * (2 * ((Λ : ℝ) + 1) + 1) := by
    have h1 : (0 : ℝ) ≤ Λ := Nat.cast_nonneg Λ
    nlinarith
  refine fix_hyp hT hr ?_ (dU_pos hx Λ) hG.le (by linarith : 1 ≤ 1 + Ae x) (by positivity : (0 : ℝ) ≤ (Λ : ℝ) + 1) ?_ ?_
    (pmx_hyp hK hb hΛ hx hx1 h T)
  · unfold rU; exact inv_le_one_of_one_le₀ hW
  · unfold rU; exact (inv_mul_cancel₀ (by linarith)).le
  · unfold dU; exact (inv_mul_cancel₀ (by positivity)).le

/-- The hard instance at sample size `b`, inside the fixed table of constants. -/
noncomputable def pairU (K T Λ : ℕ) (x : ℝ) (hK : 2 ≤ K) (hT : 1 ≤ T) (hΛ : 1 ≤ Λ) (hx : 0 < x) (hx1 : x < 1) (b : ℕ)
    (hb : 2 ≤ b) : Pair.{0} (κU K T hK) where
  easy :=
    { b := b
      two_le_b := hb
      Z := Zs (dm Λ K b)
      Θ := Th (dm Λ K b)
      E := Eo
      P := popn (pmx x Λ) false (dm Λ K b)
      S := fixSpec T (rU x Λ) (dU x Λ) x (dm Λ K b) K b
      hyp := fixU_hyp hK hT (Nat.le_of_succ_le hb) hΛ hx hx1 false }
  P₁ := popn (pmx x Λ) true (dm Λ K b)
  h₁ := inferInstance
  hyp₁ := fixU_hyp hK hT (Nat.le_of_succ_le hb) hΛ hx hx1 true

theorem fixed_price_lower (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (hT : 1 ≤ T) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ p : Pair.{0} (κU K T hK), p.easy.b = b ∧
      Plain p.easy ∧ Plain p.hard ∧
      σ ^ 2 ≤ p.easy.cv.s2 p.easy.P ∧ σ ^ 2 ≤ p.hard.cv.s2 p.hard.P ∧
      |p.easy.cv.Cn p.easy.P| ≤ ε * p.easy.cv.Dn p.easy.P ∧
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (A B : (Pt (κU K T hK).K p.easy.b → ℝ) × 𝒰 → ℝ), Measurable A → Measurable B → 1 - α ≤ tableCover p.hard ν A B →
          ENNReal.ofReal ((√2 - ε) * (2 * PriceOfTable.zq (α / 2) * √(p.easy.cv.Dn p.easy.P / p.easy.n)))
            ≤ tableWidth p.easy ν A B := by
  obtain ⟨t, ht⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  obtain ⟨x, Λ, hx, hx1, hΛ, b₀, H⟩ := hard_facts.{v} K hK t h0 h1 hε
  have hδ := dU_pos hx Λ
  refine ⟨dU x Λ * x, by positivity, b₀, fun b hb => ?_⟩
  obtain ⟨hb2, f1, f2, f3, f4⟩ := H b hb
  have hs : Scl (cvA x x (dm Λ K b) K b t) ((fixSpec T (rU x Λ) (dU x Λ) x (dm Λ K b) K b).toCV T) (dU x Λ) :=
    fix_scl ht (rU_pos hx Λ).ne' _ _
  have hpl : Plain (pairU K T Λ x hK hT hΛ hx hx1 b hb2).easy :=
    ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  refine ⟨pairU K T Λ x hK hT hΛ hx hx1 b hb2, rfl, hpl, hpl, ?_, ?_, ?_, ?_⟩
  · change (dU x Λ * x) ^ 2
      ≤ ((fixSpec T (rU x Λ) (dU x Λ) x (dm Λ K b) K b).toCV T).s2 (popn (pmx x Λ) false (dm Λ K b))
    rw [scl_s2 hs, mul_pow]; exact mul_le_mul_of_nonneg_left f1 (sq_nonneg _)
  · change (dU x Λ * x) ^ 2
      ≤ ((fixSpec T (rU x Λ) (dU x Λ) x (dm Λ K b) K b).toCV T).s2 (popn (pmx x Λ) true (dm Λ K b))
    rw [scl_s2 hs, mul_pow]; exact mul_le_mul_of_nonneg_left f2 (sq_nonneg _)
  · change |((fixSpec T (rU x Λ) (dU x Λ) x (dm Λ K b) K b).toCV T).Cn (popn (pmx x Λ) false (dm Λ K b))|
      ≤ ε * ((fixSpec T (rU x Λ) (dU x Λ) x (dm Λ K b) K b).toCV T).Dn (popn (pmx x Λ) false (dm Λ K b))
    rw [scl_Cn hs, scl_Dn hs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_left_comm]
    exact mul_le_mul_of_nonneg_left f3 (sq_nonneg _)
  · intro 𝒰 _ ν _ A B mA mB hcov
    have k := scl_lower hs hδ f4 𝒰 ν A B mA mB hcov
    refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) k
    change (√2 - ε) * (2 * PriceOfTable.zq (α / 2)
        * √(((fixSpec T (rU x Λ) (dU x Λ) x (dm Λ K b) K b).toCV T).Dn (popn (pmx x Λ) false (dm Λ K b)) / ((K : ℝ) * b))) = _
    rw [scl_Dn hs, mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ.le]; ring

theorem not_priceOn_fixed (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (hT : 1 ≤ T) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ρ : ℝ}
    (hρ : ρ < √2) : ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ N : ℕ, ∀ κ : Const, Below (κU K T hK) κ →
      ∀ σ : ℝ, 0 ≤ σ → σ ≤ σ₀ → ∀ b, N ≤ b → ¬ PriceOn κ Plain σ α ρ b := by
  have hz : 0 < PriceOfTable.zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have h2 : (1 : ℝ) < √2 := Real.one_lt_sqrt_two
  obtain ⟨e, he, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ρ < √2 - e :=
    ⟨min 1 ((√2 - ρ) / 2), lt_min one_pos (by linarith), min_le_left _ _, by
      have := min_le_right 1 ((√2 - ρ) / 2); linarith⟩
  obtain ⟨σ₀, hσ₀, b₀, H⟩ := fixed_price_lower.{0} K hK T hT h0 h1 he
  refine ⟨σ₀, hσ₀, b₀, fun κ' hκ' σ hσ0 hσ b hb hP => ?_⟩
  obtain ⟨𝒰, _, ν, _, A, B, mA, mB, hAB⟩ := priceOn_mono hκ' hσ0 hσ hP
  obtain ⟨p, hpb, i1, i2, s1, s2, -, hw⟩ := H b hb
  have c1 := (hAB p.hard hpb i2 s2).1
  have c2 := (hAB p.easy hpb i1 s1).2
  have c3 := (hw 𝒰 ν (A p.easy.b) (B p.easy.b) (mA _) (mB _) c1).trans c2
  have hn := p.easy.n_pos
  have hK0 : (0 : ℝ) < (κU K T hK).K := by exact_mod_cast lt_of_lt_of_le two_pos (κU K T hK).two_le_K
  have hsd := (s2_decomp (κU K T hK).two_le_K (Nat.le_of_succ_le p.easy.two_le_b) p.easy.P p.easy.cv
    (cond_bdd (κU K T hK) p.easy)).2
  have hD : 0 < p.easy.cv.Dn p.easy.P := by
    have : 0 < ((κU K T hK).K : ℝ) * p.easy.cv.Dn p.easy.P := lt_of_lt_of_le (by positivity) (s1.trans hsd)
    exact (mul_pos_iff_of_pos_left hK0).1 this
  have hW : 0 < 2 * PriceOfTable.zq (α / 2) * √(p.easy.cv.Dn p.easy.P / p.easy.n) := by
    have := Real.sqrt_pos.2 (div_pos hD hn); positivity
  rcases (ENNReal.ofReal_le_ofReal_iff').1 c3 with h | h
  · exact absurd (le_of_mul_le_mul_right h hW) (not_le.2 he2)
  · have : 0 < (√2 - e) * (2 * PriceOfTable.zq (α / 2) * √(p.easy.cv.Dn p.easy.P / p.easy.n)) :=
      mul_pos (by linarith) hW
    linarith

/-- The price: on the subclass `𝒞`, the infimum of the factors by which the width has to be
enlarged so that, for every lower bound `σ > 0` on the variance and all large enough sample
sizes, a method that reads only the loss table exists. Factors are relative to the textbook width
`2 z_{α/2} √(D/n)`; a method exists if some measurable interval that reads only the table
(possibly with an independent seed) has coverage at least `1-α` and expected width at most this
factor on every instance of `𝒞`. -/
noncomputable def price (κ : Const) (𝒞 : Inst.{0} κ → Prop) (α : ℝ) : ℝ :=
  sInf {ρ : ℝ | ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ b, N ≤ b → PriceOn κ 𝒞 σ α ρ b}

lemma sqrt_two_le_of_mem {K : ℕ} (hK : 2 ≤ K) {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {κ : Const}
    (hκ : Below (κU K T hK) κ) {𝒞 : Inst.{0} κ → Prop} (hP : ∀ I, Plain I → 𝒞 I) {ρ : ℝ}
    (hρ : ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ b, N ≤ b → PriceOn κ 𝒞 σ α ρ b) : √2 ≤ ρ := by
  by_contra hlt
  obtain ⟨σ₀, hσ₀, N₁, H₁⟩ := not_priceOn_fixed K hK T hT h0 h1 (not_le.1 hlt)
  obtain ⟨N₂, H₂⟩ := hρ σ₀ hσ₀
  exact H₁ κ hκ σ₀ hσ₀.le le_rfl (max N₁ N₂) (le_max_left _ _) (priceOn_sub hP (H₂ _ (le_max_right _ _)))

lemma price_eq_of {κ : Const} {𝒞 : Inst.{0} κ → Prop} {α m : ℝ}
    (hlo : ∀ ρ : ℝ, (∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ b, N ≤ b → PriceOn κ 𝒞 σ α ρ b) → m ≤ ρ)
    (hup : ∀ ρ : ℝ, m < ρ → ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ b, N ≤ b → PriceOn κ 𝒞 σ α ρ b) : price κ 𝒞 α = m := by
  refine le_antisymm (le_of_forall_pos_le_add fun e he => ?_) (le_csInf ⟨m + 1, hup _ (by linarith)⟩ hlo)
  exact csInf_le ⟨m, hlo⟩ (hup (m + e) (by linarith))

/-- One-step training: the price is exactly `√2`, for every `K ≥ 2`, every table of constants
that is at least `κU K 1` (the table with all constants equal to 1 included), every `α ∈ (0,1)`
and every subclass that contains plain gradient descent (the whole class, symmetric training and
plain gradient descent are special cases). -/
theorem price_one_step (K : ℕ) (hK : 2 ≤ K) {κ : Const} (hκ : Below (κU K 1 hK) κ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {𝒞 : Inst.{0} κ → Prop} (hP : ∀ I, Plain I → 𝒞 I) : price κ 𝒞 α = √2 :=
  price_eq_of (fun _ h => sqrt_two_le_of_mem hK le_rfl h0 h1 hκ hP h) fun ρ hρ σ hσ => by
    obtain ⟨N, H⟩ := (one_step_price_exact h0 h1).1 κ hκ.T.symm σ hσ ρ hρ
    exact ⟨N, fun b hb => priceOn_sub (fun _ _ => trivial) (priceOK_iff.1 (H b hb))⟩

theorem price_unit_class (K : ℕ) (hK : 2 ≤ K) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    price (κU K 1 hK) (fun _ => True) α = √2 ∧ price (κU K 1 hK) Sym α = √2 ∧ price (κU K 1 hK) Plain α = √2 :=
  ⟨price_one_step K hK (Below.refl _) h0 h1 fun _ _ => trivial, price_one_step K hK (Below.refl _) h0 h1 fun _ h => h.1,
    price_one_step K hK (Below.refl _) h0 h1 fun _ h => h⟩

theorem price_two_fold {T : ℕ} (hT : 1 ≤ T) {κ : Const} (hκ : Below (κU 2 T le_rfl) κ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {𝒞 : Inst.{0} κ → Prop} (hP : ∀ I, Plain I → 𝒞 I) : price κ 𝒞 α = √2 :=
  price_eq_of (fun _ h => sqrt_two_le_of_mem le_rfl hT h0 h1 hκ hP h) fun ρ hρ σ hσ => by
    obtain ⟨N, H⟩ := (two_fold_price_exact h0 h1).1 κ hκ.K.symm σ hσ ρ hρ
    exact ⟨N, fun b hb => priceOn_sub (fun _ _ => trivial) (priceOK_iff.1 (H b hb))⟩

theorem price_three_fold {T : ℕ} (hT : 1 ≤ T) {κ : Const} (hκ : Below (κU 3 T (by norm_num)) κ) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {𝒞 : Inst.{0} κ → Prop} (hP : ∀ I, Plain I → 𝒞 I) (hS : ∀ I, 𝒞 I → Sym I) : price κ 𝒞 α = √2 :=
  price_eq_of (fun _ h => sqrt_two_le_of_mem _ hT h0 h1 hκ hP h) fun ρ hρ σ hσ => by
    have hm : √(1 + PriceOfTable.muLim κ.K) < ρ := by
      have e : κ.K = 3 := hκ.K.symm
      have e3 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [e, muLim_three, e3]; exact hρ
    obtain ⟨N, H⟩ := priceOKs_of κ hσ h0 h1 hm
    exact ⟨N, fun b hb => priceOn_sub hS (H b hb)⟩

/-- Bounds for arbitrary numbers of folds and steps: for a subclass that contains plain gradient
descent the price lies between `√2` and `√K`; if all training in the subclass is symmetric, the
upper bound improves to `√(1 + μ_K)` with `μ_K = (K-1)((K-2)/(K-1))^{K-2}`. -/
theorem price_bounds (K : ℕ) (hK : 2 ≤ K) {T : ℕ} (hT : 1 ≤ T) {κ : Const} (hκ : Below (κU K T hK) κ) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {𝒞 : Inst.{0} κ → Prop} (hP : ∀ I, Plain I → 𝒞 I) :
    √2 ≤ price κ 𝒞 α ∧ price κ 𝒞 α ≤ √K ∧ ((∀ I, 𝒞 I → Sym I) → price κ 𝒞 α ≤ √(1 + PriceOfTable.muLim K)) := by
  have hlo : ∀ ρ : ℝ, (∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ b, N ≤ b → PriceOn κ 𝒞 σ α ρ b) → √2 ≤ ρ := fun _ h =>
    sqrt_two_le_of_mem hK hT h0 h1 hκ hP h
  have eK : κ.K = K := hκ.K.symm
  have hany : ∀ ρ : ℝ, √(K : ℝ) < ρ → ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ b, N ≤ b → PriceOn κ 𝒞 σ α ρ b := fun ρ hρ σ hσ => by
    obtain ⟨N, H⟩ := priceOK_any κ hσ h0 h1 (ρ := ρ) (by rw [eK]; exact hρ)
    exact ⟨N, fun b hb => priceOn_sub (fun _ _ => trivial) (priceOK_iff.1 (H b hb))⟩
  refine ⟨le_csInf ⟨√K + 1, hany _ (by linarith)⟩ hlo, le_of_forall_pos_le_add fun e he => ?_,
    fun hS => le_of_forall_pos_le_add fun e he => ?_⟩
  · exact csInf_le ⟨√2, hlo⟩ (hany _ (by linarith))
  · refine csInf_le ⟨√2, hlo⟩ fun σ hσ => ?_
    obtain ⟨N, H⟩ := priceOKs_of κ hσ h0 h1 (ρ := √(1 + PriceOfTable.muLim K) + e) (by rw [eK]; linarith)
    exact ⟨N, fun b hb => priceOn_sub hS (H b hb)⟩

theorem headline_fixed (K : ℕ) (hK : 2 ≤ K) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧
      (∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ p : Pair.{0} (κU K 1 hK), p.easy.b = b ∧ Plain p.easy ∧ Plain p.hard ∧
        σ ^ 2 ≤ p.easy.cv.s2 p.easy.P ∧ σ ^ 2 ≤ p.hard.cv.s2 p.hard.P ∧
        |p.easy.cv.Cn p.easy.P| ≤ ε * p.easy.cv.Dn p.easy.P ∧
        ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
          (A B : (Pt (κU K 1 hK).K p.easy.b → ℝ) × 𝒰 → ℝ), Measurable A → Measurable B → 1 - α ≤ tableCover p.hard ν A B →
            ENNReal.ofReal ((√2 - ε) * (2 * PriceOfTable.zq (α / 2) * √(p.easy.cv.Dn p.easy.P / p.easy.n)))
              ≤ tableWidth p.easy ν A B) ∧
      (∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ I : Inst.{0} (κU K 1 hK), N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
        ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
          1 - α ≤ tableCover I ν (loT ((1 + η) * PriceOfTable.zq (α / 2)) 2) (hiT ((1 + η) * PriceOfTable.zq (α / 2)) 2) ∧
          tableWidth I ν (loT ((1 + η) * PriceOfTable.zq (α / 2)) 2) (hiT ((1 + η) * PriceOfTable.zq (α / 2)) 2)
            ≤ ENNReal.ofReal ((√2 + ε) * (2 * PriceOfTable.zq (α / 2) * √(I.cv.Dn I.P / I.n)))) ∧
      (∀ τ : ℝ, 0 < τ → ∃ N : ℕ, ∀ (I : Inst.{0} (κU K 1 hK)) (h : ℕ) (w : ℝ) (all : Bool), N ≤ I.b →
        (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → |w - 1| ≤ 2 * h / I.b → σ ^ 2 ≤ I.cv.s2 I.P →
          |srcMean h (fun a => signMean fun e => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ PriceOfTable.zq (α / 2) * √(I.Vtr h w all a e x)})
                - (1 - α)| ≤ ε ∧
          srcMean h (fun a => signMean fun e => ∫ x, 2 * PriceOfTable.zq (α / 2) * √(I.Vtr h w all a e x / I.n) ∂I.law)
            ≤ (1 + ε) * (2 * PriceOfTable.zq (α / 2) * √(I.cv.s2 I.P / I.n))) := by
  have hz : 0 < PriceOfTable.zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨σ, hσ, b₀, H⟩ := fixed_price_lower.{v} K hK 1 le_rfl h0 h1 hε
  refine ⟨σ, hσ, ⟨b₀, H⟩, ?_, fun τ hτ => ?_⟩
  · obtain ⟨η, hη, hη2⟩ := exists_eta (m := 2) (ρ := √2 + ε) two_pos (by linarith)
    obtain ⟨N, HN⟩ := (one_step_price_upper.{0, v} (κU K 1 hK) rfl hσ h0 h1).2.2 η hη
    refine ⟨η, hη, N, fun I hNb hs2 𝒰 _ ν _ => ?_⟩
    obtain ⟨a1, a2⟩ := HN I hNb hs2 𝒰 ν
    exact ⟨a1, a2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hη2 (by positivity)))⟩
  · obtain ⟨N₁, H₁⟩ := (trace_reading.{0} (κU K 1 hK)).2 σ hσ _ α (twoSided_zq h0 h1) τ hτ ε hε
    obtain ⟨N₂, H₂⟩ := trace_width.{0} (κU K 1 hK) hσ hτ hε
    exact ⟨max N₁ N₂, fun I h w all hNb a1 a2 a3 a4 => ⟨H₁ I h w all ((le_max_left _ _).trans hNb) a1 a2 a3 a4,
      H₂ I h w all ((le_max_right _ _).trans hNb) a1 a2 a3 a4 _ hz.le⟩⟩

end NetPrice
