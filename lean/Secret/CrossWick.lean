import Secret.CrossGlue
import Secret.CrossQuad
/-! # The off-diagonal terms: mean square over the hidden constants for fixed parameters

`cross_wick`: Wick's formula and Fubini. `cross_fixed`: six mean squares of covariances bound the
mean square distance of `E_ξ[Y_k Y_l]` from a constant. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg measurable_dot₂)
open scoped ENNReal NNReal

namespace Secret
variable {K : ℕ}

attribute [local irreducible] Cv

/-- Three products of functions with small mean squares. -/
theorem six_bound {A : Type*} [MeasurableSpace A] (μ : Measure A) {g1 g2 a1 a2 b1 b2 : A → ℝ} (m1 : Measurable g1) (m2 : Measurable g2) (m3 : Measurable a1)
    (m4 : Measurable a2) (m5 : Measurable b1) (m6 : Measurable b2) {R : ℝ} (hR : 0 ≤ R) (h1 : ∫⁻ z, ENNReal.ofReal (g1 z ^ 2) ∂μ ≤ ENNReal.ofReal R)
    (h2 : ∫⁻ z, ENNReal.ofReal (g2 z ^ 2) ∂μ ≤ ENNReal.ofReal R) (h3 : ∫⁻ z, ENNReal.ofReal (a1 z ^ 2) ∂μ ≤ ENNReal.ofReal R)
    (h4 : ∫⁻ z, ENNReal.ofReal (a2 z ^ 2) ∂μ ≤ ENNReal.ofReal R) (h5 : ∫⁻ z, ENNReal.ofReal (b1 z ^ 2) ∂μ ≤ ENNReal.ofReal R)
    (h6 : ∫⁻ z, ENNReal.ofReal (b2 z ^ 2) ∂μ ≤ ENNReal.ofReal R) : ∫⁻ z, ENNReal.ofReal (g1 z * g2 z + a1 z * a2 z + b1 z * b2 z) ∂μ ≤ ENNReal.ofReal (3 * R) := by
  have key : ∀ {f g : A → ℝ}, Measurable f → Measurable g → ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ ≤ ENNReal.ofReal R → ∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂μ ≤ ENNReal.ofReal R →
      ∫⁻ z, ENNReal.ofReal (|f z * g z|) ∂μ ≤ ENNReal.ofReal R := fun {f g} mf mg hf hg =>
    (lint_dom μ (mf.pow_const 2) (mg.pow_const 2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) hR hR (fun z => by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (f z + g z), sq_nonneg (f z - g z)]) hf hg).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have k1 := key m1 m2 h1 h2
  have k2 := key m3 m4 h3 h4
  have k3 := key m5 m6 h5 h6
  have t1 := lint_dom μ (h := fun z => |g1 z * g2 z| + |a1 z * a2 z|) (f := fun z => |g1 z * g2 z|) (g := fun z => |a1 z * a2 z|) (m1.mul m2).abs (m3.mul m4).abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) zero_le_one zero_le_one hR hR
    (fun z => by rw [one_mul, one_mul]) k1 k2
  refine (lint_dom μ (f := fun z => |g1 z * g2 z| + |a1 z * a2 z|) (g := fun z => |b1 z * b2 z|) ((m1.mul m2).abs.add (m3.mul m4).abs) (m5.mul m6).abs (fun _ => by positivity) (fun _ => abs_nonneg _) zero_le_one zero_le_one (by linarith) hR (fun z => ?_) t1 k3).trans
    (ENNReal.ofReal_le_ofReal (by linarith))
  rw [one_mul, one_mul]
  exact add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _)

/-- The integrand after averaging over the hidden normals. -/
noncomputable def Wq {b d : ℕ} (hard : Bool) (e0 : ℝ) (κ : ℕ) (k l : Fin K) (c : ℝ) (q : (Fin d → ℝ) × ((Pt K b → Raw d) × (Pt K b → Raw d))) : ℝ :=
  (dot (Cv hard e0 κ k q.1 q.2.1) (Cv hard e0 κ l q.1 q.2.1) - c) * (dot (Cv hard e0 κ k q.1 q.2.2) (Cv hard e0 κ l q.1 q.2.2) - c)
    + dot (Cv hard e0 κ k q.1 q.2.1) (Cv hard e0 κ k q.1 q.2.2) * dot (Cv hard e0 κ l q.1 q.2.1) (Cv hard e0 κ l q.1 q.2.2)
    + dot (Cv hard e0 κ k q.1 q.2.1) (Cv hard e0 κ l q.1 q.2.2) * dot (Cv hard e0 κ l q.1 q.2.1) (Cv hard e0 κ k q.1 q.2.2)

theorem measurable_Wq {b d : ℕ} (hard : Bool) (e0 : ℝ) (κ : ℕ) (k l : Fin K) (c : ℝ) : Measurable (Wq (b := b) (d := d) hard e0 κ k l c) := by
  have mc1 : ∀ k : Fin K, Measurable fun q : (Fin d → ℝ) × ((Pt K b → Raw d) × (Pt K b → Raw d)) => Cv hard e0 κ k q.1 q.2.1 := fun k =>
    (measurable_Cv hard e0 κ k).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have mc2 : ∀ k : Fin K, Measurable fun q : (Fin d → ℝ) × ((Pt K b → Raw d) × (Pt K b → Raw d)) => Cv hard e0 κ k q.1 q.2.2 := fun k =>
    (measurable_Cv hard e0 κ k).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have md : ∀ (a b : (Fin d → ℝ) × ((Pt K b → Raw d) × (Pt K b → Raw d)) → Hid K d → ℝ), Measurable a → Measurable b → Measurable fun q => dot (a q) (b q) :=
    fun a b ha hb => measurable_dot₂ ha hb
  have e1 := md _ _ (mc1 k) (mc1 l)
  have e2 := md _ _ (mc2 k) (mc2 l)
  have e3 := md _ _ (mc1 k) (mc2 k)
  have e4 := md _ _ (mc1 l) (mc2 l)
  have e5 := md _ _ (mc1 k) (mc2 l)
  have e6 := md _ _ (mc1 l) (mc2 k)
  beta_reduce at e1 e2 e3 e4 e5 e6
  unfold Wq
  fun_prop

theorem measurable_F {b d : ℕ} (hard : Bool) (e0 : ℝ) (κ : ℕ) (k l : Fin K) : Measurable fun h : Secrets K d =>
    ∫ ξ : Pt K b → Raw d, Yk hard e0 κ h ξ k * Yk hard e0 κ h ξ l ∂sampleLaw K b (pop 0) := by
  have i0 : IsProbabilityMeasure (sampleLaw K b (pop (0 : Fin d → ℝ))) := by unfold sampleLaw; infer_instance
  have h3 : StronglyMeasurable fun q : Secrets K d × (Pt K b → Raw d) => Yk hard e0 κ q.1 q.2 k * Yk hard e0 κ q.1 q.2 l :=
    ((measurable_Yk hard e0 κ k).mul (measurable_Yk hard e0 κ l)).stronglyMeasurable
  exact (h3.integral_prod_right' (ν := sampleLaw K b (pop 0))).measurable

/-- **Mean square of the off-diagonal term, on the two Gaussian matrices.** -/
theorem cross_wick (p : Prm K) (hard : Bool) (k l : Fin K) (c : ℝ)
    (fk : ∫⁻ z, ENNReal.ofReal (dot (Cz hard p false k z) (Cz hard p false k z) ^ 2) ∂gmN K p.b p.d ≠ ∞)
    (fl : ∫⁻ z, ENNReal.ofReal (dot (Cz hard p false l z) (Cz hard p false l z) ^ 2) ∂gmN K p.b p.d ≠ ∞) :
    ∫⁻ h, ENNReal.ofReal (((∫ ξ : Pt K p.b → Raw p.d, Yk hard p.e0 p.κ h ξ k * Yk hard p.e0 p.κ h ξ l ∂sampleLaw K p.b (pop 0)) - c) ^ 2) ∂prior K p.d
      ≤ ∫⁻ z, ENNReal.ofReal (Wq hard p.e0 p.κ k l c (vz z, (sz false z, sz true z))) ∂gmN K p.b p.d := by
  have i0 : IsProbabilityMeasure (sampleLaw K p.b (pop (0 : Fin p.d → ℝ))) := by unfold sampleLaw; infer_instance
  have hb1 : 1 ≤ p.b := p.hκ.trans p.hb
  have mC1 : ∀ (k : Fin K) (v : Fin p.d → ℝ), Measurable fun ξ : Pt K p.b → Raw p.d => Cv hard p.e0 p.κ k v ξ := fun k v =>
    (measurable_Cv hard p.e0 p.κ k).comp (measurable_const.prodMk measurable_id)
  have mW := (measurable_Wq (b := p.b) (d := p.d) hard p.e0 p.κ k l c).ennreal_ofReal
  have mF := (((measurable_F (b := p.b) (d := p.d) hard p.e0 p.κ k l).sub_const c).pow_const 2).ennreal_ofReal
  rw [← lint_gm mW]
  unfold prior
  rw [lintegral_prod_symm _ mF.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_fin p hard k fk, ae_fin p hard l fl] with v ek el
  simp only [Yk_eq p.hK hb1]
  exact quad_fixed (mC1 k v) (mC1 l v) ek el c

/-- **Fixed parameters.** -/
theorem cross_fixed (p : Prm K) (hard : Bool) (k l : Fin K) (c : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (fk : ∫⁻ z, ENNReal.ofReal (dot (Cz hard p false k z) (Cz hard p false k z) ^ 2) ∂gmN K p.b p.d ≠ ∞)
    (fl : ∫⁻ z, ENNReal.ofReal (dot (Cz hard p false l z) (Cz hard p false l z) ^ 2) ∂gmN K p.b p.d ≠ ∞)
    (h1 : ∫⁻ z, ENNReal.ofReal ((dot (Cz hard p false k z) (Cz hard p false l z) - c) ^ 2) ∂gmN K p.b p.d ≤ ENNReal.ofReal R)
    (h2 : ∫⁻ z, ENNReal.ofReal ((dot (Cz hard p true k z) (Cz hard p true l z) - c) ^ 2) ∂gmN K p.b p.d ≤ ENNReal.ofReal R)
    (h3 : ∫⁻ z, ENNReal.ofReal (dot (Cz hard p false k z) (Cz hard p true k z) ^ 2) ∂gmN K p.b p.d ≤ ENNReal.ofReal R)
    (h4 : ∫⁻ z, ENNReal.ofReal (dot (Cz hard p false l z) (Cz hard p true l z) ^ 2) ∂gmN K p.b p.d ≤ ENNReal.ofReal R)
    (h5 : ∫⁻ z, ENNReal.ofReal (dot (Cz hard p false k z) (Cz hard p true l z) ^ 2) ∂gmN K p.b p.d ≤ ENNReal.ofReal R)
    (h6 : ∫⁻ z, ENNReal.ofReal (dot (Cz hard p false l z) (Cz hard p true k z) ^ 2) ∂gmN K p.b p.d ≤ ENNReal.ofReal R) :
    ∫⁻ h, ENNReal.ofReal (((∫ ξ : Pt K p.b → Raw p.d, Yk hard p.e0 p.κ h ξ k * Yk hard p.e0 p.κ h ξ l ∂sampleLaw K p.b (pop 0)) - c) ^ 2) ∂prior K p.d
      ≤ ENNReal.ofReal (3 * R) := by
  have dm := fun (s s' : Bool) (k m : Fin K) => (ub_cov hard s s' k m).1 p
  refine (cross_wick p hard k l c fk fl).trans ?_
  unfold Wq
  simp only [← Cz_eq]
  exact six_bound (gmN K p.b p.d) ((dm false false k l).sub_const c) ((dm true true k l).sub_const c)
    (dm false true k k) (dm false true l l) (dm false true k l) (dm false true l k) hR h1 h2 h3 h4 h5 h6

end Secret
