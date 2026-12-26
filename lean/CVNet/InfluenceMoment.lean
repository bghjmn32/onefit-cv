import CVNet.DeployedPath
import CVNet.PairMoment
/-! # Moments of the first-order influence of one sample and of the second-order error

`infl` is centred and of order `1/n`; therefore the second-order error `err` of a weighted run has a square of mean `O(1/n^2)`
(`errM_mom`), and the complement of the good event has a majorant of mean `O(1/n^2)` (`bad_mom`). No dimension enters. -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

theorem measurable_norm_clm (D : Z → Θ →L[ℝ] E) (h : ∀ v, Measurable fun z => D z v) : Measurable fun z => ‖D z‖ := by
  let L : Fin (Module.finrank ℝ Θ) → E →ₗ[ℝ] (Θ →L[ℝ] E) := fun i =>
    { toFun := fun f => (innerSL ℝ (stdOrthonormalBasis ℝ Θ i)).smulRight f
      map_add' := fun f g => by ext v; simp
      map_smul' := fun a f => ContinuousLinearMap.ext fun v => smul_comm _ _ _ }
  have e : ∀ z, D z = ∑ i, L i (D z (stdOrthonormalBasis ℝ Θ i)) := by
    intro z
    refine ContinuousLinearMap.ext fun v => ?_
    have h0 := map_sum (ContinuousLinearMap.apply ℝ E v) (fun i => L i (D z (stdOrthonormalBasis ℝ Θ i))) Finset.univ
    simp only [ContinuousLinearMap.apply_apply] at h0
    rw [h0]
    conv_lhs => rw [← (stdOrthonormalBasis ℝ Θ).sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, OrthonormalBasis.repr_apply_apply]
    simp [L]
  have hc : Continuous fun f : Fin (Module.finrank ℝ Θ) → E => ‖∑ i, L i (f i)‖ :=
    (continuous_finsetSum _ fun i _ => (L i).continuous_of_finiteDimensional.comp (continuous_apply i)).norm
  have hm : Measurable fun z => fun i => D z (stdOrthonormalBasis ℝ Θ i) := measurable_pi_iff.2 fun i => h _
  have h2 := hc.measurable.comp hm
  have e2 : (fun z => ‖D z‖) = (fun f : Fin (Module.finrank ℝ Θ) → E => ‖∑ i, L i (f i)‖) ∘
      fun z i => D z (stdOrthonormalBasis ℝ Θ i) := by
    funext z
    simp only [Function.comp]
    rw [← e z]
  rw [e2]; exact h2

theorem GDSpec.measurable_siz (S : GDSpec Z Θ E K b) (c : ℕ) : Measurable (S.siz c) := by
  have h := measurable_norm_clm S.read S.meas_read
  have h2 : Measurable fun z => (1 + ‖S.read z‖) ^ (c + 3) := (h.const_add 1).pow_const _
  exact h2

theorem norm_le_nrm (u : Θ × Θ) : ‖u‖ ≤ nrm u := by
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
end

variable {κ : Const}

/-- `n` times the influence of one sample on the state, per unit of `env`. -/
noncomputable def capI (κ : Const) (Rp : ℕ → ℝ) : ℝ := (capB κ Rp ^ κ.T * κ.T + 1) * (2 * κ.A * capq κ Rp)
/-- Bound for the fourth moment of `env`. -/
noncomputable def cap4 (κ : Const) (Rp : ℕ → ℝ) : ℝ :=
  8 * (2 ^ ((κ.c + 3) * 4) * (1 + |Rp ((κ.c + 3) * 4)|) + capV κ Rp ^ 4)
theorem capI_nonneg (κ : Const) (Rp : ℕ → ℝ) : 0 ≤ capI κ Rp := by
  have := capB_ge κ Rp; have := capq_nonneg κ Rp; have := κ.one_le_A; unfold capI; positivity
theorem cap4_nonneg (κ : Const) (Rp : ℕ → ℝ) : 0 ≤ cap4 κ Rp := by
  have := capV_ge κ Rp; unfold cap4; positivity

namespace Inst
variable {I : Inst.{u} κ} {Rp : ℕ → ℝ} {w : ℕ → Pt κ.K I.b → ℝ} {ω : ℕ → ℝ}

variable (I Rp) in
/-- The function of one sample that dominates every centred term. -/
noncomputable def env (z : I.Z) : ℝ := I.S.siz κ.c z + capV κ Rp

theorem env_nonneg (z : I.Z) : 0 ≤ I.env Rp z := add_nonneg (I.S.siz_nonneg _ _) (zero_le_one.trans (capV_ge κ Rp))
theorem measurable_env : Measurable (I.env Rp) := (I.S.measurable_siz κ.c).add_const _
theorem env_int (hR : RowHyp I.S I.P Rp) : Integrable (I.env Rp) I.P := (I.siz_int Rp hR).1.add (integrable_const _)

theorem env_four (hR : RowHyp I.S I.P Rp) :
    Integrable (fun z => I.env Rp z ^ 4) I.P ∧ ∫ z, I.env Rp z ^ 4 ∂I.P ≤ cap4 κ Rp := by
  obtain ⟨h1, h2⟩ := GDSpec.siz_mom hR κ.c 4
  have hV := capV_ge κ Rp
  have hd : ∀ z, I.env Rp z ^ 4 ≤ 8 * (I.S.siz κ.c z ^ 4 + capV κ Rp ^ 4) := fun z => by
    have h := add_pow_le (I.S.siz_nonneg κ.c z) (zero_le_one.trans hV) 4
    norm_num at h
    exact h
  have hi : Integrable (fun z => 8 * (I.S.siz κ.c z ^ 4 + capV κ Rp ^ 4)) I.P := (h1.add (integrable_const _)).const_mul 8
  have hF : Integrable (fun z => I.env Rp z ^ 4) I.P := hi.mono' (measurable_env.pow_const 4).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (pow_nonneg (env_nonneg z) 4)]; exact hd z)
  refine ⟨hF, (integral_mono hF hi hd).trans ?_⟩
  rw [integral_const_mul, integral_add h1 (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  unfold cap4
  refine mul_le_mul_of_nonneg_left (add_le_add (h2.trans ?_) le_rfl) (by norm_num)
  exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (Rp ((κ.c + 3) * 4))]) (by positivity)

/-! ## The influence of one sample -/

section influence
variable {θp : ℕ → I.Θ}

theorem cpsi_le (hR : RowHyp I.S I.P Rp) (hp : ∀ t ≤ κ.T, ‖θp t‖ ≤ capR κ Rp κ.T) {t : ℕ} (ht : t ≤ κ.T) (z : I.Z) :
    ‖I.S.psi z (θp t) - I.mPsi (θp t)‖ ≤ capq κ Rp * I.env Rp z := by
  have hρ := capR_ge κ Rp κ.T
  have a1 := (I.samp hρ z (hp t ht) (hp t ht)).1
  have a2 := (psi_int hR hρ (hp t ht)).2
  refine (norm_sub_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
  unfold env capq; ring

theorem cdpsi_le (hR : RowHyp I.S I.P Rp) (hp : ∀ t ≤ κ.T, ‖θp t‖ ≤ capR κ Rp κ.T) {t : ℕ} (ht : t ≤ κ.T) (z : I.Z) :
    ‖I.S.dpsi z (θp t) - I.mDpsi (θp t)‖ ≤ capq κ Rp * I.env Rp z := by
  have hρ := capR_ge κ Rp κ.T
  have a1 := (I.samp hρ z (hp t ht) (hp t ht)).2.1
  have a2 := (dpsi_int hR hρ (hp t ht)).2
  refine (norm_sub_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
  unfold env capq; ring

theorem infl_le (hR : RowHyp I.S I.P Rp) (h : Wts I w ω) (hp : ∀ t ≤ κ.T, ‖θp t‖ ≤ capR κ Rp κ.T) (s : Pt κ.K I.b) (z : I.Z) :
    ∀ t ≤ κ.T, nrm (I.infl w ω θp t s z) ≤ capI κ Rp / I.n * I.env Rp z := by
  have hq0 := capq_nonneg κ Rp
  have hB := capB_ge κ Rp
  have hW := capW_nonneg κ Rp
  have hA := κ.one_le_A
  have hV := capV_ge κ Rp
  have hn := I.n_pos
  have hE := env_nonneg (I := I) (Rp := Rp) z
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * κ.A / I.n * (capq κ Rp * I.env Rp z) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have key : ∀ t ≤ κ.T, nrm (I.infl w ω θp t s z) ≤ capB κ Rp ^ t * ∑ _i ∈ range t, y := by
    refine gron hB (fun t _ => hy0) (by simp [infl, nrm]) fun t ht => ?_
    simp only [infl]
    refine (nrm_step I ht _ _).trans ?_
    unfold capB
    rw [mul_assoc (3 * κ.A ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [one_le_step κ])
    have a1 : ‖w t s • (I.S.psi z (θp t) - I.mPsi (θp t))‖ ≤ y := by
      rw [norm_smul, Real.norm_eq_abs, hy]
      exact mul_le_mul (h.le t ht s) (cpsi_le hR hp ht.le z) (norm_nonneg _) (by positivity)
    have a2 : ‖ω t • I.mDpsi (θp t) (I.infl w ω θp t s z).1‖ ≤ capq κ Rp * capW κ Rp * nrm (I.infl w ω θp t s z) := by
      rw [norm_smul, Real.norm_eq_abs]
      have b1 : ‖I.mDpsi (θp t)‖ ≤ capq κ Rp * capV κ Rp := (dpsi_int hR (capR_ge κ Rp κ.T) (hp t ht.le)).2
      have b2 := ((I.mDpsi (θp t)).le_opNorm (I.infl w ω θp t s z).1).trans
        (mul_le_mul b1 (fst_le_nrm _) (norm_nonneg _) (by positivity))
      have b3 := mul_le_mul (I.mass_le h ht) b2 (norm_nonneg _) (by linarith)
      refine b3.trans ?_
      unfold capW
      have b4 := mul_nonneg (mul_nonneg (zero_le_one.trans hA) hq0) (nrm_nonneg (I.infl w ω θp t s z))
      nlinarith
    have a3 := norm_add_le (w t s • (I.S.psi z (θp t) - I.mPsi (θp t))) (ω t • I.mDpsi (θp t) (I.infl w ω θp t s z).1)
    have a4 := mul_nonneg (mul_nonneg hq0 hW) hy0
    nlinarith [nrm_nonneg (I.infl w ω θp t s z)]
  intro t ht
  refine (key t ht).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have c0 : (t : ℝ) ≤ κ.T := by exact_mod_cast ht
  have c1 : capB κ Rp ^ t * ((t : ℝ) * y) ≤ capB κ Rp ^ κ.T * (κ.T * y) :=
    mul_le_mul (pow_le_pow_right₀ hB ht) (mul_le_mul_of_nonneg_right c0 hy0) (by positivity) (by positivity)
  refine c1.trans ?_
  have c2 : capI κ Rp / I.n * I.env Rp z = (capB κ Rp ^ κ.T * κ.T + 1) * y := by unfold capI; rw [hy]; ring
  rw [c2]; nlinarith

theorem meas_infl (θp : ℕ → I.Θ) (t : ℕ) (s : Pt κ.K I.b) : Measurable (I.infl w ω θp t s) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h1 : Measurable fun z => I.S.psi z (θp t) - I.mPsi (θp t) := (I.S.measurable_psi (θp t)).sub_const _
    have h2 : Measurable fun z => I.mDpsi (θp t) (I.infl w ω θp t s z).1 := by
      have h := (I.mDpsi (θp t)).measurable.comp ih.fst
      exact h
    have h3 : Measurable fun z => w t s • (I.S.psi z (θp t) - I.mPsi (θp t)) + ω t • I.mDpsi (θp t) (I.infl w ω θp t s z).1 :=
      (h1.const_smul (w t s)).add (h2.const_smul (ω t))
    have h4 := (I.S.continuous_stp t).measurable.comp (ih.prodMk h3)
    exact h4

theorem infl_int (hR : RowHyp I.S I.P Rp) (h : Wts I w ω) (hp : ∀ t ≤ κ.T, ‖θp t‖ ≤ capR κ Rp κ.T) (s : Pt κ.K I.b) {t : ℕ}
    (ht : t ≤ κ.T) : Integrable (I.infl w ω θp t s) I.P :=
  ((env_int hR).const_mul (capI κ Rp / I.n)).mono' (meas_infl θp t s).aestronglyMeasurable
    (ae_of_all _ fun z => (norm_le_nrm _).trans (infl_le hR h hp s z t ht))

/-- The influence is centred. -/
theorem infl_mean (hR : RowHyp I.S I.P Rp) (h : Wts I w ω) (hp : ∀ t ≤ κ.T, ‖θp t‖ ≤ capR κ Rp κ.T) (s : Pt κ.K I.b) :
    ∀ t ≤ κ.T, ∫ z, I.infl w ω θp t s z ∂I.P = 0 := by
  intro t
  induction t with
  | zero => intro _; simp [infl]
  | succ t ih =>
    intro ht
    have ht' : t ≤ κ.T := by omega
    have i0 := (psi_int hR (capR_ge κ Rp κ.T) (hp t ht')).1
    have i1 := infl_int hR h hp s ht'
    have i2 : Integrable (fun z => I.S.psi z (θp t) - I.mPsi (θp t)) I.P := i0.sub (integrable_const _)
    have i3 : Integrable (fun z => (I.infl w ω θp t s z).1) I.P := i1.fst
    have i4 : Integrable (fun z => I.mDpsi (θp t) (I.infl w ω θp t s z).1) I.P := (I.mDpsi (θp t)).integrable_comp i3
    have i6 : Integrable (fun z => w t s • (I.S.psi z (θp t) - I.mPsi (θp t))) I.P := i2.smul (w t s)
    have i7 : Integrable (fun z => ω t • I.mDpsi (θp t) (I.infl w ω θp t s z).1) I.P := i4.smul (ω t)
    have i5 : Integrable (fun z => w t s • (I.S.psi z (θp t) - I.mPsi (θp t))
        + ω t • I.mDpsi (θp t) (I.infl w ω θp t s z).1) I.P := i6.add i7
    have z2 : ∫ z, (I.S.psi z (θp t) - I.mPsi (θp t)) ∂I.P = 0 := by
      rw [integral_sub i0 (integrable_const _)]
      simp [mPsi]
    have z4 : ∫ z, I.mDpsi (θp t) (I.infl w ω θp t s z).1 ∂I.P = 0 := by
      rw [(I.mDpsi (θp t)).integral_comp_comm i3, ← fst_integral i1, ih ht', Prod.fst_zero, map_zero]
    have z5 : ∫ z, (w t s • (I.S.psi z (θp t) - I.mPsi (θp t)) + ω t • I.mDpsi (θp t) (I.infl w ω θp t s z).1) ∂I.P = 0 := by
      rw [integral_add i6 i7, integral_smul, integral_smul, z2, z4, smul_zero, smul_zero, add_zero]
    have e : ∀ z, I.infl w ω θp (t + 1) s z = (I.S.stpL t).toContinuousLinearMap (I.infl w ω θp t s z,
        w t s • (I.S.psi z (θp t) - I.mPsi (θp t)) + ω t • I.mDpsi (θp t) (I.infl w ω θp t s z).1) := fun z => rfl
    rw [integral_congr_ae (ae_of_all _ e), ContinuousLinearMap.integral_comp_comm _ (i1.prodMk i5), integral_pair i1 i5, ih ht', z5]
    exact map_zero _

end influence

/-! ## Second moment of the second-order error -/

variable (I) in
/-- A majorant of `err ^ 2` with a mean of order `1/n^2`. -/
noncomputable def errM (w : ℕ → Pt κ.K I.b → ℝ) (ω : ℕ → ℝ) (θp : ℕ → I.Θ) (x : I.Ω) : ℝ :=
  2 * κ.T * ∑ t ∈ range κ.T, (‖I.xi w θp x t‖ ^ 4 + ‖I.dxi w θp x t (I.lam w ω θp x t).1‖ ^ 2)

theorem errM_nonneg (θp : ℕ → I.Θ) (x : I.Ω) : 0 ≤ I.errM w ω θp x := by unfold errM; positivity

theorem err_sq_le (θp : ℕ → I.Θ) (x : I.Ω) : I.err w ω θp x ^ 2 ≤ I.errM w ω θp x := by
  unfold err errM
  have h1 := sq_sum_le_card_mul_sum_sq (s := range κ.T)
    (f := fun t => ‖I.xi w θp x t‖ ^ 2 + ‖I.dxi w θp x t (I.lam w ω θp x t).1‖)
  rw [card_range] at h1
  refine h1.trans ?_
  rw [mul_comm (2 : ℝ), mul_assoc, Finset.mul_sum (range κ.T) _ 2]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (Nat.cast_nonneg _)
  nlinarith [sq_nonneg (‖I.xi w θp x t‖ ^ 2 - ‖I.dxi w θp x t (I.lam w ω θp x t).1‖)]

theorem errM_mom (hR : RowHyp I.S I.P Rp) (h : Wts I w ω) {θp : ℕ → I.Θ} (hp : ∀ t ≤ κ.T, ‖θp t‖ ≤ capR κ Rp κ.T) :
    Integrable (I.errM w ω θp) I.law ∧
      ∫ x, I.errM w ω θp x ∂I.law ≤ 24 * κ.T ^ 2 * capI κ Rp ^ 4 * cap4 κ Rp / I.n ^ 2 := by
  obtain ⟨e1, e2⟩ := env_four hR
  have hn := I.n_pos
  have hI := capI_nonneg κ Rp
  have hq0 := capq_nonneg κ Rp
  have hB := capB_ge κ Rp
  have hA := κ.one_le_A
  have hc0 : 0 ≤ capI κ Rp / I.n := div_nonneg hI hn.le
  have hρ := capR_ge κ Rp κ.T
  have hw : ∀ t < κ.T, ∀ s, |w t s| * capq κ Rp ≤ capI κ Rp / I.n := fun t ht s => by
    refine (mul_le_mul_of_nonneg_right (h.le t ht s) hq0).trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hn.le
    unfold capI
    have a1 : 0 ≤ capB κ Rp ^ κ.T * (κ.T : ℝ) := by positivity
    have a2 : 0 ≤ 2 * κ.A * capq κ Rp := by positivity
    nlinarith [mul_nonneg a1 a2]
  have A : ∀ t < κ.T, Integrable (fun x => ‖I.xi w θp x t‖ ^ 4) I.law ∧
      ∫ x, ‖I.xi w θp x t‖ ^ 4 ∂I.law ≤ 6 * I.n ^ 2 * ((capI κ Rp / I.n) ^ 4 * cap4 κ Rp) := by
    intro t ht
    have i0 := (psi_int hR hρ (hp t ht.le)).1
    have m1 : ∀ s : Pt κ.K I.b, Measurable fun z => w t s • (I.S.psi z (θp t) - I.mPsi (θp t)) := fun s =>
      ((I.S.measurable_psi (θp t)).sub_const _).const_smul _
    have m2 : ∀ (s : Pt κ.K I.b) z, ‖w t s • (I.S.psi z (θp t) - I.mPsi (θp t))‖ ≤ capI κ Rp / I.n * I.env Rp z := fun s z => by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (cpsi_le hR hp ht.le z) (abs_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw t ht s) (env_nonneg z)
    have m3 : ∀ s : Pt κ.K I.b, ∫ z, w t s • (I.S.psi z (θp t) - I.mPsi (θp t)) ∂I.P = 0 := fun s => by
      rw [integral_smul, integral_sub i0 (integrable_const _)]
      simp [mPsi]
    exact sum_fourth I.P (fun s z => w t s • (I.S.psi z (θp t) - I.mPsi (θp t))) (I.env Rp) hc0 env_nonneg e1 e2
      measurable_env.aestronglyMeasurable m1 m2 m3
  have B : ∀ t < κ.T, Integrable (fun x => ‖I.dxi w θp x t (I.lam w ω θp x t).1‖ ^ 2) I.law ∧
      ∫ x, ‖I.dxi w θp x t (I.lam w ω θp x t).1‖ ^ 2 ∂I.law ≤ 6 * I.n ^ 2 * ((capI κ Rp / I.n) ^ 4 * cap4 κ Rp) := by
    intro t ht
    have i0 := (dpsi_int hR hρ (hp t ht.le)).1
    have m1 : ∀ (s : Pt κ.K I.b) (v : I.Θ), Measurable fun z => (w t s • (I.S.dpsi z (θp t) - I.mDpsi (θp t))) v := fun s v => by
      have h1 : Measurable fun z => w t s • (I.S.dpsi z (θp t) v - I.mDpsi (θp t) v) :=
        ((I.S.measurable_dpsi I.tang_grad_diff (θp t) v).sub_const _).const_smul _
      exact h1
    have m2 : ∀ (s : Pt κ.K I.b) z, ‖w t s • (I.S.dpsi z (θp t) - I.mDpsi (θp t))‖ ≤ capI κ Rp / I.n * I.env Rp z := fun s z => by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (cdpsi_le hR hp ht.le z) (abs_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw t ht s) (env_nonneg z)
    have m3 : ∀ (s : Pt κ.K I.b) (v : I.Θ), ∫ z, (w t s • (I.S.dpsi z (θp t) - I.mDpsi (θp t))) v ∂I.P = 0 := fun s v => by
      have h0 : Integrable (fun z => I.S.dpsi z (θp t) - I.mDpsi (θp t)) I.P := i0.sub (integrable_const _)
      have h1 : Integrable (fun z => w t s • (I.S.dpsi z (θp t) - I.mDpsi (θp t))) I.P := h0.smul (w t s)
      rw [← ContinuousLinearMap.integral_apply h1, integral_smul, integral_sub i0 (integrable_const _)]
      simp [mDpsi]
    have m4 : ∀ s : Pt κ.K I.b, Measurable fun z => (I.infl w ω θp t s z).1 := fun s => (meas_infl θp t s).fst
    have m5 : ∀ (s : Pt κ.K I.b) z, ‖(I.infl w ω θp t s z).1‖ ≤ capI κ Rp / I.n * I.env Rp z := fun s z =>
      (fst_le_nrm _).trans (infl_le hR h hp s z t ht.le)
    have m6 : ∀ s : Pt κ.K I.b, ∫ z, (I.infl w ω θp t s z).1 ∂I.P = 0 := fun s => by
      rw [← fst_integral (infl_int hR h hp s ht.le), infl_mean hR h hp s t ht.le, Prod.fst_zero]
    have hh := pair_moment I.P (fun s z => w t s • (I.S.dpsi z (θp t) - I.mDpsi (θp t))) (fun s z => (I.infl w ω θp t s z).1)
      (I.env Rp) hc0 env_nonneg e1 e2 measurable_env.aestronglyMeasurable m1 m4 m2 m5 m3 m6
    have el : ∀ x, (I.lam w ω θp x t).1 = ∑ s, (I.infl w ω θp t s (x s)).1 := fun x => by unfold lam; rw [Prod.fst_sum]
    simp only [el]
    exact hh
  have hint : ∀ t ∈ range κ.T, Integrable (fun x => ‖I.xi w θp x t‖ ^ 4 + ‖I.dxi w θp x t (I.lam w ω θp x t).1‖ ^ 2) I.law :=
    fun t ht => (A t (mem_range.1 ht)).1.add (B t (mem_range.1 ht)).1
  refine ⟨(integrable_finsetSum _ hint).const_mul _, ?_⟩
  unfold errM
  rw [integral_const_mul, integral_finsetSum _ hint]
  have hs : ∀ t ∈ range κ.T, ∫ x, (‖I.xi w θp x t‖ ^ 4 + ‖I.dxi w θp x t (I.lam w ω θp x t).1‖ ^ 2) ∂I.law
      ≤ 2 * (6 * I.n ^ 2 * ((capI κ Rp / I.n) ^ 4 * cap4 κ Rp)) := fun t ht => by
    have ht' := mem_range.1 ht
    rw [integral_add (A t ht').1 (B t ht').1, two_mul]
    exact add_le_add (A t ht').2 (B t ht').2
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hs) (by positivity)).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-! ## The complement of the good event -/

variable (I) in
/-- At least one outside the good event. -/
noncomputable def bad (x : I.Ω) : ℝ := ((∑ s, (I.S.siz κ.c (x s) - ∫ z, I.S.siz κ.c z ∂I.P)) / I.n) ^ 4

theorem bad_nonneg (x : I.Ω) : 0 ≤ I.bad x := by unfold bad; positivity

theorem bad_ge (hR : RowHyp I.S I.P Rp) {x : I.Ω} (hx : ¬ I.Good Rp x) : 1 ≤ I.bad x := by
  have hm := (I.siz_int Rp hR).2
  have hn := I.n_pos
  unfold Good at hx
  rw [not_le] at hx
  unfold bad
  refine one_le_pow₀ ?_
  rw [le_div_iff₀ hn, one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I.card_pt]
  nlinarith [mul_le_mul_of_nonneg_left hm hn.le]

theorem bad_mom (hR : RowHyp I.S I.P Rp) : Integrable I.bad I.law ∧ ∫ x, I.bad x ∂I.law ≤ 6 * cap4 κ Rp / I.n ^ 2 := by
  obtain ⟨e1, e2⟩ := env_four hR
  obtain ⟨i1, m1⟩ := I.siz_int Rp hR
  have hn := I.n_pos
  have m0 : 0 ≤ ∫ z, I.S.siz κ.c z ∂I.P := integral_nonneg fun z => I.S.siz_nonneg κ.c z
  have p1 : ∀ (_ : Pt κ.K I.b) z, ‖I.S.siz κ.c z - ∫ z, I.S.siz κ.c z ∂I.P‖ ≤ 1 * I.env Rp z := fun _ z => by
    have := I.S.siz_nonneg κ.c z
    rw [Real.norm_eq_abs, one_mul, abs_le]
    unfold env
    constructor <;> linarith
  have p2 : ∀ _ : Pt κ.K I.b, ∫ z, (I.S.siz κ.c z - ∫ z, I.S.siz κ.c z ∂I.P) ∂I.P = 0 := fun _ => by
    rw [integral_sub i1 (integrable_const _)]; simp
  obtain ⟨h1, h2⟩ := sum_fourth I.P (fun (_ : Pt κ.K I.b) z => I.S.siz κ.c z - ∫ z, I.S.siz κ.c z ∂I.P) (I.env Rp) zero_le_one
    env_nonneg e1 e2 measurable_env.aestronglyMeasurable (fun _ => (I.S.measurable_siz κ.c).sub_const _) p1 p2
  have e : I.bad = fun x => ‖∑ s, (I.S.siz κ.c (x s) - ∫ z, I.S.siz κ.c z ∂I.P)‖ ^ 4 / I.n ^ 4 := by
    funext x; unfold bad; rw [div_pow, Real.norm_eq_abs, Even.pow_abs (by decide)]
  rw [e]
  refine ⟨h1.div_const _, ?_⟩
  rw [integral_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : ∫ x, ‖∑ s, (I.S.siz κ.c (x s) - ∫ z, I.S.siz κ.c z ∂I.P)‖ ^ 4 ∂I.law ≤ 6 * I.n ^ 2 * (1 ^ 4 * cap4 κ Rp) := h2
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ I.n ^ 2)
  refine h4.trans (le_of_eq (by ring))

end Inst
end CVNet
