import CVNet.SampleGrowth
import CVNet.RunRecursion
import CVNet.Group.L2Norm
/-! # The deployed run against the fold runs, sample by sample (no probability)

All `K + 1` runs are compared with one deterministic run `prun`, which follows the population gradient. With weights of order `1/n`
the difference splits as `dev = lam + rem`: `lam` is linear in the weights, and since the deployed weights are the average of the
fold weights, the linear part of the deployed run is exactly the average of the linear parts of the fold runs (`lam_avg`).
What is left is of second order: `loss_gap` bounds, on the event `Good`, the loss of the deployed model minus the average loss of
the fold models at every point by `C * siz * gapErr`. -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

/-! ## Constants, functions of the tables `κ` and `Rp` only -/

/-- Bound for the mean size of a sample. -/
noncomputable def capV (κ : Const) (Rp : ℕ → ℝ) : ℝ := 2 ^ (κ.c + 3) * (1 + |Rp (κ.c + 3)|)
/-- Bound for `∑ |w s| siz (x s)` on the good event. -/
noncomputable def capW (κ : Const) (Rp : ℕ → ℝ) : ℝ := 2 * κ.A * (1 + capV κ Rp)
/-- Radius that contains every run after `t` steps on the good event. -/
noncomputable def capR (κ : Const) (Rp : ℕ → ℝ) : ℕ → ℝ
  | 0 => κ.C₀
  | t + 1 => 3 * κ.A ^ 2 * (capR κ Rp t + capQ κ (capR κ Rp t) * capW κ Rp)
/-- Growth constant on that ball after `κ.T` steps. -/
noncomputable def capq (κ : Const) (Rp : ℕ → ℝ) : ℝ := capQ κ (capR κ Rp κ.T)
/-- Growth factor of one step. -/
noncomputable def capB (κ : Const) (Rp : ℕ → ℝ) : ℝ := 3 * κ.A ^ 2 * (1 + capq κ Rp * capW κ Rp)
/-- Constant of the second-order remainder. -/
noncomputable def capE (κ : Const) (Rp : ℕ → ℝ) : ℝ :=
  capB κ Rp ^ (2 * κ.T) * κ.T + capB κ Rp ^ κ.T * (κ.T * (capB κ Rp ^ (2 * κ.T) * κ.T) + 1)

theorem capV_ge (κ : Const) (Rp : ℕ → ℝ) : 1 ≤ capV κ Rp := by
  unfold capV
  have h1 : (1 : ℝ) ≤ 2 ^ (κ.c + 3) := one_le_pow₀ (by norm_num)
  nlinarith [abs_nonneg (Rp (κ.c + 3))]
theorem capW_nonneg (κ : Const) (Rp : ℕ → ℝ) : 0 ≤ capW κ Rp := by
  have := capV_ge κ Rp; have := κ.one_le_A; unfold capW; positivity
theorem one_le_step (κ : Const) : 1 ≤ 3 * κ.A ^ 2 := by nlinarith [κ.one_le_A]
theorem capR_ge (κ : Const) (Rp : ℕ → ℝ) (t : ℕ) : 1 ≤ capR κ Rp t := by
  induction t with
  | zero => exact κ.one_le_C₀
  | succ t ih =>
    have h1 := one_le_step κ
    have h2 := mul_nonneg (capQ_nonneg κ (zero_le_one.trans ih)) (capW_nonneg κ Rp)
    simp only [capR]
    nlinarith
theorem capR_mono (κ : Const) (Rp : ℕ → ℝ) : Monotone (capR κ Rp) := by
  refine monotone_nat_of_le_succ fun t => ?_
  have h1 := one_le_step κ
  have h3 := capR_ge κ Rp t
  have h2 := mul_nonneg (capQ_nonneg κ (zero_le_one.trans h3)) (capW_nonneg κ Rp)
  simp only [capR]
  nlinarith
theorem capq_nonneg (κ : Const) (Rp : ℕ → ℝ) : 0 ≤ capq κ Rp := capQ_nonneg κ (zero_le_one.trans (capR_ge κ Rp _))
theorem capQ_le (κ : Const) (Rp : ℕ → ℝ) {t : ℕ} (ht : t ≤ κ.T) : capQ κ (capR κ Rp t) ≤ capq κ Rp :=
  capQ_mono κ (zero_le_one.trans (capR_ge κ Rp _)) (capR_mono κ Rp ht)
theorem capB_ge (κ : Const) (Rp : ℕ → ℝ) : 1 ≤ capB κ Rp := by
  have h1 := one_le_step κ
  have h2 := mul_nonneg (capq_nonneg κ Rp) (capW_nonneg κ Rp)
  unfold capB; nlinarith
theorem capE_nonneg (κ : Const) (Rp : ℕ → ℝ) : 0 ≤ capE κ Rp := by
  have := capB_ge κ Rp; unfold capE; positivity

/-! ## Weights of order `1/n` -/

/-- Weights of order `1/n` with total mass `ω t` at step `t`. -/
structure Wts (I : Inst.{u} κ) (w : ℕ → Pt κ.K I.b → ℝ) (ω : ℕ → ℝ) : Prop where
  le : ∀ t < κ.T, ∀ s, |w t s| ≤ 2 * κ.A / I.n
  mass : ∀ t < κ.T, ∑ s, w t s = ω t

namespace Inst
variable (I : Inst.{u} κ)

theorem card_pt : (Fintype.card (Pt κ.K I.b) : ℝ) = I.n := by simp [Pt, Inst.n]

/-- The common mass of the batches. -/
noncomputable def mass (t : ℕ) : ℝ := ∑ s, I.S.foldWt I.k0 t s

theorem wts_fold (h : I.Balanced) (k : Fin κ.K) : Wts I (I.S.foldWt k) I.mass := by
  refine ⟨fun t ht s => ?_, fun t ht => h.mass_eq t ht k⟩
  have hK : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  have hb : (0 : ℝ) < I.b := by have := I.two_le_b; exact_mod_cast (by omega : 0 < I.b)
  have hA := κ.one_le_A
  unfold GDSpec.foldWt
  split_ifs with hs
  · have hL : 0 < ((κ.K : ℝ) - 1) * I.b := mul_pos (by linarith) hb
    rw [abs_mul, abs_of_pos (inv_pos.2 hL)]
    calc (((κ.K : ℝ) - 1) * I.b)⁻¹ * |I.S.wt k t s| ≤ (((κ.K : ℝ) - 1) * I.b)⁻¹ * κ.A :=
          mul_le_mul_of_nonneg_left (I.hyp.wt_le k t ht s) (inv_pos.2 hL).le
      _ ≤ 2 * κ.A / I.n := by
          rw [inv_mul_eq_div, div_le_div_iff₀ hL I.n_pos]
          unfold Inst.n
          nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hA) hb.le) (by linarith : (0 : ℝ) ≤ κ.K - 2)]
  · rw [abs_zero]; have := I.n_pos; positivity

theorem wts_all (h : I.Balanced) : Wts I I.S.allWt I.mass := by
  have hK : (0 : ℝ) < κ.K := by have := κ.two_le_K; exact_mod_cast (by omega : 0 < κ.K)
  refine ⟨fun t ht s => ?_, fun t ht => ?_⟩
  · unfold GDSpec.allWt
    rw [abs_div, abs_of_pos hK, div_le_iff₀ hK]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => (I.wts_fold h k).le t ht s).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  · unfold GDSpec.allWt
    rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl fun k _ => (I.wts_fold h k).mass t ht, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hK.ne']

theorem mass_le {w : ℕ → Pt κ.K I.b → ℝ} {ω : ℕ → ℝ} (h : Wts I w ω) {t : ℕ} (ht : t < κ.T) : |ω t| ≤ 2 * κ.A := by
  rw [← h.mass t ht]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => h.le t ht s).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I.card_pt, mul_div_cancel₀ _ I.n_pos.ne']

/-- The good event: the average size of the samples is at most `1 + capV`. -/
def Good (Rp : ℕ → ℝ) (x : I.Ω) : Prop := ∑ s, I.S.siz κ.c (x s) ≤ I.n * (1 + capV κ Rp)

variable {I} {Rp : ℕ → ℝ} {w : ℕ → Pt κ.K I.b → ℝ} {ω : ℕ → ℝ}

theorem wsum_le (h : Wts I w ω) {x : I.Ω} (hx : I.Good Rp x) {t : ℕ} (ht : t < κ.T) :
    ∑ s, |w t s| * I.S.siz κ.c (x s) ≤ capW κ Rp := by
  have hA := κ.one_le_A
  have hn := I.n_pos
  calc ∑ s, |w t s| * I.S.siz κ.c (x s) ≤ ∑ s, 2 * κ.A / I.n * I.S.siz κ.c (x s) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h.le t ht s) (I.S.siz_nonneg _ _)
    _ = 2 * κ.A / I.n * ∑ s, I.S.siz κ.c (x s) := by rw [Finset.mul_sum]
    _ ≤ 2 * κ.A / I.n * (I.n * (1 + capV κ Rp)) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = capW κ Rp := by unfold capW; field_simp

/-- A weighted sum of vectors bounded by `q * siz * m`. -/
theorem wsum_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : Wts I w ω) {x : I.Ω} (hx : I.Good Rp x) {t : ℕ}
    (ht : t < κ.T) {q m : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ m) (f : Pt κ.K I.b → F) (hf : ∀ s, ‖f s‖ ≤ q * I.S.siz κ.c (x s) * m) :
    ‖∑ s, w t s • f s‖ ≤ q * capW κ Rp * m := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ s, ‖w t s • f s‖ ≤ ∑ s, q * m * (|w t s| * I.S.siz κ.c (x s)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left (hf s) (abs_nonneg _)).trans (le_of_eq (by ring))
    _ = q * m * ∑ s, |w t s| * I.S.siz κ.c (x s) := by rw [Finset.mul_sum]
    _ ≤ q * m * capW κ Rp := mul_le_mul_of_nonneg_left (wsum_le h hx ht) (by positivity)
    _ = _ := by ring

variable (I) in
theorem nrm_step {t : ℕ} (ht : t < κ.T) (u : I.Θ × I.Θ) (g : I.Θ) : nrm (I.S.stp t u g) ≤ 3 * κ.A ^ 2 * (nrm u + ‖g‖) :=
  I.S.nrm_stp κ.one_le_A (I.hyp.keep_le t ht) (I.hyp.mom_le t ht) (I.hyp.lr_le t ht) (I.hyp.ext_le t ht) u g

/-- On the good event every weighted run stays in the ball of radius `capR`. -/
theorem wrun_le (h : Wts I w ω) {x : I.Ω} (hx : I.Good Rp x) {θ₀ : I.Θ} (h0 : ‖θ₀‖ ≤ κ.C₀) :
    ∀ t ≤ κ.T, nrm (I.S.wrun w θ₀ x t) ≤ capR κ Rp t := by
  intro t
  induction t with
  | zero => intro _; simpa [nrm, GDSpec.wrun, capR] using h0
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    have hR := capR_ge κ Rp t
    have h1 : ‖(I.S.wrun w θ₀ x t).1‖ ≤ capR κ Rp t := (fst_le_nrm _).trans ih'
    refine (nrm_step I (by omega) _ _).trans ?_
    simp only [capR]
    refine mul_le_mul_of_nonneg_left (add_le_add ih' ?_) (by have := one_le_step κ; linarith)
    have h2 := wsum_norm h hx (t := t) (by omega) (capQ_nonneg κ (zero_le_one.trans hR)) zero_le_one
      (fun s => I.S.psi (x s) (I.S.wrun w θ₀ x t).1) fun s => by rw [mul_one]; exact (I.samp hR (x s) h1 h1).1
    rwa [mul_one] at h2

/-! ## The population run -/

section pop
variable (I) (Rp)

theorem siz_int (hR : RowHyp I.S I.P Rp) :
    Integrable (I.S.siz κ.c) I.P ∧ ∫ z, I.S.siz κ.c z ∂I.P ≤ capV κ Rp := by
  obtain ⟨h1, h2⟩ := GDSpec.siz_mom hR κ.c 1
  simp only [pow_one, mul_one] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  unfold capV
  exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (Rp (κ.c + 3))]) (by positivity)

/-- The population gradient. -/
noncomputable def mPsi (θ : I.Θ) : I.Θ := ∫ z, I.S.psi z θ ∂I.P
/-- The derivative of the population gradient. -/
noncomputable def mDpsi (θ : I.Θ) : I.Θ →L[ℝ] I.Θ := ∫ z, I.S.dpsi z θ ∂I.P

variable {I Rp}

theorem psi_int (hR : RowHyp I.S I.P Rp) {ρ : ℝ} (hρ : 1 ≤ ρ) {θ : I.Θ} (hθ : ‖θ‖ ≤ ρ) :
    Integrable (fun z => I.S.psi z θ) I.P ∧ ‖I.mPsi θ‖ ≤ capQ κ ρ * capV κ Rp := by
  obtain ⟨i1, l1⟩ := I.siz_int Rp hR
  have hQ := capQ_nonneg κ (zero_le_one.trans hρ)
  have hi : Integrable (fun z => I.S.psi z θ) I.P :=
    (i1.const_mul (capQ κ ρ)).mono' (I.S.measurable_psi θ).aestronglyMeasurable (ae_of_all _ fun z => (I.samp hρ z hθ hθ).1)
  refine ⟨hi, (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm (i1.const_mul _)
    fun z => (I.samp hρ z hθ hθ).1).trans ?_)⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left l1 hQ

theorem dpsi_int (hR : RowHyp I.S I.P Rp) {ρ : ℝ} (hρ : 1 ≤ ρ) {θ : I.Θ} (hθ : ‖θ‖ ≤ ρ) :
    Integrable (fun z => I.S.dpsi z θ) I.P ∧ ‖I.mDpsi θ‖ ≤ capQ κ ρ * capV κ Rp := by
  obtain ⟨i1, l1⟩ := I.siz_int Rp hR
  have hQ := capQ_nonneg κ (zero_le_one.trans hρ)
  have hi : Integrable (fun z => I.S.dpsi z θ) I.P :=
    (i1.const_mul (capQ κ ρ)).mono' (aesm_clm I.P _ (I.S.measurable_dpsi I.tang_grad_diff θ))
      (ae_of_all _ fun z => (I.samp hρ z hθ hθ).2.1)
  refine ⟨hi, (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm (i1.const_mul _)
    fun z => (I.samp hρ z hθ hθ).2.1).trans ?_)⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left l1 hQ

variable (I) in
/-- **The population run**: the same rule with the population gradient; it does not depend on the sample. -/
noncomputable def prun (ω : ℕ → ℝ) (θ₀ : I.Θ) : ℕ → I.Θ × I.Θ
  | 0 => (θ₀, 0)
  | t + 1 => I.S.stp t (prun ω θ₀ t) (ω t • I.mPsi (prun ω θ₀ t).1)

theorem prun_le (hR : RowHyp I.S I.P Rp) (h : Wts I w ω) {θ₀ : I.Θ} (h0 : ‖θ₀‖ ≤ κ.C₀) :
    ∀ t ≤ κ.T, nrm (I.prun ω θ₀ t) ≤ capR κ Rp t := by
  intro t
  induction t with
  | zero => intro _; simpa [nrm, prun, capR] using h0
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    have hρ := capR_ge κ Rp t
    have h1 : ‖(I.prun ω θ₀ t).1‖ ≤ capR κ Rp t := (fst_le_nrm _).trans ih'
    have hQ := capQ_nonneg κ (zero_le_one.trans hρ)
    have hA := κ.one_le_A
    have hV := capV_ge κ Rp
    refine (nrm_step I (by omega) _ _).trans ?_
    simp only [capR]
    refine mul_le_mul_of_nonneg_left (add_le_add ih' ?_) (by have := one_le_step κ; linarith)
    rw [norm_smul, Real.norm_eq_abs]
    calc |ω t| * ‖I.mPsi (I.prun ω θ₀ t).1‖ ≤ (2 * κ.A) * (capQ κ (capR κ Rp t) * capV κ Rp) :=
          mul_le_mul (I.mass_le h (by omega)) (psi_int hR hρ h1).2 (norm_nonneg _) (by linarith)
      _ ≤ capQ κ (capR κ Rp t) * capW κ Rp := by unfold capW; nlinarith [mul_nonneg (zero_le_one.trans hA) hQ]

end pop

/-! ## Linear part -/

variable (I) in
/-- The first-order influence on the state after `t` steps of putting the point `z` at position `s`. -/
noncomputable def infl (w : ℕ → Pt κ.K I.b → ℝ) (ω : ℕ → ℝ) (θp : ℕ → I.Θ) : ℕ → Pt κ.K I.b → I.Z → I.Θ × I.Θ
  | 0 => fun _ _ => 0
  | t + 1 => fun s z => I.S.stp t (infl w ω θp t s z)
      (w t s • (I.S.psi z (θp t) - I.mPsi (θp t)) + ω t • I.mDpsi (θp t) (infl w ω θp t s z).1)

variable (I) in
/-- The centred gradient at the population run. -/
noncomputable def xi (w : ℕ → Pt κ.K I.b → ℝ) (θp : ℕ → I.Θ) (x : I.Ω) (t : ℕ) : I.Θ :=
  ∑ s, w t s • (I.S.psi (x s) (θp t) - I.mPsi (θp t))

variable (I) in
/-- The centred derivative of the gradient at the population run. -/
noncomputable def dxi (w : ℕ → Pt κ.K I.b → ℝ) (θp : ℕ → I.Θ) (x : I.Ω) (t : ℕ) : I.Θ →L[ℝ] I.Θ :=
  ∑ s, w t s • (I.S.dpsi (x s) (θp t) - I.mDpsi (θp t))

variable (I) in
/-- The linear part of the deviation from the population run. -/
noncomputable def lam (w : ℕ → Pt κ.K I.b → ℝ) (ω : ℕ → ℝ) (θp : ℕ → I.Θ) (x : I.Ω) (t : ℕ) : I.Θ × I.Θ :=
  ∑ s, I.infl w ω θp t s (x s)

theorem lam_succ (θp : ℕ → I.Θ) (x : I.Ω) (t : ℕ) : I.lam w ω θp x (t + 1)
    = I.S.stp t (I.lam w ω θp x t) (I.xi w θp x t + ω t • I.mDpsi (θp t) (I.lam w ω θp x t).1) := by
  unfold lam xi
  simp only [infl]
  rw [I.S.stp_sum, Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum, ← Prod.fst_sum]

/-- **The linear part of the deployed run is the average of the linear parts of the fold runs.** -/
theorem lam_avg (θp : ℕ → I.Θ) (x : I.Ω) (t : ℕ) :
    I.lam I.S.allWt ω θp x t = (κ.K : ℝ)⁻¹ • ∑ k, I.lam (I.S.foldWt k) ω θp x t := by
  have hK : (κ.K : ℝ) ≠ 0 := by have := κ.two_le_K; exact_mod_cast (by omega : κ.K ≠ 0)
  have key : ∀ t s z, I.infl I.S.allWt ω θp t s z = (κ.K : ℝ)⁻¹ • ∑ k, I.infl (I.S.foldWt k) ω θp t s z := by
    intro t s z
    induction t with
    | zero => simp [infl]
    | succ t ih =>
      simp only [infl]
      rw [I.S.stp_sum, I.S.stp_smul, ← ih]
      congr 1
      rw [Finset.sum_add_distrib, smul_add, ← Finset.sum_smul, ← Finset.smul_sum, ← map_sum, ih, smul_smul]
      congr 1
      · unfold GDSpec.allWt; rw [inv_mul_eq_div]
      · rw [Prod.smul_fst, Prod.fst_sum, map_smul, smul_comm]
  unfold lam
  rw [Finset.sum_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => key t s (x s)

/-! ## The remainder on the good event -/

variable (I) in
/-- The second-order error of one weighted run. -/
noncomputable def err (w : ℕ → Pt κ.K I.b → ℝ) (ω : ℕ → ℝ) (θp : ℕ → I.Θ) (x : I.Ω) : ℝ :=
  ∑ t ∈ range κ.T, (‖I.xi w θp x t‖ ^ 2 + ‖I.dxi w θp x t (I.lam w ω θp x t).1‖)

theorem err_nonneg (θp : ℕ → I.Θ) (x : I.Ω) : 0 ≤ I.err w ω θp x := by unfold err; positivity

/-- **On the good event the run differs from the population run by its linear part, up to a second-order remainder.** -/
theorem rem_le (hR : RowHyp I.S I.P Rp) (h : Wts I w ω) {θ₀ : I.Θ} (h0 : ‖θ₀‖ ≤ κ.C₀) {x : I.Ω} (hx : I.Good Rp x) :
    ‖(I.S.wrun w θ₀ x κ.T).1 - (I.prun ω θ₀ κ.T).1 - (I.lam w ω (fun t => (I.prun ω θ₀ t).1) x κ.T).1‖
      + ‖(I.S.wrun w θ₀ x κ.T).1 - (I.prun ω θ₀ κ.T).1‖ ^ 2 ≤ capE κ Rp * I.err w ω (fun t => (I.prun ω θ₀ t).1) x := by
  obtain ⟨θp, hθp⟩ : ∃ θp : ℕ → I.Θ, θp = fun t => (I.prun ω θ₀ t).1 := ⟨_, rfl⟩
  rw [← hθp]
  obtain ⟨q, hq⟩ : ∃ q, q = capq κ Rp := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact capq_nonneg κ Rp
  have hW0 := capW_nonneg κ Rp
  have hB := capB_ge κ Rp
  have hs1 := one_le_step κ
  have hBe : capB κ Rp = 3 * κ.A ^ 2 * (1 + q * capW κ Rp) := by rw [hq]; rfl
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = capR κ Rp κ.T := ⟨_, rfl⟩
  have hρ1 : 1 ≤ ρ := by rw [hρ]; exact capR_ge κ Rp _
  have hqρ : capQ κ ρ = q := by rw [hq, hρ]; rfl
  have b1 : ∀ t ≤ κ.T, ‖(I.S.wrun w θ₀ x t).1‖ ≤ ρ := fun t ht =>
    (fst_le_nrm _).trans ((wrun_le h hx h0 t ht).trans (by rw [hρ]; exact capR_mono κ Rp ht))
  have b2 : ∀ t ≤ κ.T, ‖θp t‖ ≤ ρ := fun t ht => by
    rw [hθp]; exact (fst_le_nrm _).trans ((prun_le hR h h0 t ht).trans (by rw [hρ]; exact capR_mono κ Rp ht))
  -- deviation and remainder
  let dev : ℕ → I.Θ × I.Θ := fun t => I.S.wrun w θ₀ x t - I.prun ω θ₀ t
  let rem : ℕ → I.Θ × I.Θ := fun t => dev t - I.lam w ω θp x t
  have dev1 : ∀ t, (dev t).1 = (I.S.wrun w θ₀ x t).1 - θp t := fun t => by simp only [dev, Prod.fst_sub, hθp]
  have rem1 : ∀ t, (dev t).1 = (rem t).1 + (I.lam w ω θp x t).1 := fun t => by simp only [rem, Prod.fst_sub]; abel
  -- increments of the gradient
  let G : ℕ → I.Θ := fun t => ∑ s, w t s • (I.S.psi (x s) (I.S.wrun w θ₀ x t).1 - I.S.psi (x s) (θp t))
  have dgrad : ∀ t < κ.T, (∑ s, w t s • I.S.psi (x s) (I.S.wrun w θ₀ x t).1) - ω t • I.mPsi (I.prun ω θ₀ t).1
      = I.xi w θp x t + G t := by
    intro t ht
    have e : ω t • I.mPsi (I.prun ω θ₀ t).1 = ∑ s, w t s • I.mPsi (θp t) := by
      rw [← Finset.sum_smul, h.mass t ht, hθp]
    simp only [G]
    rw [e, xi, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← smul_sub, ← smul_add]
    congr 1; abel
  have dev_succ : ∀ t < κ.T, dev (t + 1) = I.S.stp t (dev t) (I.xi w θp x t + G t) := by
    intro t ht
    simp only [dev, GDSpec.wrun, prun]
    rw [I.S.stp_sub, dgrad t ht]
  have Gle : ∀ t < κ.T, ‖G t‖ ≤ q * capW κ Rp * ‖(dev t).1‖ := by
    intro t ht
    refine wsum_norm h hx ht hq0 (norm_nonneg _) _ fun s => ?_
    have := (I.samp hρ1 (x s) (b2 t ht.le) (b1 t ht.le)).2.2.2.1
    rwa [hqρ, ← dev1] at this
  have hdev : ∀ t ≤ κ.T, nrm (dev t) ≤ capB κ Rp ^ t * ∑ i ∈ range t, ‖I.xi w θp x i‖ := by
    refine gron hB (fun t _ => norm_nonneg _) (by simp [dev, GDSpec.wrun, prun, nrm]) fun t ht => ?_
    rw [dev_succ t ht]
    refine (nrm_step I ht _ _).trans ?_
    rw [hBe, mul_assoc (3 * κ.A ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have a1 := (norm_add_le (I.xi w θp x t) (G t)).trans (add_le_add le_rfl (Gle t ht))
    have a2 := mul_le_mul_of_nonneg_left (fst_le_nrm (dev t)) (mul_nonneg hq0 hW0)
    have a3 := mul_nonneg (mul_nonneg hq0 hW0) (norm_nonneg (I.xi w θp x t))
    nlinarith
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i ∈ range κ.T, ‖I.xi w θp x i‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ i ∈ range κ.T, ‖I.dxi w θp x i (I.lam w ω θp x i).1‖ := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have herr : I.err w ω θp x = X + Y := by rw [err, Finset.sum_add_distrib, ← hX, ← hY]
  have hdev2 : ∀ t ≤ κ.T, nrm (dev t) ^ 2 ≤ capB κ Rp ^ (2 * κ.T) * κ.T * X := by
    intro t ht
    have a1 : nrm (dev t) ≤ capB κ Rp ^ κ.T * ∑ i ∈ range κ.T, ‖I.xi w θp x i‖ :=
      (hdev t ht).trans (mul_le_mul (pow_le_pow_right₀ hB ht) (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono ht) fun _ _ _ => norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
    have a2 : (∑ i ∈ range κ.T, ‖I.xi w θp x i‖) ^ 2 ≤ κ.T * X := by
      have := sq_sum_le_card_mul_sum_sq (s := range κ.T) (f := fun i => ‖I.xi w θp x i‖)
      rwa [Finset.card_range, ← hX] at this
    calc nrm (dev t) ^ 2 ≤ (capB κ Rp ^ κ.T * ∑ i ∈ range κ.T, ‖I.xi w θp x i‖) ^ 2 := pow_le_pow_left₀ (nrm_nonneg _) a1 2
      _ = capB κ Rp ^ (2 * κ.T) * (∑ i ∈ range κ.T, ‖I.xi w θp x i‖) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm κ.T 2]
      _ ≤ capB κ Rp ^ (2 * κ.T) * (κ.T * X) := mul_le_mul_of_nonneg_left a2 (by positivity)
      _ = _ := by ring
  have rem_succ : ∀ t < κ.T, rem (t + 1) = I.S.stp t (rem t) (G t - ω t • I.mDpsi (θp t) (I.lam w ω θp x t).1) := by
    intro t ht
    simp only [rem]
    rw [dev_succ t ht, lam_succ, I.S.stp_sub]
    congr 1; abel
  have split : ∀ t < κ.T, G t - ω t • I.mDpsi (θp t) (I.lam w ω θp x t).1
      = ∑ s, w t s • (I.S.psi (x s) (I.S.wrun w θ₀ x t).1 - I.S.psi (x s) (θp t) - I.S.dpsi (x s) (θp t) (dev t).1)
        + ∑ s, w t s • I.S.dpsi (x s) (θp t) (rem t).1 + I.dxi w θp x t (I.lam w ω θp x t).1 := by
    intro t ht
    have e1 : I.dxi w θp x t (I.lam w ω θp x t).1 = ∑ s, w t s • (I.S.dpsi (x s) (θp t) (I.lam w ω θp x t).1)
        - ω t • I.mDpsi (θp t) (I.lam w ω θp x t).1 := by
      rw [← h.mass t ht, Finset.sum_smul, ← Finset.sum_sub_distrib]
      unfold dxi
      have h0 := map_sum (ContinuousLinearMap.apply ℝ I.Θ (I.lam w ω θp x t).1)
        (fun s => w t s • (I.S.dpsi (x s) (θp t) - I.mDpsi (θp t))) Finset.univ
      simp only [ContinuousLinearMap.apply_apply] at h0
      rw [h0]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← smul_sub]; rfl
    rw [e1]
    simp only [G]
    rw [← add_sub_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← smul_add, ← smul_add]
    congr 1
    rw [rem1 t, map_add]; abel
  have hrem : ∀ t ≤ κ.T, nrm (rem t) ≤ capB κ Rp ^ t * ∑ i ∈ range t, (nrm (dev i) ^ 2
      + ‖I.dxi w θp x i (I.lam w ω θp x i).1‖) := by
    refine gron hB (fun t _ => by positivity) (by simp [rem, dev, GDSpec.wrun, prun, nrm, lam, infl]) fun t ht => ?_
    rw [rem_succ t ht]
    refine (nrm_step I ht _ _).trans ?_
    rw [hBe, mul_assoc (3 * κ.A ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have n1 : ‖∑ s, w t s • (I.S.psi (x s) (I.S.wrun w θ₀ x t).1 - I.S.psi (x s) (θp t) - I.S.dpsi (x s) (θp t) (dev t).1)‖
        ≤ q * capW κ Rp * ‖(dev t).1‖ ^ 2 := by
      refine wsum_norm h hx ht hq0 (by positivity) _ fun s => ?_
      have := (I.samp hρ1 (x s) (b2 t ht.le) (b1 t ht.le)).2.2.1
      rwa [hqρ, ← dev1] at this
    have n2 : ‖∑ s, w t s • I.S.dpsi (x s) (θp t) (rem t).1‖ ≤ q * capW κ Rp * ‖(rem t).1‖ := by
      refine wsum_norm h hx ht hq0 (norm_nonneg _) _ fun s => ?_
      have := (I.samp hρ1 (x s) (b2 t ht.le) (b1 t ht.le)).2.1
      rw [hqρ] at this
      exact ((I.S.dpsi (x s) (θp t)).le_opNorm _).trans (mul_le_mul_of_nonneg_right this (norm_nonneg _))
    rw [split t ht]
    have a1 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2))
      (le_refl ‖I.dxi w θp x t (I.lam w ω θp x t).1‖))
    have hqW := mul_nonneg hq0 hW0
    have a2 := mul_le_mul_of_nonneg_left (fst_le_nrm (rem t)) hqW
    have a3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (fst_le_nrm (dev t)) 2) hqW
    have a4 := mul_nonneg hqW (norm_nonneg (I.dxi w θp x t (I.lam w ω θp x t).1))
    have a5 : 0 ≤ nrm (dev t) ^ 2 := by positivity
    nlinarith
  have hremT : nrm (rem κ.T) ≤ capB κ Rp ^ κ.T * (κ.T * (capB κ Rp ^ (2 * κ.T) * κ.T * X) + Y) := by
    refine (hrem κ.T le_rfl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Finset.sum_add_distrib, ← hY]
    refine add_le_add ?_ le_rfl
    refine (Finset.sum_le_sum fun i hi => hdev2 i (Finset.mem_range.1 hi).le).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e1 : (I.S.wrun w θ₀ x κ.T).1 - (I.prun ω θ₀ κ.T).1 = (dev κ.T).1 := by simp only [dev, Prod.fst_sub]
  have e2 : (I.S.wrun w θ₀ x κ.T).1 - (I.prun ω θ₀ κ.T).1 - (I.lam w ω θp x κ.T).1 = (rem κ.T).1 := by
    rw [e1, rem1]; abel
  rw [e2, e1, herr]
  have f1 := (fst_le_nrm (rem κ.T)).trans hremT
  have f2 := (pow_le_pow_left₀ (norm_nonneg _) (fst_le_nrm (dev κ.T)) 2).trans (hdev2 κ.T le_rfl)
  obtain ⟨β, hβ⟩ : ∃ β, β = capB κ Rp ^ (2 * κ.T) * (κ.T : ℝ) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = capB κ Rp ^ κ.T := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  have hE : capE κ Rp = β + γ * (κ.T * β + 1) := by rw [hβ, hγ]; rfl
  rw [← hβ, ← hγ] at f1
  rw [← hβ] at f2
  rw [hE]
  have hT0 : (0 : ℝ) ≤ κ.T := Nat.cast_nonneg _
  nlinarith [mul_nonneg hβ0 hY0, mul_nonneg hγ0 hX0, mul_nonneg (mul_nonneg hγ0 (mul_nonneg hT0 hβ0)) hY0]

/-! ## The loss of the deployed model against the average loss of the fold models -/

variable (I) in
/-- The second-order error of all `K + 1` runs. -/
noncomputable def gapErr (x : I.Ω) : ℝ :=
  I.err I.S.allWt I.mass (fun t => (I.prun I.mass (I.S.init I.k0) t).1) x
    + (∑ k, I.err (I.S.foldWt k) I.mass (fun t => (I.prun I.mass (I.S.init I.k0) t).1) x) / κ.K

/-- **At every point the loss of the deployed model equals the average loss of the fold models, up to second order.** -/
theorem loss_gap (hR : RowHyp I.S I.P Rp) (hB : I.Balanced) {x : I.Ω} (hx : I.Good Rp x) (ζ : I.Z) :
    |I.lossAll x ζ - (∑ k, I.cv.φ x k ∅ ζ) / κ.K| ≤ capq κ Rp * capE κ Rp * I.S.siz κ.c ζ * I.gapErr x := by
  have hK : (0 : ℝ) < κ.K := by have := κ.two_le_K; exact_mod_cast (by omega : 0 < κ.K)
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀, θ₀ = I.S.init I.k0 := ⟨_, rfl⟩
  have h0 : ‖θ₀‖ ≤ κ.C₀ := by rw [hθ₀]; exact I.hyp.init_le _
  obtain ⟨θp, hθp⟩ : ∃ θp : ℕ → I.Θ, θp = fun t => (I.prun I.mass θ₀ t).1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = capq κ Rp := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact capq_nonneg κ Rp
  have hS0 := I.S.siz_nonneg κ.c ζ
  have hρ1 := capR_ge κ Rp κ.T
  -- one run
  have one : ∀ w : ℕ → Pt κ.K I.b → ℝ, Wts I w I.mass →
      |I.S.score ζ (I.S.read ζ (I.S.wrun w θ₀ x κ.T).1) - I.S.score ζ (I.S.read ζ (θp κ.T))
        - I.S.dsc ζ (θp κ.T) (I.lam w I.mass θp x κ.T).1| ≤ q * I.S.siz κ.c ζ * (capE κ Rp * I.err w I.mass θp x) := by
    intro w h
    have b1 : ‖(I.S.wrun w θ₀ x κ.T).1‖ ≤ capR κ Rp κ.T := (fst_le_nrm _).trans (wrun_le h hx h0 _ le_rfl)
    have b2 : ‖θp κ.T‖ ≤ capR κ Rp κ.T := by rw [hθp]; exact (fst_le_nrm _).trans (prun_le hR h h0 _ le_rfl)
    obtain ⟨-, -, -, -, c1, c2⟩ := I.samp hρ1 ζ b2 b1
    have hr := rem_le hR h h0 hx
    rw [← hθp] at hr
    have e0 : (I.prun I.mass θ₀ κ.T).1 = θp κ.T := by rw [hθp]
    rw [e0] at hr
    change _ ≤ capq κ Rp * _ at c1
    change _ ≤ capq κ Rp * _ * _ at c2
    rw [← hq] at c1 c2
    obtain ⟨d, hd⟩ : ∃ d, d = (I.S.wrun w θ₀ x κ.T).1 - θp κ.T := ⟨_, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l, l = (I.lam w I.mass θp x κ.T).1 := ⟨_, rfl⟩
    rw [← hd] at c2 hr
    rw [← hl] at hr ⊢
    have e : I.S.score ζ (I.S.read ζ (I.S.wrun w θ₀ x κ.T).1) - I.S.score ζ (I.S.read ζ (θp κ.T)) - I.S.dsc ζ (θp κ.T) l
        = (I.S.score ζ (I.S.read ζ (I.S.wrun w θ₀ x κ.T).1) - I.S.score ζ (I.S.read ζ (θp κ.T)) - I.S.dsc ζ (θp κ.T) d)
          + I.S.dsc ζ (θp κ.T) (d - l) := by rw [map_sub]; ring
    rw [e]
    have c3 : |I.S.dsc ζ (θp κ.T) (d - l)| ≤ q * I.S.siz κ.c ζ * ‖d - l‖ := by
      rw [← Real.norm_eq_abs]
      exact ((I.S.dsc ζ (θp κ.T)).le_opNorm _).trans (mul_le_mul_of_nonneg_right c1 (norm_nonneg _))
    calc _ ≤ q * I.S.siz κ.c ζ * ‖d‖ ^ 2 + q * I.S.siz κ.c ζ * ‖d - l‖ := (abs_add_le _ _).trans (add_le_add c2 c3)
      _ = q * I.S.siz κ.c ζ * (‖d - l‖ + ‖d‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (mul_nonneg hq0 hS0)
  have hphi : ∀ k, I.cv.φ x k ∅ ζ = I.S.score ζ (I.S.read ζ (I.S.wrun (I.S.foldWt k) θ₀ x κ.T).1) := by
    intro k
    show I.S.score ζ (I.S.read ζ (I.S.run x k ∅ κ.T).1) = _
    rw [I.S.run_eq_wrun, hB.init_eq k, ← hθ₀]
  have hall : I.lossAll x ζ = I.S.score ζ (I.S.read ζ (I.S.wrun I.S.allWt θ₀ x κ.T).1) := by
    rw [hθ₀]; rfl
  obtain ⟨sc, hsc⟩ : ∃ sc : (ℕ → Pt κ.K I.b → ℝ) → ℝ, sc = fun w => I.S.score ζ (I.S.read ζ (I.S.wrun w θ₀ x κ.T).1) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : (ℕ → Pt κ.K I.b → ℝ) → ℝ, r = fun w => sc w - I.S.score ζ (I.S.read ζ (θp κ.T))
      - I.S.dsc ζ (θp κ.T) (I.lam w I.mass θp x κ.T).1 := ⟨_, rfl⟩
  have hrle : ∀ w, Wts I w I.mass → |r w| ≤ q * I.S.siz κ.c ζ * (capE κ Rp * I.err w I.mass θp x) := fun w h => by
    rw [hr, hsc]; exact one w h
  have hav : I.S.dsc ζ (θp κ.T) (I.lam I.S.allWt I.mass θp x κ.T).1
      = (∑ k, I.S.dsc ζ (θp κ.T) (I.lam (I.S.foldWt k) I.mass θp x κ.T).1) / κ.K := by
    rw [lam_avg, Prod.smul_fst, map_smul, Prod.fst_sum, map_sum, smul_eq_mul, inv_mul_eq_div]
  have key : I.lossAll x ζ - (∑ k, I.cv.φ x k ∅ ζ) / κ.K = r I.S.allWt - (∑ k, r (I.S.foldWt k)) / κ.K := by
    have e1 : ∑ k, r (I.S.foldWt k) = ∑ k, sc (I.S.foldWt k) - κ.K * I.S.score ζ (I.S.read ζ (θp κ.T))
        - ∑ k, I.S.dsc ζ (θp κ.T) (I.lam (I.S.foldWt k) I.mass θp x κ.T).1 := by
      rw [hr]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e2 : r I.S.allWt = sc I.S.allWt - I.S.score ζ (I.S.read ζ (θp κ.T))
        - I.S.dsc ζ (θp κ.T) (I.lam I.S.allWt I.mass θp x κ.T).1 := by rw [hr]
    have e3 : ∑ k, I.cv.φ x k ∅ ζ = ∑ k, sc (I.S.foldWt k) := Finset.sum_congr rfl fun k _ => by rw [hphi, hsc]
    rw [e1, e2, e3, hav, hall, hsc]
    field_simp
    ring
  rw [key]
  have t1 := hrle _ (I.wts_all hB)
  have t2 : |(∑ k, r (I.S.foldWt k)) / κ.K| ≤ q * I.S.siz κ.c ζ * (capE κ Rp * ((∑ k, I.err (I.S.foldWt k) I.mass θp x) / κ.K)) := by
    rw [abs_div, abs_of_pos hK, div_le_iff₀ hK]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hrle _ (I.wts_fold hB k)).trans (le_of_eq ?_))
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    field_simp
  refine (abs_sub _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
  unfold gapErr
  rw [← hθ₀, ← hθp, ← hq]
  ring

end Inst
end CVNet
