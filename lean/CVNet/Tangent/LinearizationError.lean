import CVNet.Tangent.OneStep
import CVNet.Group
/-! # One step of the normalised linearisation error -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

theorem Inst.tang_err_step (I : Inst.{u} κ) (k : Fin κ.K) (t : ℕ) (ht : t < κ.T) {G : Finset (Pt κ.K I.b)}
    {j : Pt κ.K I.b} (hj : j.1 ≠ k) (hjG : j ∈ G) (w : ℝ) (x : I.Ω) {ρ Q μ : ℝ}
    (hL : (I.step x k t).Loc ∅ (I.X x) ρ Q) (hμ : ∀ s, j ≠ s → ‖I.S.read (x s) (del j (I.θ x k t) ∅)‖ ≤ μ)
    (hμ0 : 0 ≤ μ) :
    ‖I.S.tan w x k G j (t + 1) - del j (I.run x k (t + 1)) ∅‖ ≤
      2 * κ.A ^ 2 * ‖I.S.tan w x k G j t - del j (I.run x k t) ∅‖ + (I.L)⁻¹ * (2 * κ.A * (I.X x * Q *
        (|w| * (I.X x * ‖I.S.tan w x k G j t - del j (I.run x k t) ∅‖)
          + |w - 1| * (I.X x * ‖del j (I.run x k t) ∅‖) + √I.n * μ ^ 2 + √(G.card : ℝ) * μ))) := by
  obtain ⟨𝓐, 𝓑, hA, hB, hrun, htan⟩ := I.tang_lin k t ht
  have hA1 := κ.one_le_A
  have hX := I.X_nonneg x
  have hQ := hL.Q_nonneg
  have hL0 : 0 ≤ (I.L)⁻¹ := (inv_pos.2 I.L_pos).le
  obtain ⟨V, hV⟩ : ∃ V, V = I.S.tan w x k G j t := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = del j (I.run x k t) ∅ := ⟨_, rfl⟩
  have hDθ : del j (I.step x k t).θ ∅ = D.1 := by rw [hD]; rfl
  have e1 : I.S.tan w x k G j (t + 1) =
      𝓐 V + (I.L)⁻¹ • 𝓑 (w • (I.step x k t).tangC G V.1 + (I.step x k t).tangF j) := by
    have h := htan w x G fun t => I.S.force x k t j
    rw [show I.S.tan w x k G j (t + 1) = I.S.tanF w x k G (fun t => I.S.force x k t j) (t + 1) from rfl, h,
      I.tang_curv_eq, I.tang_force_eq, hV, ← map_smul, smul_add, smul_comm w]
    rfl
  have e2 : del j (I.run x k (t + 1)) ∅ = 𝓐 D + (I.L)⁻¹ • 𝓑 (del j (I.step x k t).g ∅) := by
    rw [hD]; exact del_lin 𝓐 𝓑 (I.L)⁻¹ (hrun x) j ∅
  have e3 : I.S.tan w x k G j (t + 1) - del j (I.run x k (t + 1)) ∅ = 𝓐 (V - D) + (I.L)⁻¹ •
      𝓑 (w • (I.step x k t).tangC G ((V - D).1 + del j (I.step x k t).θ ∅) + (I.step x k t).tangF j
        - del j (I.step x k t).g ∅) := by
    have : (V - D).1 + del j (I.step x k t).θ ∅ = V.1 := by rw [hDθ, Prod.fst_sub, sub_add_cancel]
    rw [this, e1, e2, map_sub, map_sub, smul_sub]; abel
  rw [← hV, ← hD, e3]
  refine (norm_lin_le 𝓐 𝓑 hA hB hL0 _ _).trans (add_le_add le_rfl ?_)
  have hjS : j ∈ (I.step x k t).S := by simp [Inst.step, hj]
  have h1 := StepD.tang_err hL hjS hjG hμ hμ0 w (V - D).1
  rw [I.grp_card_pt, hDθ] at h1
  rw [hDθ]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)) hL0
  have h2 : ‖(V - D).1‖ ≤ ‖V - D‖ := norm_fst_le _
  have h3 : ‖D.1‖ ≤ ‖D‖ := norm_fst_le _
  gcongr

theorem Inst.tang_ratio (I : Inst.{u} κ) {h : ℕ} (h1 : 1 ≤ h) (hb : h ≤ I.b) {w : ℝ} (hw : |w - 1| ≤ 2 * h / I.b)
    {N : ℕ} (hN : N ≤ κ.K * h) : 0 < √((h : ℝ) / I.b) ∧ √((h : ℝ) / I.b) ≤ 1 ∧ |w| ≤ 3 ∧
      |w - 1| ≤ 2 * √((h : ℝ) / I.b) ∧ √(N : ℝ) ≤ √I.n * √((h : ℝ) / I.b) ∧ 1 ≤ √I.n * √((h : ℝ) / I.b) := by
  have hb0 : (0 : ℝ) < I.b := by have := I.two_le_b; positivity
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have hhb : (h : ℝ) ≤ I.b := by exact_mod_cast hb
  have hK : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  have hq0 : 0 < (h : ℝ) / I.b := by positivity
  have hq1 : (h : ℝ) / I.b ≤ 1 := (div_le_one hb0).2 hhb
  have hr1 : √((h : ℝ) / I.b) ≤ 1 := Real.sqrt_le_one.2 hq1
  have hr0 : 0 < √((h : ℝ) / I.b) := Real.sqrt_pos.2 hq0
  have hqr : (h : ℝ) / I.b ≤ √((h : ℝ) / I.b) := by
    calc (h : ℝ) / I.b = √((h : ℝ) / I.b) * √((h : ℝ) / I.b) := (Real.mul_self_sqrt hq0.le).symm
      _ ≤ √((h : ℝ) / I.b) * 1 := mul_le_mul_of_nonneg_left hr1 hr0.le
      _ = _ := mul_one _
  have hw2 : |w - 1| ≤ 2 * ((h : ℝ) / I.b) := hw.trans (le_of_eq (by ring))
  have hnq : I.n * ((h : ℝ) / I.b) = κ.K * h := by unfold Inst.n; field_simp
  have hpr : √I.n * √((h : ℝ) / I.b) = √((κ.K : ℝ) * h) := by
    rw [← Real.sqrt_mul I.n_pos.le, hnq]
  refine ⟨hr0, hr1, ?_, hw2.trans (by linarith), ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub w 1
    rw [abs_one] at this
    linarith
  · rw [hpr]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  · rw [hpr]
    exact Real.one_le_sqrt.2 (by nlinarith)

theorem Inst.tang_err_step' (I : Inst.{u} κ) (k : Fin κ.K) (t : ℕ) (ht : t < κ.T) {G : Finset (Pt κ.K I.b)}
    {j : Pt κ.K I.b} (hj : j.1 ≠ k) (hjG : j ∈ G) {h : ℕ} (h1 : 1 ≤ h) (hb : h ≤ I.b) (hG : G.card ≤ κ.K * h)
    {w : ℝ} (hw : |w - 1| ≤ 2 * h / I.b) (x : I.Ω) {ρ Q μ : ℝ}
    (hL : (I.step x k t).Loc ∅ (I.X x) ρ Q) (hμ : ∀ s, j ≠ s → ‖I.S.read (x s) (del j (I.θ x k t) ∅)‖ ≤ μ)
    (hμ0 : 0 ≤ μ) :
    ‖I.S.tan w x k G j (t + 1) - del j (I.run x k (t + 1)) ∅‖ / √((h : ℝ) / I.b) ≤
      2 * κ.A ^ 2 * (‖I.S.tan w x k G j t - del j (I.run x k t) ∅‖ / √((h : ℝ) / I.b))
        + (I.L)⁻¹ * (2 * κ.A * (I.X x * Q *
        (3 * (I.X x * (‖I.S.tan w x k G j t - del j (I.run x k t) ∅‖ / √((h : ℝ) / I.b)))
          + 2 * (I.X x * ‖del j (I.run x k t) ∅‖) + I.n * μ ^ 2 + √I.n * μ))) := by
  obtain ⟨hr0, hr1, w3, w1, hN, hn1⟩ := I.tang_ratio h1 hb hw hG
  have key := I.tang_err_step k t ht hj hjG w x hL hμ hμ0
  obtain ⟨r, hr⟩ : ∃ r, r = √((h : ℝ) / I.b) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ‖I.S.tan w x k G j t - del j (I.run x k t) ∅‖ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ‖del j (I.run x k t) ∅‖ := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ norm_nonneg _
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  have hA1 := κ.one_le_A
  have hX := I.X_nonneg x
  have hQ := hL.Q_nonneg
  have hL0 : 0 ≤ (I.L)⁻¹ := (inv_pos.2 I.L_pos).le
  have hsn : 0 ≤ √I.n := Real.sqrt_nonneg _
  have hnn : √I.n * √I.n = I.n := Real.mul_self_sqrt I.n_pos.le
  rw [← hr] at hr0 hr1 w1 hN hn1 ⊢
  rw [← hV, ← hd] at key
  rw [← hV, ← hd, div_le_iff₀ hr0]
  refine key.trans ?_
  have a1 : |w| * (I.X x * V) ≤ 3 * (I.X x * V) := by gcongr
  have a2 : |w - 1| * (I.X x * d) ≤ 2 * r * (I.X x * d) := by gcongr
  have a3 : √I.n * μ ^ 2 ≤ r * (I.n * μ ^ 2) := by
    calc √I.n * μ ^ 2 = √I.n * μ ^ 2 * 1 := (mul_one _).symm
      _ ≤ √I.n * μ ^ 2 * (√I.n * r) := mul_le_mul_of_nonneg_left hn1 (by positivity)
      _ = r * (√I.n * √I.n * μ ^ 2) := by ring
      _ = _ := by rw [hnn]
  have a4 : √(G.card : ℝ) * μ ≤ √I.n * r * μ := mul_le_mul_of_nonneg_right hN hμ0
  have a5 : |w| * (I.X x * V) + |w - 1| * (I.X x * d) + √I.n * μ ^ 2 + √(G.card : ℝ) * μ ≤
      (3 * (I.X x * (V / r)) + 2 * (I.X x * d) + I.n * μ ^ 2 + √I.n * μ) * r := by
    have : 3 * (I.X x * (V / r)) * r = 3 * (I.X x * V) := by field_simp
    nlinarith
  calc _ ≤ 2 * κ.A ^ 2 * V + (I.L)⁻¹ * (2 * κ.A * (I.X x * Q *
        ((3 * (I.X x * (V / r)) + 2 * (I.X x * d) + I.n * μ ^ 2 + √I.n * μ) * r))) := by gcongr
    _ = _ := by field_simp

end CVNet
