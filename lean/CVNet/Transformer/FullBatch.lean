import CVNet.Transformer.TokenNetworks
/-! # Full-batch gradient descent as a special case -/

open MeasureTheory Finset Function

namespace CVNet

section gd
variable {d : ℕ} {μ ι : Type} [Fintype μ] [Fintype ι] {K b : ℕ}

/-- Full-batch gradient descent with initial values `init k` and step size `lr t` at step `t`. -/
noncomputable def THP.gd (init : Fin K → TPar d μ ι) (lr : ℕ → ℝ) : THP d μ ι K b where
  init := init
  α t τ := if τ = t then 1 else 0
  β t τ := if τ = t then lr t else 0
  γ t τ := if τ = t then 1 else 0
  wt _ _ _ := 1

theorem THP.gd_bdd (init : Fin K → TPar d μ ι) (lr : ℕ → ℝ) (T : ℕ) {A C₀ : ℝ} (h : ∀ k, ‖init k‖ ≤ C₀)
    (hlr : ∀ t < T, |lr t| ≤ A) : (THP.gd (b := b) init lr).Bdd T (max A 1) C₀ where
  init_le := h
  α_le t _ τ _ := by
    show |(if τ = t then (1 : ℝ) else 0)| ≤ _
    split_ifs
    · rw [abs_one]; exact le_max_right _ _
    · rw [abs_zero]; exact zero_le_one.trans (le_max_right _ _)
  β_le t ht τ _ := by
    show |(if τ = t then lr t else 0)| ≤ _
    split_ifs
    · exact (hlr t ht).trans (le_max_left _ _)
    · rw [abs_zero]; exact zero_le_one.trans (le_max_right _ _)
  γ_le t _ τ _ := by
    show |(if τ = t then (1 : ℝ) else 0)| ≤ _
    split_ifs
    · rw [abs_one]; exact le_max_right _ _
    · rw [abs_zero]; exact zero_le_one.trans (le_max_right _ _)
  wt_le _ _ _ _ := by
    show |(1 : ℝ)| ≤ _
    rw [abs_one]; exact le_max_right _ _

variable {N : ℕ} {S Λ : Type} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] {Z : Type} [MeasurableSpace Z]

theorem TokNet.spec_gd (net : TokNet N μ ι S Λ) (l : Λ) {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S}
    (hs : Measurable side) (init : Fin K → TPar d μ ι) (lr : ℕ → ℝ) (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    (net.spec l hf hs (THP.gd init lr)).theta x k D (t + 1) = (net.spec l hf hs (THP.gd init lr)).theta x k D t
      - lr t • gradient (fun θ : TPar d μ ι => (((K : ℝ) - 1) * b)⁻¹ *
          ∑ s ∈ GDSpec.trainPts k D, net.loss l (side (x s)) (trdL (feat (x s)) θ)) ((net.spec l hf hs (THP.gd init lr)).theta x k D t) := by
  set Sp := net.spec l hf hs (THP.gd (b := b) init lr) with hSp
  set θ := Sp.theta x k D t with hθ
  have h1 : ∀ s : Pt K b, HasFDerivAt (fun θ : TPar d μ ι => net.loss l (side (x s)) (trdL (feat (x s)) θ))
      (InnerProductSpace.toDual ℝ (TPar d μ ι) (Sp.pgrad t (x s) θ)) θ := fun s =>
    (tg_hasGradientAt_comp (trdL (feat (x s))) θ
      ((net.loss_temp.1 (l, side (x s))).differentiable (by norm_num) _)).hasFDerivAt
  have h2 := (HasFDerivAt.fun_sum (u := GDSpec.trainPts k D) fun s _ => h1 s).const_mul (((K : ℝ) - 1) * b)⁻¹
  have h3 : gradient (fun θ : TPar d μ ι => (((K : ℝ) - 1) * b)⁻¹ *
      ∑ s ∈ GDSpec.trainPts k D, net.loss l (side (x s)) (trdL (feat (x s)) θ)) θ
        = (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k D, Sp.pgrad t (x s) θ := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    convert h2 using 1
    simp only [map_smul, map_sum]
  have hq : Sp.query x k D t = θ := by
    have h4 : Sp.query x k D t = ∑ u ∈ range (t + 1), (if u = t then (1 : ℝ) else 0) • Sp.theta x k D u := rfl
    rw [h4, sum_ite_last, one_smul]
  have hA : ∑ τ ∈ range (t + 1), Sp.α t τ • Sp.theta x k D τ = θ := by
    have h4 : ∑ τ ∈ range (t + 1), Sp.α t τ • Sp.theta x k D τ
        = ∑ τ ∈ range (t + 1), (if τ = t then (1 : ℝ) else 0) • Sp.theta x k D τ := rfl
    rw [h4, sum_ite_last, one_smul]
  have hB : ∑ τ ∈ range (t + 1), (Sp.β t τ / (((K : ℝ) - 1) * b)) • ∑ s ∈ GDSpec.trainPts k D,
      Sp.wt k τ s • Sp.pgrad τ (x s) (Sp.query x k D τ)
        = lr t • ((((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k D, Sp.pgrad t (x s) θ) := by
    have h5 : ∀ τ ∈ range (t + 1), (Sp.β t τ / (((K : ℝ) - 1) * b)) • ∑ s ∈ GDSpec.trainPts k D,
          Sp.wt k τ s • Sp.pgrad τ (x s) (Sp.query x k D τ)
        = (if τ = t then lr t else 0) • ((((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k D, Sp.pgrad τ (x s) (Sp.query x k D τ)) := by
      intro τ _
      have h6 : Sp.β t τ = if τ = t then lr t else 0 := rfl
      have h7 : ∀ s, Sp.wt k τ s = 1 := fun s => rfl
      simp only [h6, h7, one_smul]
      rw [smul_smul, div_eq_mul_inv]
    have h8 := (sum_congr rfl h5).trans (sum_ite_last (lr t)
      (fun τ => (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k D, Sp.pgrad τ (x s) (Sp.query x k D τ)) t)
    rw [hq] at h8
    exact h8
  rw [LSpec.theta_succ, h3, hA, hB]

end gd

end CVNet
