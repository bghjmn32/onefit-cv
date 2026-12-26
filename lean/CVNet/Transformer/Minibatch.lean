import CVNet.Transformer.FullBatch
/-! # Mini-batch momentum with weight decay as a special case -/

open MeasureTheory Finset Function

namespace CVNet

theorem tok_sum_ite_prev {V : Type*} [AddCommGroup V] [Module ℝ V] (m : ℝ) (f : ℕ → V) (t : ℕ) :
    ∑ τ ∈ range (t + 1), (if τ = t - 1 then m else 0) • f τ = m • f (t - 1) := by
  rw [Finset.sum_eq_single (t - 1)]
  · rw [ite_eq_left rfl]
  · intro τ _ h
    rw [ite_eq_right h, zero_smul]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

section sgd
variable {d : ℕ} {μ ι : Type} [Fintype μ] [Fintype ι] {K b : ℕ}

/-- Mini-batch momentum with weight decay. At `t = 0` one has `t - 1 = 0`, and the momentum term
is zero. -/
noncomputable def THP.sgd (init : Fin K → TPar d μ ι) (lr wd mom : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b)) : THP d μ ι K b where
  init := init
  α t τ := (if τ = t then 1 - lr t * wd t else 0) + ((if τ = t then mom t else 0) - if τ = t - 1 then mom t else 0)
  β t τ := if τ = t then lr t else 0
  γ t τ := if τ = t then 1 else 0
  wt k t s := if s ∈ B k t then ((K : ℝ) - 1) * b / (B k t).card else 0

theorem THP.sgd_bdd (init : Fin K → TPar d μ ι) (lr wd mom : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b)) (T : ℕ) {A ρ C₀ : ℝ}
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (h : ∀ k, ‖init k‖ ≤ C₀) (hlr : ∀ t < T, |lr t| ≤ A) (hwd : ∀ t < T, |wd t| ≤ A)
    (hmom : ∀ t < T, |mom t| ≤ A) (hB : ∀ k, ∀ t < T, ((K : ℝ) - 1) * b ≤ ρ * (B k t).card) :
    (THP.sgd init lr wd mom B).Bdd T (1 + A ^ 2 + 2 * A + ρ) C₀ where
  init_le := h
  α_le t ht τ _ := by
    show |(if τ = t then 1 - lr t * wd t else 0) + ((if τ = t then mom t else 0) - if τ = t - 1 then mom t else 0)| ≤ _
    have h4 : |lr t * wd t| ≤ A ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (hlr t ht) (hwd t ht) (abs_nonneg _) hA
    have e4 := abs_le.mp h4
    have e3 := abs_le.mp (hmom t ht)
    have hA2 : 0 ≤ A ^ 2 := by positivity
    rw [abs_le]
    split_ifs <;> constructor <;> linarith [e4.1, e4.2, e3.1, e3.2]
  β_le t ht τ _ := by
    show |(if τ = t then lr t else 0)| ≤ _
    have e1 := abs_le.mp (hlr t ht)
    have hA2 : 0 ≤ A ^ 2 := by positivity
    rw [abs_le]
    split_ifs <;> constructor <;> linarith [e1.1, e1.2]
  γ_le t _ τ _ := by
    show |(if τ = t then (1 : ℝ) else 0)| ≤ _
    have hA2 : 0 ≤ A ^ 2 := by positivity
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  wt_le k t ht s := by
    show |(if s ∈ B k t then ((K : ℝ) - 1) * b / (B k t).card else 0)| ≤ _
    have hp : 0 ≤ 1 + A ^ 2 + 2 * A := by positivity
    split_ifs with hs
    · have hc : (0 : ℝ) < (B k t).card := by exact_mod_cast card_pos.mpr ⟨s, hs⟩
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast k.pos
      have h0 : 0 ≤ ((K : ℝ) - 1) * b := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      rw [abs_of_nonneg (div_nonneg h0 hc.le)]
      have h1 : ((K : ℝ) - 1) * b / (B k t).card ≤ ρ := (div_le_iff₀ hc).mpr (hB k t ht)
      linarith
    · rw [abs_zero]
      linarith

variable {N : ℕ} {S Λ : Type} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] {Z : Type} [MeasurableSpace Z]

theorem TokNet.spec_sgd (net : TokNet N μ ι S Λ) (l : Λ) {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S}
    (hs : Measurable side) (init : Fin K → TPar d μ ι) (lr wd mom : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b))
    (hL : ((K : ℝ) - 1) * b ≠ 0) (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    (net.spec l hf hs (THP.sgd init lr wd mom B)).theta x k D (t + 1) = (net.spec l hf hs (THP.sgd init lr wd mom B)).theta x k D t
      - lr t • (gradient (fun θ : TPar d μ ι => ((B k t).card : ℝ)⁻¹ *
          ∑ s ∈ GDSpec.trainPts k D with s ∈ B k t, net.loss l (side (x s)) (trdL (feat (x s)) θ))
            ((net.spec l hf hs (THP.sgd init lr wd mom B)).theta x k D t)
          + wd t • (net.spec l hf hs (THP.sgd init lr wd mom B)).theta x k D t)
      + mom t • ((net.spec l hf hs (THP.sgd init lr wd mom B)).theta x k D t
          - (net.spec l hf hs (THP.sgd init lr wd mom B)).theta x k D (t - 1)) := by
  set Sp := net.spec l hf hs (THP.sgd init lr wd mom B) with hSp
  set θ := Sp.theta x k D t with hθ
  have h1 : ∀ s : Pt K b, HasFDerivAt (fun θ : TPar d μ ι => net.loss l (side (x s)) (trdL (feat (x s)) θ))
      (InnerProductSpace.toDual ℝ (TPar d μ ι) (Sp.pgrad t (x s) θ)) θ := fun s =>
    (tg_hasGradientAt_comp (trdL (feat (x s))) θ
      ((net.loss_temp.1 (l, side (x s))).differentiable (by norm_num) _)).hasFDerivAt
  have h2 := (HasFDerivAt.fun_sum (u := (GDSpec.trainPts k D).filter fun s => s ∈ B k t) fun s _ => h1 s).const_mul ((B k t).card : ℝ)⁻¹
  have h3 : gradient (fun θ : TPar d μ ι => ((B k t).card : ℝ)⁻¹ *
      ∑ s ∈ GDSpec.trainPts k D with s ∈ B k t, net.loss l (side (x s)) (trdL (feat (x s)) θ)) θ
        = ((B k t).card : ℝ)⁻¹ • ∑ s ∈ GDSpec.trainPts k D with s ∈ B k t, Sp.pgrad t (x s) θ := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    convert h2 using 1
    simp only [map_smul, map_sum]
  have hq : Sp.query x k D t = θ := by
    have h4 : Sp.query x k D t = ∑ u ∈ range (t + 1), (if u = t then (1 : ℝ) else 0) • Sp.theta x k D u := rfl
    rw [h4, sum_ite_last, one_smul]
  have hA : ∑ τ ∈ range (t + 1), Sp.α t τ • Sp.theta x k D τ
      = (1 - lr t * wd t) • θ + (mom t • θ - mom t • Sp.theta x k D (t - 1)) := by
    have h4 : ∀ τ ∈ range (t + 1), Sp.α t τ • Sp.theta x k D τ
        = (if τ = t then 1 - lr t * wd t else 0) • Sp.theta x k D τ
          + ((if τ = t then mom t else 0) • Sp.theta x k D τ - (if τ = t - 1 then mom t else 0) • Sp.theta x k D τ) := fun τ _ => by
      have h5 : Sp.α t τ = (if τ = t then 1 - lr t * wd t else 0) + ((if τ = t then mom t else 0) - if τ = t - 1 then mom t else 0) := rfl
      rw [h5, add_smul, sub_smul]
    rw [sum_congr rfl h4, sum_add_distrib, sum_sub_distrib, sum_ite_last, sum_ite_last, tok_sum_ite_prev]
  have hB : ∑ τ ∈ range (t + 1), (Sp.β t τ / (((K : ℝ) - 1) * b)) • ∑ s ∈ GDSpec.trainPts k D,
      Sp.wt k τ s • Sp.pgrad τ (x s) (Sp.query x k D τ)
        = lr t • (((B k t).card : ℝ)⁻¹ • ∑ s ∈ GDSpec.trainPts k D with s ∈ B k t, Sp.pgrad t (x s) θ) := by
    have h5 : ∀ τ ∈ range (t + 1), (Sp.β t τ / (((K : ℝ) - 1) * b)) • ∑ s ∈ GDSpec.trainPts k D,
          Sp.wt k τ s • Sp.pgrad τ (x s) (Sp.query x k D τ)
        = (if τ = t then lr t else 0) • (((B k τ).card : ℝ)⁻¹ •
            ∑ s ∈ GDSpec.trainPts k D with s ∈ B k τ, Sp.pgrad τ (x s) (Sp.query x k D τ)) := by
      intro τ _
      have h6 : Sp.β t τ = if τ = t then lr t else 0 := rfl
      have h7 : ∀ s, Sp.wt k τ s = if s ∈ B k τ then ((K : ℝ) - 1) * b / (B k τ).card else 0 := fun s => rfl
      have h8 : ∑ s ∈ GDSpec.trainPts k D, Sp.wt k τ s • Sp.pgrad τ (x s) (Sp.query x k D τ)
          = (((K : ℝ) - 1) * b / (B k τ).card) • ∑ s ∈ GDSpec.trainPts k D with s ∈ B k τ, Sp.pgrad τ (x s) (Sp.query x k D τ) := by
        rw [smul_sum, sum_filter]
        refine sum_congr rfl fun s _ => ?_
        rw [h7]
        split_ifs
        · rfl
        · rw [zero_smul]
      rw [h8, h6, smul_smul, smul_smul]
      congr 1
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ hL]
    have h8 := (sum_congr rfl h5).trans (sum_ite_last (lr t)
      (fun τ => ((B k τ).card : ℝ)⁻¹ • ∑ s ∈ GDSpec.trainPts k D with s ∈ B k τ, Sp.pgrad τ (x s) (Sp.query x k D τ)) t)
    rw [hq] at h8
    exact h8
  rw [LSpec.theta_succ, h3, hA, hB]
  module

end sgd

end CVNet
