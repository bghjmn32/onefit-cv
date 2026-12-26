import OpenPrice.Moments
/-! # Choice of the step size, of the starting point and of the constants of the hard family -/
open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace OpenPrice
open PriceOfTable TwoStepNetwork

variable {h : ℕ}

/-- For given positive constants `(A, a₀, t)` of the dynamics there are a step size, a scale `ν'` of the good feature and
layer scales that produce them. -/
theorem exists_start {A a₀ : ℝ} {t : Fin h → ℝ} (hA : 0 < A) (ha : 0 < a₀) (ht : ∀ l, 0 < t l) :
    ∃ (η ν : ℝ) (ω : Fin h → ℝ), 0 < η ∧ 0 < ν ∧ (∀ l, 0 < ω l) ∧ cst η ν ω = ⟨A, a₀, t⟩ := by
  have pt : 0 < ∏ l, t l := Finset.prod_pos fun l _ => ht l
  set S : ℝ := a₀ * (∏ l, t l) / a₀ ^ h with hS
  have S0 : 0 < S := by positivity
  set s : ℝ := S ^ ((((h + 1 : ℕ) : ℝ))⁻¹) with hs
  have s0 : 0 < s := Real.rpow_pos_of_pos S0 _
  have sp : s ^ (h + 1) = S := Real.rpow_inv_natCast_pow S0.le (by omega)
  have w0 : ∀ l, 0 < s * a₀ / t l := fun l => by have := ht l; positivity
  have sq : ∀ l, √(s * a₀ / t l) ^ 2 = s * a₀ / t l := fun l => Real.sq_sqrt (w0 l).le
  have pr : s * ∏ l, √(s * a₀ / t l) ^ 2 = a₀ := by
    simp only [sq]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    have : s * (s ^ h * a₀ ^ h / ∏ l, t l) = s ^ (h + 1) * a₀ ^ h / ∏ l, t l := by ring
    rw [this, sp, hS]
    field_simp
  refine ⟨s / 2, √(A / s), fun l => √(s * a₀ / t l), by positivity, by positivity, fun l => Real.sqrt_pos.2 (w0 l), ?_⟩
  unfold cst
  congr 1
  · rw [Real.sq_sqrt (by positivity)]; field_simp
  · rw [mul_div_cancel₀ _ two_ne_zero, pr]
  · funext l
    have := ht l
    rw [mul_div_cancel₀ _ two_ne_zero, div_pow, mul_pow, ← Finset.prod_pow, sq]
    have e : s ^ 2 * ∏ i, √(s * a₀ / t i) ^ 2 = s * a₀ := by rw [pow_two, mul_assoc, pr]
    rw [e]; field_simp

section Constants
variable {K b : ℕ}

/-- The ratio `L C(m, q-1) / C(L, q)` with `q = 2 h + 1`. -/
noncomputable def ratio (K b h : ℕ) : ℝ :=
  Lr K b * (((K - 2) * b).choose (2 * h) : ℝ) / (((K - 1) * b).choose (2 * h + 1) : ℝ)

lemma cov_alg {L M B x δ : ℝ} (hB : 0 < B) (hx : 0 < x) (hδ : 0 < δ) (H : x * (2 * (L * M)) ≤ δ * B ^ 2) :
    (L * M / B - δ / 2) * (x + B) ≤ L * M := by
  have h3 : (L * M / B - δ / 2) * (x + B) = L * M + (L * M * x / B - δ / 2 * x - δ / 2 * B) := by field_simp; ring
  have h4 : L * M * x / B ≤ δ / 2 * B := by
    rw [div_le_iff₀ hB]; nlinarith
  have h5 : 0 ≤ δ / 2 * x := by positivity
  rw [h3]; linarith

lemma star_alg {κ₁ θ F M A Δ x b e : ℝ} (hb : b ≠ 0)
    (H : x * (((1 + e) ^ 2 - 1) * (θ ^ 2 * F ^ 2)) = b * (θ ^ 2 * F ^ 2 * M - A ^ 2 * Δ)) :
    κ₁ ^ 2 * θ ^ 2 * F ^ 2 * x * ((1 + e) ^ 2 - 1) / b + (A * κ₁) ^ 2 * Δ = κ₁ ^ 2 * θ ^ 2 * F ^ 2 * M := by
  have h3 : κ₁ ^ 2 * θ ^ 2 * F ^ 2 * x * ((1 + e) ^ 2 - 1) / b = κ₁ ^ 2 * (θ ^ 2 * F ^ 2 * M - A ^ 2 * Δ) := by
    rw [div_eq_iff hb]
    linear_combination κ₁ ^ 2 * H
  rw [h3]; ring

/-- A prior variance that is large enough. -/
lemma exists_tau {c D' β₀ w e : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∃ τ : ℝ, 0 < τ ∧ 0 < c ^ 2 * τ ^ 2 + β₀ ∧ w ^ 2 / (D' + (c ^ 2 * τ ^ 2 + β₀)) < e := by
  have tβ : Tendsto (fun τ : ℝ => c ^ 2 * τ ^ 2 + β₀) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop two_ne_zero))
  have tq : Tendsto (fun τ : ℝ => w ^ 2 / (D' + (c ^ 2 * τ ^ 2 + β₀))) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left _ _ tβ).const_div_atTop _
  obtain ⟨τ, t0, t1, t2⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((tβ.eventually (eventually_gt_atTop 0)).and
    (tq.eventually (gt_mem_nhds he)))).exists
  exact ⟨τ, t0, t1, t2⟩

/-- The share of the independent noise can be made small: `x = σ₀² / a_w²`. -/
lemma exists_share {θ F M Δ b K' As δ₁ : ℝ} (hθ : 0 < θ) (hF : 0 < F) (hΔ : 0 < Δ) (hb : 0 < b) (hK : 0 < K')
    (hAs : 0 < As) (e : As ^ 2 * Δ = θ ^ 2 * F ^ 2 * M) (hδ : 0 < δ₁) :
    ∃ A x : ℝ, 0 < A ∧ A < As ∧ 0 < x ∧ x < δ₁ ∧
      x * (((1 + A * θ / K') ^ 2 - 1) * (θ ^ 2 * F ^ 2)) = b * (θ ^ 2 * F ^ 2 * M - A ^ 2 * Δ) := by
  let den : ℝ → ℝ := fun A => ((1 + A * θ / K') ^ 2 - 1) * (θ ^ 2 * F ^ 2)
  let X : ℝ → ℝ := fun A => b * (θ ^ 2 * F ^ 2 * M - A ^ 2 * Δ) / den A
  have den0 : ∀ A, 0 < A → 0 < den A := fun A hA => by
    have : 0 < A * θ / K' := by positivity
    have h1 : 0 < (1 + A * θ / K') ^ 2 - 1 := by nlinarith
    exact mul_pos h1 (by positivity)
  have XA : X As = 0 := by
    show b * (θ ^ 2 * F ^ 2 * M - As ^ 2 * Δ) / den As = 0
    rw [e, sub_self, mul_zero, zero_div]
  have cX : ContinuousAt X As := by
    have c1 : ContinuousAt (fun A : ℝ => b * (θ ^ 2 * F ^ 2 * M - A ^ 2 * Δ)) As := by fun_prop
    have c2 : ContinuousAt den As := by
      have : Continuous den := by fun_prop
      exact this.continuousAt
    exact c1.div c2 (den0 As hAs).ne'
  have h1 : ∀ᶠ A in 𝓝[<] As, X A < δ₁ := by
    refine (cX.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds ?_)
    rw [XA]; exact hδ
  have h2 : ∀ᶠ A in 𝓝[<] As, A ∈ Set.Ioo 0 As := Ioo_mem_nhdsLT hAs
  obtain ⟨A, h3, h4, h5⟩ := (h1.and h2).exists
  refine ⟨A, X A, h4, h5, ?_, h3, div_mul_cancel₀ _ (den0 A h4).ne'⟩
  have h6 : A ^ 2 * Δ < As ^ 2 * Δ := by
    have : A ^ 2 < As ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_right this hΔ
  exact div_pos (mul_pos hb (by linarith)) (den0 A h4)

/-- Values of the constants for the parameters used below. -/
lemma prm_values {θ A σ₀ τ : ℝ} {u : Fin h → ℝ} {F aw2 : ℝ} (hF : F = ((2 * h + 1).factorial : ℝ) / ∏ l, u l)
    (ha : aw2 = (2 - θ - A) ^ 2 * θ ^ 2 * F ^ 2) (π : Prm h) (hπ : π = ⟨2 - θ, A, 1, σ₀, τ, u⟩) :
    π.cb = A * θ ∧ π.ah = A * (2 - θ - A) ∧ π.aw ^ 2 = aw2 := by
  subst hπ
  refine ⟨by show A * (2 - (2 - θ)) = A * θ; ring, by show A * (2 - θ - A) * 1 = _; ring, ?_⟩
  have h1 : (⟨2 - θ, A, 1, σ₀, τ, u⟩ : Prm h).aw = (2 - θ - A) * θ * F * (-1) ^ h := by
    show (2 - θ - A) * 1 * (2 - (2 - θ)) * (-1) ^ h * ((2 * h + 1).factorial : ℝ) / ∏ l, u l = _
    rw [hF]; ring
  rw [h1, mul_pow, ← pow_mul, mul_comm h 2, pow_mul, ha]; norm_num; ring

/-- **Choice of the constants.** The conditional variance of the target given the table comes as close as desired to
`(1 + ratio) D / n`. -/
theorem exists_prm (hK : 3 ≤ K) (hb : 1 ≤ b) (hq : 2 * h + 1 ≤ K - 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ π : Prm h, π.Valid K b ∧ 0 < π.lam0 ∧ π.lam0 < 1 ∧ 0 < π.D K b ∧
      (1 + ratio K b h - δ) * (π.D K b / (K * b)) ≤ π.s2 K b := by
  have hKL : K - 1 ≤ (K - 1) * b := Nat.le_mul_of_pos_right _ hb
  have hKm : K - 2 ≤ (K - 2) * b := Nat.le_mul_of_pos_right _ hb
  have K3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have K0 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have n0 : (0 : ℝ) < (K : ℝ) * b := by positivity
  have Lm : Lr K b = mr K b + b := by
    unfold Lr mr
    obtain ⟨j, rfl⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
    simp only [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]; push_cast; ring
  have m1 : 1 ≤ mr K b := by unfold mr; exact_mod_cast (by omega : 1 ≤ (K - 2) * b)
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have L0 : 0 < Lr K b := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (((K - 2) * b).choose (2 * h) : ℝ) := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; exact_mod_cast Nat.choose_pos (by omega : 2 * h ≤ (K - 2) * b)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (((K - 1) * b).choose (2 * h + 1) : ℝ) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; exact_mod_cast Nat.choose_pos (by omega : 2 * h + 1 ≤ (K - 1) * b)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = 2 * (Lr K b * (Lr K b - 1) - mr K b * (mr K b - 1)) / Lr K b ^ 2 := ⟨_, rfl⟩
  have Δ0 : 0 < Δ := by
    have : 0 < Lr K b * (Lr K b - 1) - mr K b * (mr K b - 1) := by rw [Lm]; nlinarith
    rw [hΔ]; positivity
  obtain ⟨u, hu, fac⟩ := signPoly_factor (N := (K - 1) * b) (h := h) (by omega)
  have pu : 0 < ∏ l, u l := Finset.prod_pos fun l _ => hu l
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = ((2 * h + 1).factorial : ℝ) / ∏ l, u l := ⟨_, rfl⟩
  have F0 : 0 < F := by rw [hF]; positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = F * √(M / Δ) := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (2 * (R + 1)) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θ1 : θ < 1 / 2 := by
    rw [hθ, div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have θR : θ * R < 1 / 2 := by
    rw [hθ, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have AsΔ : (θ * R) ^ 2 * Δ = θ ^ 2 * F ^ 2 * M := by
    rw [hR, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  obtain ⟨A, x, hA1, hA2, x0, hx1, hx2⟩ := exists_share (K' := (K : ℝ) - 1) (δ₁ := δ * B ^ 2 / (2 * (Lr K b * M))) θ0 F0 Δ0 b0
    K0 (mul_pos θ0 R0) AsΔ (by positivity)
  have k1 : 0 < 2 - θ - A := by linarith
  obtain ⟨aw2, haw2⟩ : ∃ aw2 : ℝ, aw2 = (2 - θ - A) ^ 2 * θ ^ 2 * F ^ 2 := ⟨_, rfl⟩
  have aw20 : 0 < aw2 := by rw [haw2]; positivity
  obtain ⟨σ₀, s0, s2⟩ : ∃ σ₀ : ℝ, 0 < σ₀ ∧ σ₀ ^ 2 = aw2 * x :=
    ⟨√(aw2 * x), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = aw2 * (x + B) := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (D + aw2 * (Lr K b * M) - A * θ * σ₀ ^ 2) / (K * b) := ⟨_, rfl⟩
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : ℝ, β₀ = aw2 * M + (A * (2 - θ - A)) ^ 2 * (2 * mr K b * (mr K b - 1) / Lr K b ^ 2)
    + σ₀ ^ 2 / b * (-2 * (A * θ / (K - 1)) * (1 + A * θ / (K - 1)) + (A * θ / (K - 1)) ^ 2 * K) := ⟨_, rfl⟩
  have cb1 : A * θ < 1 := by nlinarith
  obtain ⟨τ, t0, t1, t2⟩ := exists_tau (c := 1 - A * θ) (D' := D / (K * b)) (β₀ := β₀) (w := w)
    (e := δ / 2 * (D / (K * b))) (by linarith) (by positivity)
  obtain ⟨π, hπ⟩ : ∃ π : Prm h, π = ⟨2 - θ, A, 1, σ₀, τ, u⟩ := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3⟩ := prm_values hF haw2 π hπ
  have vσ : π.σ₀ = σ₀ := by rw [hπ]
  have vD : π.D K b = D := by
    unfold Prm.D; rw [v3, vσ, s2, ← hB, hD]; ring
  have vC : π.C K b = aw2 * (Lr K b * M) := by unfold Prm.C; rw [v3, ← hM]
  have vβ : π.β K b = (1 - A * θ) ^ 2 * τ ^ 2 + β₀ := by
    have vτ : π.τH = τ := by rw [hπ]
    unfold Prm.β; rw [v1, v2, v3, vσ, vτ, ← hM, hβ₀]; ring
  have vϖ : π.ϖ K b = w := by unfold Prm.ϖ; rw [vD, vC, v1, vσ, hw]
  refine ⟨π, ?_, ?_, ?_, ?_, ?_⟩
  · exact
      { κ_gt := by rw [hπ]; show 1 < 2 - θ; linarith
        κ_lt := by rw [hπ]; show 2 - θ < 2; linarith
        A_pos := by rw [hπ]; exact hA1
        κ₁_pos := by rw [hπ]; exact k1
        cb_lt := by rw [v1]; exact cb1
        r₀_pos := by rw [hπ]; exact one_pos
        σ₀_pos := by rw [vσ]; exact s0
        τH_pos := by rw [hπ]; exact t0
        u_pos := by rw [hπ]; exact hu
        fac := by rw [hπ]; exact fac
        star := by
          rw [v1, v2, v3, vσ, s2, ← hΔ, ← hM, haw2]
          exact star_alg b0.ne' hx2
        β_pos := by rw [vβ]; exact t1 }
  · unfold Prm.lam0; rw [v1, hπ]
    show 0 < 1 * (1 - A * θ); linarith
  · unfold Prm.lam0; rw [v1, hπ]
    show 1 * (1 - A * θ) < 1; linarith [mul_pos hA1 θ0]
  · rw [vD]; exact D0
  · have cov : (ratio K b h - δ / 2) * D ≤ aw2 * (Lr K b * M) := by
      have h1 : x * (2 * (Lr K b * M)) ≤ δ * B ^ 2 := by
        rw [lt_div_iff₀ (by positivity)] at hx1; exact hx1.le
      have h2 := cov_alg B0 x0 hδ h1
      have eR : ratio K b h = Lr K b * M / B := by unfold ratio; rw [← hM, ← hB]
      rw [eR, hD]
      calc (Lr K b * M / B - δ / 2) * (aw2 * (x + B)) = aw2 * ((Lr K b * M / B - δ / 2) * (x + B)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 aw20.le
    unfold Prm.s2
    rw [vD, vC, vϖ, vβ]
    have h1 : (ratio K b h - δ / 2) * (D / (K * b)) ≤ aw2 * (Lr K b * M) / (K * b) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right cov n0.le
    have h2 : (D + aw2 * (Lr K b * M)) / (K * b) = D / (K * b) + aw2 * (Lr K b * M) / (K * b) := add_div _ _ _
    rw [h2]
    linarith

/-! ## The constants for many data points -/

lemma tCover_mono {s t : ℝ} (hst : s ≤ t) : tCover K b s ≤ tCover K b t := by
  unfold tCover
  refine measureReal_mono fun q hq => ?_
  have h : |q.2| ≤ s * √(Dhat q.1) := hq
  exact h.trans (mul_le_mul_of_nonneg_right hst (Real.sqrt_nonneg _))

/-- The factor in explicit fold-ratio notation. -/
lemma ratio_eq {q : ℕ} (hq : Odd q) : ratio K b ((q - 1) / 2)
    = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1) / ((K - 1) * b).choose q := by
  obtain ⟨j, hj⟩ := hq
  have e0 : (q - 1) / 2 = j := by omega
  unfold ratio Lr
  rw [e0, hj, show 2 * j + 1 - 1 = 2 * j by omega]

/-- `q ((K-2)/(K-1))^{q-1}`: the limit of the factor for many data points. An adapter with `ℓ` layers has `q = 2 ℓ - 1`. -/
noncomputable def depthLim (K q : ℕ) : ℝ := (q : ℝ) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (q - 1)

/-- With `⌊K/2⌋` layers, `q` the odd number among `K-2` and `K-1`, this is `μ_K = (K-1) ((K-2)/(K-1))^{K-2}`. -/
lemma depthLim_top {q : ℕ} (hK : 3 ≤ K) (hqK : q = K - 2 ∨ q = K - 1) : depthLim K q = muLim K := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 3 := ⟨K - 3, by omega⟩
  have h1 : ((j : ℝ) + 3 - 1) ≠ 0 := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  unfold depthLim muLim
  rcases hqK with rfl | rfl
  · rw [show j + 3 - 2 = j + 1 by omega, show j + 1 - 1 = j by omega]
    push_cast
    rw [pow_succ]; field_simp; ring
  · rw [show j + 3 - 1 = j + 2 by omega, show j + 2 - 1 = j + 1 by omega, show j + 3 - 2 = j + 1 by omega]
    push_cast; ring

lemma depthLim_nonneg (hK : 2 ≤ K) (q : ℕ) : 0 ≤ depthLim K q := by
  have K2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) ≤ (K : ℝ) - 2 := by linarith
  unfold depthLim; positivity

/-- **The factor for many data points.** -/
theorem ratio_tendsto {q : ℕ} (hK : 2 ≤ K) (hq : Odd q) (hqK : q ≤ K - 1) :
    Tendsto (fun b : ℕ => ratio K b ((q - 1) / 2)) atTop (𝓝 (depthLim K q)) := by
  obtain ⟨j, rfl⟩ := hq
  have K2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h : Tendsto (fun b : ℕ => ((2 * j + 1 : ℕ) : ℝ)
      * ∏ i ∈ range (2 * j), (((K : ℝ) - 2) * b - i) / (((K : ℝ) - 1) * b - 1 - i)) atTop
      (𝓝 (((2 * j + 1 : ℕ) : ℝ) * ∏ _i ∈ range (2 * j), ((K : ℝ) - 2) / ((K : ℝ) - 1))) := by
    refine Tendsto.const_mul _ (tendsto_finsetProd _ fun i _ => ?_)
    have h1 : Tendsto (fun b : ℕ => ((K : ℝ) - 2) - (i : ℝ) / b) atTop (𝓝 (((K : ℝ) - 2) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    have h2 : Tendsto (fun b : ℕ => ((K : ℝ) - 1) - (1 + (i : ℝ)) / b) atTop (𝓝 (((K : ℝ) - 1) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    have h3 := h1.div h2 (by linarith)
    simp only [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with b hb
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have e1 : ((K : ℝ) - 2) - (i : ℝ) / b = (((K : ℝ) - 2) * b - i) / b := by field_simp
    have e2 : ((K : ℝ) - 1) - (1 + (i : ℝ)) / b = (((K : ℝ) - 1) * b - 1 - i) / b := by field_simp; ring
    show (((K : ℝ) - 2) - (i : ℝ) / b) / (((K : ℝ) - 1) - (1 + (i : ℝ)) / b) = _
    rw [e1, e2, div_div_div_cancel_right₀ hb']
  rw [prod_const, card_range] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  have hL : 2 * j + 1 ≤ (K - 1) * b := hqK.trans (Nat.le_mul_of_pos_right _ hb)
  obtain ⟨M, hM⟩ : ∃ M, (K - 1) * b = M + 1 := ⟨(K - 1) * b - 1, by omega⟩
  have c' : ((M : ℝ) + 1) * M.choose (2 * j) = (M + 1).choose (2 * j + 1) * (((2 * j : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq M (2 * j)
  have p1 : (0 : ℝ) < M.choose (2 * j) := by exact_mod_cast Nat.choose_pos (by omega : 2 * j ≤ M)
  have p2 : (0 : ℝ) < (M + 1).choose (2 * j + 1) := by exact_mod_cast Nat.choose_pos (by omega : 2 * j + 1 ≤ M + 1)
  have cm : ((((K - 2) * b : ℕ)) : ℝ) = ((K : ℝ) - 2) * b := by rw [Nat.cast_mul, Nat.cast_sub hK]; push_cast; ring
  have cM : (M : ℝ) = ((K : ℝ) - 1) * b - 1 := by
    have : (((K - 1) * b : ℕ) : ℝ) = (M : ℝ) + 1 := by rw [hM]; push_cast; ring
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] at this
    linarith
  have hr := choose_ratio ((K - 2) * b) M (2 * j) (by omega)
  rw [cm, cM] at hr
  rw [show (2 * j + 1 - 1) / 2 = j by omega, ← hr]
  unfold ratio Lr
  rw [hM, mul_div_assoc', div_eq_div_iff p1.ne' p2.ne']
  push_cast at c' ⊢
  linear_combination -((((K - 2) * b).choose (2 * j) : ℕ) : ℝ) * c'

/-- For many data points the coverage `tCover` at `t / √(1 + r)`, `r` close to the finite-sample factor, is close to the
normal value at `t / √(1 + depthLim K q)`. -/
lemma cover_limit {q : ℕ} (hK : 2 ≤ K) (hq : Odd q) (hqK : q ≤ K - 1) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ b : ℕ in atTop, ∀ r : ℝ, |r - ratio K b ((q - 1) / 2)| ≤ ρ →
      |tCover K b (t / √(1 + r)) - (2 * Phi (t / √(1 + depthLim K q)) - 1)| ≤ ε := by
  have m0 := depthLim_nonneg hK q
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun r => 2 * Phi (t / √(1 + r)) - 1 := ⟨_, rfl⟩
  have cF : ContinuousAt F (depthLim K q) := by
    have h1 : ContinuousAt (fun r : ℝ => t / √(1 + r)) (depthLim K q) := by
      refine continuousAt_const.div (by fun_prop) ?_
      exact (Real.sqrt_pos.2 (by linarith)).ne'
    rw [hF]
    exact ((ContinuousAt.comp (f := fun r : ℝ => t / √(1 + r)) Phi_continuous.continuousAt h1).const_mul 2).sub continuousAt_const
  obtain ⟨d, d0, hd⟩ := Metric.continuousAt_iff.1 cF (ε / 2) (by linarith)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (d / 4) (1 / 4) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; exact lt_min (by linarith) (by norm_num)
  have ρ1 : ρ ≤ d / 4 := by rw [hρ]; exact min_le_left _ _
  have ρ2 : ρ ≤ 1 / 4 := by rw [hρ]; exact min_le_right _ _
  have near : ∀ r, |r - depthLim K q| ≤ 2 * ρ → |F r - F (depthLim K q)| < ε / 2 := fun r hr => by
    have := hd (x := r) (by rw [Real.dist_eq]; linarith)
    rwa [Real.dist_eq] at this
  have lim : ∀ r, Tendsto (fun b => tCover K b (t / √(1 + r))) atTop (𝓝 (F r)) := fun r => by
    rw [hF]; exact tCover_tendsto (by omega) (by positivity)
  refine ⟨ρ, ρ0, ?_⟩
  have ev1 := Metric.tendsto_nhds.1 (ratio_tendsto hK hq hqK) ρ ρ0
  have ev2 := Metric.tendsto_nhds.1 (lim (depthLim K q - 2 * ρ)) (ε / 2) (by linarith)
  have ev3 := Metric.tendsto_nhds.1 (lim (depthLim K q + 2 * ρ)) (ε / 2) (by linarith)
  filter_upwards [ev1, ev2, ev3] with b h1 h2 h3 r hr
  rw [Real.dist_eq] at h1 h2 h3
  have a1 := abs_le.1 hr
  have a2 := abs_lt.1 h1
  have a3 := abs_lt.1 h2
  have a4 := abs_lt.1 h3
  have a5 := abs_lt.1 (near (depthLim K q - 2 * ρ) (by rw [show depthLim K q - 2 * ρ - depthLim K q = -(2 * ρ) by ring, abs_neg, abs_of_pos (by linarith)]))
  have a6 := abs_lt.1 (near (depthLim K q + 2 * ρ) (by rw [show depthLim K q + 2 * ρ - depthLim K q = 2 * ρ by ring, abs_of_pos (by linarith)]))
  have b1 : tCover K b (t / √(1 + r)) ≤ tCover K b (t / √(1 + (depthLim K q - 2 * ρ))) :=
    tCover_mono (div_le_div_of_nonneg_left ht (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt (by linarith)))
  have b2 : tCover K b (t / √(1 + (depthLim K q + 2 * ρ))) ≤ tCover K b (t / √(1 + r)) :=
    tCover_mono (div_le_div_of_nonneg_left ht (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt (by linarith)))
  have hFm : F (depthLim K q) = 2 * Phi (t / √(1 + depthLim K q)) - 1 := by rw [hF]
  rw [← hFm, abs_le]
  constructor <;> linarith

lemma tCover_near (hK : 1 ≤ K) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, |tCover K b t - (2 * Phi t - 1)| ≤ ε := by
  filter_upwards [Metric.tendsto_nhds.1 (tCover_tendsto (K := K) hK ht) ε hε] with b hb
  rw [Real.dist_eq] at hb; exact hb.le

lemma factor_near {q : ℕ} (hK : 2 ≤ K) (hq : Odd q) (hqK : q ≤ K - 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, √(1 + depthLim K q) - ε ≤ √(1 + ratio K b ((q - 1) / 2)) ∧ |ratio K b ((q - 1) / 2) - depthLim K q| ≤ ε := by
  have h2 : Tendsto (fun b : ℕ => √(1 + ratio K b ((q - 1) / 2))) atTop (𝓝 √(1 + depthLim K q)) :=
    ((ratio_tendsto hK hq hqK).const_add 1).sqrt
  filter_upwards [h2.eventually (lt_mem_nhds (show √(1 + depthLim K q) - ε < √(1 + depthLim K q) by linarith)),
    Metric.tendsto_nhds.1 (ratio_tendsto hK hq hqK) ε hε] with b hb h3 using ⟨hb.le, by rw [Real.dist_eq] at h3; exact h3.le⟩

end Constants

/-! ## Held-out points are rarely on the wrong side -/

section Margin
variable {p K b : ℕ} {π : Prm h}

/-- On the easy family held-out points are rarely on the wrong side. -/
lemma margin_easy {π : Prm h} (hl : π.lam0 < 1) (Λ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p₀ : ℕ, 1 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p → ∀ (η : ℝ) (ω : Fin h → ℝ), (∀ l, ω l ≠ 0) → ∀ ϑ : ℝ, |ϑ| ≤ Λ → ∀ i : Pt K b,
      (sampleLaw K b (easyPop K b π p ϑ)).real {x | (x i).2 * heldOut η ω x i ≤ 0} ≤ δ := by
  obtain ⟨R, hR⟩ := exists_ball (gaussianReal 0 1) hδ
  have ev : ∀ᶠ e in 𝓝 (0 : ℝ), e * (Λ + √(π.D K b) * |R|) < 1 - π.lam0 := by
    have c1 : Continuous fun e : ℝ => e * (Λ + √(π.D K b) * |R|) := by fun_prop
    exact c1.continuousAt.eventually_lt continuousAt_const (by simpa using hl)
  obtain ⟨p₁, hp₁⟩ := eventually_atTop.1 (eps_tendsto.eventually ev)
  refine ⟨max p₁ 1, le_max_right _ _, fun p hp η ω hω ϑ hϑ i => ?_⟩
  have h1 := hp₁ p ((le_max_left _ _).trans hp)
  have e0 := eps_pos ((le_max_right _ _).trans hp)
  have a1 := abs_le.1 hϑ
  have m1 : MeasurableSet {x : Pt K b → Feat p × ℝ | (x i).2 * heldOut η ω x i ≤ 0} :=
    measurableSet_le ((measurable_snd.comp (measurable_pi_apply i)).mul
      ((measurable_pi_apply i).comp (measurable_heldOut η ω))) measurable_const
  unfold easyPop
  rw [sampleLaw_pop, map_measureReal_apply (measurable_mkSmp _ _ _ _) m1]
  refine le_trans ?_ hR
  rw [← (mp_normal (p := p) i).measureReal_preimage (Metric.isClosed_closedBall.measurableSet.compl).nullMeasurableSet]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [srcLaw_ae] with w hw hc
  have hc' : w.1 i * heldOut η ω (mkSmp 0 0 (π.lam0 - eps p * ϑ) (eps p * √(π.D K b)) w) i ≤ 0 := hc
  rw [heldOut_easy η hω _ _ hw] at hc'
  have h2 : w.1 i * (w.1 i * (1 - (π.lam0 - eps p * ϑ - eps p * √(π.D K b) * w.2.1 i))) ≤ 0 := hc'
  rw [← mul_assoc, ← pow_two, hw i, one_mul] at h2
  intro hg
  have h3 : |w.2.1 i| ≤ |R| := by
    have : |w.2.1 i| ≤ R := by simpa [Real.dist_eq] using hg
    exact this.trans (le_abs_self _)
  have h4 : -(√(π.D K b) * w.2.1 i) ≤ √(π.D K b) * |R| := by
    nlinarith [Real.sqrt_nonneg (π.D K b), abs_le.1 h3, abs_nonneg R]
  nlinarith

lemma srcLaw_signs : ∀ᵐ w ∂srcLaw K b p, ∀ u j, w.2.2 u j = 1 ∨ w.2.2 u j = -1 := by
  have h1 : ∀ᵐ ζ ∂signLaw p K b, ∀ u j, ζ u j = 1 ∨ ζ u j = -1 := by
    rw [ae_all_iff]
    intro u
    exact (measurePreserving_eval (fun _ : Fin p => colLaw K b) u).quasiMeasurePreserving.ae col_signs
  have a1 : MeasurePreserving (fun w : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => w.2.2) (srcLaw K b p)
      (signLaw p K b) := by
    unfold srcLaw; exact measurePreserving_snd.comp measurePreserving_snd
  exact a1.quasiMeasurePreserving.ae h1

/-- Counts and normal numbers of a sample. -/
lemma mp_counts : MeasurePreserving (fun w : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => (cnt w.2.2, w.2.1))
    (srcLaw K b p) ((sumLaw (colLaw K b) hits p).prod (stdG (Pt K b))) := by
  have a1 : MeasurePreserving (cnt (K := K) (b := b)) (signLaw p K b) (sumLaw (colLaw K b) hits p) := ⟨measurable_cnt p, rfl⟩
  have a2 := (a1.prod (MeasurePreserving.id (stdG (Pt K b)))).comp
    (Measure.measurePreserving_swap (μ := stdTable K b) (ν := signLaw p K b))
  unfold srcLaw
  exact a2.comp measurePreserving_snd

/-- A sample from the hard family in the variables of the closed form. -/
lemma mkSmp_wv (hτ : π.τH ≠ 0) (ν' ϑ : ℝ) (w : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)) :
    mkSmp ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀) w = smp ν' w.1 (rr π p (wv π ϑ w.2.1)) w.2.2 := by
  have er : (fun j => π.r₀ - eps p * ϑ - eps p * π.σ₀ * w.2.1 j) = rr π p (wv π ϑ w.2.1) := by
    funext j
    show _ = π.r₀ + eps p * -(π.τH * (ϑ / π.τH) + π.σ₀ * w.2.1 j)
    rw [mul_div_cancel₀ _ hτ]; ring
  unfold mkSmp; rw [er]; simp only [one_mul]

/-- On the hard family held-out points are rarely on the wrong side: all final residuals are close to `λ₀ < 1`. -/
lemma margin_hard (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (hl : π.lam0 < 1) (Λ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p₀ : ℕ, 1 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p → ∀ (η ν' : ℝ) (ω : Fin h → ℝ), (∀ l, ω l ≠ 0) → cst η ν' ω = π.cst K b p →
      ∀ ϑ : ℝ, |ϑ| ≤ Λ → ∀ i : Pt K b,
        (sampleLaw K b (hardPop π p ν' ϑ)).real {x | (x i).2 * heldOut η ω x i ≤ 0} ≤ δ := by
  obtain ⟨R, hR⟩ := counts_tight (K := K) (b := b) (η := δ / 2) (by linarith)
  obtain ⟨R', hR'⟩ := exists_ball (stdG (Pt K b)) (η := δ / 2) (by linarith)
  have cS : IsCompact (((Set.Icc (0 : ℝ) 1) ×ˢ Metric.closedBall (0 : Typ K b → ℝ) R) ×ˢ
      Metric.closedBall (0 : Option (Pt K b) → ℝ) (Λ / π.τH + R')) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  have cY : Continuous fun q : Prm.Vars K b => fun i => π.YY q.1.1 q.1.2 q.2 i :=
    continuous_pi fun i => (π.smooth_YY i).continuous
  obtain ⟨M, hM⟩ := cS.exists_bound_of_continuousOn cY.continuousOn
  have ev : ∀ᶠ e in 𝓝 (0 : ℝ), e < 1 ∧ e * |M| < 1 - π.lam0 := by
    have c1 : Continuous fun e : ℝ => e * |M| := by fun_prop
    exact (gt_mem_nhds one_pos).and (c1.continuousAt.eventually_lt continuousAt_const (by simpa using hl))
  obtain ⟨p₁, hp₁⟩ := eventually_atTop.1 ((eps_tendsto.eventually ev).and hR)
  refine ⟨max p₁ 1, le_max_right _ _, fun p hp η ν' ω hω hc ϑ hϑ i => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp₁ p ((le_max_left _ _).trans hp)
  have p1 : 1 ≤ p := (le_max_right _ _).trans hp
  have e0 := eps_pos p1
  have hP := isProb_sumLaw (colLaw K b) measurable_hits p
  have m1 : MeasurableSet {x : Pt K b → Feat p × ℝ | (x i).2 * heldOut η ω x i ≤ 0} :=
    measurableSet_le ((measurable_snd.comp (measurable_pi_apply i)).mul
      ((measurable_pi_apply i).comp (measurable_heldOut η ω))) measurable_const
  let B : Set ((Typ K b → ℝ) × (Pt K b → ℝ)) :=
    (Metric.closedBall 0 R)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Metric.closedBall 0 R')ᶜ
  have mB : MeasurableSet B := (Metric.isClosed_closedBall.measurableSet.compl.prod .univ).union
    (MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet.compl)
  have pB : ((sumLaw (colLaw K b) hits p).prod (stdG (Pt K b))).real B ≤ δ := by
    refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ]
    linarith
  unfold hardPop
  rw [sampleLaw_pop, map_measureReal_apply (measurable_mkSmp _ _ _ _) m1]
  refine le_trans ?_ pB
  rw [← (mp_counts (p := p)).measureReal_preimage mB.nullMeasurableSet]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [srcLaw_ae, srcLaw_signs] with w hw hζ hc'
  by_contra hB
  have b1 : cnt w.2.2 ∈ Metric.closedBall (0 : Typ K b → ℝ) R := by
    by_contra h; exact hB (Or.inl ⟨h, trivial⟩)
  have b2 : w.2.1 ∈ Metric.closedBall (0 : Pt K b → ℝ) R' := by
    by_contra h; exact hB (Or.inr ⟨trivial, h⟩)
  have b3 : wv π ϑ w.2.1 ∈ Metric.closedBall (0 : Option (Pt K b) → ℝ) (Λ / π.τH + R') := by
    rw [mem_closedBall_zero_iff] at b2 ⊢
    linarith [norm_wv hπ.τH_pos hϑ w.2.1]
  have h4 := (norm_le_pi_norm _ i).trans (hM ((eps p, cnt w.2.2), wv π ϑ w.2.1) ⟨⟨⟨e0.le, h1.le⟩, b1⟩, b3⟩)
  have h5 : |π.YY (eps p) (cnt w.2.2) (wv π ϑ w.2.1) i| ≤ |M| := h4.trans (le_abs_self M)
  have h6 : w.1 i * heldOut η ω (mkSmp ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀) w) i ≤ 0 := hc'
  rw [mkSmp_wv hπ.τH_pos.ne', heldOut_smp η ν' _ _ hω hw, hc, resOut_eq π (Lr_pos (b := b) hK hb) p1 hζ] at h6
  rw [← mul_assoc, ← pow_two, hw i, one_mul] at h6
  nlinarith [neg_abs_le (π.YY (eps p) (cnt w.2.2) (wv π ϑ w.2.1) i), mul_le_mul_of_nonneg_left h5 e0.le]

end Margin
end OpenPrice
