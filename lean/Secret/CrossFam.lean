import Secret.CrossWts
/-! # Normalised inner products: uniform moments and limits in mean square

`fX = ⟨ξ̄, ξ̄'⟩/d`, `fQ = ⟨ξ̄, A'⟩/√d`, `fC = ⟨A, A'⟩`, `fU = ⟨ξ̄, u⟩`, for fold `k` of sample `s`
and fold `m` of sample `s'`. -/

open MeasureTheory ProbabilityTheory Finset Filter
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg measurable_dot₂)
open PriceOfTable (gM gM_even_pos)
open scoped ENNReal NNReal Topology

namespace Secret

theorem ip_bound {ι : Type*} [Fintype ι] (u v : ι → ℝ) {τ t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hτ : τ ^ 2 ≤ t * t') :
    |τ * dot u v| ≤ |t * dot u u + t' * dot v v| := by
  have hu := dot_self_nonneg u
  have hv := dot_self_nonneg v
  have h0 : 0 ≤ t * dot u u + t' * dot v v := by positivity
  rw [abs_of_nonneg h0]
  refine abs_le_of_sq_le_sq ?_ h0
  have h1 : dot u v ^ 2 ≤ dot u u * dot v v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ u v
    simpa only [dot, sq] using h
  calc (τ * dot u v) ^ 2 = τ ^ 2 * dot u v ^ 2 := by ring
    _ ≤ t * t' * (dot u u * dot v v) := mul_le_mul hτ h1 (sq_nonneg _) (by positivity)
    _ ≤ (t * dot u u + t' * dot v v) ^ 2 := by nlinarith [mul_nonneg ht hu, mul_nonneg ht' hv]

section Fam
variable {K : ℕ}

/-- Law of the two Gaussian matrices, as a family. -/
noncomputable abbrev μG (K : ℕ) (p : Prm K) : Measure (GmX K p.b p.d) := gmN K p.b p.d

theorem lint_z1 {b d : ℕ} {f : (Sg K b × Fin d → ℝ) → ℝ≥0∞} (hf : Measurable f) : ∫⁻ z, f z.1 ∂gmN K b d = ∫⁻ y, f y ∂gs (Sg K b × Fin d) :=
  (measurePreserving_fst (μ := gs (Sg K b × Fin d)) (ν := gs (Tu K b × Fin d))).lintegral_comp hf

theorem measurable_ip {b d : ℕ} (a c : Sg K b → ℝ) : Measurable fun Z : Sg K b × Fin d → ℝ => dot (row a Z) (row c Z) :=
  measurable_dot₂ (measurable_row a) (measurable_row c)

variable (a c : ∀ p : Prm K, Sg K p.b → ℝ)

/-- Squared length of a row. -/
theorem ub_len {t : Prm K → ℝ} (ht : ∀ p, 0 ≤ t p) {C : ℝ} (h : ∀ p, t p * (p.d * dot (a p) (a p)) ≤ C) :
    UB (μG K) fun p z => t p * dot (row (a p) z.1) (row (a p) z.1) := by
  have m1 : ∀ p : Prm K, Measurable fun Z : Sg K p.b × Fin p.d → ℝ => dot (row (a p) Z) (row (a p) Z) := fun p => measurable_ip _ _
  refine UB.of_nonneg (fun p => ((m1 p).comp measurable_fst).const_mul _) (fun p z => mul_nonneg (ht p) (dot_self_nonneg _)) fun m =>
    ⟨gM (2 * m) * C ^ m, fun p => ?_⟩
  have e : ∀ Z : Sg K p.b × Fin p.d → ℝ, ENNReal.ofReal ((t p * dot (row (a p) Z) (row (a p) Z)) ^ m)
      = ENNReal.ofReal (t p ^ m) * ENNReal.ofReal (dot (row (a p) Z) (row (a p) Z) ^ m) := fun Z => by
    rw [← ENNReal.ofReal_mul (pow_nonneg (ht p) m), mul_pow]
  rw [lint_z1 (f := fun Z => ENNReal.ofReal ((t p * dot (row (a p) Z) (row (a p) Z)) ^ m)) (((m1 p).const_mul _).pow_const _).ennreal_ofReal]
  simp only [e]
  rw [lintegral_const_mul _ ((m1 p).pow_const _).ennreal_ofReal]
  refine (mul_le_mul_right (row_mom p.big.d1' (a p) m) _).trans ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg (ht p) m)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc t p ^ m * (gM (2 * m) * (p.d * dot (a p) (a p)) ^ m) = gM (2 * m) * (t p * (p.d * dot (a p) (a p))) ^ m := by rw [mul_pow (t p)]; ring
    _ ≤ gM (2 * m) * C ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (ht p) (mul_nonneg (Nat.cast_nonneg _) (dot_self_nonneg _))) (h p) m)
        (gM_even_pos m).le

/-- Scaled inner product of two rows. -/
theorem ub_ip {τ t t' : Prm K → ℝ} (ht : ∀ p, 0 ≤ t p) (ht' : ∀ p, 0 ≤ t' p) (hτ : ∀ p, τ p ^ 2 ≤ t p * t' p) {C : ℝ}
    (h : ∀ p, t p * (p.d * dot (a p) (a p)) ≤ C) (h' : ∀ p, t' p * (p.d * dot (c p) (c p)) ≤ C) :
    UB (μG K) fun p z => τ p * dot (row (a p) z.1) (row (c p) z.1) :=
  ((ub_len a ht h).add (ub_len c ht' h')).mono (fun _p => ((measurable_ip _ _).comp measurable_fst).const_mul _)
    fun p _z => ip_bound _ _ (ht p) (ht' p) (hτ p)

/-- Inner product of two rows with orthogonal weights. -/
theorem ub_orth (h0 : ∀ p, dot (a p) (c p) = 0) {C : ℝ} (h : ∀ p, p.d * (dot (a p) (a p) * dot (c p) (c p)) ≤ C) :
    UB (μG K) fun p z => dot (row (a p) z.1) (row (c p) z.1) := by
  refine UB.of_even (fun p => (measurable_ip _ _).comp measurable_fst) fun m => ⟨gM (2 * m) ^ 2 * C ^ m, fun p => ?_⟩
  rw [lint_z1 (f := fun Z => ENNReal.ofReal (dot (row (a p) Z) (row (c p) Z) ^ (2 * m))) ((measurable_ip _ _).pow_const _).ennreal_ofReal]
  refine (orth_mom p.big.d1' _ _ (h0 p) m).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
  exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (dot_self_nonneg _) (dot_self_nonneg _))) (h p) m

/-- Mean-square limit of a scaled inner product of two rows. -/
theorem sm_ip {τ s : Prm K → ℝ} (hτ : ∀ p, 0 < τ p) (g : ℝ) (hs : Tendsto s (evF K) (𝓝 0))
    (h : ∀ p, τ p ^ 2 * (p.d * (dot (a p) (a p) * dot (c p) (c p) + dot (a p) (c p) ^ 2)) + (τ p * (p.d * dot (a p) (c p)) - g) ^ 2 ≤ s p) :
    SM (μG K) (evF K) fun p z => τ p * dot (row (a p) z.1) (row (c p) z.1) - g := by
  refine SM.of_bound hs fun p => ?_
  have ht := (hτ p).ne'
  have e : ∀ Z : Sg K p.b × Fin p.d → ℝ, ENNReal.ofReal ((τ p * dot (row (a p) Z) (row (c p) Z) - g) ^ 2)
      = ENNReal.ofReal (τ p ^ 2) * ENNReal.ofReal ((dot (row (a p) Z) (row (c p) Z) - g / τ p) ^ 2) := fun Z => by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; field_simp
  rw [lint_z1 (f := fun Z => ENNReal.ofReal ((τ p * dot (row (a p) Z) (row (c p) Z) - g) ^ 2))
    ((((measurable_ip _ _).const_mul _).sub_const _).pow_const _).ennreal_ofReal]
  simp only [e]
  rw [lintegral_const_mul _ (((measurable_ip _ _).sub_const _).pow_const _).ennreal_ofReal, row_mse, ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (h p))
  field_simp

end Fam

section Four
variable {K : ℕ}

noncomputable def fX (s s' : Bool) (k m : Fin K) (p : Prm K) (z : GmX K p.b p.d) : ℝ := (p.d : ℝ)⁻¹ * dot (xib (sz s z) k) (xib (sz s' z) m)
noncomputable def fQ (s s' : Bool) (k m : Fin K) (p : Prm K) (z : GmX K p.b p.d) : ℝ := (√(p.d : ℝ))⁻¹ * dot (xib (sz s z) k) (avec (xz s' z) m)
noncomputable def fC (s s' : Bool) (k m : Fin K) (p : Prm K) (z : GmX K p.b p.d) : ℝ := dot (avec (xz s z) k) (avec (xz s' z) m)
noncomputable def fU (s : Bool) (k : Fin K) (p : Prm K) (z : GmX K p.b p.d) : ℝ := dot (xib (sz s z) k) (meanOf (vz z))

/-- `1/√(K(K-1))`. -/
noncomputable def p0 (K : ℕ) : ℝ := (√((K : ℝ) * (K - 1)))⁻¹

theorem p0_sq (hK : 2 ≤ K) : p0 K * p0 K = 1 / ((K : ℝ) * (K - 1)) := by
  have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  unfold p0
  rw [inv_sqrt_sq (mul_nonneg (by linarith) (by linarith)), one_div]

theorem p0_sq_le (hK : 2 ≤ K) : p0 K ^ 2 ≤ 1 := by
  have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  rw [sq, p0_sq hK, div_le_one (mul_pos (by linarith) (by linarith))]
  nlinarith

variable (s s' : Bool) (k m : Fin K)

theorem invK_le (p : Prm K) : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) p.big.K2
theorem invκ_le (p : Prm K) : 1 / (p.κ : ℝ) ≤ 1 := by rw [div_le_one (by linarith [p.big.κ1])]; exact p.big.κ1

theorem len_X (p : Prm K) : (p.d : ℝ)⁻¹ * (p.d * dot (wX K p.b s k) (wX K p.b s k)) ≤ 2 := by
  have h1 := p.big.d1
  rw [wX_wX p.big, ite_eq_left ⟨rfl, rfl⟩, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  linarith [invK_le p]

theorem len_A (p : Prm K) : (1 : ℝ) * (p.d * dot (wA K p.b p.d s k) (wA K p.b p.d s k)) ≤ 2 := by
  have h1 := p.big.d1
  rw [wA_wA p.big, ite_eq_left rfl, ite_eq_left rfl, one_mul, mul_div_cancel₀ _ (by linarith)]
  linarith [invκ_le p]

theorem ub_fX : UB (μG K) (fX s s' k m) := by
  refine (ub_ip (fun p => wX K p.b s k) (fun p => wX K p.b s' m) (τ := fun p => (p.d : ℝ)⁻¹) (t := fun p => (p.d : ℝ)⁻¹) (t' := fun p => (p.d : ℝ)⁻¹)
    (fun p => by positivity) (fun p => by positivity) (fun p => (sq _).le) (len_X s k) (len_X s' m)).congr fun p z => ?_
  unfold fX; rw [xib_row, xib_row]

theorem ub_fQ : UB (μG K) (fQ s s' k m) := by
  refine (ub_ip (fun p => wX K p.b s k) (fun p => wA K p.b p.d s' m) (τ := fun p => (√(p.d : ℝ))⁻¹) (t := fun p => (p.d : ℝ)⁻¹) (t' := fun _ => 1)
    (fun p => by positivity) (fun p => zero_le_one) (fun p => ?_) (len_X s k) (len_A s' m)).congr fun p z => ?_
  · rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_one]
  · unfold fQ; rw [xib_row, avec_row]

theorem ub_fC : UB (μG K) (fC s s' k m) := by
  refine (ub_ip (fun p => wA K p.b p.d s k) (fun p => wA K p.b p.d s' m) (τ := fun _ => 1) (t := fun _ => 1) (t' := fun _ => 1)
    (fun p => zero_le_one) (fun p => zero_le_one) (fun p => by norm_num) (len_A s k) (len_A s' m)).congr fun p z => ?_
  unfold fC; rw [avec_row, avec_row, one_mul]

theorem ub_fU : UB (μG K) (fU s k) := by
  refine (ub_orth (fun p => wX K p.b s k) (fun p => wU K p.b p.d) (fun p => wX_wU p.big s k) (C := 1) fun p => ?_).congr fun p z => ?_
  · have h1 := p.big.d1
    rw [wX_wX p.big, ite_eq_left ⟨rfl, rfl⟩, wU_wU p.big, ← mul_assoc, mul_one_div, mul_div_assoc, mul_comm, div_mul_cancel₀ _ (by linarith)]
    linarith [invK_le p]
  · unfold fU; rw [xib_row, meanOf_row]

/-- Different blocks, or different samples: `⟨ξ̄, ξ̄'⟩/d → 0`. -/
theorem sm_fX (h : ¬ (s = s' ∧ k = m)) : SM (μG K) (evF K) (fX s s' k m) := by
  refine (sm_ip (fun p => wX K p.b s k) (fun p => wX K p.b s' m) (τ := fun p => (p.d : ℝ)⁻¹) (s := fun p => 1 / (p.d : ℝ)) (fun p => ?_) 0 tendsto_invd fun p => ?_).congr
    fun p z => ?_
  · have h1 := p.big.d1; positivity
  · have h1 := p.big.d1
    have h2 := invK_le p
    have h3 : 0 ≤ 1 / (K : ℝ) := by positivity
    rw [wX_wX p.big, wX_wX p.big, wX_wX p.big, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right h]
    have e : (p.d : ℝ)⁻¹ ^ 2 * (p.d * (1 / (K : ℝ) * (1 / K) + 0 ^ 2)) + ((p.d : ℝ)⁻¹ * (p.d * 0) - 0) ^ 2 = 1 / p.d * (1 / (K : ℝ) * (1 / K)) := by
      field_simp; ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (by nlinarith)
  · unfold fX; rw [xib_row, xib_row, sub_zero]

/-- `⟨ξ̄, A'⟩/√d` tends to `1/√(K(K-1))` for different folds of one sample and to `0` otherwise. -/
theorem sm_fQ : SM (μG K) (evF K) fun p z => fQ s s' k m p z - if s = s' ∧ k ≠ m then p0 K else 0 := by
  have ht : Tendsto (fun p : Prm K => 2 * (1 / (p.d : ℝ))) (evF K) (𝓝 0) := by simpa using (tendsto_invd (K := K)).const_mul 2
  refine (sm_ip (fun p => wX K p.b s k) (fun p => wA K p.b p.d s' m) (τ := fun p => (√(p.d : ℝ))⁻¹) (fun p => ?_) (if s = s' ∧ k ≠ m then p0 K else 0) ht
    fun p => ?_).congr fun p z => ?_
  · have h1 := p.big.d1; positivity
  · have h1 := p.big.d1
    have h2 := invK_le p
    have h3 : 0 ≤ 1 / (K : ℝ) := by positivity
    have h4 := invκ_le p
    have h5 : 0 ≤ 1 / (p.κ : ℝ) := by positivity
    have h6 : √(p.d : ℝ) ^ 2 = p.d := Real.sq_sqrt (Nat.cast_nonneg _)
    have h7 : 0 < √(p.d : ℝ) := Real.sqrt_pos.2 (by linarith)
    rw [wX_wX p.big, wA_wA p.big, wX_wA p.big, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, ite_eq_left rfl]
    set g : ℝ := if s = s' ∧ k ≠ m then p0 K else 0 with hg
    have e0 : (if s = s' ∧ k ≠ m then (√((K : ℝ) * (K - 1)))⁻¹ * (√(p.d : ℝ))⁻¹ else 0) = g * (√(p.d : ℝ))⁻¹ := by
      rw [hg]; split_ifs
      · rfl
      · ring
    have hg1 : g ^ 2 ≤ 1 := by rw [hg]; split_ifs; exacts [p0_sq_le p.hK, by norm_num]
    rw [e0]
    have e1 : (√(p.d : ℝ))⁻¹ * (p.d * (g * (√(p.d : ℝ))⁻¹)) - g = 0 := by
      rw [show (√(p.d : ℝ))⁻¹ * (p.d * (g * (√(p.d : ℝ))⁻¹)) = g * (p.d * ((√(p.d : ℝ)) ^ 2)⁻¹) by rw [← inv_pow]; ring, h6, mul_inv_cancel₀ (by linarith)]; ring
    rw [e1]
    have e2 : (√(p.d : ℝ))⁻¹ ^ 2 * (p.d * (1 / (K : ℝ) * ((1 / p.κ + 1) / p.d) + (g * (√(p.d : ℝ))⁻¹) ^ 2)) + 0 ^ 2
        = 1 / p.d * (1 / (K : ℝ) * (1 / p.κ + 1) + g ^ 2) := by
      rw [mul_pow, inv_pow, h6]; field_simp; ring
    rw [e2, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  · unfold fQ; rw [xib_row, avec_row]

/-- `⟨A_k, A_m⟩ → (K-2)/(K-1)` for different folds of one sample. -/
theorem sm_fC (h : k ≠ m) : SM (μG K) (evF K) fun p z => fC s s k m p z - ((K : ℝ) - 2) / (K - 1) := by
  have ht : Tendsto (fun p : Prm K => 8 * (1 / (p.d : ℝ)) + (1 / (p.κ : ℝ)) ^ 2) (evF K) (𝓝 0) := by
    simpa using ((tendsto_invd (K := K)).const_mul 8).add ((tendsto_invκ (K := K)).pow 2)
  refine (sm_ip (fun p => wA K p.b p.d s k) (fun p => wA K p.b p.d s m) (τ := fun _ => 1) (fun p => one_pos) (((K : ℝ) - 2) / (K - 1)) ht fun p => ?_).congr
    fun p z => ?_
  · have h1 := p.big.d1
    have h2 := p.big.K2
    have h4 := invκ_le p
    have h5 : 0 ≤ 1 / (p.κ : ℝ) := by positivity
    rw [wA_wA p.big, wA_wA p.big, wA_wA p.big]
    simp only [ite_true, ite_eq_right h]
    set q : ℝ := ((K : ℝ) - 2) / (K - 1) with hq
    have q0 : 0 ≤ q := div_nonneg (by linarith) (by linarith)
    have q1 : q ≤ 1 := by rw [hq, div_le_one (by linarith)]; linarith
    have e : (1 : ℝ) ^ 2 * (p.d * ((1 / (p.κ : ℝ) + 1) / p.d * ((1 / p.κ + 1) / p.d) + ((1 / p.κ + q) / p.d) ^ 2)) + (1 * (p.d * ((1 / (p.κ : ℝ) + q) / p.d)) - q) ^ 2
        = 1 / p.d * ((1 / p.κ + 1) ^ 2 + (1 / p.κ + q) ^ 2) + (1 / (p.κ : ℝ)) ^ 2 := by
      rw [mul_div_cancel₀ _ (by linarith : (p.d : ℝ) ≠ 0)]; field_simp; ring
    rw [e, mul_comm (8 : ℝ)]
    have : (1 / (p.κ : ℝ) + 1) ^ 2 + (1 / (p.κ : ℝ) + q) ^ 2 ≤ 8 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 1 / (p.d : ℝ))]
  · unfold fC; rw [avec_row, avec_row, one_mul]

end Four

end Secret
