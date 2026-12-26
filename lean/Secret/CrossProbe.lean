import Secret.CrossFam
/-! # The masked term: `|M_k ξ̄_k|² / (κ d)` has bounded moments

Given the first matrix, `M_k ξ̄_k` is a row of the second one with weights `L⁻¹ ⟨x_i, ξ̄_k⟩`,
`i ∈ S_k`; and `x_i` is independent of `ξ̄_k`. -/

open MeasureTheory ProbabilityTheory Finset Filter
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg measurable_dot₂)
open PriceOfTable (gM gM_even_pos)
open scoped ENNReal NNReal Topology

namespace Secret
variable {K : ℕ}

/-- Weights of `M_k ξ̄_k` on the second matrix. -/
noncomputable def aM {b d : ℕ} (s : Bool) (k : Fin K) (Z : Sg K b × Fin d → ℝ) : Tu K b → ℝ :=
  fun t => if t.1 = s ∧ t.2 ∈ GDSpec.trainPts k ∅ then (((K : ℝ) - 1) * b)⁻¹ * dot (row (wP d s t.2) Z) (row (wX K b s k) Z) else 0

theorem mk_row {b d : ℕ} (s : Bool) (k : Fin K) (z : GmX K b d) : mk (xz s z) k (xib (sz s z) k) = row (aM s k z.1) z.2 := by
  funext j
  unfold mk row aM
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp only [true_and, ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [shift_row, xib_row, mul_assoc]
    rfl
  · intro s' _ hs; exact Finset.sum_eq_zero fun q _ => by rw [ite_eq_right (by simp [hs])]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

theorem dot_aM {b d : ℕ} (s : Bool) (k : Fin K) (Z : Sg K b × Fin d → ℝ) :
    dot (aM s k Z) (aM s k Z) = ∑ q ∈ GDSpec.trainPts k ∅, ((((K : ℝ) - 1) * b)⁻¹ * dot (row (wP d s q) Z) (row (wX K b s k) Z)) ^ 2 := by
  show ∑ t, aM s k Z t * aM s k Z t = _
  unfold aM
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · rw [← Finset.sum_filter_add_sum_filter_not univ (fun q : Pt K b => q ∈ GDSpec.trainPts k ∅), Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_eq_zero (s := univ.filter _) fun q hq => by rw [ite_eq_right (by simpa using hq)]; ring, add_zero]
    exact Finset.sum_congr rfl fun q hq => by rw [ite_eq_left ⟨rfl, hq⟩, sq]
  · intro s' _ hs; exact Finset.sum_eq_zero fun q _ => by rw [ite_eq_right (by simp [hs])]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

theorem measurable_aM {b d : ℕ} (s : Bool) (k : Fin K) : Measurable fun Z : Sg K b × Fin d → ℝ => aM s k Z := by
  refine Measurable.of_eval fun t => ?_
  unfold aM
  split_ifs
  · exact (measurable_ip _ _).const_mul _
  · exact measurable_const

/-- The average over `i ∈ S_k` of `⟨x_i, ξ̄_k⟩²/d` has bounded moments. -/
theorem avg_mom (p : Prm K) (s : Bool) (k : Fin K) (m : ℕ) :
    ∫⁻ Z, ENNReal.ofReal (((((GDSpec.trainPts k (∅ : Finset (Pt K p.b))).card : ℕ) : ℝ)⁻¹
      * ∑ q ∈ GDSpec.trainPts k ∅, ((√(p.d : ℝ))⁻¹ * dot (row (wP p.d s q) Z) (row (wX K p.b s k) Z)) ^ 2) ^ m) ∂gs (Sg K p.b × Fin p.d)
      ≤ ENNReal.ofReal (gM (2 * m) ^ 2) := by
  have hd := p.big.d1
  have hne : (GDSpec.trainPts k (∅ : Finset (Pt K p.b))).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (0 : ℝ) < ((GDSpec.trainPts k (∅ : Finset (Pt K p.b))).card : ℝ) := by
      rw [card_train]; exact mul_pos (by linarith [p.big.K2]) (by linarith [p.big.b1])
    exact_mod_cast h1
  refine mean_mom _ _ hne (fun q => (measurable_ip _ _).const_mul _) m fun q hq => ?_
  have hq1 : q.1 ≠ k := by rw [trainPts_eq] at hq; exact (Finset.mem_filter.1 hq).2
  have h7 : (0 : ℝ) ≤ (√(p.d : ℝ))⁻¹ ^ (2 * m) := by positivity
  have e : ∀ Z : Sg K p.b × Fin p.d → ℝ, ENNReal.ofReal (((√(p.d : ℝ))⁻¹ * dot (row (wP p.d s q) Z) (row (wX K p.b s k) Z)) ^ (2 * m))
      = ENNReal.ofReal ((√(p.d : ℝ))⁻¹ ^ (2 * m)) * ENNReal.ofReal (dot (row (wP p.d s q) Z) (row (wX K p.b s k) Z) ^ (2 * m)) := fun Z => by
    rw [← ENNReal.ofReal_mul h7, mul_pow]
  simp only [e]
  rw [lintegral_const_mul _ ((measurable_ip _ _).pow_const _).ennreal_ofReal]
  refine (mul_le_mul_right (orth_mom p.big.d1' _ _ (wX_wP p.big s s k q hq1) m) _).trans ?_
  rw [← ENNReal.ofReal_mul h7]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [wP_wP p.big, wX_wX p.big, ite_eq_left ⟨rfl, rfl⟩, pow_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_left_comm, ← mul_pow, ← mul_assoc,
    inv_mul_cancel₀ (by linarith), one_mul]
  refine mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by positivity) ?_)
  have h1 : 1 / (p.d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hd
  have h2 := invK_le p
  have h3 : 0 ≤ 1 / (p.d : ℝ) := by positivity
  have h4 : 0 ≤ 1 / (K : ℝ) := by positivity
  nlinarith

/-- `⟨M_k ξ̄_k, M'_m ξ̄'_m⟩ / (κ d)`. -/
noncomputable def fN (s s' : Bool) (k m : Fin K) (p : Prm K) (z : GmX K p.b p.d) : ℝ :=
  ((p.κ : ℝ)⁻¹ * (p.d : ℝ)⁻¹) * dot (mk (xz s z) k (xib (sz s z) k)) (mk (xz s' z) m (xib (sz s' z) m))

theorem measurable_mkz (p : Prm K) (s : Bool) (k : Fin K) : Measurable fun z : GmX K p.b p.d => mk (xz s z) k (xib (sz s z) k) := by
  simp only [mk_row]
  refine Measurable.of_eval fun j => ?_
  unfold row
  exact Finset.measurable_fun_sum _ fun t _ => (((measurable_pi_apply t).comp ((measurable_aM s k).comp measurable_fst))).mul (by fun_prop)

theorem ub_fN_diag (s : Bool) (k : Fin K) : UB (μG K) (fN s s k k) := by
  have h0 : ∀ p : Prm K, 0 ≤ (p.κ : ℝ)⁻¹ * (p.d : ℝ)⁻¹ := fun p => by positivity
  refine UB.of_nonneg (fun p => (measurable_dot₂ (measurable_mkz p s k) (measurable_mkz p s k)).const_mul _)
    (fun p z => mul_nonneg (h0 p) (dot_self_nonneg _)) fun m => ⟨gM (2 * m) * gM (2 * m) ^ 2, fun p => ?_⟩
  have hd := p.big.d1
  have mz : Measurable fun z : GmX K p.b p.d => ENNReal.ofReal (fN s s k k p z ^ m) :=
    (((measurable_dot₂ (measurable_mkz p s k) (measurable_mkz p s k)).const_mul _).pow_const _).ennreal_ofReal
  unfold μG gmN
  rw [lintegral_prod _ mz.aemeasurable]
  have h1 : ∀ Z : Sg K p.b × Fin p.d → ℝ, ∫⁻ Z', ENNReal.ofReal (fN s s k k p (Z, Z') ^ m) ∂gs (Tu K p.b × Fin p.d)
      ≤ ENNReal.ofReal (gM (2 * m)) * ENNReal.ofReal ((((GDSpec.trainPts k (∅ : Finset (Pt K p.b))).card : ℝ)⁻¹
          * ∑ q ∈ GDSpec.trainPts k ∅, ((√(p.d : ℝ))⁻¹ * dot (row (wP p.d s q) Z) (row (wX K p.b s k) Z)) ^ 2) ^ m) := fun Z => by
    have e : ∀ Z' : Tu K p.b × Fin p.d → ℝ, ENNReal.ofReal (fN s s k k p (Z, Z') ^ m)
        = ENNReal.ofReal (((p.κ : ℝ)⁻¹ * (p.d : ℝ)⁻¹) ^ m) * ENNReal.ofReal (dot (row (aM s k Z) Z') (row (aM s k Z) Z') ^ m) := fun Z' => by
      unfold fN
      rw [mk_row, ← ENNReal.ofReal_mul (pow_nonneg (h0 p) m), mul_pow]
    simp only [e]
    rw [lintegral_const_mul _ ((measurable_dot₂ (measurable_row _) (measurable_row _)).pow_const _).ennreal_ofReal]
    refine (mul_le_mul_right (row_mom p.big.d1' (aM s k Z) m) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (pow_nonneg (h0 p) m), ← ENNReal.ofReal_mul (gM_even_pos m).le, mul_left_comm, ← mul_pow]
    congr 3
    rw [dot_aM, card_train]
    simp only [mul_pow]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hκ := p.big.κ1
    have hL : 0 < ((K : ℝ) - 1) * p.b := mul_pos (by linarith [p.big.K2]) (by linarith [p.big.b1])
    have hdd := p.big.hd
    rw [inv_pow √(p.d : ℝ), Real.sq_sqrt (Nat.cast_nonneg _)]
    have e3 : (p.κ : ℝ)⁻¹ * (p.d : ℝ)⁻¹ * (p.d * ((((K : ℝ) - 1) * p.b)⁻¹ ^ 2)) = (((K : ℝ) - 1) * p.b)⁻¹ * (p.d : ℝ)⁻¹ := by
      rw [hdd]; field_simp
    linear_combination (∑ q ∈ GDSpec.trainPts k ∅, dot (row (wP p.d s q) Z) (row (wX K p.b s k) Z) ^ 2) * e3
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul _ (((Finset.measurable_fun_sum _ fun q _ => ((measurable_ip _ _).const_mul _).pow_const 2).const_mul _).pow_const _).ennreal_ofReal,
    ENNReal.ofReal_mul (gM_even_pos m).le]
  exact mul_le_mul_right (avg_mom p s k m) _

theorem ub_fN (s s' : Bool) (k m : Fin K) : UB (μG K) (fN s s' k m) :=
  ((ub_fN_diag s k).add (ub_fN_diag s' m)).mono (fun p => (measurable_dot₂ (measurable_mkz p s k) (measurable_mkz p s' m)).const_mul _)
    fun p z => ip_bound _ _ (by positivity) (by positivity) (sq _).le

end Secret
