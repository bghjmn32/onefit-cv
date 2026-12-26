import Secret.RawLaw
import PriceLean.Moment
/-! # Moments of the rows `X_a = aᵀ Z` of a Gaussian matrix `Z`

`row_mom`: moments of `|X_a|²`. `orth_mom`: moments of `⟨X_a, X_c⟩` for orthogonal weights.
`row_mse`: mean square of `⟨X_a, X_c⟩ - t`. `cond_pow`: conditionally Gaussian linear forms. -/

open MeasureTheory ProbabilityTheory Finset
open NetPrice (gs dot dot_comm dot_self_nonneg measurable_dot measurable_dot₂)
open PriceOfTable (gM gM_even_pos)
open scoped ENNReal NNReal

namespace Secret

section Lin
variable {ι : Type*} [Fintype ι]

/-- Even moments of a linear form in independent standard normals. -/
theorem lint_pow (w : ι → ℝ) (m : ℕ) : ∫⁻ y, ENNReal.ofReal (dot w y ^ (2 * m)) ∂gs ι = ENNReal.ofReal (gM (2 * m) * dot w w ^ m) := by
  have h0 := dot_self_nonneg w
  have hmap : gaussianReal 0 (Real.toNNReal (dot w w)) = (gaussianReal 0 1).map (√(dot w w) * ·) := by
    rw [gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp [Real.sq_sqrt h0, Real.coe_toNNReal _ h0]
  have m1 : Measurable fun x : ℝ => ENNReal.ofReal (x ^ (2 * m)) := by fun_prop
  have h1 : ∫⁻ y, ENNReal.ofReal (dot w y ^ (2 * m)) ∂gs ι = ∫⁻ x, ENNReal.ofReal (x ^ (2 * m)) ∂((gs ι).map fun y => dot w y) :=
    (lintegral_map m1 (measurable_dot w)).symm
  rw [h1, NetPrice.map_dot_one, hmap, lintegral_map m1 (by fun_prop)]
  have e : ∀ x : ℝ, (√(dot w w) * x) ^ (2 * m) = dot w w ^ m * x ^ (2 * m) := fun x => by
    rw [mul_pow, pow_mul √(dot w w), Real.sq_sqrt h0]
  simp only [e, ENNReal.ofReal_mul (pow_nonneg h0 m)]
  rw [lintegral_const_mul _ m1, ← ofReal_integral_eq_lintegral_ofReal ((PriceOfTable.allLp_id.pow _).integrable)
    (ae_of_all _ fun x => (even_two_mul m).pow_nonneg x), ← ENNReal.ofReal_mul (pow_nonneg h0 m), mul_comm]
  rfl

/-- Even moments of a linear form whose coefficients are independent of the normals. -/
theorem cond_pow {A : Type*} [MeasurableSpace A] (μ : Measure A) [SFinite μ] {w : A → ι → ℝ} (hw : Measurable w) (m : ℕ) :
    ∫⁻ q, ENNReal.ofReal (dot (w q.1) q.2 ^ (2 * m)) ∂μ.prod (gs ι)
      = ENNReal.ofReal (gM (2 * m)) * ∫⁻ a, ENNReal.ofReal (dot (w a) (w a) ^ m) ∂μ := by
  have m1 : Measurable fun q : A × (ι → ℝ) => ENNReal.ofReal (dot (w q.1) q.2 ^ (2 * m)) :=
    ((measurable_dot₂ (hw.comp measurable_fst) measurable_snd).pow_const _).ennreal_ofReal
  rw [lintegral_prod _ m1.aemeasurable]
  simp only [lint_pow, ENNReal.ofReal_mul (gM_even_pos m).le]
  exact lintegral_const_mul _ ((measurable_dot₂ hw hw).pow_const _).ennreal_ofReal

end Lin

/-- Moments of an average of squares. -/
theorem mean_mom {A J : Type*} [MeasurableSpace A] (μ : Measure A) (s : Finset J) (hs : s.Nonempty) {f : J → A → ℝ}
    (hf : ∀ j, Measurable (f j)) {B : ℝ} (m : ℕ) (h : ∀ j ∈ s, ∫⁻ a, ENNReal.ofReal (f j a ^ (2 * m)) ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ a, ENNReal.ofReal (((#s : ℝ)⁻¹ * ∑ j ∈ s, f j a ^ 2) ^ m) ∂μ ≤ ENNReal.ofReal B := by
  have hc : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have hw : ∑ _j ∈ s, (#s : ℝ)⁻¹ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have h1 : ∀ a, ENNReal.ofReal (((#s : ℝ)⁻¹ * ∑ j ∈ s, f j a ^ 2) ^ m) ≤ ∑ j ∈ s, ENNReal.ofReal (#s : ℝ)⁻¹ * ENNReal.ofReal (f j a ^ (2 * m)) := fun a => by
    have h2 := Real.pow_arith_mean_le_arith_mean_pow s (fun _ => (#s : ℝ)⁻¹) (fun j => f j a ^ 2) (fun _ _ => (inv_pos.2 hc).le) hw (fun _ _ => sq_nonneg _) m
    rw [← Finset.mul_sum] at h2
    refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    exact Finset.sum_congr rfl fun j _ => by rw [← pow_mul, ENNReal.ofReal_mul (inv_pos.2 hc).le]
  calc _ ≤ ∫⁻ a, ∑ j ∈ s, ENNReal.ofReal (#s : ℝ)⁻¹ * ENNReal.ofReal (f j a ^ (2 * m)) ∂μ := lintegral_mono h1
    _ = ∑ j ∈ s, ENNReal.ofReal (#s : ℝ)⁻¹ * ∫⁻ a, ENNReal.ofReal (f j a ^ (2 * m)) ∂μ := by
        rw [lintegral_finsetSum _ fun j _ => (((hf j).pow_const _).ennreal_ofReal.const_mul _)]
        exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ ((hf j).pow_const _).ennreal_ofReal
    _ ≤ ∑ _j ∈ s, ENNReal.ofReal (#s : ℝ)⁻¹ * ENNReal.ofReal B := Finset.sum_le_sum fun j hj => mul_le_mul_right (h j hj) _
    _ = ENNReal.ofReal B := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (inv_pos.2 hc).le, hw, ENNReal.ofReal_one, one_mul]

section Rows
variable {σ : Type*} [Fintype σ] {d : ℕ}

/-- The combination `X_a = aᵀ Z` of the rows of `Z`. -/
def row (a : σ → ℝ) (Z : σ × Fin d → ℝ) (j : Fin d) : ℝ := ∑ s, a s * Z (s, j)

/-- Coefficients of `X_a(j)`. -/
def rwc (a : σ → ℝ) (j : Fin d) : σ × Fin d → ℝ := fun q => if q.2 = j then a q.1 else 0

theorem row_eq (a : σ → ℝ) (Z : σ × Fin d → ℝ) (j : Fin d) : row a Z j = dot (rwc a j) Z := by
  unfold row dot rwc
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem dot_rwc (a c : σ → ℝ) (i j : Fin d) : dot (rwc a i) (rwc c j) = if i = j then dot a c else 0 := by
  rw [← row_eq]
  unfold row rwc
  by_cases h : i = j
  · subst h; simp [dot]
  · simp [h]

@[fun_prop] theorem measurable_row (a : σ → ℝ) : Measurable fun Z : σ × Fin d → ℝ => row a Z := by unfold row; fun_prop

theorem dot_row (a c : σ → ℝ) (Z : σ × Fin d → ℝ) : dot (row a Z) (row c Z) = ∑ j, dot (rwc a j) Z * dot (rwc c j) Z :=
  Finset.sum_congr rfl fun j _ => by rw [row_eq, row_eq]

/-- Moments of the squared length of a row. -/
theorem row_mom (hd : 1 ≤ d) (a : σ → ℝ) (m : ℕ) :
    ∫⁻ Z, ENNReal.ofReal (dot (row (d := d) a Z) (row a Z) ^ m) ∂gs (σ × Fin d) ≤ ENNReal.ofReal (gM (2 * m) * (d * dot a a) ^ m) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have h1 := mean_mom (gs (σ × Fin d)) univ hne (f := fun j Z => dot (rwc a j) Z) (fun j => measurable_dot _) (B := gM (2 * m) * dot a a ^ m) m
    fun j _ => by rw [lint_pow, dot_rwc, ite_eq_left rfl]
  have e : ∀ Z : σ × Fin d → ℝ, dot (row a Z) (row a Z) ^ m
      = (d : ℝ) ^ m * (((#(Finset.univ : Finset (Fin d)) : ℕ) : ℝ)⁻¹ * ∑ j, dot (rwc a j) Z ^ 2) ^ m := fun Z => by
    rw [dot_row, ← mul_pow, Finset.card_univ, Fintype.card_fin, ← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
    simp only [sq]
  simp only [e, ENNReal.ofReal_mul (pow_nonneg hd0.le m)]
  rw [lintegral_const_mul _ (by fun_prop)]
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (pow_nonneg hd0.le m), mul_pow]
  congr 1; ring

/-- Mean square of an inner product of two rows about a constant. -/
theorem row_mse (a c : σ → ℝ) (t : ℝ) :
    ∫⁻ Z, ENNReal.ofReal ((dot (row (d := d) a Z) (row c Z) - t) ^ 2) ∂gs (σ × Fin d)
      = ENNReal.ofReal (d * (dot a a * dot c c + dot a c ^ 2) + (d * dot a c - t) ^ 2) := by
  simp only [dot_row]
  exact lint_rows _ _ (dot_rwc a a) (dot_rwc c c) (dot_rwc a c) t

/-- Reference coefficients: the two rows read from two independent vectors. -/
noncomputable def cof2 (α β : ℝ) : Fin d ⊕ Fin d → Fin d ⊕ Fin d → ℝ :=
  Sum.elim (fun j i => α * ec (Sum.inl j) i) fun j i => β * ec (Sum.inr j) i

theorem gram2 (a c : σ → ℝ) (h : dot a c = 0) (s t : Fin d ⊕ Fin d) :
    dot (Sum.elim (rwc (d := d) a) (rwc c) s) (Sum.elim (rwc a) (rwc c) t)
      = dot (cof2 √(dot a a) √(dot c c) s) (cof2 √(dot a a) √(dot c c) t) := by
  have ha := dot_self_nonneg a
  have hc := dot_self_nonneg c
  have hca : dot c a = 0 := by rw [dot_comm, h]
  rcases s with i | i <;> rcases t with j | j
  · simp only [cof2, Sum.elim_inl, dot_rwc, NetPrice.dot_smul_left, NetPrice.dot_smul_right, dot_ec]
    rw [← mul_assoc, Real.mul_self_sqrt ha]; simp [ec]
  · simp only [cof2, Sum.elim_inl, Sum.elim_inr, dot_rwc, NetPrice.dot_smul_left, NetPrice.dot_smul_right, dot_ec, h]
    simp [ec]
  · simp only [cof2, Sum.elim_inl, Sum.elim_inr, dot_rwc, NetPrice.dot_smul_left, NetPrice.dot_smul_right, dot_ec, hca]
    simp [ec]
  · simp only [cof2, Sum.elim_inr, dot_rwc, NetPrice.dot_smul_left, NetPrice.dot_smul_right, dot_ec]
    rw [← mul_assoc, Real.mul_self_sqrt hc]; simp [ec]

/-- Two rows with orthogonal weights are independent. -/
theorem pair_law (a c : σ → ℝ) (h : dot a c = 0) {F : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ Z, F (row a Z, row c Z) ∂gs (σ × Fin d)
      = ∫⁻ q, F (fun j => √(dot a a) * q.1 j, fun j => √(dot c c) * q.2 j) ∂(gs (Fin d)).prod (gs (Fin d)) := by
  have key := NetPrice.map_dot_eq _ _ (gram2 (d := d) a c h)
  have mr : Measurable fun t : Fin d ⊕ Fin d → ℝ => ((fun j => t (Sum.inl j), fun j => t (Sum.inr j)) : (Fin d → ℝ) × (Fin d → ℝ)) := by fun_prop
  have mu : Measurable fun (Z : σ × Fin d → ℝ) t => dot (Sum.elim (rwc (d := d) a) (rwc c) t) Z := Measurable.of_eval fun t => measurable_dot _
  have mu' : Measurable fun (Z : Fin d ⊕ Fin d → ℝ) t => dot (cof2 √(dot a a) √(dot c c) t) Z := Measurable.of_eval fun t => measurable_dot _
  have mG : Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) => F (fun j => √(dot a a) * q.1 j, fun j => √(dot c c) * q.2 j) := hF.comp (by fun_prop)
  have h1 := congrArg (fun ν : Measure (Fin d ⊕ Fin d → ℝ) => ∫⁻ t, F (fun j => t (Sum.inl j), fun j => t (Sum.inr j)) ∂ν) key
  have mFr : Measurable fun t : Fin d ⊕ Fin d → ℝ => F (fun j => t (Sum.inl j), fun j => t (Sum.inr j)) := hF.comp mr
  beta_reduce at h1
  rw [lintegral_map mFr mu, lintegral_map mFr mu'] at h1
  have e1 : ∀ Z : σ × Fin d → ℝ, ((fun j => dot (Sum.elim (rwc (d := d) a) (rwc c) (Sum.inl j)) Z, fun j => dot (Sum.elim (rwc (d := d) a) (rwc c) (Sum.inr j)) Z)
      : (Fin d → ℝ) × (Fin d → ℝ)) = (row a Z, row c Z) := fun Z => Prod.ext (funext fun j => (row_eq a Z j).symm) (funext fun j => (row_eq c Z j).symm)
  have e2 : ∀ Z : Fin d ⊕ Fin d → ℝ, ((fun j => dot (cof2 √(dot a a) √(dot c c) (Sum.inl j)) Z, fun j => dot (cof2 √(dot a a) √(dot c c) (Sum.inr j)) Z)
      : (Fin d → ℝ) × (Fin d → ℝ)) = (fun j => √(dot a a) * Z (Sum.inl j), fun j => √(dot c c) * Z (Sum.inr j)) := fun Z =>
    Prod.ext (funext fun j => by simp only [cof2, Sum.elim_inl, NetPrice.dot_smul_left, dot_ec])
      (funext fun j => by simp only [cof2, Sum.elim_inr, NetPrice.dot_smul_left, dot_ec])
  simp only [e1, e2] at h1
  rw [h1, ← NetPrice.gs_sum, lintegral_map mG (by fun_prop)]

/-- Moments of the squared length of a standard normal vector. -/
theorem self_mom (hd : 1 ≤ d) (m : ℕ) : ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (dot x x ^ m) ∂gs (Fin d) ≤ ENNReal.ofReal (gM (2 * m) * (d : ℝ) ^ m) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := mean_mom (gs (Fin d)) univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (f := fun j x => x j) (fun j => measurable_pi_apply j) (B := gM (2 * m)) m
    fun j _ => by
      have := lint_pow (ec j) m
      simp only [dot_ec] at this
      rw [this]; simp [ec]
  have e : ∀ x : Fin d → ℝ, dot x x ^ m = (d : ℝ) ^ m * (((#(Finset.univ : Finset (Fin d)) : ℕ) : ℝ)⁻¹ * ∑ j, x j ^ 2) ^ m := fun x => by
    rw [← mul_pow, Finset.card_univ, Fintype.card_fin, ← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
    simp only [sq, dot]
  simp only [e, ENNReal.ofReal_mul (pow_nonneg hd0.le m)]
  rw [lintegral_const_mul _ (by fun_prop)]
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (pow_nonneg hd0.le m), mul_comm]

/-- Moments of an inner product of two rows with orthogonal weights. -/
theorem orth_mom (hd : 1 ≤ d) (a c : σ → ℝ) (h : dot a c = 0) (m : ℕ) :
    ∫⁻ Z, ENNReal.ofReal (dot (row (d := d) a Z) (row c Z) ^ (2 * m)) ∂gs (σ × Fin d)
      ≤ ENNReal.ofReal (gM (2 * m) ^ 2 * (d * (dot a a * dot c c)) ^ m) := by
  have ha := dot_self_nonneg a
  have hc := dot_self_nonneg c
  have hac := pow_nonneg (mul_nonneg ha hc) m
  have m3 : Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) => ENNReal.ofReal (dot q.1 q.2 ^ (2 * m)) :=
    ((measurable_dot₂ measurable_fst measurable_snd).pow_const _).ennreal_ofReal
  have h1 := pair_law (d := d) a c h m3
  have e2 : ∀ q : (Fin d → ℝ) × (Fin d → ℝ), ENNReal.ofReal (dot (fun j => √(dot a a) * q.1 j) (fun j => √(dot c c) * q.2 j) ^ (2 * m))
      = ENNReal.ofReal ((dot a a * dot c c) ^ m) * ENNReal.ofReal (dot q.1 q.2 ^ (2 * m)) := fun q => by
    rw [← ENNReal.ofReal_mul hac, NetPrice.dot_smul_left, NetPrice.dot_smul_right, ← mul_assoc, mul_pow, pow_mul (√(dot a a) * √(dot c c)), mul_pow √(dot a a),
      Real.sq_sqrt ha, Real.sq_sqrt hc]
  simp only [e2] at h1
  rw [lintegral_const_mul _ m3, cond_pow (gs (Fin d)) (w := fun x => x) measurable_id] at h1
  refine h1.le.trans ((mul_le_mul_right (mul_le_mul_right (self_mom hd m) _) _).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul (gM_even_pos m).le, ← ENNReal.ofReal_mul hac]
  congr 1
  rw [mul_pow (d : ℝ)]; ring

end Rows

end Secret
