import CVNet.Variance.EfronStein
/-! # Averages over the trees that avoid a point

`B` trees are drawn independently from `ν`; `A w ∈ {0, 1}` says whether a tree with seed `w` is kept. The average of the kept trees is a ratio of two sums with a
random denominator, and it may be empty. With `p = E A` and `N` the number of kept trees, `E[1/N; N > 0] ≤ (2 - p)/(B p)` (`integral_inv_count_le`) and `P(N = 0) = (1 - p)^B`
(`integral_empty_count`). The other result, `sum_sq_cov_avoid_le`, bounds the sum of the squared covariances of a bounded function with the avoidance indicators of the training points. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe w

section Cov
variable {𝒲 : Type w} [MeasurableSpace 𝒲] (ν : Measure 𝒲) [IsProbabilityMeasure ν]

/-- **The avoidance indicators are weakly dependent.** If every indicator `A j` has mean `p₁` and every product of two has mean `p₂ ≤ p₁²`, then the squared covariances with
any bounded function add up to at most `p₁ - p₂` times its variance. -/
theorem sum_sq_cov_avoid_le {J : Type*} [DecidableEq J] (s : Finset J) {T : 𝒲 → ℝ} (hT : BM T) {A : J → 𝒲 → ℝ} (hA : ∀ j ∈ s, BM (A j)) {p₁ p₂ : ℝ}
    (h1 : ∀ j ∈ s, ∫ w, A j w ∂ν = p₁) (h11 : ∀ j ∈ s, ∫ w, A j w * A j w ∂ν = p₁)
    (h2 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ w, A i w * A j w ∂ν = p₂) (hp : p₂ ≤ p₁ ^ 2) (hq : p₂ ≤ p₁) :
    ∑ j ∈ s, (∫ w, A j w * T w ∂ν - p₁ * ∫ w, T w ∂ν) ^ 2 ≤ (p₁ - p₂) * ∫ w, (T w - ∫ v, T v ∂ν) ^ 2 ∂ν := by
  set f := ∫ w, T w ∂ν with hf
  set c : J → ℝ := fun j => ∫ w, A j w * T w ∂ν - p₁ * f with hc
  set S := ∑ j ∈ s, c j ^ 2 with hS
  set V := ∫ w, (T w - f) ^ 2 ∂ν with hV
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hV0 : 0 ≤ V := integral_nonneg fun w => sq_nonneg _
  have bT : BM fun w => T w - f := hT.sub (BM.const f)
  have bA : ∀ j ∈ s, BM fun w => A j w - p₁ := fun j hj => (hA j hj).sub (BM.const p₁)
  have bX : BM fun w => ∑ j ∈ s, c j * (A j w - p₁) := BM.sum s fun j hj => (bA j hj).const_mul _
  -- the mixed moment is the sum of squares
  have e1 : ∫ w, (T w - f) * ∑ j ∈ s, c j * (A j w - p₁) ∂ν = S := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun j hj => (bT.mul ((bA j hj).const_mul _)).integrable]
    refine Finset.sum_congr rfl fun j hj => ?_
    have e : ∀ w, (T w - f) * (c j * (A j w - p₁)) = c j * (A j w * T w - f * A j w - p₁ * T w + p₁ * f) := fun w => by ring
    simp only [e]
    have b1 := (hA j hj).mul hT
    have b2 := (hA j hj).const_mul f
    have b3 := hT.const_mul p₁
    rw [integral_const_mul, integral_add ((b1.sub b2).sub b3).integrable (BM.const _).integrable, integral_sub (b1.sub b2).integrable b3.integrable,
      integral_sub b1.integrable b2.integrable, integral_const_mul, integral_const_mul, h1 j hj, ← hf]
    simp only [integral_const, probReal_univ, one_smul, hc]
    ring
  -- the second moment of the linear combination
  have e2 : ∫ w, (∑ j ∈ s, c j * (A j w - p₁)) ^ 2 ∂ν ≤ (p₁ - p₂) * S := by
    rw [integral_sq_sum s fun j hj => (bA j hj).const_mul _]
    have e : ∀ i ∈ s, ∀ j ∈ s, ∫ w, c i * (A i w - p₁) * (c j * (A j w - p₁)) ∂ν
        = c i * c j * (p₂ - p₁ ^ 2) + if i = j then c i * c j * (p₁ - p₂) else 0 := by
      intro i hi j hj
      have e3 : ∀ w, c i * (A i w - p₁) * (c j * (A j w - p₁)) = c i * c j * (A i w * A j w - p₁ * A i w - p₁ * A j w + p₁ ^ 2) := fun w => by ring
      simp only [e3]
      have b1 := (hA i hi).mul (hA j hj)
      have b2 := (hA i hi).const_mul p₁
      have b3 := (hA j hj).const_mul p₁
      rw [integral_const_mul, integral_add ((b1.sub b2).sub b3).integrable (BM.const _).integrable, integral_sub (b1.sub b2).integrable b3.integrable,
        integral_sub b1.integrable b2.integrable, integral_const_mul, integral_const_mul, h1 i hi, h1 j hj]
      simp only [integral_const, probReal_univ, one_smul]
      by_cases hij : i = j
      · subst hij
        rw [h11 i hi]
        simp only [ite_true]
        ring
      · rw [h2 i hi j hj hij]
        simp only [hij, ite_false]
        ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => e i hi j hj]
    simp only [Finset.sum_add_distrib]
    have e4 : ∑ i ∈ s, ∑ j ∈ s, c i * c j * (p₂ - p₁ ^ 2) = (∑ i ∈ s, c i) ^ 2 * (p₂ - p₁ ^ 2) := by
      rw [pow_two (∑ i ∈ s, c i), Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    have e5 : ∑ i ∈ s, ∑ j ∈ s, (if i = j then c i * c j * (p₁ - p₂) else 0) = (p₁ - p₂) * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_ite_eq s i, ite_eq_left hi]
      ring
    rw [e4, e5]
    have := mul_nonneg (sq_nonneg (∑ i ∈ s, c i)) (sub_nonneg.2 hp)
    nlinarith
  -- a quadratic inequality with a free scale
  have key : ∀ l : ℝ, 0 < l → p₁ - p₂ ≤ l → S ≤ l * V := by
    intro l hl hql
    have h3 : 0 ≤ ∫ w, (l * (T w - f) - ∑ j ∈ s, c j * (A j w - p₁)) ^ 2 ∂ν := integral_nonneg fun w => sq_nonneg _
    have e : ∀ w, (l * (T w - f) - ∑ j ∈ s, c j * (A j w - p₁)) ^ 2
        = l ^ 2 * (T w - f) ^ 2 - 2 * l * ((T w - f) * ∑ j ∈ s, c j * (A j w - p₁)) + (∑ j ∈ s, c j * (A j w - p₁)) ^ 2 := fun w => by ring
    simp only [e] at h3
    have b1 := (bT.pow 2).const_mul (l ^ 2)
    have b2 := (bT.mul bX).const_mul (2 * l)
    rw [integral_add (b1.sub b2).integrable (bX.pow 2).integrable, integral_sub b1.integrable b2.integrable, integral_const_mul, integral_const_mul, e1, ← hV] at h3
    have h4 : (p₁ - p₂) * S ≤ l * S := mul_le_mul_of_nonneg_right hql hS0
    have h5 : l * S ≤ l * (l * V) := by nlinarith
    exact le_of_mul_le_mul_left h5 hl
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h3 : 0 < ε / (V + 1) := by positivity
  have h4 := key (p₁ - p₂ + ε / (V + 1)) (by linarith) (by linarith)
  have h5 : ε / (V + 1) * V ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end Cov

/-! ## The inverse of a count -/

/-- The inverse of a count lies below its tangent at `μ` plus `(m - μ)² / μ²`; for `m = 0` the left side is `0`. -/
theorem inv_count_le (m : ℕ) {μ : ℝ} (hμ : 0 < μ) : ((m : ℝ))⁻¹ ≤ 1 / μ - ((m : ℝ) - μ) / μ ^ 2 + ((m : ℝ) - μ) ^ 2 / μ ^ 2 := by
  have e : 1 / μ - ((m : ℝ) - μ) / μ ^ 2 + ((m : ℝ) - μ) ^ 2 / μ ^ 2 = (2 * μ - m + ((m : ℝ) - μ) ^ 2) / μ ^ 2 := by
    field_simp
    ring
  rw [e]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, inv_zero]
    exact div_nonneg (by nlinarith [sq_nonneg (0 - μ)]) (by positivity)
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hm1) (sq_nonneg ((m : ℝ) - μ))]

/-- `(1 - p)^B ≤ 1/(e B p)`. -/
theorem one_sub_pow_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {B : ℕ} (hB : 1 ≤ B) : (1 - p) ^ B ≤ 1 / (Real.exp 1 * (B * p)) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hx : 0 < (B : ℝ) * p := by positivity
  have h1 : (1 - p) ^ B ≤ Real.exp (-(B * p)) := by
    calc (1 - p) ^ B ≤ (Real.exp (-p)) ^ B := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) B
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  refine h1.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have h2 : (B : ℝ) * p ≤ Real.exp (B * p - 1) := by linarith [Real.add_one_le_exp ((B : ℝ) * p - 1)]
  calc Real.exp (-(B * p)) * (Real.exp 1 * (B * p)) ≤ Real.exp (-(B * p)) * (Real.exp 1 * Real.exp (B * p - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, ← Real.exp_add, show -((B : ℝ) * p) + (1 + (B * p - 1)) = 0 by ring, Real.exp_zero]

section Count
variable {𝒲 : Type w} [MeasurableSpace 𝒲] (ν : Measure 𝒲) [IsProbabilityMeasure ν] {B : ℕ}

/-- A factor of mean zero that depends on one tree integrates to zero against a function of the other trees. -/
theorem integral_mul_others (t : Fin B) {U : 𝒲 → ℝ} (hU : BM U) (h0 : ∫ w, U w ∂ν = 0) {H : (Fin B → 𝒲) → ℝ} (hH : BM H)
    (hup : ∀ s w, H (Function.update s t w) = H s) : ∫ s, U (s t) * H s ∂(Measure.pi fun _ : Fin B => ν) = 0 := by
  have b : BM fun s : Fin B → 𝒲 => U (s t) := hU.comp (measurable_pi_apply t)
  rw [integral_resample ν t (b.mul hH)]
  have h : ∀ s : Fin B → 𝒲, ∫ w, U (Function.update s t w t) * H (Function.update s t w) ∂ν = 0 := fun s => by
    simp only [Function.update_self, hup]
    rw [integral_mul_const, h0, zero_mul]
  simp only [h, integral_zero]

variable {A : 𝒲 → ℝ} (hAm : Measurable A) (hA : ∀ w, A w = 0 ∨ A w = 1)
include hA

omit [MeasurableSpace 𝒲] in
theorem exists_count (S : Finset (Fin B)) (s : Fin B → 𝒲) : ∃ m : ℕ, ∑ t ∈ S, A (s t) = m := by
  refine Finset.sum_induction (fun t => A (s t)) (fun r : ℝ => ∃ m : ℕ, r = m) ?_ ⟨0, by simp⟩ fun t _ => ?_
  · rintro a c ⟨m, rfl⟩ ⟨m', rfl⟩
    exact ⟨m + m', by push_cast; rfl⟩
  · rcases hA (s t) with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩

omit [MeasurableSpace 𝒲] in
theorem inv_count_mem (S : Finset (Fin B)) (s : Fin B → 𝒲) : |(∑ t ∈ S, A (s t))⁻¹| ≤ 1 := by
  obtain ⟨m, hm⟩ := exists_count hA S s
  rw [hm, abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)

include hAm

theorem bm_keep : BM A := ⟨hAm, 1, fun w => by rcases hA w with h | h <;> simp [h]⟩

theorem bm_inv_count : BM fun s : Fin B → 𝒲 => (∑ t, A (s t))⁻¹ :=
  ⟨(Finset.measurable_fun_sum _ fun t _ => hAm.comp (measurable_pi_apply t)).inv, 1, fun s => inv_count_mem hA univ s⟩

omit hA in
theorem bm_empty_count : BM fun s : Fin B → 𝒲 => if ∑ t, A (s t) = 0 then (1 : ℝ) else 0 :=
  ⟨Measurable.ite ((Finset.measurable_fun_sum _ fun t _ => hAm.comp (measurable_pi_apply t)) (measurableSet_singleton 0)) measurable_const measurable_const,
    1, fun s => by
      show |if ∑ t, A (s t) = 0 then (1 : ℝ) else 0| ≤ 1
      split_ifs <;> simp⟩

/-- The count has mean `B p`. -/
theorem integral_count_sub : ∫ s : Fin B → 𝒲, (∑ t, A (s t) - B * ∫ w, A w ∂ν) ∂(Measure.pi fun _ : Fin B => ν) = 0 := by
  have bA := bm_keep hAm hA
  have b : ∀ t : Fin B, BM fun s : Fin B → 𝒲 => A (s t) := fun t => bA.comp (φ := fun s : Fin B → 𝒲 => s t) (measurable_pi_apply t)
  rw [integral_sub (BM.sum _ fun t _ => b t).integrable (BM.const _).integrable, integral_finsetSum _ fun t _ => (b t).integrable]
  have h : ∀ t : Fin B, ∫ s : Fin B → 𝒲, A (s t) ∂(Measure.pi fun _ : Fin B => ν) = ∫ w, A w ∂ν := fun t =>
    integral_comp_eval (μ := fun _ : Fin B => ν) (i := t) (f := A) bA.1.aestronglyMeasurable
  simp [h]

/-- The count has variance at most `B p (1 - p)`. -/
theorem integral_sq_count_sub_le : ∫ s : Fin B → 𝒲, (∑ t, A (s t) - B * ∫ w, A w ∂ν) ^ 2 ∂(Measure.pi fun _ : Fin B => ν) ≤ B * (∫ w, A w ∂ν) * (1 - ∫ w, A w ∂ν) := by
  set p := ∫ w, A w ∂ν with hp
  have bA := bm_keep hAm hA
  have bA' : BM fun w => A w - p := bA.sub (BM.const p)
  have h0 : ∫ w, (A w - p) ∂ν = 0 := by
    rw [integral_sub bA.integrable (BM.const p).integrable]
    simp [hp]
  have e : ∀ s : Fin B → 𝒲, ∑ t, A (s t) - B * p = ∑ t, (A (s t) - p) := fun s => by simp [Finset.sum_sub_distrib]
  simp only [e]
  rw [integral_sq_sum_orth univ fun t _ => bA'.comp (φ := fun s : Fin B → 𝒲 => s t) (measurable_pi_apply t)]
  · have h1 : ∀ t : Fin B, ∫ s : Fin B → 𝒲, (A (s t) - p) ^ 2 ∂(Measure.pi fun _ : Fin B => ν) ≤ p * (1 - p) := fun t => by
      rw [integral_comp_eval (μ := fun _ : Fin B => ν) (i := t) (f := fun w => (A w - p) ^ 2) (bA'.pow 2).1.aestronglyMeasurable]
      have e2 : ∀ w, (A w - p) ^ 2 = A w - 2 * p * A w + p ^ 2 := fun w => by
        rcases hA w with h | h <;> rw [h] <;> ring
      simp only [e2]
      rw [integral_add (bA.sub (bA.const_mul _)).integrable (BM.const _).integrable, integral_sub bA.integrable (bA.const_mul _).integrable, integral_const_mul, ← hp]
      simp only [integral_const, probReal_univ, one_smul]
      exact le_of_eq (by ring)
    refine (Finset.sum_le_sum fun t _ => h1 t).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  · intro t _ u _ htu
    exact integral_mul_others ν t bA' h0 (bA'.comp (φ := fun s : Fin B → 𝒲 => s u) (measurable_pi_apply u)) fun s w => by
      show A (Function.update s t w u) - p = A (s u) - p
      rw [Function.update_of_ne (Ne.symm htu)]

/-- **`P(N = 0) = (1 - p)^B`.** -/
theorem integral_empty_count : ∫ s : Fin B → 𝒲, (if ∑ t, A (s t) = 0 then (1 : ℝ) else 0) ∂(Measure.pi fun _ : Fin B => ν) = (1 - ∫ w, A w ∂ν) ^ B := by
  have e : ∀ s : Fin B → 𝒲, (if ∑ t, A (s t) = 0 then (1 : ℝ) else 0) = ∏ t, (1 - A (s t)) := fun s => by
    by_cases h : ∀ t, A (s t) = 0
    · simp [h]
    · push Not at h
      obtain ⟨t, ht⟩ := h
      have h1 : A (s t) = 1 := (hA (s t)).resolve_left ht
      have hpos : 0 < ∑ u, A (s u) := Finset.sum_pos' (fun u _ => by rcases hA (s u) with h | h <;> simp [h]) ⟨t, mem_univ t, by rw [h1]; exact one_pos⟩
      rw [ite_eq_right hpos.ne', Finset.prod_eq_zero (mem_univ t) (by rw [h1]; ring)]
  simp only [e]
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin B) (w : 𝒲) => 1 - A w)]
  have h : ∫ w, (1 - A w) ∂ν = 1 - ∫ w, A w ∂ν := by
    rw [integral_sub (BM.const 1).integrable (bm_keep hAm hA).integrable]
    simp
  simp [h]

/-- **`E[1/N; N > 0] ≤ (2 - p)/(B p)`.** -/
theorem integral_inv_count_le (hB : 0 < (B : ℝ) * ∫ w, A w ∂ν) :
    ∫ s : Fin B → 𝒲, (∑ t, A (s t))⁻¹ ∂(Measure.pi fun _ : Fin B => ν) ≤ (2 - ∫ w, A w ∂ν) / (B * ∫ w, A w ∂ν) := by
  have hv := integral_sq_count_sub_le (B := B) ν hAm hA
  have h0 := integral_count_sub (B := B) ν hAm hA
  set p := ∫ w, A w ∂ν with hp
  set μ := (B : ℝ) * p with hμ
  have b0 : BM fun s : Fin B → 𝒲 => ∑ t, A (s t) - μ :=
    (BM.sum _ fun t _ => (bm_keep hAm hA).comp (φ := fun s : Fin B → 𝒲 => s t) (measurable_pi_apply t)).sub (BM.const μ)
  have b1 := b0.pow 2
  have h := integral_mono (μ := Measure.pi fun _ : Fin B => ν) (bm_inv_count hAm hA).integrable
    (((BM.const (1 / μ)).sub (b0.div_const (μ ^ 2))).add (b1.div_const (μ ^ 2))).integrable fun s => by
      obtain ⟨m, hm⟩ := exists_count hA univ s
      show (∑ t, A (s t))⁻¹ ≤ 1 / μ - (∑ t, A (s t) - μ) / μ ^ 2 + (∑ t, A (s t) - μ) ^ 2 / μ ^ 2
      rw [hm]
      exact inv_count_le m hB
  refine h.trans ?_
  rw [integral_add ((BM.const _).sub (b0.div_const _)).integrable (b1.div_const _).integrable, integral_sub (BM.const _).integrable (b0.div_const _).integrable,
    integral_div (μ ^ 2), integral_div (μ ^ 2), h0]
  simp only [integral_const, probReal_univ, one_smul, zero_div, sub_zero]
  calc _ ≤ 1 / μ + μ * (1 - p) / μ ^ 2 := by
        have := div_le_div_of_nonneg_right hv (by positivity : 0 ≤ μ ^ 2)
        linarith
    _ = (2 - p) / μ := by field_simp; ring

end Count
end CVNet
