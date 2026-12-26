import NetPrice.Gram
/-! # Total variation of two centred Gaussian vectors from a relative covariance bound

`tvLe_relCov`: the covariance of the second vector plus `B Y Bᵀ` is the covariance of the first,
and `B Bᵀ` is at most the covariance of the second. `tvLe_rankOnes`: the difference is a finite
sum of rank-one terms, each of small length relative to the second covariance. -/

open MeasureTheory ProbabilityTheory Finset Matrix
open PriceOfTable NetPrice
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Secret

section
variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- A symmetric matrix with nonnegative quadratic form is a Gram matrix. -/
theorem exists_gram (A : τ → τ → ℝ) (hs : ∀ s t, A s t = A t s) (h : ∀ c : τ → ℝ, 0 ≤ ∑ s, ∑ t, c s * A s t * c t) :
    ∃ (n : ℕ) (v : τ → Fin n → ℝ), ∀ s t, dot (v s) (v t) = A s t := by
  have hp : (Matrix.of A).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun s t => by simp [hs s t]) fun c => ?_
    have h1 : star c ⬝ᵥ (Matrix.of A) *ᵥ c = ∑ s, ∑ t, c s * A s t * c t := by
      simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum, mul_assoc, Matrix.of_apply]
    rw [h1]
    exact h c
  obtain ⟨n, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hp
  refine ⟨n, fun s i => v i s, fun s t => ?_⟩
  have h2 : A s t = (Matrix.of A) s t := rfl
  rw [h2, hv, Matrix.sum_apply]
  simp [dot, Matrix.vecMulVec_apply]

end

section
variable {τ ι ι₀ m : Type*} [Fintype τ] [DecidableEq τ] [Fintype ι] [Fintype ι₀] [Fintype m] [DecidableEq m]

/-- Relative covariance bound: `Cov(u) = Cov(u₀) + B Y Bᵀ` with `B Bᵀ ≤ Cov(u₀)`. -/
theorem tvLe_relCov (u : τ → ι → ℝ) (u₀ : τ → ι₀ → ℝ) (B : τ → m → ℝ) (Y : m → m → ℝ) (hY : ∀ i j, Y i j = Y j i)
    (hB : ∀ c : τ → ℝ, ∑ i, (∑ t, c t * B t i) ^ 2 ≤ dot (fun i => ∑ t, c t * u₀ t i) (fun i => ∑ t, c t * u₀ t i))
    (hD : ∀ s t, dot (u s) (u t) = dot (u₀ s) (u₀ t) + ∑ i, ∑ j, B s i * Y i j * B t j) :
    TVLe ((gs ι).map fun y t => dot (u t) y) ((gs ι₀).map fun y t => dot (u₀ t) y) (√(2 * ∑ i, ∑ j, Y i j ^ 2)) := by
  have mu : Measurable fun (y : ι → ℝ) (t : τ) => dot (u t) y := Measurable.of_eval fun t => measurable_dot _
  have mu₀ : Measurable fun (y : ι₀ → ℝ) (t : τ) => dot (u₀ t) y := Measurable.of_eval fun t => measurable_dot _
  have i1 : IsProbabilityMeasure ((gs ι).map fun y t => dot (u t) y) := (Measure.isProbabilityMeasure_map_iff mu.aemeasurable).2 inferInstance
  have i2 : IsProbabilityMeasure ((gs ι₀).map fun y t => dot (u₀ t) y) := (Measure.isProbabilityMeasure_map_iff mu₀.aemeasurable).2 inferInstance
  set N := ∑ i, ∑ j, Y i j ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases le_or_gt 1 N with h1 | h1
  · exact (tvLe_one _ _).mono (Real.one_le_sqrt.2 (by linarith))
  -- the remainder of the reference covariance is a Gram matrix
  obtain ⟨n, R, hR⟩ := exists_gram (fun s t => dot (u₀ s) (u₀ t) - dot (B s) (B t)) (fun s t => by rw [dot_comm, dot_comm (B s)]) fun c => by
    have e1 : ∑ s, ∑ t, c s * (dot (u₀ s) (u₀ t) - dot (B s) (B t)) * c t
        = dot (fun i => ∑ t, c t * u₀ t i) (fun i => ∑ t, c t * u₀ t i) - dot (fun i => ∑ t, c t * B t i) (fun i => ∑ t, c t * B t i) := by
      rw [dot_comb, dot_comb, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e1, sub_nonneg]
    refine le_trans (le_of_eq ?_) (hB c)
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  -- `1 + Y` is a Gram matrix
  obtain ⟨n', V, hV⟩ := exists_gram (fun i j => (if i = j then (1 : ℝ) else 0) + Y i j) (fun i j => by simp only [eq_comm, hY i j]) fun c => by
    have e1 : ∑ i, ∑ j, c i * ((if i = j then (1 : ℝ) else 0) + Y i j) * c j = ∑ i, c i ^ 2 + ∑ i, ∑ j, c i * Y i j * c j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    have e2 : (∑ i, ∑ j, c i * Y i j * c j) ^ 2 ≤ (∑ i, c i ^ 2) ^ 2 * N := by
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (m × m)) (fun p => c p.1 * c p.2) (fun p => Y p.1 p.2)
      have h3 : ∑ p : m × m, c p.1 * c p.2 * Y p.1 p.2 = ∑ i, ∑ j, c i * Y i j * c j := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h4 : ∑ p : m × m, (c p.1 * c p.2) ^ 2 = (∑ i, c i ^ 2) ^ 2 := by
        rw [Fintype.sum_prod_type, sq (∑ i, c i ^ 2), Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h5 : ∑ p : m × m, Y p.1 p.2 ^ 2 = N := by rw [Fintype.sum_prod_type]
      rw [h3, h4, h5] at h2
      exact h2
    rw [e1]
    have h6 : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h7 : |∑ i, ∑ j, c i * Y i j * c j| ≤ ∑ i, c i ^ 2 := by
      refine abs_le_of_sq_le_sq (e2.trans ?_) h6
      nlinarith [sq_nonneg (∑ i, c i ^ 2)]
    linarith [(abs_le.1 h7).1]
  -- both vectors as images of a small vector and a common independent one
  set f : (m → ℝ) × (Fin n → ℝ) → τ → ℝ := fun q t => dot (B t) q.1 + dot (R t) q.2 with hf
  have mf : Measurable f := Measurable.of_eval fun t => ((measurable_dot _).comp measurable_fst).add ((measurable_dot _).comp measurable_snd)
  have key : ∀ {κ₁ : Type} [Fintype κ₁] (w : m → κ₁ → ℝ) {κ₂ : Type _} [Fintype κ₂] (u' : τ → κ₂ → ℝ),
      (∀ s t, dot (u' s) (u' t) = dot (fun k => ∑ i, B s i * w i k) (fun k => ∑ i, B t i * w i k) + dot (R s) (R t)) →
      (gs κ₂).map (fun y t => dot (u' t) y) = (((gs κ₁).map fun y i => dot (w i) y).prod (gs (Fin n))).map f := by
    intro κ₁ _ w κ₂ _ u' hu'
    have mw : Measurable fun (y : κ₁ → ℝ) (i : m) => dot (w i) y := Measurable.of_eval fun t => measurable_dot _
    have h8 := map_dot_eq u' (fun t => Sum.elim (fun k => ∑ i, B t i * w i k) (R t)) fun s t => by
      rw [hu' s t]
      simp only [dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have h9 := Measure.map_prod_map (gs κ₁) (gs (Fin n)) mw measurable_id
    rw [Measure.map_id] at h9
    have ms : Measurable fun x : κ₁ ⊕ Fin n → ℝ => ((fun i => x (Sum.inl i)), fun j => x (Sum.inr j)) := by fun_prop
    rw [h8, h9, ← gs_sum, Measure.map_map (mw.prodMap measurable_id) ms, Measure.map_map mf ((mw.prodMap measurable_id).comp ms)]
    congr 1
    funext x t
    simp only [hf, Function.comp, Prod.map, id, dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have k1 := key V u fun s t => by
    rw [hD, hR, dot_comb]
    simp only [hV]
    have e3 : ∑ i, ∑ j, B s i * ((if i = j then (1 : ℝ) else 0) + Y i j) * B t j = dot (B s) (B t) + ∑ i, ∑ j, B s i * Y i j * B t j := by
      unfold dot
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [e3]; ring
  have e4 : (((gs m).map fun y i => dot (fun j => if j = i then (1 : ℝ) else 0) y)) = gs m := by
    simp only [dot_single]
    exact Measure.map_id
  have k2 : (gs ι₀).map (fun y t => dot (u₀ t) y) = ((gs m).prod (gs (Fin n))).map f := by
    have h8 := map_dot_eq u₀ (fun t => Sum.elim (B t) (R t)) fun s t => by
      have : dot (Sum.elim (B s) (R s)) (Sum.elim (B t) (R t)) = dot (B s) (B t) + dot (R s) (R t) := by
        simp only [dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [this, hR]; ring
    have ms : Measurable fun x : m ⊕ Fin n → ℝ => ((fun i => x (Sum.inl i)), fun j => x (Sum.inr j)) := by fun_prop
    rw [h8, ← gs_sum, Measure.map_map mf ms]
    congr 1
    funext x t
    simp only [hf, Function.comp, dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h10 := tvLe_gram V
  have h11 : gramErr V = N := by
    unfold gramErr
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hV]; ring
  rw [h11] at h10
  have mV : Measurable fun (y : Fin n' → ℝ) (i : m) => dot (V i) y := Measurable.of_eval fun t => measurable_dot _
  have i3 : IsProbabilityMeasure ((gs (Fin n')).map fun y i => dot (V i) y) :=
    (Measure.isProbabilityMeasure_map_iff mV.aemeasurable).2 inferInstance
  rw [k1, k2]
  exact (h10.prod_right (gs (Fin n))).map mf

/-- The two covariances differ by a finite sum of rank-one terms `a_j ⊗ a'_j` whose factors have
lengths at most `w_j`, `w'_j` relative to the second covariance. -/
theorem tvLe_rankOnes {J : Type*} [Fintype J] [DecidableEq J] (u : τ → ι → ℝ) (u₀ : τ → ι₀ → ℝ) (a a' : J → τ → ℝ) (w w' : J → ℝ)
    (hw : ∀ j, 0 < w j) (hw' : ∀ j, 0 < w' j)
    (ha : ∀ j (c : τ → ℝ), (∑ t, c t * a j t) ^ 2 ≤ w j ^ 2 * dot (fun i => ∑ t, c t * u₀ t i) (fun i => ∑ t, c t * u₀ t i))
    (ha' : ∀ j (c : τ → ℝ), (∑ t, c t * a' j t) ^ 2 ≤ w' j ^ 2 * dot (fun i => ∑ t, c t * u₀ t i) (fun i => ∑ t, c t * u₀ t i))
    (hD : ∀ s t, dot (u s) (u t) = dot (u₀ s) (u₀ t) + ∑ j, a j s * a' j t) :
    TVLe ((gs ι).map fun y t => dot (u t) y) ((gs ι₀).map fun y t => dot (u₀ t) y)
      (2 * ((Fintype.card J : ℝ) + 1) * ∑ j, w j * w' j) := by
  set N : ℝ := (Fintype.card J : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  set q : ℝ := √(2 * N) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hq2 : q ^ 2 = 2 * N := Real.sq_sqrt (by positivity)
  have hsym : ∀ s t, ∑ j, a j s * a' j t = ∑ j, a' j s * a j t := fun s t => by
    have h1 := hD s t
    have h2 := hD t s
    rw [dot_comm (u t), dot_comm (u₀ t)] at h2
    have h3 : ∑ j, a j s * a' j t = ∑ j, a j t * a' j s := by linarith
    rw [h3]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  set y : J → ℝ := fun j => N * (w j * w' j) with hy
  have hy0 : ∀ j, 0 ≤ y j := fun j => by have := hw j; have := hw' j; positivity
  let B : τ → J ⊕ J → ℝ := fun t => Sum.elim (fun j => a j t / (w j * q)) (fun j => a' j t / (w' j * q))
  let Y : J ⊕ J → J ⊕ J → ℝ := fun i k => Sum.elim
    (fun j => Sum.elim (fun _ => (0 : ℝ)) (fun j' => if j = j' then y j else 0) k)
    (fun j => Sum.elim (fun j' => if j' = j then y j' else 0) (fun _ => (0 : ℝ)) k) i
  have hYs : ∀ i k, Y i k = Y k i := by rintro (i | i) (k | k) <;> rfl
  have hscale : ∀ (v : τ → ℝ) (r : ℝ) (c : τ → ℝ), ∑ t, c t * (v t / r) = (∑ t, c t * v t) / r := fun v r c => by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun t _ => by ring
  have hone : ∀ (v : τ → ℝ) (r : ℝ) (c : τ → ℝ) (E : ℝ), 0 < r → (∑ t, c t * v t) ^ 2 ≤ r ^ 2 * E →
      (∑ t, c t * (v t / (r * q))) ^ 2 ≤ E / (2 * N) := fun v r c E hr h => by
    rw [hscale, div_pow, mul_pow, hq2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hB : ∀ c : τ → ℝ, ∑ i, (∑ t, c t * B t i) ^ 2 ≤ dot (fun i => ∑ t, c t * u₀ t i) (fun i => ∑ t, c t * u₀ t i) := fun c => by
    set E := dot (fun i => ∑ t, c t * u₀ t i) (fun i => ∑ t, c t * u₀ t i) with hE
    have hE0 : 0 ≤ E := dot_self_nonneg _
    rw [Fintype.sum_sum_type]
    have b1 : ∑ j : J, (∑ t, c t * B t (Sum.inl j)) ^ 2 ≤ ∑ _j : J, E / (2 * N) :=
      Finset.sum_le_sum fun j _ => hone (a j) (w j) c E (hw j) (ha j c)
    have b2 : ∑ j : J, (∑ t, c t * B t (Sum.inr j)) ^ 2 ≤ ∑ _j : J, E / (2 * N) :=
      Finset.sum_le_sum fun j _ => hone (a' j) (w' j) c E (hw' j) (ha' j c)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b1 b2
    have b3 : (Fintype.card J : ℝ) * (E / (2 * N)) ≤ E / 2 := by
      have h5 : (Fintype.card J : ℝ) = N - 1 := by rw [hN]; ring
      rw [h5, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hD' : ∀ s t, dot (u s) (u t) = dot (u₀ s) (u₀ t) + ∑ i, ∑ k, B s i * Y i k * B t k := fun s t => by
    rw [hD s t]
    congr 1
    have c1 : ∀ j : J, a j s / (w j * q) * y j * (a' j t / (w' j * q)) = a j s * a' j t / 2 := fun j => by
      have := (hw j).ne'; have := (hw' j).ne'
      have h6 : a j s / (w j * q) * y j * (a' j t / (w' j * q)) = N / q ^ 2 * (a j s * a' j t) := by
        simp only [hy]; field_simp
      rw [h6, hq2]; field_simp
    have c2 : ∀ j : J, a' j s / (w' j * q) * y j * (a j t / (w j * q)) = a' j s * a j t / 2 := fun j => by
      have := (hw j).ne'; have := (hw' j).ne'
      have h6 : a' j s / (w' j * q) * y j * (a j t / (w j * q)) = N / q ^ 2 * (a' j s * a j t) := by
        simp only [hy]; field_simp
      rw [h6, hq2]; field_simp
    have c3 : ∑ i, ∑ k, B s i * Y i k * B t k = ∑ j, a j s * a' j t / 2 + ∑ j, a' j s * a j t / 2 := by
      simp only [Fintype.sum_sum_type, B, Y, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
        mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, c1, c2]
    rw [c3, ← Finset.sum_div, ← Finset.sum_div, ← hsym s t]
    ring
  refine (tvLe_relCov u u₀ B Y hYs hB hD').mono ?_
  have e1 : ∑ i, ∑ k, Y i k ^ 2 = 2 * ∑ j, y j ^ 2 := by
    simp only [Fintype.sum_sum_type, Y, Sum.elim_inl, Sum.elim_inr, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_add, add_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have e2 : ∑ j, y j ^ 2 ≤ (∑ j, y j) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hy0 j
  have e3 : ∑ j, y j = N * ∑ j, w j * w' j := by rw [Finset.mul_sum]
  have e4 : 0 ≤ ∑ j, y j := Finset.sum_nonneg fun j _ => hy0 j
  rw [e1, show 2 * N * ∑ j, w j * w' j = 2 * ∑ j, y j by rw [e3]; ring]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith

end

end Secret
