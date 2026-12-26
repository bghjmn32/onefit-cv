import Reciprocity.Attained
/-! # A learner for every vector of order shares -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

section Learner
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {P : Measure Z} [IsProbabilityMeasure P] {ν : Measure 𝒰}
  [IsProbabilityMeasure ν] {ψ : Z → ℝ} {v : ℝ} {K b : ℕ}

/-- For every vector of order shares there is a sign learner with exactly these shares. -/
theorem exists_sign_learner (mψ : Measurable ψ) (bψ : ∀ z, |ψ z| ≤ 1) (h0 : ∫ z, ψ z ∂P = 0) (hv : ∫ z, ψ z ^ 2 ∂P = v) (v0 : 0 < v)
    (hK : 2 ≤ K) (hb : 1 ≤ b) {p : ℕ → ℝ} (p0 : ∀ r, 0 ≤ p r) (p1 : ∑ r ∈ range ((K - 1) * b + 1), p r = 1) :
    ∃ T : 𝒰 → Multiset Z → Z → ℝ, (∀ u S z, T u S z ∈ Set.Icc (0 : ℝ) 1) ∧ SqAt T P ν ((K - 1) * b) ∧
      0 < ov T P ν ((K - 1) * b) ((K - 1) * b) ∧
      (∀ c ≤ (K - 1) * b, ov T P ν ((K - 1) * b) c = (∑ r ∈ range ((K - 1) * b + 1), p r * ((c.choose r : ℝ) / ((K - 1) * b).choose r))
        * ov T P ν ((K - 1) * b) ((K - 1) * b)) ∧
      ((K - 1) * b : ℕ) * recip T P ν ((K - 1) * b) ((K - 2) * b)
        = (∑ r ∈ range ((K - 1) * b + 1), p r * ordWt ((K - 1) * b) ((K - 2) * b) r) * ov T P ν ((K - 1) * b) ((K - 1) * b) := by
  have hmL : (K - 2) * b + b = (K - 1) * b := PriceOfTable.m0_add hK b
  -- two rows in different folds
  let p₁ : Fin K × Fin b := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p₂ : Fin K × Fin b := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have hne : p₂.1 ≠ p₁.1 := fun h => by have := congrArg Fin.val h; simp [p₁, p₂] at this
  have hA := card_outFold (b := b) p₁.1
  have hA' := card_outFold (b := b) p₂.1
  have hi := notMem_own p₁
  have hj := notMem_own p₂
  have hij := mem_outFold.2 hne
  have hji := mem_outFold.2 hne.symm
  have hAA := card_out_inter (b := b) hne.symm
  obtain ⟨L, hL⟩ : ∃ L, L = (K - 1) * b := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (K - 2) * b := ⟨_, rfl⟩
  rw [← hL] at hA hA' p1 hmL ⊢
  rw [← hm] at hAA hmL ⊢
  have cp : ∀ r ∈ range (L + 1), (0 : ℝ) < L.choose r := fun r hr => by
    exact_mod_cast Nat.choose_pos (by have := Finset.mem_range.1 hr; omega)
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ r ∈ range (L + 1), √(p r / (L.choose r * v ^ r)) * L.choose r := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun r _ => mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / (2 * (M + 1)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  let β : ℕ → ℝ := fun r => ε * √(p r / (L.choose r * v ^ r))
  have hβ : ∑ r ∈ range (L + 1), |β r| * L.choose r ≤ 1 / 2 := by
    have e : ∀ r, |β r| * L.choose r = ε * (√(p r / (L.choose r * v ^ r)) * L.choose r) := fun r => by
      show |ε * √_| * _ = _
      rw [abs_of_nonneg (mul_nonneg ε0.le (Real.sqrt_nonneg _))]; ring
    simp only [e]
    rw [← Finset.mul_sum, ← hM, hε, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hβ2 : ∀ r ∈ range (L + 1), β r ^ 2 * v ^ r = ε ^ 2 * (p r / L.choose r) := fun r hr => by
    have h1 := cp r hr
    have h2 : 0 < v ^ r := pow_pos v0 r
    show (ε * √_) ^ 2 * _ = _
    rw [mul_pow, Real.sq_sqrt (div_nonneg (p0 r) (mul_pos h1 h2).le)]; field_simp
  have hs : SqAt (fun _ : 𝒰 => signRule ψ β L) P ν L := sqAt_sign mψ bψ hβ
  have eo : ∀ c ≤ L, ov (fun _ : 𝒰 => signRule ψ β L) P ν L c
      = v * ε ^ 2 * ∑ r ∈ range (L + 1), p r * ((c.choose r : ℝ) / L.choose r) := fun c hc => by
    rw [ov_sign mψ bψ h0 hv hβ hc, mul_assoc, Finset.mul_sum (range (L + 1)) _ (ε ^ 2)]
    congr 1
    exact Finset.sum_congr rfl fun r hr => by rw [hβ2 r hr]; ring
  have eL : ov (fun _ : 𝒰 => signRule ψ β L) P ν L L = v * ε ^ 2 := by
    rw [eo L le_rfl, Finset.sum_congr rfl fun r hr => by rw [div_self (cp r hr).ne', mul_one], p1, mul_one]
  refine ⟨fun _ => signRule ψ β L, fun _ => signRule_mem bψ hβ, hs, by rw [eL]; positivity, fun c hc => by rw [eo c hc, eL]; ring, ?_⟩
  rw [recip_sign mψ bψ h0 hv hβ hA hA' hi hj hij hji hAA, eL, Finset.sum_range_succ' _ L]
  have w0 : ordWt L m 0 = 0 := by unfold ordWt; simp
  rw [w0, mul_zero, add_zero, Finset.mul_sum, Finset.sum_mul]
  have hsub : range (m + 1) ⊆ range L := Finset.range_subset_range.2 (by omega)
  rw [← Finset.sum_subset hsub fun r hr hr' => ?_]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : r + 1 ∈ range (L + 1) := Finset.mem_range.2 (by have := Finset.mem_range.1 (hsub hr); omega)
    have h1 := cp (r + 1) hr1
    have h3 : ((m + 1).choose (r + 1) : ℝ) - m.choose (r + 1) = m.choose r := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    rw [← ordWt_eq (by omega) (show r + 1 ≤ L by have := Finset.mem_range.1 hr1; omega), h3,
      show v ^ (r + 2) = v ^ (r + 1) * v by ring, ← mul_assoc (β (r + 1) ^ 2), hβ2 _ hr1]
    field_simp
  · rw [← ordWt_eq (by omega) (show r + 1 ≤ L by have := Finset.mem_range.1 hr; omega), Nat.choose_succ_succ,
      Nat.choose_eq_zero_of_lt (show m < r by have := Finset.mem_range.not.1 hr'; omega)]
    simp

end Learner

end Reciprocity
