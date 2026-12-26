import CVNet.Bagging.RandomCount
/-! # The average of the kept trees about its conditional mean

`keptMean A T g₀ s` is the average of `T` over the trees with `A = 1`, and `g₀` when there is none. With `p = E A` and `f = E[A T] / p`, its error is `keptPart + (g₀ - f) 1{no tree is kept}`
(`keptMean_sub`), where `keptPart` has mean zero and second moment at most `r² (2 - p) / (B p)` for outputs within `r` of a common centre (`keptPart_moments`). -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe w
variable {𝒲 : Type w} [MeasurableSpace 𝒲] {B : ℕ}

/-- Average of `T` over the trees with `A = 1`; `g₀` when there is no such tree. -/
noncomputable def keptMean (A T : 𝒲 → ℝ) (g₀ : ℝ) (s : Fin B → 𝒲) : ℝ :=
  if ∑ t, A (s t) = 0 then g₀ else (∑ t, A (s t) * T (s t)) / ∑ t, A (s t)

/-- The centred average of the kept trees; it is `0` when no tree is kept. -/
noncomputable def keptPart (A T : 𝒲 → ℝ) (f : ℝ) (s : Fin B → 𝒲) : ℝ := ∑ t, A (s t) * (T (s t) - f) * (∑ u, A (s u))⁻¹

omit [MeasurableSpace 𝒲] in
theorem keptPart_of_empty {A T : 𝒲 → ℝ} {f : ℝ} {s : Fin B → 𝒲} (h : ∑ t, A (s t) = 0) : keptPart A T f s = 0 := by simp [keptPart, h]

omit [MeasurableSpace 𝒲] in
/-- Exact decomposition of the error into a centred part and the event that no tree is kept. -/
theorem keptMean_sub (A T : 𝒲 → ℝ) (g₀ f : ℝ) (s : Fin B → 𝒲) :
    keptMean A T g₀ s - f = keptPart A T f s + (g₀ - f) * (if ∑ t, A (s t) = 0 then 1 else 0) := by
  unfold keptMean keptPart
  rw [← Finset.sum_mul]
  by_cases h : ∑ t, A (s t) = 0
  · simp [h]
  · have e : ∑ t, A (s t) * (T (s t) - f) = ∑ t, A (s t) * T (s t) - f * ∑ t, A (s t) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [ite_eq_right h, ite_eq_right h, e]
    field_simp
    ring

variable (ν : Measure 𝒲) [IsProbabilityMeasure ν] {A T : 𝒲 → ℝ} (hAm : Measurable A) (hA : ∀ w, A w = 0 ∨ A w = 1) (hT : Measurable T)
  {c r : ℝ} (hr : ∀ w, |T w - c| ≤ r)

include hT hr in
theorem bm_of_near : BM T := ⟨hT, r + |c|, fun w => by
  calc |T w| = |(T w - c) + c| := by ring_nf
    _ ≤ |T w - c| + |c| := abs_add_le _ _
    _ ≤ r + |c| := by linarith [hr w]⟩

include hAm hA hT hr

/-- The conditional mean stays within `r` of the centre. -/
theorem abs_condMean_sub_le (hp : 0 < ∫ w, A w ∂ν) : |(∫ w, A w * T w ∂ν) / (∫ w, A w ∂ν) - c| ≤ r := by
  have bA := bm_keep hAm hA
  have bT := bm_of_near hT hr
  have e : (∫ w, A w * T w ∂ν) / (∫ w, A w ∂ν) - c = (∫ w, A w * (T w - c) ∂ν) / ∫ w, A w ∂ν := by
    have e1 : ∫ w, A w * (T w - c) ∂ν = ∫ w, A w * T w ∂ν - c * ∫ w, A w ∂ν := by
      have e2 : ∀ w, A w * (T w - c) = A w * T w - c * A w := fun w => by ring
      simp only [e2]
      rw [integral_sub (bA.mul bT).integrable (bA.const_mul c).integrable, integral_const_mul]
    rw [e1, sub_div, mul_div_cancel_right₀ _ hp.ne']
  rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have h1 := norm_integral_le_of_norm_le (μ := ν) (f := fun w => A w * (T w - c)) (g := fun w => r * A w) (bA.const_mul r).integrable
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      rcases hA w with h | h
      · simp [h]
      · simpa [h] using hr w)
  rw [integral_const_mul, Real.norm_eq_abs] at h1
  exact h1

theorem bm_keptPart (f : ℝ) : BM fun s : Fin B → 𝒲 => keptPart A T f s :=
  BM.sum _ fun t _ => (((bm_keep hAm hA).mul ((bm_of_near hT hr).sub (BM.const f))).comp (φ := fun s : Fin B → 𝒲 => s t) (measurable_pi_apply t)).mul (bm_inv_count hAm hA)

/-- **Mean and mean square of the centred average of the kept trees.** With `p = E A > 0` and `f = E[A T] / p`: the mean is `0` and the second moment is at most `r² (2 - p)/(B p)`. -/
theorem keptPart_moments (hB : 0 < (B : ℝ) * ∫ w, A w ∂ν) :
    ∫ s : Fin B → 𝒲, keptPart A T ((∫ w, A w * T w ∂ν) / ∫ w, A w ∂ν) s ∂(Measure.pi fun _ : Fin B => ν) = 0 ∧
    ∫ s : Fin B → 𝒲, keptPart A T ((∫ w, A w * T w ∂ν) / ∫ w, A w ∂ν) s ^ 2 ∂(Measure.pi fun _ : Fin B => ν) ≤ r ^ 2 * ((2 - ∫ w, A w ∂ν) / (B * ∫ w, A w ∂ν)) := by
  have hp : 0 < ∫ w, A w ∂ν := pos_of_mul_pos_right hB (Nat.cast_nonneg B)
  have hN := integral_inv_count_le ν hAm hA hB
  set p := ∫ w, A w ∂ν with hpdef
  set f := (∫ w, A w * T w ∂ν) / p with hf
  set Q := Measure.pi fun _ : Fin B => ν with hQ
  have bA := bm_keep hAm hA
  have bT := bm_of_near hT hr
  have bU : BM fun w => A w * (T w - f) := bA.mul (bT.sub (BM.const f))
  have hU0 : ∫ w, A w * (T w - f) ∂ν = 0 := by
    have e : ∀ w, A w * (T w - f) = A w * T w - f * A w := fun w => by ring
    simp only [e]
    rw [integral_sub (bA.mul bT).integrable (bA.const_mul f).integrable, integral_const_mul, ← hpdef, hf, div_mul_cancel₀ _ hp.ne', sub_self]
  -- the conditional variance of the output is at most `r²`
  have hU2 : ∫ w, (A w * (T w - f)) ^ 2 ∂ν ≤ r ^ 2 * p := by
    have h1 : ∫ w, ((A w * (T w - f)) ^ 2 + 2 * (f - c) * (A w * (T w - f))) ∂ν ≤ ∫ w, r ^ 2 * A w ∂ν :=
      integral_mono ((bU.pow 2).add (bU.const_mul _)).integrable (bA.const_mul _).integrable fun w => by
        show (A w * (T w - f)) ^ 2 + 2 * (f - c) * (A w * (T w - f)) ≤ r ^ 2 * A w
        have h2 : (T w - c) ^ 2 ≤ r ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hr w) 2
        rcases hA w with h | h
        · simp [h]
        · rw [h]
          nlinarith [sq_nonneg (f - c)]
    rwa [integral_add (bU.pow 2).integrable (bU.const_mul _).integrable, integral_const_mul, hU0, mul_zero, add_zero, integral_const_mul] at h1
  have bev : ∀ t : Fin B, BM fun s : Fin B → 𝒲 => A (s t) * (T (s t) - f) := fun t => bU.comp (φ := fun s : Fin B → 𝒲 => s t) (measurable_pi_apply t)
  have bAt : ∀ t : Fin B, BM fun s : Fin B → 𝒲 => A (s t) := fun t => bA.comp (φ := fun s : Fin B → 𝒲 => s t) (measurable_pi_apply t)
  have bN := bm_inv_count (B := B) hAm hA
  -- the count as one plus the other trees
  let H : Fin B → (Fin B → 𝒲) → ℝ := fun t s => (1 + ∑ u ∈ univ.erase t, A (s u))⁻¹
  have hAH : ∀ t s, A (s t) * (∑ u, A (s u))⁻¹ = A (s t) * H t s := fun t s => by
    rcases hA (s t) with h | h
    · simp [h]
    · show _ = _ * (1 + ∑ u ∈ univ.erase t, A (s u))⁻¹
      rw [← Finset.add_sum_erase univ (fun u => A (s u)) (mem_univ t), h]
  have hH : ∀ t s, A (s t) * (T (s t) - f) * (∑ u, A (s u))⁻¹ = A (s t) * (T (s t) - f) * H t s := fun t s => by
    rw [mul_right_comm, hAH, mul_right_comm]
  have bH : ∀ t, BM (H t) := fun t => by
    refine ⟨(measurable_const.add (Finset.measurable_fun_sum _ fun u _ => hAm.comp (measurable_pi_apply u))).inv, 1, fun s => ?_⟩
    obtain ⟨m, hm⟩ := exists_count hA (univ.erase t) s
    show |(1 + ∑ u ∈ univ.erase t, A (s u))⁻¹| ≤ 1
    rw [hm, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  have uH : ∀ t s w, H t (Function.update s t w) = H t s := fun t s w => by
    show (1 + ∑ u ∈ univ.erase t, A (Function.update s t w u))⁻¹ = (1 + ∑ u ∈ univ.erase t, A (s u))⁻¹
    congr 2
    exact Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  have bG : ∀ t : Fin B, BM fun s : Fin B → 𝒲 => A (s t) * (T (s t) - f) * (∑ u, A (s u))⁻¹ := fun t => (bev t).mul bN
  constructor
  · -- the mean
    unfold keptPart
    rw [integral_finsetSum _ fun t _ => (bG t).integrable]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [hH t]
    exact integral_mul_others ν t bU hU0 (bH t) (uH t)
  · -- the mean square
    unfold keptPart
    rw [integral_sq_sum_orth univ fun t _ => bG t]
    · have h3 : ∀ t : Fin B, ∫ s : Fin B → 𝒲, (A (s t) * (T (s t) - f) * (∑ u, A (s u))⁻¹) ^ 2 ∂Q
          ≤ r ^ 2 * ∫ s : Fin B → 𝒲, A (s t) * ((∑ u, A (s u))⁻¹) ^ 2 ∂Q := fun t => by
        have hsq : ∀ s : Fin B → 𝒲, A (s t) * ((∑ u, A (s u))⁻¹) ^ 2 = A (s t) * H t s ^ 2 := fun s => by
          rw [pow_two, ← mul_assoc, hAH, mul_assoc, mul_comm (H t s), ← mul_assoc, hAH, mul_assoc, ← pow_two]
        set V := ∫ w, (A w * (T w - f)) ^ 2 ∂ν with hV
        have b4 : BM fun w => (A w * (T w - f)) ^ 2 - V / p * A w := (bU.pow 2).sub (bA.const_mul _)
        have h4 : ∫ w, ((A w * (T w - f)) ^ 2 - V / p * A w) ∂ν = 0 := by
          rw [integral_sub (bU.pow 2).integrable (bA.const_mul _).integrable, integral_const_mul, ← hpdef, ← hV, div_mul_cancel₀ _ hp.ne', sub_self]
        have h5 := integral_mul_others ν t b4 h4 ((bH t).pow 2) fun s w => by rw [uH t s w]
        have e5 : ∀ s : Fin B → 𝒲, ((A (s t) * (T (s t) - f)) ^ 2 - V / p * A (s t)) * H t s ^ 2
            = (A (s t) * (T (s t) - f) * (∑ u, A (s u))⁻¹) ^ 2 - V / p * (A (s t) * ((∑ u, A (s u))⁻¹) ^ 2) := fun s => by
          rw [hH t s, hsq s]; ring
        simp only [e5] at h5
        rw [integral_sub ((bG t).pow 2).integrable (((bAt t).mul (bN.pow 2)).const_mul _).integrable, integral_const_mul, sub_eq_zero] at h5
        rw [h5]
        refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).2 hU2) (integral_nonneg fun s => ?_)
        show 0 ≤ A (s t) * ((∑ u, A (s u))⁻¹) ^ 2
        rcases hA (s t) with h | h <;> rw [h] <;> positivity
      refine (Finset.sum_le_sum fun t _ => h3 t).trans ?_
      rw [← Finset.mul_sum, ← integral_finsetSum _ fun t _ => ((bAt t).mul (bN.pow 2)).integrable]
      have h5 : ∀ s : Fin B → 𝒲, ∑ t, A (s t) * ((∑ u, A (s u))⁻¹) ^ 2 = (∑ u, A (s u))⁻¹ := fun s => by
        rw [← Finset.sum_mul]
        by_cases h : ∑ u, A (s u) = 0
        · simp [h]
        · field_simp
      simp only [h5]
      exact mul_le_mul_of_nonneg_left hN (sq_nonneg r)
    · intro t _ u _ htu
      have e2 : ∀ s : Fin B → 𝒲, A (s t) * (T (s t) - f) * (∑ v, A (s v))⁻¹ * (A (s u) * (T (s u) - f) * (∑ v, A (s v))⁻¹)
          = A (s t) * (T (s t) - f) * (A (s u) * (T (s u) - f) * H t s ^ 2) := fun s => by
        calc _ = (A (s t) * (T (s t) - f) * (∑ v, A (s v))⁻¹) * (∑ v, A (s v))⁻¹ * (A (s u) * (T (s u) - f)) := by ring
          _ = (A (s t) * (T (s t) - f) * (∑ v, A (s v))⁻¹) * H t s * (A (s u) * (T (s u) - f)) := by
            rw [hH t s, mul_right_comm (A (s t) * (T (s t) - f)) (H t s), hH t s]
          _ = _ := by rw [hH t s]; ring
      simp only [e2]
      refine integral_mul_others ν t bU hU0 ((bev u).mul ((bH t).pow 2)) fun s w => ?_
      show A (Function.update s t w u) * (T (Function.update s t w u) - f) * H t (Function.update s t w) ^ 2 = A (s u) * (T (s u) - f) * H t s ^ 2
      rw [uH t s w, Function.update_of_ne (Ne.symm htu)]

end CVNet
