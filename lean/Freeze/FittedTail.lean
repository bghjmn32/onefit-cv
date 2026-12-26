import Freeze.Fitted
/-! # The gap between two sets of fold models: a bound in probability -/

open MeasureTheory ProbabilityTheory Finset CVNet

namespace Freeze
universe u

namespace Fitted
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (D : Fitted Z K b) (P : Measure Z) [IsProbabilityMeasure P]

/-- If the difference between the losses of two models is at most `ϱ` at the held-out points, on an event of
probability at least `1 - δ₀` and for the folds whose model is inside its window, then the centred average of the
differences is at most `(2 K ϱ √(b log(e n)) + M) / √n`, outside an event of small probability. -/
theorem prob_stat_gt (hK : 2 ≤ K) (hb : 2 ≤ b) {M ϱ δ₀ ε₁ : ℝ} (hM : 0 ≤ M) (hϱ : 0 < ϱ)
    (hbd : ∀ x k ζ, |D.f x k ζ| ≤ M) {G : Set (Pt K b → Z)} (hG : MeasurableSet G) {N : Fin K → Set (Pt K b → Z)}
    (hN : ∀ k, MeasurableSet (N k)) (hNr : ∀ k x y, refill k x y ∈ N k ↔ x ∈ N k)
    (hPG : (sampleLaw K b P).real Gᶜ ≤ δ₀) (hPN : ∀ k, (sampleLaw K b P).real (N k)ᶜ ≤ ε₁)
    (hsmall : ∀ x ∈ G, ∀ k, x ∈ N k → ∀ i : Fin b, |D.f x k (x (k, i))| ≤ ϱ) :
    (sampleLaw K b P).real {x | (K * (2 * ϱ * √(b * Real.log (Real.exp 1 * ((K : ℝ) * b)))) + M) / √((K : ℝ) * b)
        < |D.stat P x|}
      ≤ δ₀ + K * (ε₁ + 2 * Real.exp (-(2 * Real.log (Real.exp 1 * ((K : ℝ) * b)))) + (K : ℝ) * b * δ₀) := by
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hb0 : (0 : ℝ) < b := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hL : 0 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) := Real.log_nonneg (by
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith [four_le_size hK hb])
  set L := Real.log (Real.exp 1 * ((K : ℝ) * b)) with hLd
  set t := 2 * ϱ * √(b * L) with ht
  have ht0 : 0 ≤ t := by positivity
  classical
  -- the truncated difference, switched off when the model of the fold is outside its window
  set H : Fin K → (Pt K b → Z) → Z → ℝ := fun k x ζ => (N k).indicator (fun _ => (1 : ℝ)) x * clip ϱ (D.f x k ζ) with hH
  set U : Fin K → (Pt K b → Z) → Z → ℝ := fun k x ζ =>
    (N k).indicator (fun _ => (1 : ℝ)) x * (if ϱ < |D.f x k ζ| then 1 else 0) with hU
  have ind : ∀ k x, (N k).indicator (fun _ => (1 : ℝ)) x = 0 ∨ (N k).indicator (fun _ => (1 : ℝ)) x = 1 := by
    intro k x
    by_cases h : x ∈ N k
    · exact Or.inr (Set.indicator_of_mem h _)
    · exact Or.inl (Set.indicator_of_notMem h _)
  have indr : ∀ k x y, (N k).indicator (fun _ => (1 : ℝ)) (refill k x y) = (N k).indicator (fun _ => (1 : ℝ)) x := by
    intro k x y
    by_cases h : x ∈ N k
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hNr k x y).mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h ((hNr k x y).mp h')]
  have mI : ∀ k, Measurable fun q : (Pt K b → Z) × Z => (N k).indicator (fun _ => (1 : ℝ)) q.1 := fun k =>
    (measurable_const.indicator (hN k)).comp measurable_fst
  have Hle : ∀ k x ζ, |H k x ζ| ≤ ϱ := by
    intro k x ζ
    simp only [hH]
    rcases ind k x with h | h <;> rw [h]
    · simpa using hϱ.le
    · rw [one_mul]; exact abs_clip_le hϱ.le _
  have bH : ∀ k, BM fun q : (Pt K b → Z) × Z => H k q.1 q.2 := fun k =>
    ⟨(mI k).mul ((measurable_clip ϱ).comp (D.meas k)), ϱ, fun q => Hle k q.1 q.2⟩
  have Ule : ∀ k x ζ, 0 ≤ U k x ζ ∧ U k x ζ ≤ 1 := by
    intro k x ζ
    simp only [hU]
    rcases ind k x with h | h <;> rw [h] <;> split_ifs <;> simp
  have bU : ∀ k, BM fun q : (Pt K b → Z) × Z => U k q.1 q.2 := fun k =>
    ⟨(mI k).mul (Measurable.ite (measurableSet_lt measurable_const (D.meas k).abs) measurable_const measurable_const), 1,
      fun q => by rw [abs_of_nonneg (Ule k q.1 q.2).1]; exact (Ule k q.1 q.2).2⟩
  -- the exceptional events
  set B3 : Fin K → Set (Pt K b → Z) := fun k =>
    {x | t ≤ |∑ v : Fin b, (H k x (x (k, v)) - ∫ ζ, H k x ζ ∂P)|} with hB3
  set B4 : Fin K → Set (Pt K b → Z) := fun k => {x | 1 / ((K : ℝ) * b) ≤ foldProb P Gᶜ k x} with hB4
  have p3 : ∀ k, (sampleLaw K b P).real (B3 k) ≤ 2 * Real.exp (-(2 * L)) := by
    intro k
    refine (hoeffding_refill P k (bH k) (fun x y => ?_) hϱ.le (Hle k) ht0).trans (le_of_eq ?_)
    · funext ζ; simp only [hH, indr, D.refill_eq]
    · congr 2
      rw [ht, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
  have p4 : ∀ k, (sampleLaw K b P).real (B4 k) ≤ (K : ℝ) * b * δ₀ := by
    intro k
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw K b P)
      (ae_of_all _ fun x => foldProb_nonneg P Gᶜ k x) (bm_foldProb P hG.compl k).integrable (1 / ((K : ℝ) * b))
    rw [integral_foldProb P hG.compl k] at h1
    have h2 : 1 / ((K : ℝ) * b) * (sampleLaw K b P).real (B4 k) ≤ δ₀ := h1.trans hPG
    calc (sampleLaw K b P).real (B4 k) = (K : ℝ) * b * (1 / ((K : ℝ) * b) * (sampleLaw K b P).real (B4 k)) := by
          rw [← mul_assoc, mul_one_div_cancel hn.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hn.le
  have cover : {x | (K * t + M) / √((K : ℝ) * b) < |D.stat P x|} ⊆ Gᶜ ∪ ⋃ k ∈ (univ : Finset (Fin K)), ((N k)ᶜ ∪ B3 k ∪ B4 k) := by
    intro x hx
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hxG : x ∈ G := not_not.mp hnot.1
    have hrest : ∀ k, x ∈ N k ∧ x ∉ B3 k ∧ x ∉ B4 k := by
      intro k
      have h1 : x ∉ (N k)ᶜ ∪ B3 k ∪ B4 k := fun h => hnot.2 (Set.mem_biUnion (Finset.mem_univ k) h)
      simp only [Set.mem_union, not_or] at h1
      exact ⟨not_not.mp h1.1.1, h1.1.2, h1.2⟩
    refine absurd (D.abs_stat_le P hn x (t := t + M / K) fun k => ?_) (not_le.mpr ?_)
    · obtain ⟨hk, h3, h4⟩ := hrest k
      have h3' : |∑ v : Fin b, (H k x (x (k, v)) - ∫ ζ, H k x ζ ∂P)| ≤ t := (not_le.mp h3).le
      have h4' : foldProb P Gᶜ k x ≤ 1 / ((K : ℝ) * b) := (not_le.mp h4).le
      have i1 : (N k).indicator (fun _ => (1 : ℝ)) x = 1 := Set.indicator_of_mem hk _
      -- at the held-out points nothing is truncated
      have e1 : ∑ i : Fin b, D.f x k (x (k, i)) = ∑ v : Fin b, H k x (x (k, v)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hH]
        rw [i1, one_mul, clip_of_abs_le (hsmall x hxG k hk i)]
      -- the truncation error at a new point
      have bD : BM (D.f x k) := ⟨(D.meas k).comp (measurable_const.prodMk measurable_id), M, hbd x k⟩
      have bHx : BM (H k x) := (bH k).comp (measurable_const.prodMk measurable_id)
      have bUx : BM (U k x) := (bU k).comp (measurable_const.prodMk measurable_id)
      have h5 : |∫ ζ, H k x ζ ∂P - ∫ ζ, D.f x k ζ ∂P| ≤ M * ∫ ζ, U k x ζ ∂P := by
        rw [← integral_sub bHx.integrable bD.integrable, ← integral_const_mul]
        refine abs_integral_le_integral_abs.trans (integral_mono (bHx.sub bD).abs.integrable (bUx.const_mul M).integrable
          fun ζ => ?_)
        show |H k x ζ - D.f x k ζ| ≤ M * U k x ζ
        simp only [hH, hU, i1, one_mul]
        by_cases h6 : ϱ < |D.f x k ζ|
        · rw [ite_eq_left h6, mul_one]
          exact (abs_clip_sub_le hϱ.le _).trans (hbd x k ζ)
        · rw [ite_eq_right h6, clip_of_abs_le (not_lt.mp h6)]; simp
      have h6 := new_point_le P k (G := U k) (bU k) (fun y z => by funext ζ; simp only [hU, indr, D.refill_eq]) hG
        (T := 0) (T' := b) hb0.le
        (fun y hy => by
          refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
          simp only [hU]
          by_cases hyk : y ∈ N k
          · rw [ite_eq_right (not_lt.mpr (hsmall y hy k hyk i)), mul_zero]
          · rw [Set.indicator_of_notMem hyk, zero_mul])
        (fun y => by
          refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (Ule k y _).2).trans (le_of_eq ?_)
          rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring) x
      have h7 : (b : ℝ) * ∫ ζ, U k x ζ ∂P ≤ 1 / K := by
        refine h6.trans ?_
        rw [zero_add]
        refine (mul_le_mul_of_nonneg_left h4' hb0.le).trans (le_of_eq ?_)
        have hK0 : (K : ℝ) ≠ 0 := fun h => by simp [h] at hn
        field_simp
      have e2 : ∑ i : Fin b, D.f x k (x (k, i)) - b * ∫ ζ, D.f x k ζ ∂P
          = ∑ v : Fin b, (H k x (x (k, v)) - ∫ ζ, H k x ζ ∂P) + b * (∫ ζ, H k x ζ ∂P - ∫ ζ, D.f x k ζ ∂P) := by
        rw [e1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [e2]
      refine (abs_add_le _ _).trans (add_le_add h3' ?_)
      rw [abs_mul, abs_of_pos hb0]
      calc (b : ℝ) * |∫ ζ, H k x ζ ∂P - ∫ ζ, D.f x k ζ ∂P| ≤ b * (M * ∫ ζ, U k x ζ ∂P) := mul_le_mul_of_nonneg_left h5 hb0.le
        _ = M * (b * ∫ ζ, U k x ζ ∂P) := by ring
        _ ≤ M * (1 / K) := mul_le_mul_of_nonneg_left h7 hM
        _ = M / K := by ring
    · have hK0 : (K : ℝ) ≠ 0 := fun h => by simp [h] at hn
      have e3 : (K : ℝ) * (t + M / K) = K * t + M := by field_simp
      rw [e3]; exact hx
  refine (measureReal_mono cover).trans ((measureReal_union_le _ _).trans (add_le_add hPG ?_))
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (ε₁ + 2 * Real.exp (-(2 * L)) + (K : ℝ) * b * δ₀) fun k _ => ?_).trans (le_of_eq ?_)
  · exact (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans (add_le_add (hPN k) (p3 k))) (p4 k))
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Fitted

end Freeze
