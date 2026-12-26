import NoSignal.OlsFinal

/-! Least squares without intercept, `p² / n → 0`: the limit `1 + 2/π`. -/

namespace NoSignal
open MeasureTheory ProbabilityTheory Finset Filter Topology NetPrice PolyPrice PriceOfTable

variable {K : ℕ}

lemma tendsto_olsErr (hK : 2 ≤ K) {b p : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    (hp : Tendsto p atTop atTop) (hpn : Tendsto (fun t => (p t : ℝ) ^ 2 / (b t : ℝ)) atTop (𝓝 0))
    {τ : ℝ} :
    Tendsto (fun t => olsErr K (b t) (p t) (trn K (b t) ^ (-(1 / 8) : ℝ)) τ) atTop
      (𝓝 (8 * (τ * √(2 * Real.pi) / 2))) := by
  have hL := tendsto_trn hK hb
  have hLinv : Tendsto (fun t => 1 / trn K (b t)) atTop (𝓝 0) := by
    simp_rw [one_div]; exact tendsto_inv_atTop_zero.comp hL
  have hpinv : Tendsto (fun t => 1 / (p t : ℝ)) atTop (𝓝 0) := by
    simp_rw [one_div]; exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp)
  have hq : Tendsto (fun t => smq K (b t) (p t)) atTop (𝓝 0) := by
    unfold smq
    simpa using (hLinv.add hpinv).const_mul cst
  have h1 : Tendsto (fun t => 16 * cst / (trn K (b t) * (trn K (b t) ^ (-(1 / 8) : ℝ)) ^ 4))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun t => 16 * cst * trn K (b t) ^ (-(1 / 2) : ℝ)) atTop (𝓝 (16 * cst * 0)) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 2)).comp hL).const_mul _
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with t ht
    have e : trn K (b t) * (trn K (b t) ^ (-(1 / 8) : ℝ)) ^ 4 = trn K (b t) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      nth_rw 1 [← Real.rpow_one (trn K (b t))]
      rw [← Real.rpow_add ht]
      norm_num
    rw [e, Real.rpow_neg ht.le]
    exact (div_eq_mul_inv _ _).symm
  have hη : Tendsto (fun t => trn K (b t) ^ (-(1 / 8) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 8)).comp hL
  have h3 : Tendsto (fun t => 8 * (τ * √(2 * Real.pi) / 2 +
      3 * (trn K (b t) ^ (-(1 / 8) : ℝ)) ^ 2 / τ ^ 4)) atTop (𝓝 (8 * (τ * √(2 * Real.pi) / 2))) := by
    have h := ((((hη.pow 2).const_mul 3).div_const (τ ^ 4)).const_add (τ * √(2 * Real.pi) / 2)).const_mul 8
    simpa using h
  have hpL : Tendsto (fun t => (p t : ℝ) ^ 2 / trn K (b t)) atTop (𝓝 0) := by
    have h := hpn.mul_const (1 / (((K - 1 : ℕ) : ℝ)))
    rw [zero_mul] at h
    refine h.congr fun t => ?_
    unfold trn
    rw [div_mul_div_comm, mul_one, mul_comm (b t : ℝ)]
  have h4 := (hpL.const_mul (16 * m4)).add ((hpL.const_mul 8).sqrt.const_mul (4 * (m4 + 1) / τ))
  simp only [mul_zero, add_zero, Real.sqrt_zero] at h4
  have h := (((hq.const_mul 16).add h1).add h3).add h4
  unfold olsErr
  simpa using h

/-- **No signal, least squares without intercept, independent standard normal features.**
`θ t X i v` is any solution of the normal equations for the training points of `i` with labels `v`
(the least squares fit; unique when the training Gram matrix is invertible) such that the score at
`i` does not use the labels of the own fold.  If `b, p → ∞` with `K` fixed and `p² / b → 0`, then,
given the features, `4 n Var(error rate) → 1 + 2/π` in probability. -/
theorem least_squares (hK : 2 ≤ K) (b p : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (hp : Tendsto p atTop atTop) (hpn : Tendsto (fun t => (p t : ℝ) ^ 2 / (b t : ℝ)) atTop (𝓝 0))
    {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)]
    (y : ∀ t, Fin K × Fin (b t) → Ω t → ℝ) (hy : ∀ t, FairSigns (P t) (y t))
    (θ : ∀ t, (Fin K × Fin (b t) → Fin (p t) → ℝ) → Fin K × Fin (b t) →
      (Fin K × Fin (b t) → ℝ) → Fin (p t) → ℝ)
    (hθ : ∀ t X i v l, ∑ j with j.1 ≠ i.1, (v j - dot (X j) (θ t X i v)) * X j l = 0)
    (hbl : ∀ t X, OwnBlind Prod.fst fun i v => dot (X i) (θ t X i v)) (e : ℝ) (he : 0 < e) :
    Tendsto (fun t => (gaussCoord (Fin K × Fin (b t)) (Fin (p t))).real
        {X | e ≤ |4 * (K * b t : ℝ) *
          variance (fun ω => errOf (fun i v => dot (X i) (θ t X i v)) (fun i => y t i ω)) (P t) -
            (1 + 2 / Real.pi)|}) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t =>
    ha.trans_le measureReal_nonneg, fun d hd => ?_⟩
  set C : ℝ := 2 * ((K:ℝ) + 1) with hC
  have hC0 : 0 < C := by positivity
  have hc : Tendsto (fun τ : ℝ => 2 * C / e * √(8 * (τ * √(2 * Real.pi) / 2))) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun τ : ℝ => 2 * C / e * √(8 * (τ * √(2 * Real.pi) / 2)) := by fun_prop
    have h2 := h.tendsto 0
    simp only [zero_mul, zero_div, mul_zero, Real.sqrt_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨τ, hτ1, hτ⟩ := ((hc.eventually_lt_const (show (0:ℝ) < d / 2 by positivity)).and
    self_mem_nhdsWithin).exists
  have hB := (tendsto_olsErr hK hb hp hpn (τ := τ)).sqrt.const_mul (2 * C / e)
  have h1 := (nearest_mean hK b p hb hp P y hy).2.1 (e / 2) (by positivity)
  filter_upwards [hb.eventually_ge_atTop 1, hp.eventually_ge_atTop 1,
    (tendsto_trn hK hb).eventually_ge_atTop 1, hB.eventually_lt_const hτ1,
    h1.eventually_lt_const (show (0:ℝ) < d / 2 by positivity)] with t hb1 hp1 hL1 h3 h4
  have hη : 0 < trn K (b t) ^ (-(1 / 8) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨M, mM, hM0, iM, hM⟩ := ols_major (K := K) (b := b t) (p := p t) hK hb1 hp1 hη hτ
  set μ := gaussCoord (Fin K × Fin (b t)) (Fin (p t)) with hμ
  have hne : Nonempty (Fin K × Fin (b t)) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hcard : (Fintype.card (Fin K × Fin (b t)) : ℝ) = K * b t := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  have hsub : {X | e ≤ |4 * (K * b t : ℝ) *
      variance (fun ω => errOf (fun i v => dot (X i) (θ t X i v)) (fun i => y t i ω)) (P t) -
        (1 + 2 / Real.pi)|} ⊆
      {X | e / 2 ≤ |4 * (K * b t : ℝ) *
        variance (fun ω => errRate (meanRule X) (fun i => y t i ω)) (P t) - (1 + 2 / Real.pi)|} ∪
      {X | e / 2 ≤ C * √(M X)} := by
    intro X hX
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hX hn
    have h := variance_sub_le Prod.fst (meanRule X) (meanRule_same X) (hbl t X) (hy t)
    rw [hcard, Fintype.card_fin] at h
    have h5 := Real.sqrt_le_sqrt (hM X (θ t X) (hθ t X))
    have h6 := h.trans (mul_le_mul_of_nonneg_left h5 hC0.le)
    set u := 4 * (K * b t : ℝ) * variance (fun ω => errOf (fun i v => dot (X i) (θ t X i v))
      (fun i => y t i ω)) (P t)
    set w := 4 * (K * b t : ℝ) * variance (fun ω => errRate (meanRule X) (fun i => y t i ω)) (P t)
    have h7 : |u - (1 + 2 / Real.pi)| ≤ |u - w| + |w - (1 + 2 / Real.pi)| := abs_sub_le _ _ _
    linarith [hn.1, hn.2]
  obtain ⟨s1, s2⟩ := integral_sqrt_le μ mM.int hM0
  have hmk : μ.real {X | e / 2 ≤ C * √(M X)} ≤
      2 * C / e * √(olsErr K (b t) (p t) (trn K (b t) ^ (-(1 / 8) : ℝ)) τ) := by
    have h5 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun X => C * √(M X))
      (ae_of_all _ fun X => mul_nonneg hC0.le (Real.sqrt_nonneg _)) (s1.const_mul C) (e / 2)
    rw [integral_const_mul] at h5
    have h6 := mul_le_mul_of_nonneg_left (s2.trans (Real.sqrt_le_sqrt iM)) hC0.le
    have h7 := h5.trans h6
    have h8 : 2 * C / e * √(olsErr K (b t) (p t) (trn K (b t) ^ (-(1 / 8) : ℝ)) τ) =
        C * √(olsErr K (b t) (p t) (trn K (b t) ^ (-(1 / 8) : ℝ)) τ) / (e / 2) := by
      field_simp
    rw [h8, le_div_iff₀ (by positivity), mul_comm]
    exact h7
  calc _ ≤ μ.real ({X | e / 2 ≤ |4 * (K * b t : ℝ) *
        variance (fun ω => errRate (meanRule X) (fun i => y t i ω)) (P t) - (1 + 2 / Real.pi)|} ∪
      {X | e / 2 ≤ C * √(M X)}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _
    _ < d / 2 + d / 2 := add_lt_add h4 (hmk.trans_lt h3)
    _ = d := by ring

end NoSignal
