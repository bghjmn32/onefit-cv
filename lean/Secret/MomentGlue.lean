import Secret.MomentIds
/-! # The moment block for the linear margin loss from its three pieces: the derivation -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_self_nonneg measurable_dot₂)
open scoped ENNReal NNReal

namespace Secret
variable {K b d : ℕ}

/-- Markov's inequality with real thresholds. -/
theorem markov_ofReal {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] {f : A → ℝ≥0∞} (hf : Measurable f)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (h : ∫⁻ a, f a ∂μ ≤ ENNReal.ofReal r) : μ.real {a | ¬ f a ≤ ENNReal.ofReal s} ≤ r / s := by
  have h1 := mul_meas_ge_le_lintegral (μ := μ) hf (ENNReal.ofReal s)
  have h2 : ENNReal.ofReal s * μ {a | ¬ f a ≤ ENNReal.ofReal s} ≤ ENNReal.ofReal r :=
    (mul_le_mul_right (measure_mono fun a ha => (not_le.1 ha).le) _).trans (h1.trans h)
  rw [show μ {a | ¬ f a ≤ ENNReal.ofReal s} = ENNReal.ofReal (μ.real {a | ¬ f a ≤ ENNReal.ofReal s}) from
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm, ← ENNReal.ofReal_mul hs.le, ENNReal.ofReal_le_ofReal_iff hr] at h2
  rw [le_div_iff₀ hs]; linarith

/-- **The moment block for the linear margin loss from its three pieces.** -/
theorem momentBlock_of (hS : SizeBlock) (hD : DiagBlock) (hX : CrossBlock) : MomentBlock fun _ x => x := by
  intro K hK ρ hρ
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have r1 : 0 < ρ ^ 2 / (2 * K) := by positivity
  have r2 : 0 < ρ ^ 2 / (2 * (K : ℝ) ^ 4) := by positivity
  refine (((hS K hK _ r1).and (hX K hK _ r2)).and (Ev.of_forall (P := fun _ κ b => 1 ≤ κ ∧ 2 ≤ b) fun _ _ _ _ _ h1 h2 => ⟨h1, h2⟩)).mono ?_
  rintro e0 κ b ⟨⟨h1, h2⟩, hκ, hb⟩ hard
  have hb1 : 1 ≤ b := by omega
  have hd1 : 1 ≤ dim K b κ := Nat.mul_pos hκ (Nat.mul_pos (by omega) hb1)
  have hn : 0 < (K : ℝ) * b := mul_pos hK0 (by exact_mod_cast hb1)
  set μ0 : Measure (Pt K b → Raw (dim K b κ)) := sampleLaw K b (pop 0) with hμ0
  have i0 : IsProbabilityMeasure μ0 := by rw [hμ0]; unfold sampleLaw; infer_instance
  set c0 : ℝ := cLim hard K / (K * (K - 1)) with hc0
  set f : Fin K → Secrets K (dim K b κ) → ℝ≥0∞ := fun k h => ∫⁻ ξ, ENNReal.ofReal |dot (wh0 hard e0 κ h ξ k) (wh0 hard e0 κ h ξ k) - 1| ∂μ0 with hf
  set g : Fin K × Fin K → Secrets K (dim K b κ) → ℝ≥0∞ := fun p h =>
    if p.1 = p.2 then 0 else ENNReal.ofReal |(∫ ξ, Yk hard e0 κ h ξ p.1 * Yk hard e0 κ h ξ p.2 ∂μ0) - c0| with hg
  have mf1 : ∀ k, Measurable fun q : Secrets K (dim K b κ) × (Pt K b → Raw (dim K b κ)) =>
      ENNReal.ofReal |dot (wh0 hard e0 κ q.1 q.2 k) (wh0 hard e0 κ q.1 q.2 k) - 1| := fun k =>
    ((measurable_len hard e0 κ k).sub_const 1).abs.ennreal_ofReal
  have mf : ∀ k, Measurable (f k) := fun k => (mf1 k).lintegral_prod_right'
  have mg : ∀ p, Measurable (g p) := fun p => by
    simp only [hg]
    split_ifs
    · exact measurable_const
    · have h3 : StronglyMeasurable fun q : Secrets K (dim K b κ) × (Pt K b → Raw (dim K b κ)) => Yk hard e0 κ q.1 q.2 p.1 * Yk hard e0 κ q.1 q.2 p.2 :=
        ((measurable_Yk hard e0 κ p.1).mul (measurable_Yk hard e0 κ p.2)).stronglyMeasurable
      exact ((h3.integral_prod_right' (ν := μ0)).measurable.sub_const c0).abs.ennreal_ofReal
  have P1 : ∀ k, (prior K (dim K b κ)).real {h | ¬ f k h ≤ ENNReal.ofReal ρ} ≤ ρ ^ 2 / (2 * K) / ρ := fun k => by
    refine markov_ofReal _ (mf k) r1.le hρ (le_trans (le_of_eq ?_) (h1 hard k))
    exact (lintegral_prod _ (mf1 k).aemeasurable).symm
  have P2 : ∀ p, (prior K (dim K b κ)).real {h | ¬ g p h ≤ ENNReal.ofReal (ρ / (K : ℝ) ^ 2)} ≤ ρ ^ 2 / (2 * (K : ℝ) ^ 4) / (ρ / (K : ℝ) ^ 2) := fun p => by
    refine markov_ofReal _ (mg p) r2.le (by positivity) ?_
    by_cases hp : p.1 = p.2
    · simp only [hg, ite_eq_left hp, lintegral_zero]; exact zero_le
    · simp only [hg, ite_eq_right hp]; exact h2 hard p.1 p.2 hp
  have hsub : {h : Secrets K (dim K b κ) | ¬ (|DnW (K := K) (b := b) (fun x => x) (meanOf h.2) (wvec hard e0 κ h) - 1| ≤ ρ ∧
      |CnW (K := K) (b := b) (fun x => x) (meanOf h.2) (wvec hard e0 κ h) - cLim hard K| ≤ ρ)}
      ⊆ (⋃ k, {h | ¬ f k h ≤ ENNReal.ofReal ρ}) ∪ ⋃ p, {h | ¬ g p h ≤ ENNReal.ofReal (ρ / (K : ℝ) ^ 2)} := by
    intro h hh
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hcon
    obtain ⟨c1, c2⟩ := hcon
    have hdg := fun k => hD K b (dim K b κ) hK hb1 hd1 hard e0 κ h k
    refine hh ⟨?_, ?_⟩
    · rw [DnW_eq]
      have h4 : ∀ k, |(∫ ξ, dot (wh0 hard e0 κ h ξ k) (wh0 hard e0 κ h ξ k) ∂μ0) - 1| ≤ ρ := fun k => by
        have h5 : (∫ ξ, dot (wh0 hard e0 κ h ξ k) (wh0 hard e0 κ h ξ k) ∂μ0) - 1 = ∫ ξ, (dot (wh0 hard e0 κ h ξ k) (wh0 hard e0 κ h ξ k) - 1) ∂μ0 := by
          rw [integral_sub (hdg k).2.1 (integrable_const _), integral_const, probReal_univ, one_smul]
        have h6 : Integrable (fun ξ => |dot (wh0 hard e0 κ h ξ k) (wh0 hard e0 κ h ξ k) - 1|) μ0 := ((hdg k).2.1.sub (integrable_const _)).abs
        have h7 := c1 k
        simp only [hf] at h7
        rw [← ofReal_integral_eq_lintegral_ofReal h6 (ae_of_all _ fun ξ => abs_nonneg _), ENNReal.ofReal_le_ofReal_iff hρ.le] at h7
        rw [h5]
        exact (abs_integral_le_integral_abs).trans h7
      have h8 : (∑ k, ∫ ξ, dot (wh0 hard e0 κ h ξ k) (wh0 hard e0 κ h ξ k) ∂μ0) / K - 1
          = (∑ k, ((∫ ξ, dot (wh0 hard e0 κ h ξ k) (wh0 hard e0 κ h ξ k) ∂μ0) - 1)) / K := by
          rw [Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          rw [sub_div, div_self hK0.ne']
      rw [h8, abs_div, abs_of_pos hK0, div_le_iff₀ hK0]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h4 k).trans (le_of_eq ?_))
      simp [mul_comm]
    · rw [CnW_eq hn (fun k => (hdg k).1) fun k => (hdg k).2.2]
      have h4 : ∀ k, ∀ l ∈ Finset.univ.erase k, |(∫ ξ, Yk hard e0 κ h ξ k * Yk hard e0 κ h ξ l ∂μ0) - c0| ≤ ρ / (K : ℝ) ^ 2 := fun k l hl => by
        have h5 := c2 (k, l)
        simp only [hg, ite_eq_right (Finset.ne_of_mem_erase hl).symm] at h5
        rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
      have hcard : ∀ k : Fin K, (((Finset.univ.erase k).card : ℕ) : ℝ) = K - 1 := fun k => by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
      have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
      have h6 : cLim hard K = ∑ k : Fin K, ∑ _l ∈ Finset.univ.erase k, c0 := by
        simp only [Finset.sum_const, nsmul_eq_mul, hcard, Finset.card_univ, Fintype.card_fin]
        rw [hc0]; field_simp
      rw [h6, ← Finset.sum_sub_distrib]
      simp only [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, |(∫ ξ, Yk hard e0 κ h ξ k * Yk hard e0 κ h ξ l ∂μ0) - c0| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ k : Fin K, ∑ _l ∈ Finset.univ.erase k, ρ / (K : ℝ) ^ 2 := Finset.sum_le_sum fun k _ => Finset.sum_le_sum (h4 k)
        _ = K * ((K - 1) * (ρ / (K : ℝ) ^ 2)) := by simp only [Finset.sum_const, nsmul_eq_mul, hcard, Finset.card_univ, Fintype.card_fin]
        _ ≤ ρ := by
            rw [show (K : ℝ) * ((K - 1) * (ρ / (K : ℝ) ^ 2)) = ρ * ((K - 1) / K) by field_simp]
            exact mul_le_of_le_one_right hρ.le ((div_le_one hK0).2 (by linarith))
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have u1 : (prior K (dim K b κ)).real (⋃ k, {h | ¬ f k h ≤ ENNReal.ofReal ρ}) ≤ ρ / 2 := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun k _ => P1 k).trans (le_of_eq ?_))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have u2 : (prior K (dim K b κ)).real (⋃ p, {h | ¬ g p h ≤ ENNReal.ofReal (ρ / (K : ℝ) ^ 2)}) ≤ ρ / 2 := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun p _ => P2 p).trans (le_of_eq ?_))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    field_simp
  linarith

end Secret
