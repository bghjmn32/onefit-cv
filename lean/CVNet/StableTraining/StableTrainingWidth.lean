import CVNet.StableTraining.TangentInterval
/-! # Stable training: the intervals have the right width

An interval can have correct coverage and still be too wide or too narrow on many data sets. Here the two standard errors, the one
that refits after each deletion and the one read off the stored training runs, are shown to be within a factor `1 ± ε` of the
true standard deviation of `√n (R̂ - R̄)`, with probability close to one, for any number of training steps. -/

open MeasureTheory ProbabilityTheory Finset Module

namespace CVNet
universe u v w

/-- A standard error with relative error above `ε` comes from a variance estimate with error above `ε c₀`, where `c₀` is a lower
bound of the true variance. -/
theorem lt_abs_sub_of_not_sqrt_close {v s c₀ ε : ℝ} (hc : 0 < c₀) (hs : c₀ ≤ s) (hε : 0 < ε) (h : ¬ |√v - √s| ≤ ε * √s) :
    ε * c₀ < |v - s| := by
  by_contra hcon
  rw [not_lt] at hcon
  apply h
  have hs0 : 0 < s := hc.trans_le hs
  have hr := Real.sqrt_pos.2 hs0
  have hs2 := Real.sq_sqrt hs0.le
  have hv := Real.sqrt_nonneg v
  have h1 : |√v ^ 2 - s| ≤ |v - s| := by
    rcases le_total 0 v with h0 | h0
    · rw [Real.sq_sqrt h0]
    · rw [Real.sqrt_eq_zero_of_nonpos h0, abs_of_nonpos (by linarith [zero_pow (M₀ := ℝ) two_ne_zero]), abs_of_nonpos (by linarith)]
      linarith [zero_pow (M₀ := ℝ) two_ne_zero]
  have h2 : |√v - √s| * √s ≤ |√v ^ 2 - s| := by
    have e : √v ^ 2 - s = (√v - √s) * (√v + √s) := by
      have e1 : (√v - √s) * (√v + √s) = √v ^ 2 - √s ^ 2 := by ring
      rw [e1, hs2]
    rw [e, abs_mul, abs_of_nonneg (add_nonneg hv hr.le)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h3 : |√v - √s| * √s ≤ (ε * √s) * √s := by
    calc _ ≤ ε * c₀ := h2.trans (h1.trans hcon)
      _ ≤ ε * s := mul_le_mul_of_nonneg_left hs hε.le
      _ = ε * √s * √s := by rw [mul_assoc, ← sq, hs2]
  exact le_of_mul_le_mul_right h3 hr

/-- Chebyshev's inequality for a bounded measurable function. -/
theorem prob_lt_abs_sub_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : BM f)
    {s t M : ℝ} (ht : 0 < t) (h : ∫ x, (f x - s) ^ 2 ∂μ ≤ M) : μ.real {x | t < |f x - s|} ≤ M / t ^ 2 := by
  have hi : Integrable (fun x => (f x - s) ^ 2) μ := ((hf.sub (BM.const s)).pow 2).integrable
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun x => sq_nonneg (f x - s)) hi (t ^ 2)
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => ?_) (sq_nonneg t)) (h1.trans h)
  have h2 : t ^ 2 ≤ |f x - s| ^ 2 := pow_le_pow_left₀ ht.le (le_of_lt hx) 2
  rwa [sq_abs] at h2

/-- **The intervals have the right width, for any number of steps.** Let `s² = (S.toCV T).s2 P ≥ c₀ > 0` be the true variance of
`√n (R̂ - R̄)`, `n = K b`. For every `ε ∈ (0, 1]`, outside an event of probability at most
`C Λ⁴⁴ (log (e n (T + 1)))¹² / (ε² n)`, the standard error `√V̂` that refits after each deletion is within a factor `1 ± ε` of `s`,
and the same holds for the standard error read off the `K` stored training runs. The half-width `z √(V̂ / n)` is
therefore that of the interval built from the true variance, up to the factor `1 ± ε`. -/
theorem stable_training_width (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Λ : ℝ), 2 ≤ b →
        S.StableTraining P T A ϱ Cx Cω Λ m → c₀ ≤ (S.toCV T).s2 P → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          (sampleLaw K b P).real {x | ¬ |√((S.toCV T).Vhat x) - √((S.toCV T).s2 P)| ≤ ε * √((S.toCV T).s2 P)}
              ≤ C * Λ ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / (ε ^ 2 * ((K : ℝ) * b)) ∧
            (sampleLaw K b P).real {x | ¬ |√(S.tangentVhat T x) - √((S.toCV T).s2 P)| ≤ ε * √((S.toCV T).s2 P)}
              ≤ C * Λ ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / (ε ^ 2 * ((K : ℝ) * b)) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, H⟩ := deletionTables_of_stableTraining.{u, v, w} A ϱ Cx m
  have hM1 := one_le_levelConst (le_max_right Cx 0) m
  have hG1 := StableTraining.one_le_hbd A |ϱ|
  set M := levelConst (max Cx 0) m with hM
  set G := StableTraining.hbd A |ϱ| with hG
  set C₃ := tangentConst A ϱ (max Cx 0) m with hC₃
  have hC₃0 : 0 ≤ C₃ := tangentConst_nonneg (le_max_right _ _) m
  set C₄ := (2 * (m : ℝ) + 3) * max Cx 0 + |Cω| with hC₄
  have hC₄0 : 0 ≤ C₄ := by have := le_max_right Cx 0; positivity
  set W := |varianceConst K A ((2 * m + 2) * Cx + Cω)| with hW
  have hW0 : 0 ≤ W := abs_nonneg _
  set C₅ := C₀ + 40800 * G ^ 16 * M with hC₅
  have hGM : 0 ≤ 40800 * G ^ 16 * M := by positivity
  have hC₅0 : 0 ≤ C₅ := by rw [hC₅]; linarith
  refine ⟨4 * (W * C₁ ^ 4) / c₀ ^ 2 + C₄ + 4 * C₃ ^ 2 / c₀ ^ 2 + C₅ ^ 2, by positivity, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T Λ hb hS hs2 ε hε hε1
  have hCx := hS.reading.nonneg
  have hlog := (one_le_log_size hK hb T).1
  have hn4 := four_le_size hK hb
  have hΛ := hS.one_le
  set n : ℝ := (K : ℝ) * b with hn
  set lg := Real.log (Real.exp 1 * (n * (T + 1))) with hlg
  have hn0 : 0 < n := by linarith
  have hs : 0 < √n := Real.sqrt_pos.mpr hn0
  have hsq : √n ^ 2 = n := Real.sq_sqrt hn0.le
  have hlg0 : 0 ≤ lg := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  set B := Λ ^ 44 * lg ^ 12 with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ) (one_le_pow₀ hlog)
  have hB0 : 0 ≤ B := by linarith
  set a := B / (ε ^ 2 * n) with ha
  have hεn : 0 < ε ^ 2 * n := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have e0 : ∀ C : ℝ, C * Λ ^ 44 * lg ^ 12 / (ε ^ 2 * n) = C * a := fun C => by rw [ha, hB]; ring
  rw [e0]
  -- the four terms of the constant
  have t1 : 0 ≤ 4 * (W * C₁ ^ 4) / c₀ ^ 2 * a := by positivity
  have t2 : 0 ≤ C₄ * a := by positivity
  have t3 : 0 ≤ 4 * C₃ ^ 2 / c₀ ^ 2 * a := by positivity
  have t4 : 0 ≤ C₅ ^ 2 * a := by positivity
  have hsplit : (4 * (W * C₁ ^ 4) / c₀ ^ 2 + C₄ + 4 * C₃ ^ 2 / c₀ ^ 2 + C₅ ^ 2) * a
      = 4 * (W * C₁ ^ 4) / c₀ ^ 2 * a + C₄ * a + 4 * C₃ ^ 2 / c₀ ^ 2 * a + C₅ ^ 2 * a := by ring
  rw [hsplit]
  by_cases hsmall : C₅ * Λ ^ 6 * lg ≤ √n
  · have hΛlg : 0 ≤ Λ ^ 6 * lg := by positivity
    have s1 : C₀ * Λ ^ 6 * lg ≤ √n := by
      refine le_trans ?_ hsmall
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [hC₅]; linarith) hΛlg
    have s2 : 40800 * G ^ 16 * M * Λ ^ 6 * lg ≤ √n := by
      refine le_trans ?_ hsmall
      rw [mul_assoc (40800 * G ^ 16 * M), mul_assoc C₅]
      exact mul_le_mul_of_nonneg_right (by rw [hC₅]; linarith) hΛlg
    obtain ⟨D⟩ := H Z Θ E P K b S T Cω c₀ Λ hK hb hS hs2 s1
    have hV : BM ((S.toCV T).Vhat) := ((S.toCV T).bm_Dhat D.bdd).add ((S.toCV T).bm_Qcenter D.bdd)
    have hI : ∫ x, ((S.toCV T).Vhat x - (S.toCV T).s2 P) ^ 2 ∂sampleLaw K b P ≤ W * C₁ ^ 4 * B / n := by
      refine (show _ ≤ _ from D.integral_Vhat_sub_sq hK hb).trans (div_le_div_of_nonneg_right ?_ hn0.le)
      have e1 : (C₁ * Λ ^ 11 * lg ^ 3) ^ 4 = C₁ ^ 4 * B := by rw [hB]; ring
      rw [e1, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hP : ∀ r : ℝ, 0 < r → (sampleLaw K b P).real {x | ε * c₀ / r < |(S.toCV T).Vhat x - (S.toCV T).s2 P|}
        ≤ r ^ 2 * (W * C₁ ^ 4) / c₀ ^ 2 * a := by
      intro r hr
      refine (prob_lt_abs_sub_le _ hV (by positivity) hI).trans (le_of_eq ?_)
      rw [ha]; field_simp
    have hP1 := hP 1 zero_lt_one
    have hP2 := hP 2 zero_lt_two
    rw [div_one, one_pow, one_mul] at hP1
    have e4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [e4] at hP2
    constructor
    · refine (measureReal_mono fun x hx => ?_).trans (hP1.trans ?_)
      · exact lt_abs_sub_of_not_sqrt_close hc hs2 hε hx
      · have h1 : W * C₁ ^ 4 / c₀ ^ 2 * a ≤ 4 * (W * C₁ ^ 4) / c₀ ^ 2 * a := by
          have h2 : 0 ≤ W * C₁ ^ 4 / c₀ ^ 2 * a := by positivity
          calc _ ≤ 4 * (W * C₁ ^ 4 / c₀ ^ 2 * a) := by linarith
            _ = _ := by ring
        linarith
    · rw [hM, max_eq_left hCx] at s2
      obtain ⟨bad, hbad, hclose⟩ := prob_not_close_le hK hb hS s2
      rw [max_eq_left hCx] at hC₃ hC₄
      rw [← hC₃] at hclose
      by_cases hgap : C₃ * (Λ ^ 8 * lg ^ 4 / √n) ≤ ε * c₀ / 2
      · have hsub : {x | ¬ |√(S.tangentVhat T x) - √((S.toCV T).s2 P)| ≤ ε * √((S.toCV T).s2 P)}
            ⊆ bad ∪ {x | ε * c₀ / 2 < |(S.toCV T).Vhat x - (S.toCV T).s2 P|} := by
          intro x hx
          by_contra hcon
          rw [Set.mem_union, not_or] at hcon
          have h1 := lt_abs_sub_of_not_sqrt_close hc hs2 hε hx
          have h2 := (hclose x hcon.1).1.trans hgap
          have h3 : |(S.toCV T).Vhat x - (S.toCV T).s2 P| ≤ ε * c₀ / 2 := not_lt.1 hcon.2
          have h4 := abs_sub_le (S.tangentVhat T x) ((S.toCV T).Vhat x) ((S.toCV T).s2 P)
          linarith
        refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ((add_le_add hbad hP2).trans ?_))
        have h5 : ((2 * (m : ℝ) + 3) * Cx + Cω) / n ^ 8 ≤ C₄ * a := by
          have h6 : (2 * (m : ℝ) + 3) * Cx + Cω ≤ C₄ := by rw [hC₄]; linarith [le_abs_self Cω]
          have h7 : ε ^ 2 * n ≤ n ^ 8 :=
            (mul_le_of_le_one_left hn0.le hε2).trans (le_self_pow₀ (by linarith) (by norm_num))
          calc _ ≤ C₄ / n ^ 8 := div_le_div_of_nonneg_right h6 (by positivity)
            _ ≤ C₄ / (ε ^ 2 * n) := div_le_div_of_nonneg_left hC₄0 hεn h7
            _ = C₄ * (1 / (ε ^ 2 * n)) := by ring
            _ ≤ C₄ * a := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hB1 hεn.le) hC₄0
        linarith
      · refine measureReal_le_one.trans ?_
        have h1 : 1 ≤ 4 * C₃ ^ 2 / c₀ ^ 2 * a := by
          have h2 : ε * c₀ / 2 < C₃ * (Λ ^ 8 * lg ^ 4 / √n) := not_le.1 hgap
          have h3 : (ε * c₀ / 2) ^ 2 ≤ (C₃ * (Λ ^ 8 * lg ^ 4 / √n)) ^ 2 := pow_le_pow_left₀ (by positivity) h2.le 2
          have h4 : (C₃ * (Λ ^ 8 * lg ^ 4 / √n)) ^ 2 = C₃ ^ 2 * (Λ ^ 16 * lg ^ 8) / n := by
            rw [mul_pow, div_pow, hsq]; ring
          have h5 : Λ ^ 16 * lg ^ 8 ≤ B :=
            mul_le_mul (pow_le_pow_right₀ hΛ (by norm_num)) (pow_le_pow_right₀ hlog (by norm_num)) (by positivity) (by positivity)
          have h6 : (ε * c₀ / 2) ^ 2 ≤ C₃ ^ 2 * B / n := by
            rw [h4] at h3
            exact h3.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)) hn0.le)
          rw [le_div_iff₀ hn0] at h6
          have h7 : 4 * C₃ ^ 2 / c₀ ^ 2 * a = 4 * (C₃ ^ 2 * B) / (c₀ ^ 2 * (ε ^ 2 * n)) := by rw [ha]; field_simp
          rw [h7, one_le_div (by positivity)]
          calc c₀ ^ 2 * (ε ^ 2 * n) = 4 * ((ε * c₀ / 2) ^ 2 * n) := by ring
            _ ≤ 4 * (C₃ ^ 2 * B) := by linarith
        linarith
  · have h1 : 1 ≤ C₅ ^ 2 * a := by
      have h2 : √n ≤ C₅ * Λ ^ 6 * lg := (not_le.1 hsmall).le
      have h3 : n ≤ (C₅ * Λ ^ 6 * lg) ^ 2 := by rw [← hsq]; exact pow_le_pow_left₀ hs.le h2 2
      have h4 : (C₅ * Λ ^ 6 * lg) ^ 2 = C₅ ^ 2 * (Λ ^ 12 * lg ^ 2) := by ring
      have h5 : Λ ^ 12 * lg ^ 2 ≤ B :=
        mul_le_mul (pow_le_pow_right₀ hΛ (by norm_num)) (pow_le_pow_right₀ hlog (by norm_num)) (by positivity) (by positivity)
      rw [ha, ← mul_div_assoc, one_le_div hεn]
      calc ε ^ 2 * n ≤ n := mul_le_of_le_one_left hn0.le hε2
        _ ≤ C₅ ^ 2 * (Λ ^ 12 * lg ^ 2) := h3.trans h4.le
        _ ≤ C₅ ^ 2 * B := mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
    constructor <;> exact measureReal_le_one.trans (by linarith)

end CVNet
