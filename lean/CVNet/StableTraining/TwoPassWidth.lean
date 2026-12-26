import CVNet.StableTraining.StableTrainingWidth
import CVNet.StableTraining.TwoPassExamples
/-! # Two linear passes per fold give intervals of the right width

The standard error computed from one forward and one reverse linear pass through each stored run and round is within a factor
`1 ± ε` of the true standard deviation of `√n (R̂ - R̄)`, with probability close to one, for any number of training steps. -/

open MeasureTheory ProbabilityTheory Finset Module

namespace CVNet
universe u v w

/-- **The variance estimate from sampled sources is close to the true variance**, for any learner whose tables of deletion differences
satisfy the hypotheses of the general theorems. -/
theorem any_learner_sampled_variance_close (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ)
      (A : CVArray Z K b) (ℓ : ℝ), 2 ≤ b → A.DeletionTables P A₀ c₀ Cω ℓ →
      ∀ (signed : Bool) (h R : ℕ), 1 ≤ h → h ≤ b → 1 ≤ R → ∀ t : ℝ, 0 < t → t ≤ 1 →
        ((sampleLaw K b P).prod (Round.lawR K b h R)).real {q | t < |A.sampledVhat signed h q.1 q.2 - A.s2 P|}
          ≤ C * (ℓ ^ 4 / (t ^ 2 * ((K : ℝ) * b)) + ℓ ^ 4 / (t ^ 2 * ((R : ℝ) * h))) := by
  set A₁ := max A₀ 1 with hA₁
  set C₁ := max Cω 0 with hC₁
  have hA1 : 1 ≤ A₁ := le_max_right _ _
  have hC10 : 0 ≤ C₁ := le_max_right _ _
  set Rc := radiusConst K A₁ C₁ with hRc
  set N := noiseConst K with hN
  have hN0 : 0 ≤ N := noiseConst_nonneg K
  set W := |varianceConst K A₁ C₁| with hW
  have hW0 : 0 ≤ W := abs_nonneg _
  set G := (1 + (K : ℝ)) * C₁ + 4 * K with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨G + 4 * W + 4 * Rc ^ 2 + 4 * N, by positivity, ?_⟩
  intro Z _ P _ b A ℓ hb T₀ signed h R hh hhb hR t ht ht1
  have T := T₀.weaken (le_max_left A₀ 1) (le_max_left Cω 0)
  have := Round.isProbabilityMeasure_lawR (K := K) hhb R
  have hn4 := four_le_size hK hb
  have hℓ := T.one_le
  have hE := T.varianceEstimate signed hK hb hA1 hh hhb hR
  have hnoise := hE.noise
  have hvm : Measurable fun q : (Pt K b → Z) × (Fin R → Round K b) => A.sampledVhat signed h q.1 q.2 := hE.bm_v.1
  have b1 := T.prob_tame hK hb (zero_lt_one.trans_le hA1) hC10
  have hVb : BM A.Vhat := (A.bm_Dhat T.bdd).add (A.bm_Qcenter T.bdd)
  have b2 := prob_lt_abs_sub_le (sampleLaw K b P) hVb (half_pos ht) (T.integral_Vhat_sub_sq hK hb)
  rw [← hG] at b1
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set n : ℝ := (K : ℝ) * b with hn
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  have hsq : √n ^ 2 = n := Real.sq_sqrt hn0.le
  set μ := sampleLaw K b P with hμ
  set ν := Round.lawR K b h R with hν
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = N * ℓ ^ 4 / (R * h) + Rc ^ 2 * ℓ ^ 4 / n := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hς : √(N * ℓ ^ 4 / h / R + (Rc * ℓ ^ 2 / √n) ^ 2) ^ 2 = κ := by
    rw [Real.sq_sqrt (by positivity), hκ, div_div, mul_comm (h : ℝ) R, div_pow, hsq]; ring
  let Φ : (Pt K b → Z) → (Fin R → Round K b) → ℝ := fun x ω =>
    T.tame.indicator (fun x => (A.sampledVhat signed h x ω - A.Vhat x) ^ 2) x
  have hΦ : (μ.prod ν).real {q | (t / 2) ^ 2 < Φ q.1 q.2} ≤ κ / (t / 2) ^ 2 := by
    refine prod_real_lt_le μ ν (Φ := Φ) (fun x ω => ?_) (fun ω => ?_) (by positivity) hκ0 fun x => ?_
    · exact Set.indicator_nonneg (fun x _ => sq_nonneg _) x
    · exact (((hvm.comp measurable_prodMk_right).sub hVb.1).pow_const 2).indicator T.measurable_tame
    · by_cases hx : x ∈ T.tame
      · have h1 : ∀ ω, Φ x ω = (A.sampledVhat signed h x ω - A.Vhat x) ^ 2 := fun ω => Set.indicator_of_mem hx _
        simp only [h1]
        have h2 := hnoise x hx
        rw [hς] at h2
        exact h2
      · have h1 : ∀ ω, Φ x ω = 0 := fun ω => Set.indicator_of_notMem hx _
        simp only [h1, integral_zero]
        exact hκ0
  have p1 : (μ.prod ν).real {q | q.1 ∈ T.tameᶜ} ≤ G / n ^ 7 :=
    prod_real_le_of_sections μ ν _ (by positivity) fun _ => b1
  have p2 : (μ.prod ν).real {q | t / 2 < |A.Vhat q.1 - A.s2 P|} ≤ W * ℓ ^ 4 / n / (t / 2) ^ 2 := by
    refine prod_real_le_of_sections μ ν _ (by positivity) fun _ => b2.trans ?_
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hn0.le) (by positivity)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hsub : {q : (Pt K b → Z) × (Fin R → Round K b) | t < |A.sampledVhat signed h q.1 q.2 - A.s2 P|}
      ⊆ ({q | q.1 ∈ T.tameᶜ} ∪ {q | t / 2 < |A.Vhat q.1 - A.s2 P|}) ∪ {q | (t / 2) ^ 2 < Φ q.1 q.2} := by
    rintro ⟨x, ω⟩ hq
    by_contra hcon
    rw [Set.mem_union, Set.mem_union, not_or, not_or] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_not, not_lt] at h1 h2 h3 hq
    have h4 : Φ x ω = (A.sampledVhat signed h x ω - A.Vhat x) ^ 2 := Set.indicator_of_mem h1 _
    rw [h4] at h3
    have h5 : |A.sampledVhat signed h x ω - A.Vhat x| ≤ t / 2 := abs_le_of_sq_le_sq h3 (by linarith)
    have h6 := abs_sub_le (A.sampledVhat signed h x ω) (A.Vhat x) (A.s2 P)
    linarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add p1 p2)) hΦ).trans ?_))
  set u := ℓ ^ 4 / (t ^ 2 * n) with hu
  set w := ℓ ^ 4 / (t ^ 2 * ((R : ℝ) * h)) with hw
  have hu0 : 0 ≤ u := by positivity
  have hw0 : 0 ≤ w := by positivity
  have e1 : W * ℓ ^ 4 / n / (t / 2) ^ 2 = 4 * W * u := by rw [hu]; field_simp; ring
  have e2 : κ / (t / 2) ^ 2 = 4 * N * w + 4 * Rc ^ 2 * u := by rw [hκ, hu, hw]; field_simp; ring
  have e3 : G / n ^ 7 ≤ G * u := by
    have h1 : 1 / n ^ 7 ≤ u := by
      refine div_le_div₀ (by positivity) (one_le_pow₀ hℓ) (by positivity) ?_
      exact (mul_le_of_le_one_left hn0.le (pow_le_one₀ ht.le ht1)).trans (le_self_pow₀ hn1 (by norm_num))
    calc G / n ^ 7 = G * (1 / n ^ 7) := by ring
      _ ≤ G * u := mul_le_mul_of_nonneg_left h1 hG0
  rw [e1, e2]
  have q1 : 0 ≤ (G + 4 * W + 4 * Rc ^ 2) * w := by positivity
  have q2 : 0 ≤ 4 * N * u := by positivity
  linarith

/-- **Two linear passes per fold give intervals of the right width, for any number of training steps.** Under the hypotheses of
`stable_training_two_pass_interval` and for every `ε ∈ (0, 1]`, the standard error `√(S.twoPassVhat T h)` is within a factor `1 ± ε` of
the true standard deviation, outside an event of probability at most `C Λ⁴⁴ lg¹² (1 / (R h) + h / b) / ε²` with
`lg = log (e n (T + 1))`. -/
theorem stable_training_two_pass_width (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Λ : ℝ), 2 ≤ b →
        S.StableTraining P T A ϱ Cx Cω Λ m →
        (sampleLaw K b P).real {x | ¬ ∀ k, S.StableSteps T Λ x k} ≤ Cω / ((K : ℝ) * b) ^ 8 →
        c₀ ≤ (S.toCV T).s2 P →
        ∀ (h R : ℕ), 1 ≤ h → h ≤ b → 1 ≤ R → R ≤ K * b → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          ((sampleLaw K b P).prod (Round.lawR K b h R)).real
              {q | ¬ |√(S.twoPassVhat T h q.1 q.2) - √((S.toCV T).s2 P)| ≤ ε * √((S.toCV T).s2 P)}
            ≤ C * Λ ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 * (1 / ((R : ℝ) * h) + (h : ℝ) / b) / ε ^ 2 := by
  obtain ⟨C₀, C₁, hC₀, hC₁, H⟩ := deletionTables_of_stableTraining.{u, v, w} A ϱ Cx m
  obtain ⟨C₂, hC₂, H₂⟩ := any_learner_sampled_variance_close.{u} K hK A c₀ ((2 * m + 2) * Cx + Cω)
  have hM1 := one_le_levelConst (le_max_right Cx 0) m
  have hG1 := StableTraining.one_le_hbd A |ϱ|
  set M := levelConst (max Cx 0) m with hM
  set G := StableTraining.hbd A |ϱ| with hG
  set C₃ := 20 * twoPassConst A ϱ (max Cx 0) m with hC₃
  have hC₃1 : 1 ≤ C₃ := by
    have := one_le_twoPassConst (A := A) (ϱ := ϱ) (le_max_right Cx 0) m
    linarith
  set C₄ := (2 * (m : ℝ) + 4) * max Cx 0 + 2 * |Cω + 8| with hC₄
  have hC₄0 : 0 ≤ C₄ := by have := le_max_right Cx 0; positivity
  set C₅ := C₀ + 40800 * G ^ 16 * M with hC₅
  have hGM : 0 ≤ 40800 * G ^ 16 * M := by positivity
  have hC₅0 : 0 ≤ C₅ := by rw [hC₅]; linarith
  -- half of the smaller of `c₀` and `1`
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = min c₀ 1 / 2 := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; have := lt_min hc zero_lt_one; linarith
  have hc₁1 : c₁ ≤ 1 := by rw [hc₁]; have := min_le_right c₀ 1; linarith
  have hc₁c : 2 * c₁ ≤ c₀ := by rw [hc₁]; have := min_le_left c₀ 1; linarith
  refine ⟨C₂ * C₁ ^ 4 / c₁ ^ 2 + (C₃ / c₁) ^ 2 + C₄ + C₅ ^ 2, by positivity, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T Λ hb hS hst hs2 h R hh hhb hR hRn ε hε hε1
  have := Round.isProbabilityMeasure_lawR (K := K) hhb R
  have hCx := hS.reading.nonneg
  have hlog := (one_le_log_size hK hb T).1
  have hn4 := four_le_size hK hb
  have hΛ := hS.one_le
  rw [max_eq_left hCx] at hM hC₃ hC₄
  have hRn' : (R : ℝ) ≤ (K : ℝ) * b := by exact_mod_cast hRn
  set n : ℝ := (K : ℝ) * b with hn
  set lg := Real.log (Real.exp 1 * (n * (T + 1))) with hlg
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  have hs : 0 < √n := Real.sqrt_pos.mpr hn0
  have hsq : √n ^ 2 = n := Real.sq_sqrt hn0.le
  have hlg0 : 0 < lg := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Λ ^ 44 * lg ^ 12 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ) (one_le_pow₀ hlog)
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Λ ^ 16 * lg ^ 6 * √((h : ℝ) / b) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hyB : y ^ 2 ≤ B * ((h : ℝ) / b) := by
    have h1 : y ^ 2 = Λ ^ 32 * lg ^ 12 * ((h : ℝ) / b) := by
      rw [hy, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [h1, hB]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ (by norm_num)) (by positivity)) (by positivity)
  have hεn : 0 < ε ^ 2 * n := by positivity
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = B / (ε ^ 2 * n) := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = B / (ε ^ 2 * ((R : ℝ) * h)) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = B * ((h : ℝ) / b) / ε ^ 2 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hc0 : 0 ≤ c := by rw [hcd]; positivity
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have had : a ≤ d := by
    have hbn : (b : ℝ) ≤ n := by
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
      rw [hn]; exact le_mul_of_one_le_left hb0.le hK1
    have h1 : 1 / n ≤ (h : ℝ) / b := div_le_div₀ hh0.le (by exact_mod_cast hh) hb0 hbn
    calc a = B * (1 / n) / ε ^ 2 := by rw [ha]; field_simp
      _ ≤ d := by rw [hd]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hB0) (by positivity)
  have egoal : (C₂ * C₁ ^ 4 / c₁ ^ 2 + (C₃ / c₁) ^ 2 + C₄ + C₅ ^ 2) * Λ ^ 44 * lg ^ 12 * (1 / ((R : ℝ) * h) + (h : ℝ) / b) / ε ^ 2
      = (C₂ * C₁ ^ 4 / c₁ ^ 2 + (C₃ / c₁) ^ 2 + C₄ + C₅ ^ 2) * (c + d) := by
    rw [mul_assoc (C₂ * C₁ ^ 4 / c₁ ^ 2 + (C₃ / c₁) ^ 2 + C₄ + C₅ ^ 2), ← hB, hcd, hd]
    generalize C₂ * C₁ ^ 4 / c₁ ^ 2 + (C₃ / c₁) ^ 2 + C₄ + C₅ ^ 2 = Q
    field_simp
  rw [egoal]
  have k1 : 0 ≤ C₂ * C₁ ^ 4 / c₁ ^ 2 := by positivity
  have k2 : 0 ≤ (C₃ / c₁) ^ 2 := sq_nonneg _
  have k3 : 0 ≤ C₅ ^ 2 := sq_nonneg _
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
    rw [hM] at s2
    by_cases hfar : C₃ * y ≤ c₁ * ε
    · have ht : 0 < c₁ * ε := by positivity
      have ht1 : c₁ * ε ≤ 1 := (mul_le_of_le_one_left hε.le hc₁1).trans hε1
      have q1 := H₂ Z P b (S.toCV T) _ hb D true h R hh hhb hR (c₁ * ε) ht ht1
      have q2 := prob_not_twoPass_close_le hK hb hS hst (fun p q => ((S.toCV T).bm_delTable D.bdd p q).1) s2 hh hhb hR hRn
      rw [← hC₃, ← hy] at q2
      have hsub : {q : (Pt K b → Z) × (Fin R → Round K b) |
            ¬ |√(S.twoPassVhat T h q.1 q.2) - √((S.toCV T).s2 P)| ≤ ε * √((S.toCV T).s2 P)}
          ⊆ {q | C₃ * y < |S.twoPassVhat T h q.1 q.2 - (S.toCV T).sampledVhat true h q.1 q.2|}
            ∪ {q | c₁ * ε < |(S.toCV T).sampledVhat true h q.1 q.2 - (S.toCV T).s2 P|} := by
        intro q hq
        by_contra hcon
        rw [Set.mem_union, not_or] at hcon
        simp only [Set.mem_ofPred_eq, not_lt] at hcon
        have h1 := lt_abs_sub_of_not_sqrt_close hc hs2 hε hq
        have h2 := abs_sub_le (S.twoPassVhat T h q.1 q.2) ((S.toCV T).sampledVhat true h q.1 q.2) ((S.toCV T).s2 P)
        have h3 : 2 * c₁ * ε ≤ c₀ * ε := mul_le_mul_of_nonneg_right hc₁c hε.le
        linarith [hcon.1, hcon.2]
      refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ((add_le_add q2 q1).trans ?_))
      have e1 : (C₁ * Λ ^ 11 * lg ^ 3) ^ 4 = C₁ ^ 4 * B := by rw [hB]; ring
      rw [e1]
      have e2 : C₂ * (C₁ ^ 4 * B / ((c₁ * ε) ^ 2 * n) + C₁ ^ 4 * B / ((c₁ * ε) ^ 2 * ((R : ℝ) * h)))
          = C₂ * C₁ ^ 4 / c₁ ^ 2 * (a + c) := by rw [ha, hcd]; field_simp
      have e4 : ((2 * (m : ℝ) + 3) * Cx + 2 * (Cω + 8)) / n ^ 8 + R * (Cx / n ^ 8) ≤ C₄ * a := by
        have h1 : ((2 * (m : ℝ) + 3) * Cx + 2 * (Cω + 8)) + R * Cx ≤ C₄ * n := by
          have h2 : (R : ℝ) * Cx ≤ n * Cx := mul_le_mul_of_nonneg_right hRn' hCx
          have h3 : 0 ≤ (2 * (m : ℝ) + 3) * Cx + 2 * |Cω + 8| := by positivity
          have h4 : (2 * (m : ℝ) + 3) * Cx + 2 * |Cω + 8| ≤ ((2 * (m : ℝ) + 3) * Cx + 2 * |Cω + 8|) * n :=
            le_mul_of_one_le_right h3 hn1
          have h5 : C₄ * n = ((2 * (m : ℝ) + 3) * Cx + 2 * |Cω + 8|) * n + n * Cx := by rw [hC₄]; ring
          rw [h5]; linarith [le_abs_self (Cω + 8)]
        have h2 : ε ^ 2 * n * n ≤ n ^ 8 := by
          calc ε ^ 2 * n * n ≤ n * n := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hn0.le hε2) hn0.le
            _ = n ^ 2 := by ring
            _ ≤ n ^ 8 := pow_le_pow_right₀ hn1 (by norm_num)
        calc ((2 * (m : ℝ) + 3) * Cx + 2 * (Cω + 8)) / n ^ 8 + R * (Cx / n ^ 8)
            = ((2 * (m : ℝ) + 3) * Cx + 2 * (Cω + 8) + R * Cx) / n ^ 8 := by ring
          _ ≤ C₄ * n / n ^ 8 := div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ C₄ * n / (ε ^ 2 * n * n) := div_le_div_of_nonneg_left (by positivity) (by positivity) h2
          _ = C₄ * (1 / (ε ^ 2 * n)) := by field_simp
          _ ≤ C₄ * a := by rw [ha]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hB1 hεn.le) hC₄0
      rw [e2]
      have r0 : C₂ * C₁ ^ 4 / c₁ ^ 2 * (a + c) ≤ C₂ * C₁ ^ 4 / c₁ ^ 2 * (c + d) :=
        mul_le_mul_of_nonneg_left (by linarith) k1
      have r1 : C₄ * a ≤ C₄ * (c + d) := mul_le_mul_of_nonneg_left (by linarith) hC₄0
      have r2 : 0 ≤ (C₃ / c₁) ^ 2 * (c + d) := mul_nonneg k2 (add_nonneg hc0 hd0)
      have r4 : 0 ≤ C₅ ^ 2 * (c + d) := mul_nonneg k3 (add_nonneg hc0 hd0)
      linarith
    · have h1 : 1 ≤ (C₃ / c₁) ^ 2 * d := by
        have h2 : c₁ * ε ≤ C₃ * y := (not_le.1 hfar).le
        have h3 : (c₁ * ε) ^ 2 ≤ (C₃ * y) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        have h4 : (C₃ / c₁) ^ 2 * d = C₃ ^ 2 * (B * ((h : ℝ) / b)) / (c₁ * ε) ^ 2 := by rw [hd]; field_simp
        rw [h4, one_le_div (by positivity)]
        refine h3.trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hyB (sq_nonneg _)
      refine measureReal_le_one.trans (h1.trans ?_)
      have r1 : 0 ≤ (C₂ * C₁ ^ 4 / c₁ ^ 2 + C₄ + C₅ ^ 2) * (c + d) := by positivity
      have r2 : 0 ≤ (C₃ / c₁) ^ 2 * c := mul_nonneg k2 hc0
      linarith
  · have h1 : 1 ≤ C₅ ^ 2 * a := by
      have h2 : √n ≤ C₅ * Λ ^ 6 * lg := (not_le.1 hsmall).le
      have h3 : n ≤ (C₅ * Λ ^ 6 * lg) ^ 2 := by rw [← hsq]; exact pow_le_pow_left₀ hs.le h2 2
      have h4 : (C₅ * Λ ^ 6 * lg) ^ 2 = C₅ ^ 2 * (Λ ^ 12 * lg ^ 2) := by ring
      have h5 : Λ ^ 12 * lg ^ 2 ≤ B := by
        rw [hB]
        exact mul_le_mul (pow_le_pow_right₀ hΛ (by norm_num)) (pow_le_pow_right₀ hlog (by norm_num)) (by positivity) (by positivity)
      rw [ha, ← mul_div_assoc, one_le_div hεn]
      calc ε ^ 2 * n ≤ n := mul_le_of_le_one_left hn0.le hε2
        _ ≤ C₅ ^ 2 * (Λ ^ 12 * lg ^ 2) := h3.trans h4.le
        _ ≤ C₅ ^ 2 * B := mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
    refine measureReal_le_one.trans (h1.trans ?_)
    have r1 : 0 ≤ (C₂ * C₁ ^ 4 / c₁ ^ 2 + (C₃ / c₁) ^ 2 + C₄) * (c + d) := by positivity
    have r2 : C₅ ^ 2 * a ≤ C₅ ^ 2 * (c + d) := mul_le_mul_of_nonneg_left (by linarith) k3
    linarith

/-- **Ridge-penalised logistic regression on frozen Gaussian features: two linear passes per fold give the right width**, for any
number of steps; the setting is that of `logistic_head_interval`. -/
theorem logistic_head_two_pass_width (K : ℕ) (hK : 2 ≤ K) (C₀ C₁ ρ cost lam W : ℝ) (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 < C₁) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) (hlam : 0 < lam) :
    ∃ C η₀ : ℝ, 0 ≤ C ∧ 0 < η₀ ∧
      ∀ (b d : ℕ) (y₀ : EuclideanSpace ℝ (Fin d) → Bool) (q : HeadSchedule d K b) (T : ℕ), 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → Measurable y₀ → (∀ t, 0 ≤ q.lr t ∧ q.lr t ≤ η₀) →
        (∀ k t s, 0 ≤ q.wt k t s ∧ q.wt k t s ≤ W) →
        ∀ (h R : ℕ), 1 ≤ h → h ≤ b → 1 ≤ R → R ≤ K * b → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          ((sampleLaw K b (gaussTeacher d C₁ y₀ ρ)).prod (Round.lawR K b h R)).real
              {p | ¬ |√((logisticHead q lam cost).twoPassVhat T h p.1 p.2)
                    - √(((logisticHead q lam cost).toCV T).s2 (gaussTeacher d C₁ y₀ ρ))|
                ≤ ε * √(((logisticHead q lam cost).toCV T).s2 (gaussTeacher d C₁ y₀ ρ))}
            ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 * (1 / ((R : ℝ) * h) + (h : ℝ) / b) / ε ^ 2 := by
  obtain ⟨A, ϱ, η₀, hη, H₁⟩ := logisticHead_hypotheses C₀ C₁ cost lam W hC₀ hC₁ hcost0 hlam
  obtain ⟨C, hC, H⟩ := stable_training_two_pass_width.{0, 0, 0} K hK A ϱ (max 2 (C₁ ^ 2))
    (Nat.factorial 8 : ℝ) _ 1 (noise_cost_pos hρ0 hρ1 hcost)
  refine ⟨C * max 1 (1 / lam) ^ 44, η₀, by positivity, hη, ?_⟩
  intro b d y₀ q T hb hd hy hlr hwt h R hh hhb hR hRn ε hε hε1
  obtain ⟨hP, hS, hs2, hcd⟩ := H₁ K b d ρ y₀ q T hK hb hρ0.le hρ1.le hd hy hlr hwt
  have hsub : {x : Pt K b → Smp d | ¬ ∀ k, (logisticHead q lam cost).StableSteps T (max 1 (1 / lam)) x k}
      ⊆ {x | ¬ ((logisticHead q lam cost).BoundedStack ϱ x
          ∧ ∀ k, (logisticHead q lam cost).BoundedAmplification T (max 1 (1 / lam)) x k)} :=
    fun x hx hx' => hx fun k => hcd.stableSteps hS.plain hK hx'.1 k
  have hst := (measureReal_mono (μ := sampleLaw K b (gaussTeacher d C₁ y₀ ρ)) hsub).trans hS.event
  exact H (Smp d) (EuclideanSpace ℝ (Fin d)) ℝ (gaussTeacher d C₁ y₀ ρ) b (logisticHead q lam cost) T _ hb hS hst hs2
    h R hh hhb hR hRn ε hε hε1

/-- **Two-layer networks with all weights trained: two linear passes per fold give the right width**, for any number of steps, on
Gaussian inputs with labels from an arbitrary teacher with random flips; the setting is that of `two_layer_network_interval`. -/
theorem two_layer_network_two_pass_width (K : ℕ) (hK : 2 ≤ K) (m : ℕ) (C₀ C₁ ρ cost V₀ W H₀ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b d : ℕ) (y₀ : EuclideanSpace ℝ (Fin d) → Bool) (q : TwoSchedule d m K b) (T : ℕ), 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → Measurable y₀ → q.Bounded T V₀ W H₀ →
        ∀ (h R : ℕ), 1 ≤ h → h ≤ b → 1 ≤ R → R ≤ K * b → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          ((sampleLaw K b (gaussTeacher d C₁ y₀ ρ)).prod (Round.lawR K b h R)).real
              {p | ¬ |√((twoLayerNet q cost).twoPassVhat T h p.1 p.2)
                    - √(((twoLayerNet q cost).toCV T).s2 (gaussTeacher d C₁ y₀ ρ))|
                ≤ ε * √(((twoLayerNet q cost).toCV T).s2 (gaussTeacher d C₁ y₀ ρ))}
            ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 * (1 / ((R : ℝ) * h) + (h : ℝ) / b) / ε ^ 2 := by
  have hγ : 0 < ρ * (1 - ρ) := mul_pos hρ0 (by linarith)
  have hc₀ : 0 < ρ * (1 - ρ) * ((cost - 1) / 4) ^ 2 := noise_cost_pos hρ0 hρ1 hcost
  obtain ⟨c, hc, A, ϱ, Λ, hΛ, H⟩ := twoLayer_hypotheses m C₀ C₁ (ρ * (1 - ρ)) cost V₀ W H₀ hC₀ hC₁ hγ.le hcost0
  obtain ⟨C, hC, H₂⟩ := stable_training_two_pass_width.{0, 0, 0} K hK A ϱ (((m : ℝ) + 1) * max 2 (C₁ ^ 2)) (Nat.factorial 8 : ℝ)
    (ρ * (1 - ρ) * ((cost - 1) / 4) ^ 2) (2 * m) hc₀
  refine ⟨C * Λ ^ 44, by positivity, ?_⟩
  intro b d y₀ q T hb hd hy hq h R hh hhb hR hRn ε hε hε1
  obtain ⟨hP, hS, hsym, hn⟩ := gaussTeacher_facts hC₁ hy hρ0.le hρ1.le
  obtain ⟨hst, hs2, e1, -, e3, hsteps⟩ := H K b d (gaussTeacher d C₁ y₀ ρ) q T hK hb hd hS hsym hn hq
  simp only [e3]
  rw [e1]
  exact H₂ (Smp d) (TwoPar d m) (TwoRd m) (gaussTeacher d C₁ y₀ ρ) b (twoLayer c hc q cost) T Λ hb hst hsteps hs2
    h R hh hhb hR hRn ε hε hε1

end CVNet
