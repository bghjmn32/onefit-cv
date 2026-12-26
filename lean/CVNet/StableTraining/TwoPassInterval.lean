import CVNet.StableTraining.TwoPassReading
/-! # Two linear passes per fold are enough, for any number of training steps

The interval uses, in each of `R` rounds, one forward and one reverse linear pass through every stored training run
(`GDSpec.sampledForm_two_pass`). No model is trained again. Besides stability of the training runs it asks for control of the
linearised steps for every group of removed points; convex losses with weight decay, and training for a bounded learning time,
satisfy this for every number of steps. -/

open MeasureTheory ProbabilityTheory Finset Module

namespace CVNet
universe u v w

section Product
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Finite Y] [MeasurableSingletonClass Y]

/-- Markov's inequality in a product with a finite probability space, from bounds on the averages over the finite factor. -/
theorem prod_real_lt_le (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν] {Φ : X → Y → ℝ}
    (h0 : ∀ x y, 0 ≤ Φ x y) (hm : ∀ y, Measurable fun x => Φ x y) {κ θ : ℝ} (hθ : 0 < θ) (hκ : 0 ≤ κ)
    (h : ∀ x, ∫ y, Φ x y ∂ν ≤ κ) : (μ.prod ν).real {q | θ < Φ q.1 q.2} ≤ κ / θ := by
  have hm' : Measurable fun q : X × Y => Φ q.1 q.2 := measurable_from_prod_countable_left hm
  have h1 : ∫⁻ q, ENNReal.ofReal (Φ q.1 q.2) ∂μ.prod ν ≤ ENNReal.ofReal κ := by
    rw [lintegral_prod _ hm'.ennreal_ofReal.aemeasurable]
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Φ x y) ∂ν ∂μ ≤ ∫⁻ _, ENNReal.ofReal κ ∂μ := lintegral_mono fun x => by
          rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_finite) (Filter.Eventually.of_forall (h0 x))]
          exact ENNReal.ofReal_le_ofReal (h x)
      _ = ENNReal.ofReal κ := by simp
  have h2 := mul_meas_ge_le_lintegral (μ := μ.prod ν) hm'.ennreal_ofReal (ENNReal.ofReal θ)
  have h3 : (μ.prod ν) {q | θ < Φ q.1 q.2} ≤ (μ.prod ν) {q | ENNReal.ofReal θ ≤ ENNReal.ofReal (Φ q.1 q.2)} :=
    measure_mono fun q hq => ENNReal.ofReal_le_ofReal (le_of_lt hq)
  have h4 : ENNReal.ofReal θ * (μ.prod ν) {q | θ < Φ q.1 q.2} ≤ ENNReal.ofReal κ :=
    (mul_le_mul' le_rfl h3).trans (h2.trans h1)
  have h5 := ENNReal.toReal_le_of_le_ofReal hκ h4
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ.le] at h5
  rw [measureReal_def, le_div_iff₀ hθ, mul_comm]
  exact h5

/-- A set in a product with a finite probability space is small when all its sections are small. -/
theorem prod_real_le_of_sections (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (s : Set (X × Y)) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ y, μ.real {x | (x, y) ∈ s} ≤ δ) : (μ.prod ν).real s ≤ δ := by
  classical
  let t : Set (X × Y) := ⋃ y, toMeasurable μ {x | (x, y) ∈ s} ×ˢ {y}
  have ht : MeasurableSet t :=
    MeasurableSet.iUnion fun y => (measurableSet_toMeasurable _ _).prod (measurableSet_singleton y)
  have hst : s ⊆ t := by
    rintro ⟨x, y⟩ hq
    exact Set.mem_iUnion.2 ⟨y, Set.mem_prod.2 ⟨subset_toMeasurable _ _ hq, rfl⟩⟩
  have h1 : (μ.prod ν) t ≤ ENNReal.ofReal δ := by
    rw [Measure.prod_apply_symm ht]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal δ) fun y => ?_).trans (by simp)
    have h2 : (fun x => (x, y)) ⁻¹' t = toMeasurable μ {x | (x, y) ∈ s} := by
      ext x; simp [t]
    show μ ((fun x => (x, y)) ⁻¹' t) ≤ ENNReal.ofReal δ
    rw [h2, measure_toMeasurable, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (h y)
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hδ ((measure_mono hst).trans h1)

end Product

/-- The average over independent rounds of a function of one round has the mean of one round. -/
theorem Round.integral_avg {K b h R : ℕ} (hb : h ≤ b) (hR : 1 ≤ R) (g : Round K b → ℝ) :
    ∫ ω, (∑ ρ, g (ω ρ)) / R ∂Round.lawR K b h R = ∫ w, g w ∂Round.law K b h := by
  have := Round.isProbabilityMeasure_law (K := K) hb
  have := Round.isProbabilityMeasure_lawR (K := K) hb R
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have bg := Round.bm_round g
  have h1 : ∀ ρ : Fin R, ∫ ω, g (ω ρ) ∂Round.lawR K b h R = ∫ w, g w ∂Round.law K b h := by
    intro ρ
    have h2 := (measurePreserving_eval (fun _ : Fin R => Round.law K b h) ρ).map_eq
    conv_rhs => rw [← h2]
    rw [integral_map (measurable_pi_apply ρ).aemeasurable bg.1.aestronglyMeasurable]
    rfl
  rw [integral_div, integral_finsetSum _ (fun ρ _ => Integrable.of_finite)]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

section
variable {Z : Type u} {Θ : Type v} {E : Type w} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

open StableTraining

/-- Constant in the distance between the two-pass reading and the signed reading with retraining. -/
noncomputable def twoPassConst (A ϱ Cx : ℝ) (m : ℕ) : ℝ := 2352672000 * hbd A |ϱ| ^ 40 * levelConst Cx m ^ 5

theorem one_le_twoPassConst {A ϱ Cx : ℝ} (hCx : 0 ≤ Cx) (m : ℕ) : 1 ≤ twoPassConst A ϱ Cx m := by
  have h1 := one_le_levelConst hCx m
  have h2 := one_le_hbd A |ϱ|
  unfold twoPassConst
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h2)) (one_le_pow₀ h1)

/-- The exceptional probability of the signs at level `20 lg`. -/
theorem exp_neg_ten_log_le (hK : 2 ≤ K) (hb : 2 ≤ b) (T : ℕ) :
    Real.exp (-(10 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))))) ≤ 1 / ((K : ℝ) * b) ^ 10 := by
  have hn4 := four_le_size hK hb
  have hn0 : 0 < (K : ℝ) * b := by linarith
  have hT : (1 : ℝ) ≤ T + 1 := by have : (0 : ℝ) ≤ T := Nat.cast_nonneg _; linarith
  have h1 : (K : ℝ) * b ≤ Real.exp 1 * ((K : ℝ) * b * (T + 1)) := by
    have h2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    calc (K : ℝ) * b ≤ (K : ℝ) * b * (T + 1) := le_mul_of_one_le_right hn0.le hT
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h2
  have h3 : 0 < Real.exp 1 * ((K : ℝ) * b * (T + 1)) := lt_of_lt_of_le hn0 h1
  have h4 : Real.exp (10 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1)))) = (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 10 := by
    have h5 : (10 : ℝ) * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1)))
        = ((10 : ℕ) : ℝ) * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) := by norm_num
    rw [h5, Real.exp_natCast_mul, Real.exp_log h3]
  rw [Real.exp_neg, h4, one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hn0.le h1 10)

/-- **The variance estimate from two linear passes per fold is close to the signed one with retraining**, for every number of
training steps and up to `n` rounds. The exceptional set has probability `O(R / n⁸)`. -/
theorem prob_not_twoPass_close_le {S : GDSpec Z Θ E K b} {P : Measure Z} [IsProbabilityMeasure P] {T m : ℕ}
    {A ϱ Cx Cω Λ : ℝ} (hK : 2 ≤ K) (hb : 2 ≤ b) (hS : S.StableTraining P T A ϱ Cx Cω Λ m)
    (hst : (sampleLaw K b P).real {x | ¬ ∀ k, S.StableSteps T Λ x k} ≤ Cω / ((K : ℝ) * b) ^ 8)
    (hbm : ∀ p q, Measurable fun x => (S.toCV T).delTable x p q)
    (hsm : 40800 * hbd A |ϱ| ^ 16 * levelConst Cx m * Λ ^ 6 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ≤ √((K : ℝ) * b))
    {h R : ℕ} (hh : 1 ≤ h) (hhb : h ≤ b) (hR : 1 ≤ R) (hRn : R ≤ K * b) :
    ((sampleLaw K b P).prod (Round.lawR K b h R)).real
        {q | 20 * twoPassConst A ϱ Cx m
            * (Λ ^ 16 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 6 * √((h : ℝ) / b))
          < |S.twoPassVhat T h q.1 q.2 - (S.toCV T).sampledVhat true h q.1 q.2|}
      ≤ ((2 * m + 3) * Cx + 2 * (Cω + 8)) / ((K : ℝ) * b) ^ 8 + R * (Cx / ((K : ℝ) * b) ^ 8) := by
  classical
  have := Round.isProbabilityMeasure_law (K := K) hhb
  have := Round.isProbabilityMeasure_lawR (K := K) hhb R
  have hCx := hS.reading.nonneg
  have hΛ := hS.one_le
  have hlog := (one_le_log_size hK hb T).1
  have hn4 := four_le_size hK hb
  have hexp := exp_neg_ten_log_le hK hb T
  obtain ⟨g1, g2, g3, g4, g5⟩ := readingLevel_facts hCx m hlog
  have b1 := prob_not_stableAt_le hK hb hS
  set lg := Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) with hlg
  set lev := √((Cx * (((4 : ℕ) : ℝ) + 8) + 1) * lg) with hlev
  set τ := readingLevel Cx m lg with hτ
  have b2 := S.prob_not_tameGap_le (P := P) (T := T) (u := lev) hS.reading hS.plain.differentiable_grad (by omega) (by omega)
    (by linarith) g2
  have b3 := S.prob_not_tameGroup_le (P := P) (T := T) (u := lev) hS.reading hS.plain.differentiable_grad (by omega) (by omega)
    (by linarith) g2
  set n8 := ((K : ℝ) * b) ^ 8 with hn8
  have hn80 : 0 < n8 := by have : 0 < (K : ℝ) * b := by linarith
                           positivity
  set μ := sampleLaw K b P with hμ
  set ν := Round.lawR K b h R with hν
  -- the data sets on which some condition fails
  set bad : Set (Pt K b → Z) := ({x | ¬ ∀ k, S.StableAt T |ϱ| Λ τ x k} ∪ {x | ¬ S.TameGap T lev x}) ∪ {x | ¬ ∀ k, S.StableSteps T Λ x k}
    with hbad
  have hbadp : μ.real bad ≤ ((2 * m + 3) * Cx + 2 * Cω) / n8 := by
    refine (measureReal_union_le _ _).trans ((add_le_add ((measureReal_union_le _ _).trans (add_le_add b1 b2)) hst).trans (le_of_eq ?_))
    rw [← add_div, ← add_div]; ring
  set U := toMeasurable μ bad with hU
  let W : (Fin K → Finset (Fin b)) → Set (Pt K b → Z) := fun a => toMeasurable μ {x | ¬ S.TameGroup T lev a x}
  have hUp : μ.real U ≤ ((2 * m + 3) * Cx + 2 * Cω) / n8 := by
    rw [measureReal_def, hU, measure_toMeasurable]; exact hbadp
  have hWp : ∀ a, μ.real (W a) ≤ Cx / n8 := fun a => by
    show (μ (toMeasurable μ _)).toReal ≤ _
    rw [measure_toMeasurable]; exact b3 a
  have hδ0 : 0 ≤ ((2 * m + 3) * Cx + 2 * Cω) / n8 := measureReal_nonneg.trans hUp
  -- distance of the two readings of one round
  let D : (Pt K b → Z) → Round K b → ℝ := fun x w =>
    |sampledForm true h (center (S.dtil T 1 true x w.src)) w.src w.sign - sampledForm true h (center ((S.toCV T).delTable x)) w.src w.sign|
  have mform : ∀ (M : (Pt K b → Z) → Pt K b → Pt K b → ℝ), (∀ p q, Measurable fun x => M x p q) → ∀ (a : Fin K → Finset (Fin b))
      (e : Pt K b → Bool), Measurable fun x => sampledForm true h (center (M x)) a e := by
    intro M hM a e
    have hc : ∀ p q, Measurable fun x => center (M x) p q := fun p q => by
      unfold center
      exact (hM p q).sub ((Finset.measurable_fun_sum _ fun u _ => hM (p.1, u) q).div_const _)
    unfold sampledForm
    simp only [ite_true]
    refine (Measurable.const_mul ?_ _).div_const _
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact (Finset.measurable_fun_sum _ fun j _ => (hc i j).const_mul _).mul
      (Finset.measurable_fun_sum _ fun j _ => (hc j i).const_mul _)
  have hDm : ∀ w, Measurable fun x => D x w := fun w => by
    have h1 := (mform (fun x => S.dtil T 1 true x w.src) (S.measurable_dtil_all hS.plain T w.src) w.src w.sign).sub
      (mform (fun x => (S.toCV T).delTable x) hbm w.src w.sign)
    exact continuous_abs.measurable.comp h1
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 20 * twoPassConst A ϱ Cx m * (Λ ^ 16 * lg ^ 6 * √((h : ℝ) / b)) := ⟨_, rfl⟩
  -- indicator of a round with atypical signs on a typical data set
  let F : (Pt K b → Z) → Round K b → ℝ := fun x w => (U ∪ W w.src)ᶜ.indicator (fun x => if θ < D x w then (1 : ℝ) else 0) x
  have hF0 : ∀ x w, 0 ≤ F x w := fun x w => Set.indicator_nonneg (fun x _ => by split_ifs <;> norm_num) x
  have hFm : ∀ w, Measurable fun x => F x w := fun w =>
    (Measurable.ite (measurableSet_lt measurable_const (hDm w)) measurable_const measurable_const).indicator
      ((measurableSet_toMeasurable _ _).union (measurableSet_toMeasurable _ _)).compl
  have hu2 : √(20 * lg) ^ 2 = 20 * lg := Real.sq_sqrt (by linarith)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 8 * ((K : ℝ) * h) * Real.exp (-(10 * lg)) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hsm' : 40800 * hbd A |ϱ| ^ 16 * Λ ^ 6 * τ ^ 2 ≤ √((K : ℝ) * b) := by
    rw [g5]; refine le_trans (le_of_eq ?_) hsm; ring
  have hF1 : ∀ x, ∫ w, F x w ∂Round.law K b h ≤ κ := by
    intro x
    rw [Round.integral_law]
    have h1 : ∀ a ∈ srcs K b h, signMean (fun e => F x (a, e)) ≤ κ := by
      intro a ha
      have hac : ∀ l, (a l).card = h := dsg_mem_srcs.1 ha
      by_cases hxm : x ∈ (U ∪ W a)ᶜ
      · have h2 : ∀ e, F x (a, e) = if θ < D x (a, e) then (1 : ℝ) else 0 := fun e => Set.indicator_of_mem hxm _
        rw [dsg_signMean_congr h2]
        rw [Set.mem_compl_iff, Set.mem_union, not_or] at hxm
        have h3 : x ∉ bad := fun h4 => hxm.1 (subset_toMeasurable _ _ h4)
        have h4 : x ∉ {x | ¬ S.TameGroup T lev a x} := fun h5 => hxm.2 (subset_toMeasurable _ _ h5)
        rw [hbad, Set.mem_union, Set.mem_union, not_or, not_or] at h3
        simp only [Set.mem_ofPred_eq, not_not] at h3 h4
        obtain ⟨⟨h5, h6⟩, h7⟩ := h3
        have h8 : S.TameGap T τ x := fun i j hij => (h6 i j hij).trans (mul_le_mul_of_nonneg_right g3 (norm_nonneg _))
        have h9 : S.TameGroup T τ a x := fun i j hij => (h4 i j hij).trans (mul_le_mul_of_nonneg_right g3 (norm_nonneg _))
        have key := GDSpec.signMean_two_pass_far_le (u := √(20 * lg)) hS.plain hK hb hΛ g4 (Real.sqrt_nonneg _) hsm' h5 h7 h8 hh hac h9
        have e1 : √(20 * lg) ^ 2 * (2352672000 * (hbd A |ϱ| ^ 40 * Λ ^ 16 * τ ^ 10) * √((h : ℝ) / b)) = θ := by
          rw [hu2, hθ, show τ ^ 10 = (τ ^ 2) ^ 5 by ring, g5, twoPassConst]; ring
        have e2 : √(20 * lg) ^ 2 / 2 = 10 * lg := by rw [hu2]; ring
        rw [e1, e2, ← hκ] at key
        exact key
      · have h2 : ∀ e, F x (a, e) = 0 := fun e => Set.indicator_of_notMem hxm _
        rw [dsg_signMean_congr h2, dsg_signMean_const]
        exact hκ0
    unfold srcMean
    have hcard : (0 : ℝ) < (srcs K b h).card := by exact_mod_cast (dsg_srcs_nonempty hhb).card_pos
    rw [div_le_iff₀ hcard]
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  let Φ : (Pt K b → Z) → (Fin R → Round K b) → ℝ := fun x ω => (∑ ρ, F x (ω ρ)) / R
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hR2 : 0 < 1 / (2 * (R : ℝ)) := by positivity
  have p1 : (μ.prod ν).real {q | 1 / (2 * (R : ℝ)) < Φ q.1 q.2} ≤ 16 / n8 := by
    refine (prod_real_lt_le μ ν (Φ := Φ) (fun x ω => ?_) (fun ω => ?_) hR2 hκ0 fun x => ?_).trans ?_
    · exact div_nonneg (Finset.sum_nonneg fun ρ _ => hF0 x _) hR0.le
    · exact (Finset.measurable_fun_sum _ fun ρ _ => hFm (ω ρ)).div_const _
    · exact (le_of_eq (Round.integral_avg hhb hR (F x))).trans (hF1 x)
    · have r1 : (R : ℝ) ≤ (K : ℝ) * b := by exact_mod_cast hRn
      have r2 : (K : ℝ) * h ≤ (K : ℝ) * b := mul_le_mul_of_nonneg_left (by exact_mod_cast hhb) (Nat.cast_nonneg _)
      have hn0 : 0 < (K : ℝ) * b := by linarith
      have r3 : (R : ℝ) * ((K : ℝ) * h) ≤ ((K : ℝ) * b) ^ 2 := by
        rw [sq]; exact mul_le_mul r1 r2 (by positivity) hn0.le
      calc κ / (1 / (2 * (R : ℝ))) = 16 * ((R : ℝ) * ((K : ℝ) * h)) * Real.exp (-(10 * lg)) := by rw [hκ]; field_simp; ring
        _ ≤ 16 * ((K : ℝ) * b) ^ 2 * (1 / ((K : ℝ) * b) ^ 10) :=
            mul_le_mul (mul_le_mul_of_nonneg_left r3 (by norm_num)) hexp (Real.exp_pos _).le (by positivity)
        _ = 16 / n8 := by rw [hn8]; field_simp
  have p2 : (μ.prod ν).real {q | q.1 ∈ U} ≤ ((2 * m + 3) * Cx + 2 * Cω) / n8 :=
    prod_real_le_of_sections μ ν _ hδ0 fun _ => hUp
  have p3 : ∀ ρ : Fin R, (μ.prod ν).real {q | q.1 ∈ W (q.2 ρ).src} ≤ Cx / n8 := fun ρ =>
    prod_real_le_of_sections μ ν _ (by positivity) fun ω => hWp (ω ρ).src
  have p4 : (μ.prod ν).real (⋃ ρ ∈ (Finset.univ : Finset (Fin R)), {q | q.1 ∈ W (q.2 ρ).src}) ≤ R * (Cx / n8) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun ρ _ => p3 ρ).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsub : {q : (Pt K b → Z) × (Fin R → Round K b) | θ < |S.twoPassVhat T h q.1 q.2 - (S.toCV T).sampledVhat true h q.1 q.2|}
      ⊆ ({q | q.1 ∈ U} ∪ ⋃ ρ ∈ (Finset.univ : Finset (Fin R)), {q | q.1 ∈ W (q.2 ρ).src}) ∪ {q | 1 / (2 * (R : ℝ)) < Φ q.1 q.2} := by
    rintro ⟨x, ω⟩ hq
    by_contra hcon
    rw [Set.mem_union, Set.mem_union, not_or, not_or] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, Finset.mem_univ, exists_prop, true_and] at h1 h2 h3
    have h4 : ∀ ρ, D x (ω ρ) ≤ θ := by
      intro ρ
      by_contra h5
      have h6 : F x (ω ρ) = 1 := by
        have h7 : F x (ω ρ) = if θ < D x (ω ρ) then (1 : ℝ) else 0 :=
          Set.indicator_of_mem (by rw [Set.mem_compl_iff, Set.mem_union, not_or]; exact ⟨h1, h2 ρ⟩) _
        rw [h7, ite_eq_left (not_le.1 h5)]
      have h8 : 1 ≤ ∑ ρ, F x (ω ρ) := by
        rw [← h6]; exact Finset.single_le_sum (f := fun ρ => F x (ω ρ)) (fun ρ _ => hF0 x _) (Finset.mem_univ ρ)
      refine h3 (lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right h8 hR0.le))
      exact one_div_lt_one_div_of_lt hR0 (by linarith)
    refine absurd (show θ < |S.twoPassVhat T h x ω - (S.toCV T).sampledVhat true h x ω| from hq) (not_lt.2 ?_)
    unfold GDSpec.twoPassVhat CVArray.sampledVhat CVArray.avgReading
    rw [add_sub_add_left_eq_sub, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ρ _ => h4 ρ).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  rw [← hθ]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add p2 p4)) p1).trans (le_of_eq ?_)))
  ring

end

/-- Bookkeeping: the exceptional events of all rounds together are below the main error. -/
theorem exceptional_rounds_le {n R Cx Cω a : ℝ} (m : ℕ) (hn : 4 ≤ n) (hRn : R ≤ n) (hCx : 0 ≤ Cx) (ha : 1 / √n ≤ a) :
    ((2 * (m : ℝ) + 3) * Cx + 2 * Cω) / n ^ 8 + R * (Cx / n ^ 8) ≤ ((2 * (m : ℝ) + 4) * Cx + 2 * |Cω|) * a := by
  have hn1 : 1 ≤ n := by linarith
  have hs : 0 < √n := Real.sqrt_pos.mpr (by linarith)
  have q1 : √n ≤ n := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have q4 : n * √n ≤ n ^ 8 := by
    calc n * √n ≤ n * n := mul_le_mul_of_nonneg_left q1 (by linarith)
      _ = n ^ 2 := by ring
      _ ≤ n ^ 8 := pow_le_pow_right₀ hn1 (by norm_num)
  have q6 : 2 * Cω ≤ 2 * |Cω| := by linarith [le_abs_self Cω]
  have q8 : R * Cx ≤ n * Cx := mul_le_mul_of_nonneg_right hRn hCx
  have q9 : 0 ≤ (2 * (m : ℝ) + 3) * Cx + 2 * |Cω| := by positivity
  have q10 : (2 * (m : ℝ) + 3) * Cx + 2 * |Cω| ≤ ((2 * (m : ℝ) + 3) * Cx + 2 * |Cω|) * n := le_mul_of_one_le_right q9 hn1
  have q7 : (2 * (m : ℝ) + 3) * Cx + 2 * Cω + R * Cx ≤ ((2 * (m : ℝ) + 4) * Cx + 2 * |Cω|) * n := by
    have e : ((2 * (m : ℝ) + 4) * Cx + 2 * |Cω|) * n = ((2 * (m : ℝ) + 3) * Cx + 2 * |Cω|) * n + n * Cx := by ring
    rw [e]; linarith
  have q11 : n / n ^ 8 ≤ 1 / √n := by
    rw [div_le_div_iff₀ (by positivity) hs, one_mul]; exact q4
  have q12 : 0 ≤ (2 * (m : ℝ) + 4) * Cx + 2 * |Cω| := by positivity
  calc ((2 * (m : ℝ) + 3) * Cx + 2 * Cω) / n ^ 8 + R * (Cx / n ^ 8)
      = ((2 * (m : ℝ) + 3) * Cx + 2 * Cω + R * Cx) / n ^ 8 := by ring
    _ ≤ ((2 * (m : ℝ) + 4) * Cx + 2 * |Cω|) * n / n ^ 8 := div_le_div_of_nonneg_right q7 (by positivity)
    _ = ((2 * (m : ℝ) + 4) * Cx + 2 * |Cω|) * (n / n ^ 8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (q11.trans ha) q12

/-- Bookkeeping: the terms of the error bound are collected in one constant. -/
theorem two_pass_bookkeeping {C₂ C₃ C₄ C₅ p q a c d δ : ℝ} (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃) (h4 : 0 ≤ C₄) (h5 : 0 ≤ C₅)
    (hpq : p ≤ q) (hq : 0 ≤ q) (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hδ : δ ≤ C₄ * a) :
    C₂ * (p * a + q * c + C₃ * d) + δ ≤ (C₂ * (q + C₃) + C₄ + C₅) * (a + c + d) := by
  have e1 : (C₂ * (q + C₃) + C₄ + C₅) * (a + c + d) = C₂ * (q * a + q * c + C₃ * d) + C₄ * a
      + (C₂ * C₃ * (a + c) + C₂ * q * d + C₄ * (c + d) + C₅ * (a + c + d)) := by ring
  have h6 : C₂ * (p * a + q * c + C₃ * d) ≤ C₂ * (q * a + q * c + C₃ * d) :=
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hpq ha) le_rfl) le_rfl) h2
  have h7 : 0 ≤ C₂ * C₃ * (a + c) + C₂ * q * d + C₄ * (c + d) + C₅ * (a + c + d) := by positivity
  rw [e1]
  linarith

/-- **Two linear passes per fold are enough, for any number of training steps.** The variance estimate `S.twoPassVhat T h` uses, in
each of `R` rounds, one forward and one reverse linear pass through each of the `K` stored runs, with `h` randomly signed sources per
fold (`GDSpec.sampledForm_two_pass`); no model is refitted. For stable training whose linearised steps are under control for every
group of removed points, and true variance at least `c₀ > 0`, the coverage error is at most
`C (Λ⁴⁴ lg¹² / √n + Λ⁸⁸ lg²⁴ / (R h) + Λ¹⁶ lg⁶ √(h / b))` with `lg = log (e n (T + 1))`, and `C` does not depend on the number of
steps, the schedules, the initial value, the number of parameters or the data law. With one round and `h` of order `n^{1/3}` the
error is of order `n^{-1/3}` up to logarithms; with `h` fixed and `R` of order `√n` it is of order `n^{-1/2}` up to logarithms. -/
theorem stable_training_two_pass_interval (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Λ : ℝ), 2 ≤ b →
        S.StableTraining P T A ϱ Cx Cω Λ m →
        (sampleLaw K b P).real {x | ¬ ∀ k, S.StableSteps T Λ x k} ≤ Cω / ((K : ℝ) * b) ^ 8 →
        c₀ ≤ (S.toCV T).s2 P →
        ∀ (h R : ℕ), 1 ≤ h → h ≤ b → 1 ≤ R → R ≤ K * b → ∀ z α : ℝ, IsTwoSided z α →
          |((sampleLaw K b P).prod (Round.lawR K b h R)).real
              {q | |√((K : ℝ) * b) * ((S.toCV T).Rhat q.1 - (S.toCV T).Rbar P q.1)|
                ≤ z * √(S.twoPassVhat T h q.1 q.2)} - (1 - α)|
            ≤ C * (Λ ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b)
              + Λ ^ 88 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 24 / ((R : ℝ) * h)
              + Λ ^ 16 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 6 * √((h : ℝ) / b)) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, H⟩ := deletionTables_of_stableTraining.{u, v, w} A ϱ Cx m
  obtain ⟨C₂, hC₂, H₂⟩ := any_learner_sampled_interval_approx.{u} K hK A c₀ ((2 * m + 2) * Cx + Cω) hc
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
  have hC₅1 : 1 ≤ C₅ := by
    have : 0 ≤ 40800 * G ^ 16 * M := by positivity
    linarith
  refine ⟨C₂ * (C₁ ^ 8 + C₃) + C₄ + C₅, by positivity, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T Λ hb hS hst hs2 h R hh hhb hR hRn z α hz
  have := Round.isProbabilityMeasure_lawR (K := K) hhb R
  have hCx := hS.reading.nonneg
  have hlog := (one_le_log_size hK hb T).1
  have hn4 := four_le_size hK hb
  have hΛ := hS.one_le
  rw [max_eq_left hCx] at hM hC₃ hC₄
  have hRn' : (R : ℝ) ≤ (K : ℝ) * b := by exact_mod_cast hRn
  set n : ℝ := (K : ℝ) * b with hn
  set lg := Real.log (Real.exp 1 * (n * (T + 1))) with hlg
  have hs : 0 < √n := Real.sqrt_pos.mpr (by linarith)
  have hlg0 : 0 < lg := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hy0 : 0 < (h : ℝ) / b := by positivity
  set a := Λ ^ 44 * lg ^ 12 / √n with ha
  set c := Λ ^ 88 * lg ^ 24 / ((R : ℝ) * h) with hcd
  set d := Λ ^ 16 * lg ^ 6 * √((h : ℝ) / b) with hd
  have ha0 : 0 ≤ a := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hd0 : 0 ≤ d := by positivity
  by_cases hsmall : C₅ * Λ ^ 6 * lg ≤ √n
  · have s1 : C₀ * Λ ^ 6 * lg ≤ √n := by
      refine le_trans ?_ hsmall
      have : 0 ≤ 40800 * G ^ 16 * M := by positivity
      gcongr; linarith
    have s2 : 40800 * G ^ 16 * M * Λ ^ 6 * lg ≤ √n := by
      refine le_trans ?_ hsmall
      gcongr; linarith
    obtain ⟨D⟩ := H Z Θ E P K b S T Cω c₀ Λ hK hb hS hs2 s1
    rw [hM] at s2
    have hclose := prob_not_twoPass_close_le hK hb hS hst (fun p q => ((S.toCV T).bm_delTable D.bdd p q).1) s2 hh hhb hR hRn
    rw [← hC₃, ← hd] at hclose
    have hθ : 0 ≤ C₃ * d := by positivity
    refine (H₂ Z P b (S.toCV T) _ hb D true h R hh hhb hR (fun q => S.twoPassVhat T h q.1 q.2) _ _ hθ hclose z α hz).trans ?_
    have e1 : (C₁ * Λ ^ 11 * lg ^ 3) ^ 4 / √n = C₁ ^ 4 * a := by rw [ha]; ring
    have e2 : (C₁ * Λ ^ 11 * lg ^ 3) ^ 8 / ((R : ℝ) * h) = C₁ ^ 8 * c := by rw [hcd]; ring
    rw [e1, e2]
    -- the exceptional events
    have h1 : ((2 * (m : ℝ) + 3) * Cx + 2 * (Cω + 8)) / n ^ 8 + R * (Cx / n ^ 8) ≤ C₄ * a := by
      rw [hC₄]
      refine exceptional_rounds_le m hn4 hRn' hCx (div_le_div_of_nonneg_right ?_ hs.le)
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ) (one_le_pow₀ hlog)
    have h3 : C₁ ^ 4 ≤ C₁ ^ 8 := pow_le_pow_right₀ hC₁ (by norm_num)
    have hC₃0 : 0 ≤ C₃ := zero_le_one.trans hC₃1
    exact two_pass_bookkeeping hC₂ hC₃0 hC₄0 (zero_le_one.trans hC₅1) h3 (by positivity) ha0 hc0 hd0 h1
  · refine (abs_prob_sub_le_one _ _ hz).trans ((one_le_rate hC₅1 hΛ hlog hs hsmall).trans ?_)
    have e1 : C₅ * Λ ^ 44 * lg ^ 12 / √n = C₅ * a := by rw [ha]; ring
    rw [e1]
    have h1 : 0 ≤ C₂ * (C₁ ^ 8 + C₃) + C₄ := by positivity
    calc C₅ * a ≤ C₅ * (a + c + d) := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end CVNet
