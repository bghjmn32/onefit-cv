import ZO.Ideal
/-! # The ideal world: from the hard side to the easy side -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

/-- The image of an interval rule in standardised coordinates (both ends relaxed by `η`); it is
empty when `A > B`. -/
def Ibig (K b : ℕ) (θ η : ℝ) (A B : (Fin K → ℕ) → ℝ) (N : Fin K → ℕ) : Set ℝ :=
  {y | A N ≤ B N ∧ y ∈ Icc (θ * (K * b) * (hatN K b N - B N) - η) (θ * (K * b) * (hatN K b N - A N) + η)}

lemma Ibig_of_le {K b : ℕ} {θ η : ℝ} {A B : (Fin K → ℕ) → ℝ} {N : Fin K → ℕ} (h : A N ≤ B N) :
    Ibig K b θ η A B N = Icc (θ * (K * b) * (hatN K b N - B N) - η) (θ * (K * b) * (hatN K b N - A N) + η) := by
  ext y; simp [Ibig, h]

lemma Ibig_of_not {K b : ℕ} {θ η : ℝ} {A B : (Fin K → ℕ) → ℝ} {N : Fin K → ℕ} (h : ¬ A N ≤ B N) :
    Ibig K b θ η A B N = ∅ := by
  ext y; simp [Ibig, h]

lemma measurableSet_Ibig {K b : ℕ} {θ η : ℝ} (A B : (Fin K → ℕ) → ℝ) (N : Fin K → ℕ) :
    MeasurableSet (Ibig K b θ η A B N) := by
  by_cases h : A N ≤ B N
  · rw [Ibig_of_le h]; exact measurableSet_Icc
  · rw [Ibig_of_not h]; exact .empty

section
variable {K b : ℕ} {p θ τ ε δ η s : ℝ} {v : ℝ≥0} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {ζ : Ξ → Pt K b → ℝ} {L : Ξ → ℝ}

lemma count_dev (h : Base K b p θ τ ε v Q ζ L) (hs : 0 < s) (hps : b * p ≤ s ^ 2) {c : ℕ} (hc : |b * p - c| ≤ 1)
    (t : Fin K) : Integrable (fun ξ => |(Nct (ζ ξ) t : ℝ) - c|) Q ∧ ∫ ξ, |(Nct (ζ ξ) t : ℝ) - c| ∂Q ≤ s + 1 := by
  have mN : Measurable fun ξ => (Nct (ζ ξ) t : ℝ) :=
    (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp
      ((measurable_pi_apply t).comp (measurable_Nct.comp h.meas))
  have bd : ∀ ξ, |(Nct (ζ ξ) t : ℝ)| ≤ b := fun ξ => by
    rw [abs_of_nonneg (Nat.cast_nonneg _), cast_Nct (h.two ξ)]
    refine (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (sum_abs_le h ξ (t, i))).trans ?_
    simp
  have i0 : Integrable (fun ξ => (Nct (ζ ξ) t : ℝ)) Q :=
    Integrable.of_bound mN.aestronglyMeasurable b (Eventually.of_forall bd)
  have i1 : Integrable (fun ξ => |(Nct (ζ ξ) t : ℝ) - c|) Q := (i0.sub (integrable_const _)).abs
  refine ⟨i1, ?_⟩
  have i2 : Integrable (fun ξ => ((Nct (ζ ξ) t : ℝ) - b * p) ^ 2) Q := by
    refine Integrable.of_bound ((mN.sub_const _).pow_const 2).aestronglyMeasurable ((b + |b * p|) ^ 2)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have : |(Nct (ζ ξ) t : ℝ) - b * p| ≤ b + |b * p| := (abs_sub _ _).trans (by gcongr; exact bd ξ)
    gcongr
  have fold : ∫ ξ, ((Nct (ζ ξ) t : ℝ) - b * p) ^ 2 ∂Q ≤ s ^ 2 := by
    refine le_trans (le_of_eq ?_) ((h.fold t).trans hps)
    exact integral_congr_ae (Eventually.of_forall fun ξ => by simp only [cast_Nct (h.two ξ)])
  have ptw : ∀ ξ, |(Nct (ζ ξ) t : ℝ) - c| ≤ (2 * s)⁻¹ * ((Nct (ζ ξ) t : ℝ) - b * p) ^ 2 + (s / 2 + 1) := fun ξ => by
    set y := (Nct (ζ ξ) t : ℝ) - b * p with hy
    have h1 : |(Nct (ζ ξ) t : ℝ) - c| ≤ |y| + 1 := by
      have : (Nct (ζ ξ) t : ℝ) - c = y + (b * p - c) := by rw [hy]; ring
      rw [this]; exact (abs_add_le _ _).trans (by gcongr)
    have h2 : |y| ≤ (2 * s)⁻¹ * y ^ 2 + s / 2 := by
      have : 0 ≤ (|y| - s) ^ 2 := sq_nonneg _
      have e : (2 * s)⁻¹ * y ^ 2 + s / 2 - |y| = (2 * s)⁻¹ * (|y| - s) ^ 2 := by
        rw [← sq_abs y]; field_simp; ring
      have : 0 ≤ (2 * s)⁻¹ * (|y| - s) ^ 2 := by positivity
      linarith
    linarith
  calc ∫ ξ, |(Nct (ζ ξ) t : ℝ) - c| ∂Q
      ≤ ∫ ξ, ((2 * s)⁻¹ * ((Nct (ζ ξ) t : ℝ) - b * p) ^ 2 + (s / 2 + 1)) ∂Q :=
        integral_mono i1 ((i2.const_mul _).add (integrable_const _)) ptw
    _ = (2 * s)⁻¹ * ∫ ξ, ((Nct (ζ ξ) t : ℝ) - b * p) ^ 2 ∂Q + (s / 2 + 1) := by
        rw [integral_add (i2.const_mul _) (integrable_const _), integral_const_mul]; simp
    _ ≤ (2 * s)⁻¹ * s ^ 2 + (s / 2 + 1) := by gcongr
    _ = s + 1 := by field_simp; ring

lemma flat_avg (h : Base K b p θ τ ε v Q ζ L) (hs : 0 < s) (hps : b * p ≤ s ^ 2) {c : ℕ} (hc : |b * p - c| ≤ 1)
    (d0 : 0 < δ) :
    ∫⁻ ξ, ENNReal.ofReal (∑ t, |(Nct (ζ ξ) t : ℝ) - c| / (δ * (b + 1))) ∂Q
      ≤ ENNReal.ofReal (K * (s + 1) / (δ * (b + 1))) := by
  have hd : 0 < δ * ((b : ℝ) + 1) := by positivity
  have i : Integrable (fun ξ => ∑ t : Fin K, |(Nct (ζ ξ) t : ℝ) - c| / (δ * (b + 1))) Q :=
    integrable_finsetSum _ fun t _ => (count_dev h hs hps hc t).1.div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun ξ => Finset.sum_nonneg fun t _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_finsetSum _ fun t _ => (count_dev h hs hps hc t).1.div_const _]
  calc ∑ t : Fin K, ∫ ξ, |(Nct (ζ ξ) t : ℝ) - c| / (δ * (b + 1)) ∂Q ≤ ∑ _t : Fin K, (s + 1) / (δ * (b + 1)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [integral_div]; gcongr; exact (count_dev h hs hps hc t).2
    _ = _ := by simp; ring

lemma measurable_shift (δ : ℝ) (h : Fin K → ℕ) : Measurable fun (υ : Smo K b) t => Mct δ υ t + h t :=
  Measurable.of_eval fun t => (((measurable_pi_apply t).comp (measurable_Mct (K := K) (b := b) δ))).add_const _

lemma swap_le (d0 : 0 < δ) (d1 : δ ≤ 1) (h h' : Fin K → ℕ) {f : (Fin K → ℕ) → ℝ≥0∞} (hf : ∀ N, f N ≤ 1) :
    ∫⁻ υ, f (fun t => Mct δ υ t + h t) ∂smoLaw K b ≤ ∫⁻ υ, f (fun t => Mct δ υ t + h' t) ∂smoLaw K b
      + ENNReal.ofReal (∑ t, |(h t : ℝ) - h' t| / (δ * (b + 1))) := by
  have i1 : ∀ h : Fin K → ℕ, IsProbabilityMeasure ((smoLaw K b).map fun υ t => Mct δ υ t + h t) := fun h =>
    (Measure.isProbabilityMeasure_map_iff (measurable_shift δ h).aemeasurable).2 inferInstance
  have := (flat K b d0 d1 h h').lintegral_le (f := f) .of_discrete hf
  rwa [lintegral_map .of_discrete (measurable_shift δ h), lintegral_map .of_discrete (measurable_shift δ h')] at this

theorem cover_le (h : Base K b p θ τ ε v Q ζ L) (hK : 0 < K) (hb : 0 < b) (p0 : 0 ≤ p) (hθ : 0 < θ)
    (d0 : 0 < δ) (d1 : δ ≤ 1) (hη : 0 < η) (hsm : θ * (b * p * δ * K) ≤ η / 3) (hs : 0 < s)
    (hps : b * p ≤ s ^ 2) {c : ℕ} (hc : |b * p - c| ≤ 1) (hε : 0 ≤ ε) (A B : (Fin K → ℕ) → ℝ) :
    (Q.prod (smoLaw K b)) {w | A (Nct (eTab δ (ζ w.1) w.2)) ≤ avg (rTab δ p w.2)
        ∧ avg (rTab δ p w.2) ≤ B (Nct (eTab δ (ζ w.1) w.2))}
      ≤ ∫⁻ υ, gaussianReal 0 v (Ibig K b θ η A B fun t => Mct δ υ t + c) ∂smoLaw K b
        + ENNReal.ofReal ((K * b * δ * p + 9 * θ ^ 2 * K ^ 2 * b * δ / η ^ 2 + 9 * τ / η ^ 2)
          + K * (s + 1) / (δ * (b + 1)) + ε) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : 0 < θ * (K * b) := by positivity
  have τ0 : 0 ≤ τ := (integral_nonneg fun ξ => sq_nonneg _).trans h.near
  have cp := close_prob h hK hb p0 hθ.le d0.le d1 hη hsm
  set bad : Set (Ξ × Smo K b) := {w | clash δ (ζ w.1) w.2 ∨
        η < |θ * (K * b) * (hatN K b (Nct (eTab δ (ζ w.1) w.2)) - avg (rTab δ p w.2)) - L w.1|} with hbad
  let G : Set (Ξ × Smo K b) := {w | L w.1 ∈ Ibig K b θ η A B fun t => Mct δ w.2 t + Nct (ζ w.1) t}
  have sub : {w : Ξ × Smo K b | A (Nct (eTab δ (ζ w.1) w.2)) ≤ avg (rTab δ p w.2)
        ∧ avg (rTab δ p w.2) ≤ B (Nct (eTab δ (ζ w.1) w.2))} ⊆ bad ∪ G := by
    rintro w ⟨h1, h2⟩
    by_cases hw : w ∈ bad
    · exact Or.inl hw
    · refine Or.inr ?_
      have hw' : ¬ (clash δ (ζ w.1) w.2 ∨
        η < |θ * (K * b) * (hatN K b (Nct (eTab δ (ζ w.1) w.2)) - avg (rTab δ p w.2)) - L w.1|) := hw
      push Not at hw'
      obtain ⟨n1, n2⟩ := hw'
      have e := Nct_eTab n1
      show L w.1 ∈ Ibig K b θ η A B fun t => Mct δ w.2 t + Nct (ζ w.1) t
      rw [← e]
      have n3 := abs_le.1 n2
      have a1 := mul_le_mul_of_nonneg_left h1 hn.le
      have a2 := mul_le_mul_of_nonneg_left h2 hn.le
      refine ⟨h1.trans h2, ?_, ?_⟩
      · rw [mul_sub] at n3 ⊢; linarith [n3.1, n3.2]
      · rw [mul_sub] at n3 ⊢; linarith [n3.1, n3.2]
  have mI : ∀ c' : Ξ → Fin K → ℕ, Measurable c' →
      MeasurableSet {w : Ξ × Smo K b | L w.1 ∈ Ibig K b θ η A B fun t => Mct δ w.2 t + c' w.1 t} := fun c' hc' => by
    have mN : Measurable fun w : Ξ × Smo K b => ((fun t => Mct δ w.2 t + c' w.1 t : Fin K → ℕ), L w.1) := by
      refine Measurable.prodMk (Measurable.of_eval fun t => ?_) (h.measL.comp measurable_fst)
      exact ((measurable_pi_apply t).comp ((measurable_Mct δ).comp measurable_snd)).add
        ((measurable_pi_apply t).comp (hc'.comp measurable_fst))
    have mJ : MeasurableSet {q : (Fin K → ℕ) × ℝ | q.2 ∈ Ibig K b θ η A B q.1} := by
      have : {q : (Fin K → ℕ) × ℝ | q.2 ∈ Ibig K b θ η A B q.1} = ⋃ N, {N} ×ˢ Ibig K b θ η A B N := by
        ext ⟨N, y⟩; simp
      rw [this]
      exact .iUnion fun N => (measurableSet_singleton N).prod (measurableSet_Ibig A B N)
    exact mN mJ
  have mG : MeasurableSet G := mI (fun ξ => Nct (ζ ξ)) (measurable_Nct.comp h.meas)
  have mG' : MeasurableSet {w : Ξ × Smo K b | L w.1 ∈ Ibig K b θ η A B fun t => Mct δ w.2 t + c} :=
    mI (fun _ _ => c) measurable_const
  have main : (Q.prod (smoLaw K b)) G ≤ ∫⁻ υ, gaussianReal 0 v (Ibig K b θ η A B fun t => Mct δ υ t + c) ∂smoLaw K b
      + ENNReal.ofReal ε + ENNReal.ofReal (K * (s + 1) / (δ * (b + 1))) := by
    rw [Measure.prod_apply mG]
    have step : ∀ ξ, smoLaw K b (Prod.mk ξ ⁻¹' G)
        ≤ smoLaw K b (Prod.mk ξ ⁻¹' {w : Ξ × Smo K b | L w.1 ∈ Ibig K b θ η A B fun t => Mct δ w.2 t + c})
          + ENNReal.ofReal (∑ t, |(Nct (ζ ξ) t : ℝ) - c| / (δ * (b + 1))) := fun ξ => by
      have := swap_le (K := K) (b := b) d0 d1 (Nct (ζ ξ)) (fun _ => c)
        (f := fun N => (Ibig K b θ η A B N).indicator 1 (L ξ)) (fun N => indicator_le_self' (fun _ _ => zero_le_one) _)
      have e : ∀ h : Fin K → ℕ, ∫⁻ υ, (Ibig K b θ η A B fun t => Mct δ υ t + h t).indicator (1 : ℝ → ℝ≥0∞) (L ξ) ∂smoLaw K b
          = smoLaw K b {υ | L ξ ∈ Ibig K b θ η A B fun t => Mct δ υ t + h t} := fun h => by
        have ms : MeasurableSet {υ : Smo K b | L ξ ∈ Ibig K b θ η A B fun t => Mct δ υ t + h t} := by
          have : MeasurableSet {N : Fin K → ℕ | L ξ ∈ Ibig K b θ η A B N} := .of_discrete
          exact (measurable_shift (b := b) δ h) this
        rw [← lintegral_indicator_one ms]
        exact lintegral_congr fun υ => rfl
      rw [e, e] at this
      exact this
    refine (lintegral_mono step).trans ?_
    rw [lintegral_add_left (measurable_measure_prodMk_left mG'), ← Measure.prod_apply mG']
    refine add_le_add ?_ (flat_avg h hs hps hc d0)
    rw [Measure.prod_apply_symm mG']
    calc ∫⁻ υ, Q ((fun ξ => (ξ, υ)) ⁻¹' {w : Ξ × Smo K b | L w.1 ∈ Ibig K b θ η A B fun t => Mct δ w.2 t + c}) ∂smoLaw K b
        ≤ ∫⁻ υ, (gaussianReal 0 v (Ibig K b θ η A B fun t => Mct δ υ t + c) + ENNReal.ofReal ε) ∂smoLaw K b := by
          refine lintegral_mono fun υ => ?_
          show Q {ξ | L ξ ∈ Ibig K b θ η A B fun t => Mct δ υ t + c} ≤ _
          by_cases hAB : A (fun t => Mct δ υ t + c) ≤ B (fun t => Mct δ υ t + c)
          · rw [Ibig_of_le hAB]
            have := h.clt _ _ (show θ * (K * b) * (hatN K b (fun t => Mct δ υ t + c) - B (fun t => Mct δ υ t + c)) - η
              ≤ θ * (K * b) * (hatN K b (fun t => Mct δ υ t + c) - A (fun t => Mct δ υ t + c)) + η by
                have := mul_le_mul_of_nonneg_left hAB hn.le
                rw [mul_sub, mul_sub]; linarith)
            rw [← ENNReal.ofReal_toReal (measure_ne_top Q _),
              ← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 v) _), ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε]
            exact ENNReal.ofReal_le_ofReal this
          · rw [Ibig_of_not hAB]; simp
      _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ((add_le_add cp main).trans (le_of_eq ?_)))
  have p1 : 0 ≤ K * b * δ * p + 9 * θ ^ 2 * K ^ 2 * b * δ / η ^ 2 + 9 * τ / η ^ 2 := by positivity
  have p2 : 0 ≤ K * (s + 1) / (δ * ((b : ℝ) + 1)) := by positivity
  rw [ENNReal.ofReal_add (by positivity) hε, ENNReal.ofReal_add p1 p2]
  ring

theorem easy_ge (h : Base K b p θ τ ε v Q ζ L) (p0 : 0 ≤ p) (d0 : 0 < δ) (d1 : δ ≤ 1) (hs : 0 < s)
    (hps : b * p ≤ s ^ 2) {c : ℕ} (hc : |b * p - c| ≤ 1) {f : (Fin K → ℕ) → ℝ≥0∞} (hf : ∀ N, f N ≤ 1) :
    ∫⁻ υ, f (fun t => Mct δ υ t + c) ∂smoLaw K b
      ≤ ∫⁻ w, f (Nct (eTab δ (ζ w.1) w.2)) ∂Q.prod (smoLaw K b)
        + ENNReal.ofReal (K * b * δ * p + K * (s + 1) / (δ * (b + 1))) := by
  have mc : MeasurableSet {w : Ξ × Smo K b | clash δ (ζ w.1) w.2} := by
    have : {w : Ξ × Smo K b | clash δ (ζ w.1) w.2}
        = ⋃ i : Pt K b, {w | (w.2 i.1).2 i.2 ≤ δ * (w.2 i.1).1} ∩ {w | ζ w.1 i = 1} := by
      ext w; simp [clash]
    rw [this]
    refine .iUnion fun i => (measurableSet_le (by fun_prop) (by fun_prop)).inter ?_
    exact ((measurable_pi_apply i).comp (h.meas.comp measurable_fst)) (measurableSet_singleton 1)
  have mB : Measurable fun w : Ξ × Smo K b => f fun t => Mct δ w.2 t + Nct (ζ w.1) t := by
    refine (Measurable.of_discrete (f := f)).comp (Measurable.of_eval fun t => ?_)
    exact ((measurable_pi_apply t).comp ((measurable_Mct δ).comp measurable_snd)).add
      ((measurable_pi_apply t).comp (measurable_Nct.comp (h.meas.comp measurable_fst)))
  have p1 : 0 ≤ K * b * δ * p := by positivity
  have p2 : 0 ≤ K * (s + 1) / (δ * ((b : ℝ) + 1)) := by positivity
  calc ∫⁻ υ, f (fun t => Mct δ υ t + c) ∂smoLaw K b
      = ∫⁻ _ξ, ∫⁻ υ, f (fun t => Mct δ υ t + c) ∂smoLaw K b ∂Q := by simp
    _ ≤ ∫⁻ ξ, (∫⁻ υ, f (fun t => Mct δ υ t + Nct (ζ ξ) t) ∂smoLaw K b
          + ENNReal.ofReal (∑ t, |(Nct (ζ ξ) t : ℝ) - c| / (δ * (b + 1)))) ∂Q := by
        refine lintegral_mono fun ξ => ?_
        have := swap_le (K := K) (b := b) d0 d1 (fun _ => c) (Nct (ζ ξ)) hf
        simp_rw [abs_sub_comm (c : ℝ)] at this
        exact this
    _ = ∫⁻ w, f (fun t => Mct δ w.2 t + Nct (ζ w.1) t) ∂Q.prod (smoLaw K b)
          + ∫⁻ ξ, ENNReal.ofReal (∑ t, |(Nct (ζ ξ) t : ℝ) - c| / (δ * (b + 1))) ∂Q := by
        rw [lintegral_add_left mB.lintegral_prod_right', lintegral_prod _ mB.aemeasurable]
    _ ≤ (∫⁻ w, f (Nct (eTab δ (ζ w.1) w.2)) ∂Q.prod (smoLaw K b) + ENNReal.ofReal (K * b * δ * p))
          + ENNReal.ofReal (K * (s + 1) / (δ * (b + 1))) := by
        refine add_le_add ?_ (flat_avg h hs hps hc d0)
        calc ∫⁻ w, f (fun t => Mct δ w.2 t + Nct (ζ w.1) t) ∂Q.prod (smoLaw K b)
            ≤ ∫⁻ w, (f (Nct (eTab δ (ζ w.1) w.2)) + {w : Ξ × Smo K b | clash δ (ζ w.1) w.2}.indicator 1 w)
                ∂Q.prod (smoLaw K b) := by
              refine lintegral_mono fun w => ?_
              by_cases hw : clash δ (ζ w.1) w.2
              · rw [indicator_of_mem (show w ∈ {w : Ξ × Smo K b | clash δ (ζ w.1) w.2} from hw)]
                exact (hf _).trans (le_add_left le_rfl)
              · rw [Nct_eTab hw]; exact le_self_add
          _ = _ := by rw [lintegral_add_right _ (measurable_one.indicator mc), lintegral_indicator_one mc]
          _ ≤ _ := by gcongr; exact clash_prob h p0 d0.le
    _ = _ := by rw [ENNReal.ofReal_add p1 p2, add_assoc]

end

end PriceOfTable.ZO
