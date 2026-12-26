import ZO.World
/-! # The ideal world: coverage on the hard side -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

lemma cheb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Integrable (fun ω => X ω ^ 2) μ) {a s : ℝ} (ha : 0 < a) (hs : ∫ ω, X ω ^ 2 ∂μ ≤ s) :
    μ {ω | a < |X ω|} ≤ ENNReal.ofReal (s / a ^ 2) := by
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg (X ω)) hX (a ^ 2)
  have sub : {ω | a < |X ω|} ⊆ {ω | a ^ 2 ≤ X ω ^ 2} := fun ω hω => by
    have : a < |X ω| := hω
    show a ^ 2 ≤ X ω ^ 2
    rw [← sq_abs (X ω)]; gcongr
  refine (measure_mono sub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | a ^ 2 ≤ X ω ^ 2})]
  refine ENNReal.ofReal_le_ofReal ?_
  have ha2 : 0 < a ^ 2 := by positivity
  rw [le_div_iff₀ ha2, mul_comm]
  exact h.trans hs

lemma tvLe_apply {α : Type*} [MeasurableSpace α] {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (h : TVLe P Q ε) {S : Set α} (hS : MeasurableSet S) : P S ≤ Q S + ENNReal.ofReal ε := by
  have h1 := (abs_le.1 (h S hS)).2
  rw [← ENNReal.ofReal_toReal (measure_ne_top P S), ← ENNReal.ofReal_toReal (measure_ne_top Q S),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg h.nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [measureReal_def] at h1
  linarith

/-- The properties required of the base errors `ζ`: values in `{0,1}`, mean `p`, the variance of
the fold sums, total sum close to `L`, and `L` approximately normal. -/
structure Base (K b : ℕ) (p θ τ ε : ℝ) (v : ℝ≥0) {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ)
    (ζ : Ξ → Pt K b → ℝ) (L : Ξ → ℝ) : Prop where
  meas : Measurable ζ
  two : ∀ ξ i, ζ ξ i = 0 ∨ ζ ξ i = 1
  mean : ∀ i, ∫ ξ, ζ ξ i ∂Q = p
  fold : ∀ t, ∫ ξ, (∑ i, ζ ξ (t, i) - b * p) ^ 2 ∂Q ≤ b * p
  measL : Measurable L
  bddL : ∃ M, ∀ ξ, |L ξ| ≤ M
  near : ∫ ξ, (θ * (∑ i, ζ ξ i - K * b * p) - L ξ) ^ 2 ∂Q ≤ τ
  clt : ∀ l r, l ≤ r → Q.real {ξ | L ξ ∈ Icc l r} ≤ (gaussianReal 0 v).real (Icc l r) + ε
  clt' : ∀ l r, l ≤ r → (gaussianReal 0 v).real (Icc l r) ≤ Q.real {ξ | L ξ ∈ Icc l r} + ε

section
variable {K b : ℕ} {p θ τ ε δ η : ℝ} {v : ℝ≥0} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {ζ : Ξ → Pt K b → ℝ} {L : Ξ → ℝ}

lemma ae_smo : ∀ᵐ υ ∂smoLaw K b, ∀ t, 0 ≤ (υ t).1 ∧ (υ t).1 ≤ 1 := by
  rw [ae_all_iff]
  intro t
  have h : ∀ᵐ w ∂foldLaw b, 0 ≤ w.1 ∧ w.1 ≤ 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := unif) (ν := Measure.pi fun _ : Fin b => unif)).ae ae_unif
  exact (measurePreserving_eval (fun _ : Fin K => foldLaw b) t).quasiMeasurePreserving.ae h

lemma ae_smo' : ∀ᵐ w ∂Q.prod (smoLaw K b), ∀ t, 0 ≤ (w.2 t).1 ∧ (w.2 t).1 ≤ 1 :=
  (Measure.quasiMeasurePreserving_snd (μ := Q) (ν := smoLaw K b)).ae ae_smo

lemma sum_abs_le (h : Base K b p θ τ ε v Q ζ L) (ξ : Ξ) (i : Pt K b) : |ζ ξ i| ≤ 1 := by
  rcases h.two ξ i with h | h <;> simp [h]

lemma clash_prob (h : Base K b p θ τ ε v Q ζ L) (p0 : 0 ≤ p) (d0 : 0 ≤ δ) :
    (Q.prod (smoLaw K b)) {w | clash δ (ζ w.1) w.2} ≤ ENNReal.ofReal (K * b * δ * p) := by
  have sub : {w : Ξ × Smo K b | clash δ (ζ w.1) w.2}
      ⊆ ⋃ i : Pt K b, {ξ | ζ ξ i = 1} ×ˢ {υ : Smo K b | (υ i.1).2 i.2 ≤ δ * (υ i.1).1} := by
    rintro w ⟨i, h1, h2⟩
    exact mem_iUnion.2 ⟨i, h2, h1⟩
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have one : ∀ i : Pt K b, (Q.prod (smoLaw K b)) ({ξ | ζ ξ i = 1} ×ˢ {υ : Smo K b | (υ i.1).2 i.2 ≤ δ * (υ i.1).1})
      ≤ ENNReal.ofReal (δ * p) := fun i => by
    rw [Measure.prod_prod]
    have mi : Measurable fun ξ => ζ ξ i := (measurable_pi_apply i).comp h.meas
    have a : Q {ξ | ζ ξ i = 1} = ENNReal.ofReal p := by
      have ms : MeasurableSet {ξ | ζ ξ i = 1} := mi (measurableSet_singleton 1)
      rw [← ENNReal.ofReal_toReal (measure_ne_top Q {ξ | ζ ξ i = 1}), ← measureReal_def, ← integral_indicator_one ms,
        ← h.mean i]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      rcases h.two ξ i with hz | hz <;> simp [hz]
    have c : smoLaw K b {υ : Smo K b | (υ i.1).2 i.2 ≤ δ * (υ i.1).1} ≤ ENNReal.ofReal δ := by
      have e : {υ : Smo K b | (υ i.1).2 i.2 ≤ δ * (υ i.1).1}
          = (fun υ : Smo K b => υ i.1) ⁻¹' {w | w.2 i.2 ≤ δ * w.1} := rfl
      rw [e, smoLaw, (measurePreserving_eval (fun _ : Fin K => foldLaw b) i.1).measure_preimage
        (measurableSet_hit i.2).nullMeasurableSet]
      exact prob_hit d0 i.2
    rw [a, mul_comm δ p, ENNReal.ofReal_mul p0]
    gcongr
  refine (Finset.sum_le_sum fun i _ => one i).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1; push_cast; ring

/-- The smoothing count of one fold minus its conditional mean. -/
noncomputable def cen (b : ℕ) (δ : ℝ) (w : ℝ × (Fin b → ℝ)) : ℝ := (smo b δ w : ℝ) - b * (δ * w.1)

lemma measurable_cen : Measurable (cen b δ) := by
  have ms : Measurable fun w : ℝ × (Fin b → ℝ) => (smo b δ w : ℝ) :=
    (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp (measurable_smo b δ)
  unfold cen; fun_prop

lemma cen_bdd (d0 : 0 ≤ δ) (d1 : δ ≤ 1) : ∀ᵐ w ∂foldLaw b, |cen b δ w| ≤ 2 * b := by
  have := (Measure.quasiMeasurePreserving_fst (μ := unif) (ν := Measure.pi fun _ : Fin b => unif)).ae ae_unif
  filter_upwards [this] with w hw
  have h1 : (smo b δ w : ℝ) ≤ b := by
    unfold smo cnt
    push_cast
    calc ∑ i : Fin b, (if w.2 i ≤ δ * w.1 then (1 : ℝ) else 0) ≤ ∑ _i : Fin b, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
      _ = b := by simp
  have h0 : (0 : ℝ) ≤ smo b δ w := Nat.cast_nonneg _
  have h2 : 0 ≤ δ * w.1 := mul_nonneg d0 hw.1
  have h3 : δ * w.1 ≤ 1 := (mul_le_mul d1 hw.2 hw.1 zero_le_one).trans (by norm_num)
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have h4 : (b : ℝ) * (δ * w.1) ≤ b := by nlinarith
  have h5 : 0 ≤ (b : ℝ) * (δ * w.1) := by positivity
  unfold cen; rw [abs_le]; constructor <;> linarith

lemma integrable_cen (d0 : 0 ≤ δ) (d1 : δ ≤ 1) : Integrable (fun w => cen b δ w ^ 2) (foldLaw b) := by
  refine Integrable.of_bound (measurable_cen.pow_const 2).aestronglyMeasurable ((2 * b : ℝ) ^ 2)
    ((cen_bdd d0 d1).mono fun w hw => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; gcongr

lemma ev_fold (t : Fin K) : MeasurePreserving (fun υ : Smo K b => υ t) (smoLaw K b) (foldLaw b) :=
  measurePreserving_eval (fun _ : Fin K => foldLaw b) t

lemma integrable_cen' (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (t : Fin K) :
    Integrable (fun υ : Smo K b => cen b δ (υ t) ^ 2) (smoLaw K b) :=
  (ev_fold t).integrable_comp_of_integrable (g := fun w => cen b δ w ^ 2) (integrable_cen d0 d1)

lemma integral_cen' (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (t : Fin K) :
    ∫ υ : Smo K b, cen b δ (υ t) ^ 2 ∂smoLaw K b ≤ b * δ := by
  have h := integral_map (μ := smoLaw K b) (φ := fun υ : Smo K b => υ t) (measurable_pi_apply t).aemeasurable
    (f := fun w => cen b δ w ^ 2) (measurable_cen.pow_const 2).aestronglyMeasurable
  rw [(ev_fold t).map_eq] at h
  rw [← h]
  exact smo_sq d0 d1

lemma smooth_prob (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (hη : 0 < η) :
    smoLaw K b {υ | η / 3 < |θ * ∑ t, cen b δ (υ t)|}
      ≤ ENNReal.ofReal (9 * θ ^ 2 * K ^ 2 * b * δ / η ^ 2) := by
  have iS : Integrable (fun υ : Smo K b => θ ^ 2 * (K * ∑ t, cen b δ (υ t) ^ 2)) (smoLaw K b) :=
    ((integrable_finsetSum _ fun t _ => integrable_cen' d0 d1 t).const_mul _).const_mul _
  have ptw : ∀ υ : Smo K b, (θ * ∑ t, cen b δ (υ t)) ^ 2 ≤ θ ^ 2 * (K * ∑ t, cen b δ (υ t) ^ 2) := fun υ => by
    rw [mul_pow]
    have := sq_sum_le (Finset.univ : Finset (Fin K)) fun t => cen b δ (υ t)
    rw [Finset.card_univ, Fintype.card_fin] at this
    gcongr
  have mt : ∀ t : Fin K, Measurable fun υ : Smo K b => cen b δ (υ t) := fun t =>
    measurable_cen.comp (measurable_pi_apply t)
  have iX : Integrable (fun υ : Smo K b => (θ * ∑ t, cen b δ (υ t)) ^ 2) (smoLaw K b) := by
    refine iS.mono' ?_ (Eventually.of_forall fun υ => ?_)
    · have : Measurable fun υ : Smo K b => (θ * ∑ t, cen b δ (υ t)) ^ 2 := by fun_prop
      exact this.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ptw υ
  have hs : ∫ υ, (θ * ∑ t, cen b δ (υ t)) ^ 2 ∂smoLaw K b ≤ θ ^ 2 * K ^ 2 * b * δ := by
    refine (integral_mono iX iS ptw).trans ?_
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun t _ => integrable_cen' d0 d1 t]
    calc θ ^ 2 * (K * ∑ t : Fin K, ∫ υ, cen b δ (υ t) ^ 2 ∂smoLaw K b) ≤ θ ^ 2 * (K * ∑ _t : Fin K, (b * δ : ℝ)) := by
          gcongr with t _; exact integral_cen' d0 d1 t
      _ = _ := by simp; ring
  refine (cheb iX (a := η / 3) (by positivity) hs).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  field_simp; ring

lemma close_prob (h : Base K b p θ τ ε v Q ζ L) (hK : 0 < K) (hb : 0 < b) (p0 : 0 ≤ p) (hθ : 0 ≤ θ)
    (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (hη : 0 < η) (hsm : θ * (b * p * δ * K) ≤ η / 3) :
    (Q.prod (smoLaw K b)) {w | clash δ (ζ w.1) w.2 ∨
        η < |θ * (K * b) * (hatN K b (Nct (eTab δ (ζ w.1) w.2)) - avg (rTab δ p w.2)) - L w.1|}
      ≤ ENNReal.ofReal (K * b * δ * p + 9 * θ ^ 2 * K ^ 2 * b * δ / η ^ 2 + 9 * τ / η ^ 2) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  let X : Ξ → ℝ := fun ξ => θ * (∑ i, ζ ξ i - K * b * p) - L ξ
  have mζ : ∀ i, Measurable fun ξ => ζ ξ i := fun i => (measurable_pi_apply i).comp h.meas
  have mX : Measurable X := by
    have := h.measL
    simp only [X]; fun_prop
  obtain ⟨M, hM⟩ := h.bddL
  have bX : ∀ ξ, |X ξ| ≤ θ * (K * b + |K * b * p|) + M := fun ξ => by
    have h1 : |∑ i, ζ ξ i| ≤ K * b := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => sum_abs_le h ξ i).trans ?_)
      simp
    calc |X ξ| ≤ |θ * (∑ i, ζ ξ i - K * b * p)| + |L ξ| := abs_sub _ _
      _ ≤ θ * (K * b + |K * b * p|) + M := by
          rw [abs_mul, abs_of_nonneg hθ]
          gcongr
          · exact (abs_sub _ _).trans (by gcongr)
          · exact hM ξ
  have iX : Integrable (fun ξ => X ξ ^ 2) Q := by
    refine Integrable.of_bound (mX.pow_const 2).aestronglyMeasurable ((θ * (K * b + |K * b * p|) + M) ^ 2)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have := bX ξ
    gcongr
  have c1 := clash_prob (δ := δ) h p0 d0
  have c2 := smooth_prob (K := K) (b := b) (θ := θ) d0 d1 hη
  have c3 := cheb iX (a := η / 3) (by positivity) h.near
  let S2 : Set (Smo K b) := {υ | η / 3 < |θ * ∑ t, cen b δ (υ t)|}
  let S3 : Set Ξ := {ξ | η / 3 < |X ξ|}
  have sub : {w : Ξ × Smo K b | clash δ (ζ w.1) w.2 ∨
        η < |θ * (K * b) * (hatN K b (Nct (eTab δ (ζ w.1) w.2)) - avg (rTab δ p w.2)) - L w.1|}
      ≤ᵐ[Q.prod (smoLaw K b)] ({w | clash δ (ζ w.1) w.2} ∪ univ ×ˢ S2) ∪ S3 ×ˢ univ := by
    filter_upwards [ae_smo' (Q := Q) (K := K) (b := b)] with w hw hbad
    by_contra hne
    have hne' : ¬ (w ∈ ({w | clash δ (ζ w.1) w.2} ∪ univ ×ˢ S2) ∪ S3 ×ˢ (univ : Set (Smo K b))) := hne
    simp only [mem_union, mem_prod, mem_univ, true_and, and_true, not_or] at hne'
    obtain ⟨⟨n1, n2⟩, n3⟩ := hne'
    have n1' : ¬ clash δ (ζ w.1) w.2 := n1
    have n2' : |θ * ∑ t, cen b δ (w.2 t)| ≤ η / 3 := not_lt.1 n2
    have n3' : |X w.1| ≤ η / 3 := not_lt.1 n3
    have hb2 : η < |θ * (K * b) * (hatN K b (Nct (eTab δ (ζ w.1) w.2)) - avg (rTab δ p w.2)) - L w.1| :=
      (show clash δ (ζ w.1) w.2 ∨ _ from hbad).resolve_left n1'
    have s1 : ∑ t, (Nct (ζ w.1) t : ℝ) = ∑ i, ζ w.1 i := by
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun t _ => cast_Nct (h.two w.1) t
    have id1 : θ * (K * b) * (hatN K b (Nct (eTab δ (ζ w.1) w.2)) - avg (rTab δ p w.2)) - L w.1
        = θ * ∑ t, cen b δ (w.2 t) + X w.1
          + θ * (b * p * δ * ∑ t, (w.2 t).1) := by
      rw [Nct_eTab n1']
      unfold hatN avg rTab
      simp only [X]
      push_cast
      have e1 : ∑ t, (δ * (w.2 t).1 + (1 - δ * (w.2 t).1) * p) = δ * ∑ t, (w.2 t).1 + K * p - δ * p * ∑ t, (w.2 t).1 := by
        have : ∀ t, δ * (w.2 t).1 + (1 - δ * (w.2 t).1) * p = δ * (w.2 t).1 + p - δ * p * (w.2 t).1 := fun t => by ring
        simp_rw [this]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; simp
      have e2 : ∑ t, cen b δ (w.2 t) = ∑ t, (Mct δ w.2 t : ℝ) - b * (δ * ∑ t, (w.2 t).1) := by
        unfold cen Mct
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [e1, e2, Finset.sum_add_distrib, s1]
      field_simp
      ring
    have u0 : 0 ≤ ∑ t, (w.2 t).1 := Finset.sum_nonneg fun t _ => (hw t).1
    have u1 : ∑ t, (w.2 t).1 ≤ K := by
      refine (Finset.sum_le_sum fun t _ => (hw t).2).trans ?_
      simp
    have r0 : 0 ≤ θ * (b * p * δ * ∑ t, (w.2 t).1) := by positivity
    have r1 : θ * (b * p * δ * ∑ t, (w.2 t).1) ≤ η / 3 := by
      refine le_trans ?_ hsm
      gcongr
    rw [id1] at hb2
    have := abs_add_three (θ * ∑ t, cen b δ (w.2 t)) (X w.1) (θ * (b * p * δ * ∑ t, (w.2 t).1))
    rw [abs_of_nonneg r0] at this
    linarith
  refine (measure_mono_ae sub).trans ((measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) le_rfl).trans ?_))
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
  have p1 : 0 ≤ (K : ℝ) * b * δ * p := by positivity
  have p2 : 0 ≤ 9 * θ ^ 2 * K ^ 2 * b * δ / η ^ 2 := by positivity
  have τ0 : 0 ≤ τ := (integral_nonneg fun ξ => sq_nonneg _).trans h.near
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add p1 p2]
  refine add_le_add (add_le_add c1 c2) (c3.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  field_simp; ring

end

end PriceOfTable.ZO
