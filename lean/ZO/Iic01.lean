import ZO.Suff01
/-! # Bounds for distribution functions -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

section side
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P]
  {p θ τ ε δ εN η : ℝ} {v : ℝ≥0} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {ζ : Ξ → Pt K b → ℝ} {L : Ξ → ℝ}

lemma base_Iic (h : Base K b p θ τ ε v Q ζ L) (x : ℝ) :
    Q.real {ξ | L ξ ≤ x} ≤ (gaussianReal 0 v).real (Iic x) + ε ∧
      (gaussianReal 0 v).real (Iic x) ≤ Q.real {ξ | L ξ ≤ x} + ε := by
  obtain ⟨M, hM⟩ := h.bddL
  constructor
  · have h1 : Q.real {ξ | L ξ ≤ x} ≤ Q.real {ξ | L ξ ∈ Icc (min (-M) x) x} :=
      measureReal_mono (fun ξ hξ => ⟨(min_le_left _ _).trans (abs_le.1 (hM ξ)).1, hξ⟩) (measure_ne_top _ _)
    have h2 := h.clt (min (-M) x) x (min_le_right _ _)
    have h3 : (gaussianReal 0 v).real (Icc (min (-M) x) x) ≤ (gaussianReal 0 v).real (Iic x) :=
      measureReal_mono Icc_subset_Iic_self (measure_ne_top _ _)
    linarith
  · have mono : Monotone fun n : ℕ => Icc (-(n : ℝ)) x := fun m n hmn =>
      Icc_subset_Icc (neg_le_neg (by exact_mod_cast hmn)) le_rfl
    have T := tendsto_measure_iUnion_atTop (μ := gaussianReal 0 v) mono
    have U : (⋃ n : ℕ, Icc (-(n : ℝ)) x) = Iic x := by
      ext y
      simp only [mem_iUnion, mem_Icc, mem_Iic]
      constructor
      · rintro ⟨_, _, h⟩; exact h
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_ge (-y)
        exact ⟨n, by linarith, hy⟩
    rw [U] at T
    have T' := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 v) (Iic x))).comp T
    refine le_of_tendsto T' ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (-x)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hnx : -(n : ℝ) ≤ x := by
      have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h2 := h.clt' (-(n : ℝ)) x hnx
    have h3 : Q.real {ξ | L ξ ∈ Icc (-(n : ℝ)) x} ≤ Q.real {ξ | L ξ ≤ x} :=
      measureReal_mono (fun ξ hξ => hξ.2) (measure_ne_top _ _)
    exact h2.trans (by linarith)

theorem dist_side (h : Base K b p θ τ ε v Q ζ L) (hK : 0 < K) (hb : 0 < b) (p0 : 0 ≤ p) (hθ : 0 < θ)
    (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (hη : 0 < η) (hsm : θ * (b * p * δ * K) ≤ η / 3)
    (mℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (mR : Measurable (foldRisk (K := K) (b := b) ℓ P))
    (tv : TVLe (fullLaw K b ℓ P) ((Q.prod (smoLaw K b)).map fun w => (eTab δ (ζ w.1) w.2, rTab δ p w.2)) εN) (x : ℝ) :
    (sampleLaw K b P).real {y | θ * (K * b) * (Rhat (lossTable ℓ y) - Rbar ℓ P y) ≤ x}
        ≤ (gaussianReal 0 v).real (Iic (x + η))
          + (ε + (K * b * δ * p + 9 * θ ^ 2 * K ^ 2 * b * δ / η ^ 2 + 9 * τ / η ^ 2) + εN) ∧
      (gaussianReal 0 v).real (Iic (x - η))
        ≤ (sampleLaw K b P).real {y | θ * (K * b) * (Rhat (lossTable ℓ y) - Rbar ℓ P y) ≤ x}
          + (ε + (K * b * δ * p + 9 * θ ^ 2 * K ^ 2 * b * δ / η ^ 2 + 9 * τ / η ^ 2) + εN) := by
  have mO : Measurable fun w : Ξ × Smo K b => (eTab δ (ζ w.1) w.2, rTab δ p w.2) :=
    (measurable_eTab h.meas δ).prodMk ((measurable_rTab δ p).comp measurable_snd)
  let S : Set (TR K b) := {o | θ * (K * b) * (Rhat o.1 - avg o.2) ≤ x}
  have mS : MeasurableSet S :=
    measurableSet_le (((measurable_Rhat.comp measurable_fst).sub (measurable_avg.comp measurable_snd)).const_mul _)
      measurable_const
  let G : Set (Ξ × Smo K b) := {w | clash δ (ζ w.1) w.2 ∨
        η < |θ * (K * b) * (hatN K b (Nct (eTab δ (ζ w.1) w.2)) - avg (rTab δ p w.2)) - L w.1|}
  have hG := close_prob h hK hb p0 hθ.le d0 d1 hη hsm
  have t0 : 0 ≤ τ := le_trans (integral_nonneg fun _ => sq_nonneg _) h.near
  have hG' : (Q.prod (smoLaw K b)).real G ≤ K * b * δ * p + 9 * θ ^ 2 * K ^ 2 * b * δ / η ^ 2 + 9 * τ / η ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hG
  have fst : ∀ y : ℝ, (Q.prod (smoLaw K b)).real {w | L w.1 ≤ y} = Q.real {ξ | L ξ ≤ y} := fun y => by
    have mp : MeasurePreserving (Prod.fst : Ξ × Smo K b → Ξ) (Q.prod (smoLaw K b)) Q := measurePreserving_fst
    have := mp.measure_preimage (s := {ξ | L ξ ≤ y}) (h.measL measurableSet_Iic).nullMeasurableSet
    exact congrArg ENNReal.toReal this
  have key : ∀ ω, ω ∉ G → |θ * (K * b) * (Rhat (eTab δ (ζ ω.1) ω.2) - avg (rTab δ p ω.2)) - L ω.1| ≤ η := fun ω g => by
    rw [Rhat_eq (eTab_01 (h.two ω.1) ω.2)]
    exact not_lt.1 fun hh => g (Or.inr hh)
  have c4 : (Q.prod (smoLaw K b)).real ((fun w : Ξ × Smo K b => (eTab δ (ζ w.1) w.2, rTab δ p w.2)) ⁻¹' S)
      = ((Q.prod (smoLaw K b)).map fun w => (eTab δ (ζ w.1) w.2, rTab δ p w.2)).real S :=
    (map_measureReal_apply mO mS).symm
  have c5 := abs_le.1 (tv S mS)
  have c6 : (fullLaw K b ℓ P).real S
      = (sampleLaw K b P).real {y | θ * (K * b) * (Rhat (lossTable ℓ y) - Rbar ℓ P y) ≤ x} := by
    unfold fullLaw
    rw [map_measureReal_apply (mℓ.prodMk mR) mS]
    rfl
  rw [← c4, c6] at c5
  constructor
  · have c3 : (Q.prod (smoLaw K b)).real ((fun w : Ξ × Smo K b => (eTab δ (ζ w.1) w.2, rTab δ p w.2)) ⁻¹' S)
        ≤ (Q.prod (smoLaw K b)).real {w | L w.1 ≤ x + η} + (Q.prod (smoLaw K b)).real G := by
      refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
      intro ω hω
      by_cases g : ω ∈ G
      · exact Or.inr g
      · refine Or.inl ?_
        have a := (abs_le.1 (key ω g)).1
        have hω' : θ * (K * b) * (Rhat (eTab δ (ζ ω.1) ω.2) - avg (rTab δ p ω.2)) ≤ x := hω
        show L ω.1 ≤ x + η
        linarith
    rw [fst] at c3
    have := (base_Iic h (x + η)).1
    linarith [c5.2]
  · have c3 : (Q.prod (smoLaw K b)).real {w | L w.1 ≤ x - η}
        ≤ (Q.prod (smoLaw K b)).real ((fun w : Ξ × Smo K b => (eTab δ (ζ w.1) w.2, rTab δ p w.2)) ⁻¹' S)
          + (Q.prod (smoLaw K b)).real G := by
      refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
      intro ω hω
      by_cases g : ω ∈ G
      · exact Or.inr g
      · refine Or.inl ?_
        have a := (abs_le.1 (key ω g)).2
        have hω' : L ω.1 ≤ x - η := hω
        show θ * (K * b) * (Rhat (eTab δ (ζ ω.1) ω.2) - avg (rTab δ p ω.2)) ≤ x
        linarith
    rw [fst] at c3
    have := (base_Iic h (x - η)).2
    linarith [c5.1]

lemma sVar_01 {b : ℕ} (hb : 2 ≤ b) {x : Fin b → ℝ} (h : ∀ i, x i = 0 ∨ x i = 1) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    |sVar x - p| ≤ 6 * |(∑ i, x i) / b - p| + 4 * p ^ 2 + 2 * p / b := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have b0 : (0 : ℝ) < b := by linarith
  have b1 : (0 : ℝ) < b - 1 := by linarith
  have sq : ∀ i, x i ^ 2 = x i := fun i => by rcases h i with e | e <;> rw [e] <;> norm_num
  rw [sVar_eq (by omega)]
  simp_rw [sq]
  set a := (∑ i, x i) / b with ha
  have a0 : 0 ≤ a := div_nonneg (Finset.sum_nonneg fun i _ => by rcases h i with e | e <;> rw [e]; norm_num) b0.le
  have a1 : a ≤ 1 := by
    rw [ha, div_le_one b0]
    calc ∑ i, x i ≤ ∑ _i : Fin b, (1 : ℝ) := Finset.sum_le_sum fun i _ => by rcases h i with e | e <;> rw [e]; norm_num
      _ = b := by simp
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = b / (b - 1) := ⟨_, rfl⟩
  have β1 : 1 ≤ β := by rw [hβ, le_div_iff₀ b1]; linarith
  have β2 : β ≤ 2 := by rw [hβ, div_le_iff₀ b1]; linarith
  have β3 : β - 1 ≤ 2 / b := by
    rw [hβ, div_sub_one b1.ne', div_le_div_iff₀ b1 b0]; linarith
  rw [← hβ]
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = |a - p| := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; exact abs_nonneg _
  have d1 : d ≤ 1 := by rw [hd, abs_le]; constructor <;> linarith
  have asq : a ^ 2 ≤ 2 * d + 2 * p ^ 2 := by
    have : (a - p) ^ 2 = d ^ 2 := by rw [hd, sq_abs]
    nlinarith [sq_nonneg (a - 2 * p)]
  have e : β * (a - a ^ 2) - p = β * (a - p) + (β - 1) * p - β * a ^ 2 := by ring
  rw [e, ← hd]
  have t1 : |β * (a - p)| ≤ 2 * d := by
    rw [abs_mul, ← hd, abs_of_nonneg (by linarith)]; exact mul_le_mul_of_nonneg_right β2 d0
  have t2 : |(β - 1) * p| ≤ 2 * p / b := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) p0), mul_comm 2 p, mul_div_assoc, mul_comm p]
    exact mul_le_mul_of_nonneg_right β3 p0
  have t3 : |β * a ^ 2| ≤ 4 * d + 4 * p ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    calc β * a ^ 2 ≤ 2 * a ^ 2 := mul_le_mul_of_nonneg_right β2 (sq_nonneg a)
      _ ≤ _ := by linarith
  calc |β * (a - p) + (β - 1) * p - β * a ^ 2| ≤ |β * (a - p)| + |(β - 1) * p| + |β * a ^ 2| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

lemma rate_dev (h : Base K b p θ τ ε v Q ζ L) (hb : 0 < b) (d0 : 0 ≤ δ) {c : ℝ} (hc : 0 < c) (t : Fin K) :
    ∫ w, |(∑ i, eTab δ (ζ w.1) w.2 (t, i)) / b - p| ∂Q.prod (smoLaw K b) ≤ ((b * p / c + c) / 2 + b * δ) / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  let H : Fin b → Set (Smo K b) := fun i => {υ | (υ t).2 i ≤ δ * (υ t).1}
  have mH : ∀ i, MeasurableSet (H i) := fun i => by
    have m1 : Measurable fun υ : Smo K b => υ t := measurable_pi_apply t
    exact m1 (measurableSet_hit i)
  have vH : ∀ i, (smoLaw K b).real (H i) ≤ δ := fun i => by
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal d0 ?_
    have e : H i = (fun υ : Smo K b => υ t) ⁻¹' {w | w.2 i ≤ δ * w.1} := rfl
    rw [e, (ev_fold t).measure_preimage (measurableSet_hit i).nullMeasurableSet]
    exact prob_hit d0 i
  have iH : ∀ i, Integrable (fun w : Ξ × Smo K b => (H i).indicator (1 : Smo K b → ℝ) w.2) (Q.prod (smoLaw K b)) := fun i =>
    Integrable.comp_snd ((integrable_const (1 : ℝ)).indicator (mH i)) Q
  have mH' : ∀ i, ∫ w, (H i).indicator (1 : Smo K b → ℝ) w.2 ∂Q.prod (smoLaw K b) ≤ δ := fun i => by
    rw [integral_fun_snd (fun υ => (H i).indicator (1 : Smo K b → ℝ) υ), integral_indicator_one (mH i)]; simpa using vH i
  let X : Ξ → ℝ := fun ξ => ∑ i, ζ ξ (t, i) - b * p
  have mX : Measurable X := by
    have := fun i => (measurable_pi_apply ((t, i) : Pt K b)).comp h.meas
    exact (Finset.measurable_fun_sum _ fun i _ => this i).sub_const _
  have bX : ∀ ξ, |X ξ| ≤ b + |b * p| := fun ξ => by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |ζ ξ (t, i)| ≤ ∑ _i : Fin b, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rcases h.two ξ (t, i) with e | e <;> rw [e] <;> norm_num
      _ = b := by simp
  have iX : Integrable (fun ξ => X ξ ^ 2) Q := by
    refine Integrable.of_bound (mX.pow_const 2).aestronglyMeasurable ((b + |b * p|) ^ 2) (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (bX ξ) 2
  have iX' : Integrable (fun w : Ξ × Smo K b => X w.1 ^ 2) (Q.prod (smoLaw K b)) := iX.comp_fst _
  have mX' : ∫ w, X w.1 ^ 2 ∂Q.prod (smoLaw K b) ≤ b * p := by
    rw [integral_fun_fst (fun ξ => X ξ ^ 2)]; simpa using h.fold t
  have ptw : ∀ w : Ξ × Smo K b, |(∑ i, eTab δ (ζ w.1) w.2 (t, i)) / b - p|
      ≤ ((X w.1 ^ 2 / c + c) / 2 + ∑ i, (H i).indicator (1 : Smo K b → ℝ) w.2) / b := fun w => by
    have lo : ∀ i, ζ w.1 (t, i) ≤ eTab δ (ζ w.1) w.2 (t, i) := fun i => by
      unfold eTab; split_ifs
      · rcases h.two w.1 (t, i) with e | e <;> rw [e]; norm_num
      · exact le_rfl
    have hi : ∀ i, eTab δ (ζ w.1) w.2 (t, i) ≤ (H i).indicator (1 : Smo K b → ℝ) w.2 + ζ w.1 (t, i) := fun i => by
      unfold eTab
      by_cases c : (w.2 t).2 i ≤ δ * (w.2 t).1
      · rw [ite_eq_left c, indicator_of_mem (show w.2 ∈ H i from c)]
        rcases h.two w.1 (t, i) with e | e <;> rw [e] <;> simp
      · rw [ite_eq_right c, indicator_of_notMem (show w.2 ∉ H i from c), zero_add]
    have s1 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin b))) => lo i
    have s2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin b))) => hi i
    rw [Finset.sum_add_distrib] at s2
    have e : (∑ i, eTab δ (ζ w.1) w.2 (t, i)) / b - p = (∑ i, eTab δ (ζ w.1) w.2 (t, i) - b * p) / b := by field_simp
    rw [e, abs_div, abs_of_pos hb']
    refine div_le_div_of_nonneg_right ?_ hb'.le
    have y1 : |X w.1| ≤ (X w.1 ^ 2 / c + c) / 2 := by
      have : (X w.1 ^ 2 / c + c) / 2 - |X w.1| = (|X w.1| - c) ^ 2 / (2 * c) := by
        rw [← sq_abs (X w.1)]; field_simp; ring
      have : 0 ≤ (|X w.1| - c) ^ 2 / (2 * c) := by positivity
      linarith
    have y2 := abs_le.1 (le_refl |X w.1|)
    have hn : 0 ≤ ∑ i, (H i).indicator (1 : Smo K b → ℝ) w.2 :=
      Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
    have xe : X w.1 = ∑ i, ζ w.1 (t, i) - b * p := rfl
    rw [abs_le]; constructor <;> linarith [y2.1, y2.2]
  have iS : Integrable (fun w : Ξ × Smo K b => ∑ i, (H i).indicator (1 : Smo K b → ℝ) w.2) (Q.prod (smoLaw K b)) :=
    integrable_finsetSum _ fun i _ => iH i
  have iA : Integrable (fun w : Ξ × Smo K b => (X w.1 ^ 2 / c + c) / 2) (Q.prod (smoLaw K b)) :=
    ((iX'.div_const c).add (integrable_const c)).div_const 2
  refine (integral_mono_of_nonneg (Eventually.of_forall fun w => abs_nonneg _) ((iA.add iS).div_const _)
    (Eventually.of_forall ptw)).trans ?_
  rw [integral_div]
  refine div_le_div_of_nonneg_right ?_ hb'.le
  simp only [Pi.add_apply]
  rw [integral_add iA iS, integral_div, integral_add (iX'.div_const c) (integrable_const c), integral_div,
    integral_finsetSum _ fun i _ => iH i]
  have z1 : ∑ i : Fin b, ∫ w, (H i).indicator (1 : Smo K b → ℝ) w.2 ∂Q.prod (smoLaw K b) ≤ b * δ := by
    refine (Finset.sum_le_sum fun i _ => mH' i).trans (le_of_eq ?_); simp
  have z2 : (∫ w, X w.1 ^ 2 ∂Q.prod (smoLaw K b)) / c ≤ b * p / c := div_le_div_of_nonneg_right mX' hc.le
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith

theorem Dhat_side (h : Base K b p θ τ ε v Q ζ L) (hK : 0 < K) (hb : 2 ≤ b) (p0 : 0 ≤ p) (p1 : p ≤ 1) (d0 : 0 ≤ δ)
    (mℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (mR : Measurable (foldRisk (K := K) (b := b) ℓ P))
    (tv : TVLe (fullLaw K b ℓ P) ((Q.prod (smoLaw K b)).map fun w => (eTab δ (ζ w.1) w.2, rTab δ p w.2)) εN)
    {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    (sampleLaw K b P).real {x | 6 * y + 4 * p ^ 2 + 2 * p / b < |Dhat (lossTable ℓ x) - p|}
      ≤ K * (((b * p / c + c) / 2 + b * δ) / b / y) + εN := by
  have mO : Measurable fun w : Ξ × Smo K b => (eTab δ (ζ w.1) w.2, rTab δ p w.2) :=
    (measurable_eTab h.meas δ).prodMk ((measurable_rTab δ p).comp measurable_snd)
  let S : Set (TR K b) := {o | 6 * y + 4 * p ^ 2 + 2 * p / b < |Dhat o.1 - p|}
  have mS : MeasurableSet S := measurableSet_lt measurable_const ((measurable_Dhat.comp measurable_fst).sub measurable_const).abs
  have c5 := (abs_le.1 (tv S mS)).2
  have c6 : (fullLaw K b ℓ P).real S
      = (sampleLaw K b P).real {x | 6 * y + 4 * p ^ 2 + 2 * p / b < |Dhat (lossTable ℓ x) - p|} := by
    unfold fullLaw
    rw [map_measureReal_apply (mℓ.prodMk mR) mS]
    rfl
  rw [c6, map_measureReal_apply mO mS] at c5
  let F : Fin K → Ξ × Smo K b → ℝ := fun t w => |(∑ i, eTab δ (ζ w.1) w.2 (t, i)) / b - p|
  have mF : ∀ t, Measurable (F t) := fun t => by
    have m1 : ∀ i, Measurable fun w : Ξ × Smo K b => eTab δ (ζ w.1) w.2 (t, i) := fun i =>
      (measurable_pi_apply ((t, i) : Pt K b)).comp (measurable_eTab h.meas δ)
    exact (((Finset.measurable_fun_sum _ fun i _ => m1 i).div_const _).sub_const _).abs
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have F1 : ∀ t w, F t w ≤ 1 + |p| := fun t w => by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_div, abs_of_pos b0, div_le_one b0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |eTab δ (ζ w.1) w.2 (t, i)| ≤ ∑ _i : Fin b, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rcases eTab_01 (δ := δ) (h.two w.1) w.2 (t, i) with e | e <;> rw [e] <;> norm_num
      _ = b := by simp
  have iF : ∀ t, Integrable (F t) (Q.prod (smoLaw K b)) := fun t =>
    Integrable.of_bound (mF t).aestronglyMeasurable (1 + |p|) (Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact F1 t w)
  have each : ∀ t, (Q.prod (smoLaw K b)).real {w | y ≤ F t w} ≤ ((b * p / c + c) / 2 + b * δ) / b / y := fun t => by
    have mk := mul_meas_ge_le_integral_of_nonneg (μ := Q.prod (smoLaw K b)) (Eventually.of_forall fun w => abs_nonneg _)
      (iF t) y
    rw [le_div_iff₀ hy, mul_comm]
    exact mk.trans (rate_dev h (by omega) d0 hc t)
  have sub : (fun w : Ξ × Smo K b => (eTab δ (ζ w.1) w.2, rTab δ p w.2)) ⁻¹' S ⊆ ⋃ t : Fin K, {w | y ≤ F t w} := by
    intro w hw
    have hw' : eTab δ (ζ w.1) w.2 ∈ {T : Pt K b → ℝ | 6 * y + 4 * p ^ 2 + 2 * p / b < |Dhat T - p|} := hw
    obtain ⟨t, ht⟩ := mem_iUnion.1 (Dhat_tail_subset (by omega) p _ hw')
    refine mem_iUnion.2 ⟨t, ?_⟩
    have ht' : 6 * y + 4 * p ^ 2 + 2 * p / b < |sVar (fun i => eTab δ (ζ w.1) w.2 (t, i)) - p| := ht
    have sv := sVar_01 hb (x := fun i => eTab δ (ζ w.1) w.2 (t, i)) (fun i => eTab_01 (h.two w.1) w.2 (t, i)) p0 p1
    show y ≤ |(∑ i, eTab δ (ζ w.1) w.2 (t, i)) / b - p|
    linarith
  have tot : (Q.prod (smoLaw K b)).real ((fun w : Ξ × Smo K b => (eTab δ (ζ w.1) w.2, rTab δ p w.2)) ⁻¹' S)
      ≤ K * (((b * p / c + c) / 2 + b * δ) / b / y) := by
    refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    refine (Finset.sum_le_sum fun t _ => each t).trans (le_of_eq ?_)
    simp
  linarith

end side

end PriceOfTable.ZO
