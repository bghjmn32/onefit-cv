import EchoFit.Cover
/-! # Guarantees for one round and for averages over rounds

One round trains two more models and returns one number `Ĉ`. Rounds may use any pairs of folds chosen in advance, each with
its own random numbers; the constants do not depend on the number of rounds. Three variance estimates are covered: `D̂ + Ĉ`;
the same number restricted to the range from `0` to `κ D̂`; and `D̂ + min(max(Ĉ, 0), κ D̂)`. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit
universe u
variable [Tuning]

/-- The sum `D + C`, restricted to the range from `0` to `κ D`. -/
noncomputable def ranged (κ D C : ℝ) : ℝ := min (max (D + C) 0) (κ * D)

/-- The variance estimate with a floor at zero and a cap `κ D` for the missing term. -/
noncomputable def capped (κ D C : ℝ) : ℝ := D + min (max C 0) (κ * D)

omit [Tuning] in
/-- If the sum `D₀ + C₀` lies between `0` and `κ D₀`, the restriction costs only a multiple of the error of `D`. -/
theorem abs_ranged_sub_le {κ D D₀ C C₀ : ℝ} (hκ : 0 ≤ κ) (h0 : 0 ≤ D₀ + C₀) (h1 : D₀ + C₀ ≤ κ * D₀) :
    |ranged κ D C - (D₀ + C₀)| ≤ |C - C₀| + (1 + κ) * |D - D₀| := by
  have e : D₀ + C₀ = min (max (D₀ + C₀) 0) (κ * D₀) := by rw [max_eq_left h0, min_eq_left h1]
  have h2 := abs_min_sub_min_le_max (max (D + C) 0) (κ * D) (max (D₀ + C₀) 0) (κ * D₀)
  rw [← e] at h2
  have h3 : |max (D + C) 0 - max (D₀ + C₀) 0| ≤ |C - C₀| + |D - D₀| := by
    have h4 : |max (D + C) 0 - max (D₀ + C₀) 0| ≤ |(D + C) - (D₀ + C₀)| := by
      simpa using abs_max_sub_max_le_abs (D + C) (D₀ + C₀) 0
    refine h4.trans (le_trans (le_of_eq ?_) (abs_add_le _ _))
    congr 1; ring
  have h5 : |κ * D - κ * D₀| = κ * |D - D₀| := by rw [← mul_sub, abs_mul, abs_of_nonneg hκ]
  have h6 : 0 ≤ κ * |D - D₀| := by positivity
  unfold ranged
  refine h2.trans (max_le ?_ ?_)
  · linarith
  · rw [h5]; linarith [abs_nonneg (C - C₀), abs_nonneg (D - D₀)]

omit [Tuning] in
/-- If the missing term is at most `κ D₀`, the estimate with floor and cap is close to the larger one of `D₀ + C₀` and `D₀`. -/
theorem abs_capped_sub_le {κ D D₀ C C₀ : ℝ} (hκ : 0 ≤ κ) (h0 : 0 ≤ D₀) (h1 : C₀ ≤ κ * D₀) :
    |capped κ D C - max (D₀ + C₀) D₀| ≤ |C - C₀| + (1 + κ) * |D - D₀| := by
  have e : max C₀ 0 = min (max C₀ 0) (κ * D₀) := (min_eq_left (max_le h1 (by positivity))).symm
  have h2 : |min (max C 0) (κ * D) - max C₀ 0| ≤ |C - C₀| + κ * |D - D₀| := by
    have h3 : |max C 0 - max C₀ 0| ≤ |C - C₀| := by simpa using abs_max_sub_max_le_abs C C₀ 0
    have h4 : |κ * D - κ * D₀| = κ * |D - D₀| := by rw [← mul_sub, abs_mul, abs_of_nonneg hκ]
    have h5 := abs_min_sub_min_le_max (max C 0) (κ * D) (max C₀ 0) (κ * D₀)
    rw [← e, h4] at h5
    exact h5.trans (max_le (h3.trans (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_left (abs_nonneg _)))
  have h6 : capped κ D C - max (D₀ + C₀) D₀ = (D - D₀) + (min (max C 0) (κ * D) - max C₀ 0) := by
    have h7 : max (D₀ + C₀) D₀ = D₀ + max C₀ 0 := by rw [← max_add_add_left, add_zero]
    rw [h7]; unfold capped; ring
  rw [h6]
  refine (abs_add_le _ _).trans ?_
  linarith

omit [Tuning] in
/-- If the missing term is at most `κ D₀`, the estimate with floor and cap is not much too small. -/
theorem capped_ge {κ D D₀ C C₀ : ℝ} (hκ : 0 ≤ κ) (h1 : C₀ ≤ κ * D₀) :
    D₀ + C₀ - (|C - C₀| + (1 + κ) * |D - D₀|) ≤ capped κ D C := by
  have h2 : C₀ - |C - C₀| ≤ max C 0 := le_trans (by linarith [neg_abs_le (C - C₀)]) (le_max_left C 0)
  have h3 : C₀ - κ * |D - D₀| ≤ κ * D := by nlinarith [neg_abs_le (D - D₀)]
  have h4 : 0 ≤ κ * |D - D₀| := by positivity
  have h5 : C₀ - |C - C₀| - κ * |D - D₀| ≤ min (max C 0) (κ * D) :=
    le_min (by linarith) (by linarith [abs_nonneg (C - C₀)])
  unfold capped
  linarith [neg_abs_le (D - D₀)]

section Defs
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {Y : Type} [MeasurableSpace Y]

/-- The variance estimate `w` is within `C ρ` of the true variance in mean, and the interval built from it has the nominal
coverage up to `C √ρ + C η`. The probability is over the data and over random numbers with law `Q`. -/
structure Exact (A : CVNet.CVArray Z K b) (P : Measure Z) (Q : Measure Y) (w : (CVNet.Pt K b → Z) × Y → ℝ) (C ρ η : ℝ) :
    Prop where
  cover : ∀ z α : ℝ, CVNet.IsTwoSided z α → |((CVNet.sampleLaw K b P).prod Q).real
      {s | |√((K : ℝ) * b) * (A.Rhat s.1 - A.Rbar P s.1)| ≤ z * √(w s)} - (1 - α)| ≤ C * √ρ + C * η
  integrable : Integrable (fun s => w s - A.s2 P) ((CVNet.sampleLaw K b P).prod Q)
  mean : ∫ s, |w s - A.s2 P| ∂(CVNet.sampleLaw K b P).prod Q ≤ C * ρ

/-- The interval with variance estimate `w` has at least the nominal coverage, up to the same error. -/
def Safe (A : CVNet.CVArray Z K b) (P : Measure Z) (Q : Measure Y) (w : (CVNet.Pt K b → Z) × Y → ℝ) (C ρ η : ℝ) : Prop :=
  ∀ z α : ℝ, CVNet.IsTwoSided z α → 1 - α - (C * √ρ + C * η) ≤ ((CVNet.sampleLaw K b P).prod Q).real
      {s | |√((K : ℝ) * b) * (A.Rhat s.1 - A.Rbar P s.1)| ≤ z * √(w s)}

/-- What an estimate `Ĉ` of the missing term gives. It is within `C ρ` of the missing term in mean, and `D̂ + Ĉ` is exact.
Restricted to the range from `0` to `κ D̂` it stays exact if the true variance is at most `κ` times the within-fold part. If
the missing term is at most `κ` times the within-fold part, the estimate with floor and cap is safe; it is close in mean to the
larger one of the true variance and the within-fold part; and it is exact when the missing term is not negative. -/
structure Reads (A : CVNet.CVArray Z K b) (P : Measure Z) (Q : Measure Y) (Ĉ : (CVNet.Pt K b → Z) × Y → ℝ)
    (κ₀ C ρ η : ℝ) : Prop where
  integrable : Integrable (fun s => Ĉ s - A.Cn P) ((CVNet.sampleLaw K b P).prod Q)
  mean : ∫ s, |Ĉ s - A.Cn P| ∂(CVNet.sampleLaw K b P).prod Q ≤ C * ρ
  plain : Exact A P Q (fun s => A.Dhat s.1 + Ĉ s) C ρ η
  range : ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → A.s2 P ≤ κ * A.Dn P → Exact A P Q (fun s => ranged κ (A.Dhat s.1) (Ĉ s)) C ρ η
  safe : ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → A.Cn P ≤ κ * A.Dn P → Safe A P Q (fun s => capped κ (A.Dhat s.1) (Ĉ s)) C ρ η
  safe_integrable : ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → A.Cn P ≤ κ * A.Dn P →
    Integrable (fun s => capped κ (A.Dhat s.1) (Ĉ s) - max (A.s2 P) (A.Dn P)) ((CVNet.sampleLaw K b P).prod Q)
  safe_mean : ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → A.Cn P ≤ κ * A.Dn P →
    ∫ s, |capped κ (A.Dhat s.1) (Ĉ s) - max (A.s2 P) (A.Dn P)| ∂(CVNet.sampleLaw K b P).prod Q ≤ C * ρ
  exact : ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → A.Cn P ≤ κ * A.Dn P → 0 ≤ A.Cn P →
    Exact A P Q (fun s => capped κ (A.Dhat s.1) (Ĉ s)) C ρ η

omit [Tuning] in
/-- The variance estimate is close to the true variance with high probability. -/
theorem Exact.close {A : CVNet.CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P] {Q : Measure Y} [IsProbabilityMeasure Q]
    {w : (CVNet.Pt K b → Z) × Y → ℝ} {C ρ η : ℝ} (H : Exact A P Q w C ρ η) {t : ℝ} (ht : 0 < t) :
    ((CVNet.sampleLaw K b P).prod Q).real {s | t < |w s - A.s2 P|} ≤ C * ρ / t := by
  rw [le_div_iff₀ ht, mul_comm]
  refine le_trans ?_ H.mean
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun s (hs : t < _) => hs.le) ht.le)
    (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun s => abs_nonneg _) H.integrable.abs t)

end Defs

omit [Tuning] in
/-- A measurable estimate that is close in mean is integrable. -/
theorem MeanClose.integrable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {Q : Measure Y} [IsProbabilityMeasure Q] {w : X × Y → ℝ} {c B : ℝ} (H : MeanClose μ Q w c B) (mw : Measurable w) :
    Integrable (fun s => w s - c) (μ.prod Q) :=
  (integrable_norm_iff (mw.sub_const c).aestronglyMeasurable).mp H.bm.integrable

omit [Tuning] in
/-- **From the mean error of `Ĉ` to the interval.** -/
theorem reads_of_mean {K : ℕ} (hK : 2 ≤ K) (A₀ c₀ Cω κ₀ C₂ a₂ : ℝ) (hc : 0 < c₀) (hC2 : 0 ≤ C₂) (hω : 0 ≤ Cω) (hκ₀ : 0 ≤ κ₀)
    (ha₂ : 1 ≤ a₂) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → A.DeletionTables P A₀ c₀ Cω ℓ →
      ∀ (Y : Type) [MeasurableSpace Y] (Q : Measure Y) [IsProbabilityMeasure Q] (Ĉ : (CVNet.Pt K b → Z) × Y → ℝ) (ρ : ℝ),
        0 < ρ → ℓ ^ 2 / √((K : ℝ) * b) ≤ a₂ * ρ → Measurable Ĉ →
        MeanClose (CVNet.sampleLaw K b P) Q Ĉ (A.Cn P) (C₂ * ρ) →
        Reads A P Q Ĉ κ₀ C ρ (ℓ ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨C₃, hC30, hC₃⟩ := cover_of_width.{u} hK A₀ c₀ Cω hc
  have hD := cD_nonneg (K := K) (A₀ := A₀) hω
  have ha0 : 0 ≤ a₂ := by linarith
  set W : ℝ := C₂ + (1 + κ₀) * ((cD K A₀ Cω + 1) / 2) * a₂ with hW
  have hW0 : 0 ≤ W := by positivity
  have hCW : W ≤ (C₃ + 2 * W) * a₂ := by nlinarith
  refine ⟨(C₃ + 2 * W) * a₂, by positivity, ?_⟩
  intro Z _ P _ b A ℓ hb T Y _ Q _ Ĉ ρ r1 r2 mC H
  set η : ℝ := ℓ ^ 4 / √((K : ℝ) * b) with hη
  have hη0 : 0 ≤ η := by have := T.one_le; positivity
  obtain ⟨hs2, hsK⟩ := CVNet.s2_decomp hK (by omega) P A T.bdd
  have hs0 : 0 ≤ A.s2 P := mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  have mD : Measurable fun s : (CVNet.Pt K b → Z) × Y => A.Dhat s.1 := (measurable_Dhat A).comp measurable_fst
  have up : C₂ * ρ ≤ (C₃ + 2 * W) * a₂ * ρ := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hCW) r1.le
    rw [hW]; exact le_add_of_nonneg_right (by positivity)
  -- every estimate whose error is bounded by the two errors is close to its target in mean
  have close : ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → ∀ (w : (CVNet.Pt K b → Z) × Y → ℝ) (v : ℝ), Measurable w →
      (∀ s, |w s - v| ≤ |Ĉ s - A.Cn P| + (1 + κ) * |A.Dhat s.1 - A.Dn P|) →
      MeanClose (CVNet.sampleLaw K b P) Q w v (W * ρ) := by
    intro κ hκ hκ1 w v mw hw
    have hle : C₂ + (1 + κ) * ((cD K A₀ Cω + 1) / 2) * a₂ ≤ W := by
      rw [hW]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) ha0)
    exact (estimate_meanClose T hK hb hω hκ r2 H mw hw).mono (mul_le_mul_of_nonneg_right hle r1.le)
  -- if the target is the true variance, the interval is exact
  have main : ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → ∀ w : (CVNet.Pt K b → Z) × Y → ℝ, Measurable w →
      (∀ s, |w s - A.s2 P| ≤ |Ĉ s - A.Cn P| + (1 + κ) * |A.Dhat s.1 - A.Dn P|) →
      Exact A P Q w ((C₃ + 2 * W) * a₂) ρ η := by
    intro κ hκ hκ1 w mw hw
    have M := close κ hκ hκ1 w _ mw hw
    have r1' : 0 < a₂ * ρ := by positivity
    have width : ∀ t : ℝ, 0 < t →
        ((CVNet.sampleLaw K b P).prod Q).real {s | t < |w s - A.s2 P|} ≤ W * (a₂ * ρ) / t + W * η := by
      intro t ht
      refine ((markov_lt M.bm (fun s => abs_nonneg _) ht).trans (div_le_div_of_nonneg_right M.mean ht.le)).trans ?_
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left r1.le ha₂) hW0) ht.le).trans ?_
      exact le_add_of_nonneg_right (by positivity)
    refine ⟨fun z α hz => ?_, M.integrable mw, M.mean.trans (mul_le_mul_of_nonneg_right hCW r1.le)⟩
    refine (hC₃ Z P b A ℓ hb T Y Q w (a₂ * ρ) W r1' r2 hW0 width z α hz).trans (add_le_add ?_ ?_)
    · have h1 : √(a₂ * ρ) ≤ a₂ * √ρ := by
        rw [Real.sqrt_mul ha0]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨ha0, by nlinarith⟩) (Real.sqrt_nonneg _)
      calc _ ≤ (C₃ + 2 * W) * (a₂ * √ρ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    · refine mul_le_mul_of_nonneg_right ?_ hη0
      calc C₃ + W ≤ (C₃ + 2 * W) * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left ha₂ (by positivity)
  have mcap : ∀ κ : ℝ, Measurable fun s : (CVNet.Pt K b → Z) × Y => capped κ (A.Dhat s.1) (Ĉ s) := fun κ =>
    mD.add ((mC.max measurable_const).min (mD.const_mul κ))
  have hD0 : 0 ≤ A.Dn P := by
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    by_contra h6
    nlinarith [not_le.mp h6]
  have cap : ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → A.Cn P ≤ κ * A.Dn P →
      MeanClose (CVNet.sampleLaw K b P) Q (fun s => capped κ (A.Dhat s.1) (Ĉ s)) (max (A.s2 P) (A.Dn P)) (W * ρ) :=
    fun κ hκ hκ1 hcap => close κ hκ hκ1 _ _ (mcap κ) fun s => by
      rw [hs2]; exact abs_capped_sub_le hκ hD0 hcap
  refine ⟨H.integrable mC, H.mean.trans up, main 0 le_rfl hκ₀ _ (mD.add mC) fun s => ?_,
    fun κ hκ hκ1 hcap => main κ hκ hκ1 _ (((mD.add mC).max measurable_const).min (mD.const_mul κ)) fun s => ?_,
    fun κ hκ hκ1 hcap z α hz => ?_, fun κ hκ hκ1 hcap => (cap κ hκ hκ1 hcap).integrable (mcap κ),
    fun κ hκ hκ1 hcap => (cap κ hκ hκ1 hcap).mean.trans (mul_le_mul_of_nonneg_right hCW r1.le),
    fun κ hκ hκ1 hcap h0 => main κ hκ hκ1 _ (mcap κ) fun s => ?_⟩
  · rw [hs2, add_zero, one_mul, add_comm]
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    congr 1; ring
  · rw [hs2] at hs0 hcap ⊢; exact abs_ranged_sub_le hκ hs0 hcap
  · -- compare with the smaller estimate `min w s²`
    set w : (CVNet.Pt K b → Z) × Y → ℝ := fun s => capped κ (A.Dhat s.1) (Ĉ s) with hw
    have h1 := (main κ hκ hκ1 (fun s => min (w s) (A.s2 P)) ((mcap κ).min measurable_const) fun s => by
      have h2 : 0 ≤ |Ĉ s - A.Cn P| + (1 + κ) * |A.Dhat s.1 - A.Dn P| := by positivity
      have h3 := capped_ge (D := A.Dhat s.1) (C := Ĉ s) hκ hcap
      rw [← hs2] at h3
      rw [abs_le]
      constructor
      · have h4 : A.s2 P - (|Ĉ s - A.Cn P| + (1 + κ) * |A.Dhat s.1 - A.Dn P|) ≤ min (w s) (A.s2 P) :=
          le_min h3 (by linarith)
        linarith
      · linarith [min_le_right (w s) (A.s2 P)]).cover z α hz
    have h5 : ((CVNet.sampleLaw K b P).prod Q).real
          {s | |√((K : ℝ) * b) * (A.Rhat s.1 - A.Rbar P s.1)| ≤ z * √(min (w s) (A.s2 P))}
        ≤ ((CVNet.sampleLaw K b P).prod Q).real
          {s | |√((K : ℝ) * b) * (A.Rhat s.1 - A.Rbar P s.1)| ≤ z * √(w s)} :=
      measureReal_mono fun s hs => (show _ ≤ _ from hs).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) hz.1.le)
    linarith [neg_abs_le (((CVNet.sampleLaw K b P).prod Q).real
          {s | |√((K : ℝ) * b) * (A.Rhat s.1 - A.Rbar P s.1)| ≤ z * √(min (w s) (A.s2 P))} - (1 - α))]
  · have h1 := abs_capped_sub_le (D := A.Dhat s.1) (C := Ĉ s) hκ hD0 hcap
    rwa [max_eq_left (by linarith), ← hs2] at h1

section Rounds
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- The average of the numbers `Ĉ` over rounds. Round `r` uses the pair of folds `p r` and its own random numbers. -/
noncomputable def ChatAvg {ι : Type} [Fintype ι] (A : CVNet.CVArray Z K b) (h : ℕ) (p : ι → Fin K × Fin K)
    (x : CVNet.Pt K b → Z) (s : ι → Dice b) : ℝ :=
  (∑ r, Chat A h (p r).1 (p r).2 x (s r)) / Fintype.card ι

/-- The random numbers of different rounds are independent. -/
noncomputable def diceLawRounds (ι : Type) [Fintype ι] (b : ℕ) : Measure (ι → Dice b) := Measure.pi fun _ => diceLaw b

instance (ι : Type) [Fintype ι] (b : ℕ) : IsProbabilityMeasure (diceLawRounds ι b) := by unfold diceLawRounds; infer_instance

end Rounds

/-- **One round, and averages over rounds.** The range of the group size is `30 log (e n) ≤ h ≤ a √n` with any constant `a`.
The pairs of folds are chosen in advance and the average of their contributions has to be the missing term. -/
theorem reads_all {K : ℕ} (hK : 2 ≤ K) (a A₀ c₀ Cω κ₀ : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      (∀ k q : Fin K, k ≠ q → A.Cn P = pairTarget A P k q →
        Reads A P (diceLaw b) (fun s => Chat A h k q s.1 s.2) κ₀ C (ℓ ^ 5 * (1 / √(h : ℝ))) (ℓ ^ 4 / √((K : ℝ) * b))) ∧
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (p : ι → Fin K × Fin K), (∀ r, (p r).1 ≠ (p r).2) →
        A.Cn P = (∑ r, pairTarget A P (p r).1 (p r).2) / Fintype.card ι →
        Reads A P (diceLawRounds ι b) (fun s => ChatAvg A h p s.1 s.2) κ₀ C (ℓ ^ 5 * (1 / √(h : ℝ)))
          (ℓ ^ 4 / √((K : ℝ) * b)) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨Cp, hCp0, hCp⟩ := pair_mean.{u} hK a A₀ c₀ Cω hc
  obtain ⟨Cr, hCr0, hCr⟩ := reads_of_mean.{u} hK A₀ c₀ (max Cω 0) (max κ₀ 0) Cp (1 + |a|) hc hCp0 (le_max_right _ _)
    (le_max_right _ _) (by linarith [abs_nonneg a])
  refine ⟨Cr, hCr0, ?_⟩
  intro Z _ P _ b h A ℓ hb T₀ hbig hah
  have T := T₀.weaken le_rfl (le_max_left Cω 0)
  have hℓ1 := T.one_le
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hn1 : 1 ≤ (K : ℝ) * b := by nlinarith
  have hhr : (0 : ℝ) < h := by
    have h1 : 1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
      linarith [Real.log_nonneg hn1]
    linarith
  have hh : 0 < h := by exact_mod_cast hhr
  have T1 := T.toTables (by omega)
  have r1 : 0 < ℓ ^ 5 * (1 / √(h : ℝ)) := by
    have := Real.sqrt_pos.mpr hhr
    positivity
  have r2 := rate_le hn1 hhr hah hℓ1 (by norm_num : 2 ≤ 5)
  have low : ∀ {Y : Type} [MeasurableSpace Y] {Q : Measure Y} {Ĉ : (CVNet.Pt K b → Z) × Y → ℝ} {C ρ η : ℝ},
      Reads A P Q Ĉ (max κ₀ 0) C ρ η → Reads A P Q Ĉ κ₀ C ρ η := fun R =>
    ⟨R.integrable, R.mean, R.plain, fun κ h1 h2 => R.range κ h1 (h2.trans (le_max_left _ _)),
      fun κ h1 h2 => R.safe κ h1 (h2.trans (le_max_left _ _)), fun κ h1 h2 => R.safe_integrable κ h1 (h2.trans (le_max_left _ _)),
      fun κ h1 h2 => R.safe_mean κ h1 (h2.trans (le_max_left _ _)), fun κ h1 h2 => R.exact κ h1 (h2.trans (le_max_left _ _))⟩
  refine ⟨fun k q hkq hCn => low (hCr Z P b A ℓ hb T1 _ _ _ _ r1 r2 (measurable_Chat A h k q) ?_),
    fun ι _ _ p hp hCn => low (hCr Z P b A ℓ hb T1 _ _ _ _ r1 r2 ?_ ?_)⟩
  · rw [hCn]; exact hCp Z P b h A ℓ hb T₀ hbig hah k q hkq
  · exact (Finset.measurable_sum _ fun r _ => (measurable_Chat A h (p r).1 (p r).2).comp
      (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd))).div_const _
  · rw [hCn]
    exact MeanClose.average (fun r => measurable_Chat A h (p r).1 (p r).2) fun r =>
      hCp Z P b h A ℓ hb T₀ hbig hah (p r).1 (p r).2 (hp r)

end EchoFit
