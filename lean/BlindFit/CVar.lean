import BlindFit.CPairs
/-! # Block C, part 4: the mean square error of one average

The square of an average over the points is an average over two independent copies of the points. When all the points of the
two copies are different, the two terms are independent and centred. The probability of a coincidence is at most the square
of the number of points divided by `N`. -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable

namespace BlindFit.BlkC
variable {N K b : ℕ}

/-- Two different points coincide with probability `1 / N`. -/
theorem prob_eq [NeZero N] {ι : Type*} [Fintype ι] {s t : ι} (h : s ≠ t) :
    (Measure.pi fun _ : ι => unifPt N).real {y | y s = y t} = 1 / N := by
  classical
  have hb : CVNet.BM (fun y : ι → Fin N => if y s = y t then (1 : ℝ) else 0) :=
    ⟨measurable_of_countable _, 1, fun y => by dsimp only; split_ifs <;> simp⟩
  have h1 : (Measure.pi fun _ : ι => unifPt N).real {y | y s = y t}
      = ∫ y, (if y s = y t then (1 : ℝ) else 0) ∂(Measure.pi fun _ : ι => unifPt N) := by
    rw [← integral_indicator_one (Set.toFinite _).measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [Set.indicator_apply]
  rw [h1, CVNet.integral_resample (unifPt N) s hb]
  simp only [Function.update_self, Function.update_of_ne h.symm, integral_unifPt, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, integral_const, probReal_univ, one_smul]

/-- The probability that some of the points coincide. -/
theorem prob_not_injective [NeZero N] {ι : Type*} [Fintype ι] :
    (Measure.pi fun _ : ι => unifPt N).real {y | ¬ Function.Injective y} ≤ (Fintype.card ι : ℝ) ^ 2 / N := by
  have hs : {y : ι → Fin N | ¬ Function.Injective y} ⊆ ⋃ q : ι × ι, {y | q.1 ≠ q.2 ∧ y q.1 = y q.2} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hy
    obtain ⟨s, t, h1, h2⟩ := hy
    exact Set.mem_iUnion.2 ⟨(s, t), h2, h1⟩
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have hq : ∀ q : ι × ι, (Measure.pi fun _ : ι => unifPt N).real {y | q.1 ≠ q.2 ∧ y q.1 = y q.2} ≤ 1 / N := by
    intro q
    by_cases h : q.1 = q.2
    · have e : {y : ι → Fin N | q.1 ≠ q.2 ∧ y q.1 = y q.2} = ∅ := Set.eq_empty_of_forall_notMem fun y hy => hy.1 h
      rw [e, measureReal_empty]
      positivity
    · have hsub : {y : ι → Fin N | q.1 ≠ q.2 ∧ y q.1 = y q.2} ⊆ {y | y q.1 = y q.2} := fun y hy => hy.2
      exact (measureReal_mono hsub).trans (prob_eq h).le
  refine (Finset.sum_le_sum fun q _ => hq q).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
  push_cast
  ring

/-- The probability of a coincidence among two independent copies of the points. -/
theorem prob_pair [NeZero N] : ((ptsLaw N K b).prod (ptsLaw N K b)).real {q | ¬ Function.Injective (Sum.elim q.1 q.2)}
    ≤ (2 * ((K : ℝ) * b + 2)) ^ 2 / N := by
  have hm := measurePreserving_sumPiEquivProdPi_symm (fun _ : Ix K b ⊕ Ix K b => unifPt N)
  have e : ((ptsLaw N K b).prod (ptsLaw N K b)).real {q | ¬ Function.Injective (Sum.elim q.1 q.2)}
      = (Measure.pi fun _ : Ix K b ⊕ Ix K b => unifPt N).real {y | ¬ Function.Injective y} := by
    rw [measureReal_def, measureReal_def, ← hm.measure_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]
    congr 2
  rw [e]
  refine prob_not_injective.trans (le_of_eq ?_)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

/-- The mean square error of an average, when the centred terms are uncorrelated outside a set of pairs. -/
theorem sq_avg_le {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] {Φ : Ω → Y → ℝ} (hm : Measurable fun q : Ω × Y => Φ q.1 q.2)
    (hb : ∀ ω y, |Φ ω y| ≤ 1) {t : ℝ} (ht : |t| ≤ 1) {bad : Set (Y × Y)} (hbad : MeasurableSet bad)
    (h : ∀ q, q ∉ bad → ∫ ω, (Φ ω q.1 - t) * (Φ ω q.2 - t) ∂μ = 0) :
    ∫ ω, (∫ y, Φ ω y ∂ν - t) ^ 2 ∂μ ≤ 4 * (ν.prod ν).real bad := by
  have h2 : ∀ ω y, |Φ ω y - t| ≤ 2 := fun ω y => (abs_sub _ _).trans (by linarith [hb ω y])
  have hΦ : ∀ ω, Integrable (Φ ω) ν := fun ω =>
    Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => hb ω y)
  have e : ∀ ω, (∫ y, Φ ω y ∂ν - t) ^ 2 = ∫ q : Y × Y, (Φ ω q.1 - t) * (Φ ω q.2 - t) ∂ν.prod ν := by
    intro ω
    rw [integral_prod_mul (fun y => Φ ω y - t) (fun y => Φ ω y - t), integral_sub (hΦ ω) (integrable_const t),
      integral_const, probReal_univ, one_smul, sq]
  simp only [e]
  have m1 : Measurable fun z : Ω × (Y × Y) => Φ z.1 z.2.1 :=
    hm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have m2 : Measurable fun z : Ω × (Y × Y) => Φ z.1 z.2.2 :=
    hm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hbb : ∀ ω (q : Y × Y), |(Φ ω q.1 - t) * (Φ ω q.2 - t)| ≤ 4 := fun ω q => by
    rw [abs_mul]
    exact (mul_le_mul (h2 ω q.1) (h2 ω q.2) (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
  have hi : Integrable (fun z : Ω × (Y × Y) => (Φ z.1 z.2.1 - t) * (Φ z.1 z.2.2 - t)) (μ.prod (ν.prod ν)) :=
    Integrable.of_bound ((m1.sub_const t).mul (m2.sub_const t)).aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun z => hbb z.1 z.2)
  rw [integral_integral_swap hi]
  have hle : ∀ q : Y × Y, ∫ ω, (Φ ω q.1 - t) * (Φ ω q.2 - t) ∂μ ≤ bad.indicator (fun _ => (4 : ℝ)) q := by
    intro q
    by_cases hq : q ∈ bad
    · rw [Set.indicator_of_mem hq]
      refine (le_abs_self _).trans ?_
      have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => (Φ ω q.1 - t) * (Φ ω q.2 - t)) (C := 4)
        (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbb ω q)
      simpa using this
    · rw [Set.indicator_of_notMem hq, h q hq]
  refine (integral_mono hi.integral_prod_right ((integrable_const (4 : ℝ)).indicator hbad) hle).trans ?_
  rw [integral_indicator_const _ hbad, smul_eq_mul, mul_comm]

theorem measurable_val (x : CVNet.Pt K b → Fin N) (k : Fin K) (a : Fin N) :
    Measurable fun G : Tab N => val G x k a := by
  unfold val fit
  fun_prop

theorem measurable_term (k l : Fin K) (u w : Ix K b) : Measurable fun q : Tab N × (Ix K b → Fin N) =>
    val q.1 (fun p => q.2 (.inl p)) k (q.2 u) * val q.1 (fun p => q.2 (.inl p)) l (q.2 w) :=
  measurable_from_prod_countable_left fun _ => (measurable_val _ _ _).mul (measurable_val _ _ _)

/-- The averages are bounded measurable functions of the table. -/
theorem bm_avg [NeZero N] (k l : Fin K) (u w : Ix K b) : CVNet.BM fun G : Tab N => avg b G k l u w := by
  refine ⟨((measurable_term k l u w).stronglyMeasurable.integral_prod_right' (ν := ptsLaw N K b)).measurable, 1,
    fun G => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := ptsLaw N K b)
    (f := fun y => val G (fun p => y (.inl p)) k (y u) * val G (fun p => y (.inl p)) l (y w)) (C := 1)
    (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact abs_sin_mul_sin_le _ _)
  simpa [avg] using this

/-- For a covariance `c` between zero and the variance the mean of the product is at most one. -/
theorem abs_mean_le {v c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ v) : |Real.exp (-v) * Real.sinh c| ≤ 1 := by
  have e1 : Real.exp (-v) * Real.exp c ≤ 1 := by
    rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith)
  have e2 : 0 ≤ Real.sinh c := Real.sinh_nonneg_iff.2 h0
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le e2), Real.sinh_eq]
  have e3 : 0 ≤ Real.exp (-v) * Real.exp (-c) := by positivity
  nlinarith

#print axioms prob_pair
#print axioms sq_avg_le
#print axioms bm_avg

end BlindFit.BlkC
