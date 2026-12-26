import CVNet.Traj.ProductLaw
/-! # Second moment of a product of two independent centred sums, free of dimension

`pair_moment`: for centred `B s z : H →L G` and `a s z : H` with `‖B s z‖, ‖a s z‖ ≤ ε p z`,
`E ‖(∑ B s (x s)) (∑ a s (x s))‖² ≤ 6 n² ε⁴ E p⁴`. The operator norm of `B` is enough; no dimension enters.
`sum_fourth`: the case `B = ⟨a, ·⟩` is the fourth moment of a centred sum in a Hilbert space. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace CVNet

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} (P : Measure Z) [IsProbabilityMeasure P]

/-- If integrating out one coordinate gives zero at every sample, the expectation is zero. -/
theorem integral_zero_of_coord (s : Pt K b) {f : (Pt K b → Z) → ℝ}
    (h : ∀ x, ∫ z, f (Function.update x s z) ∂P = 0) : ∫ x, f x ∂sampleLaw K b P = 0 := by
  by_cases hf : Integrable f (sampleLaw K b P)
  · have hφ : Measurable fun q : (Pt K b → Z) × Z => Function.update q.1 s q.2 := measurable_update' (a := s)
    have e := map_update_sampleLaw (K := K) (b := b) P s
    have hf' : Integrable f (((sampleLaw K b P).prod P).map fun q : (Pt K b → Z) × Z => Function.update q.1 s q.2) := by
      rwa [e]
    have h1 : Integrable (fun q : (Pt K b → Z) × Z => f (Function.update q.1 s q.2)) ((sampleLaw K b P).prod P) :=
      hf'.comp_measurable hφ
    calc ∫ x, f x ∂sampleLaw K b P
        = ∫ x, f x ∂(((sampleLaw K b P).prod P).map fun q : (Pt K b → Z) × Z => Function.update q.1 s q.2) := by rw [e]
      _ = ∫ q, f (Function.update q.1 s q.2) ∂((sampleLaw K b P).prod P) :=
          integral_map hφ.aemeasurable hf'.aestronglyMeasurable
      _ = ∫ x, ∫ z, f (Function.update x s z) ∂P ∂sampleLaw K b P := integral_prod _ h1
      _ = 0 := by simp [h]
  · exact integral_undef hf

/-- A function of one coordinate. -/
theorem coord_int (s : Pt K b) {f : Z → ℝ} (hf : Integrable f P) :
    Integrable (fun x : Pt K b → Z => f (x s)) (sampleLaw K b P) ∧
      ∫ x, f (x s) ∂sampleLaw K b P = ∫ z, f z ∂P := by
  have hm : MeasurePreserving (fun x : Pt K b → Z => x s) (sampleLaw K b P) P :=
    measurePreserving_eval (fun _ : Pt K b => P) s
  have hf' : Integrable f ((sampleLaw K b P).map fun x : Pt K b → Z => x s) := by rw [hm.map_eq]; exact hf
  refine ⟨hf'.comp_measurable hm.measurable, ?_⟩
  rw [← integral_map hm.measurable.aemeasurable hf'.aestronglyMeasurable, hm.map_eq]
end

/-- A family that is orthogonal except that each member may correlate with one partner. -/
theorem integral_norm_sum_sq_le {J Ω G : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (V : J → Ω → G) (σ : J → J) {v : ℝ}
    (mV : ∀ i, AEStronglyMeasurable (V i) μ) (hV : ∀ i, Integrable (fun x => ‖V i x‖ ^ 2) μ)
    (hv : ∀ i, ∫ x, ‖V i x‖ ^ 2 ∂μ ≤ v)
    (h0 : ∀ i j, j ≠ i → j ≠ σ i → ∫ x, inner ℝ (V i x) (V j x) ∂μ = 0) :
    ∫ x, ‖∑ i, V i x‖ ^ 2 ∂μ ≤ 2 * Fintype.card J * v := by
  have hpt : ∀ i j x, |inner ℝ (V i x) (V j x)| ≤ (‖V i x‖ ^ 2 + ‖V j x‖ ^ 2) / 2 := by
    intro i j x
    have h1 := abs_real_inner_le_norm (V i x) (V j x)
    nlinarith [sq_nonneg (‖V i x‖ - ‖V j x‖)]
  have hint : ∀ i j, Integrable (fun x => inner ℝ (V i x) (V j x)) μ := fun i j =>
    (((hV i).add (hV j)).div_const 2).mono' ((mV i).inner (mV j)) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hpt i j x)
  have hle : ∀ i j, ∫ x, inner ℝ (V i x) (V j x) ∂μ ≤ v := by
    intro i j
    calc ∫ x, inner ℝ (V i x) (V j x) ∂μ ≤ ∫ x, (‖V i x‖ ^ 2 + ‖V j x‖ ^ 2) / 2 ∂μ :=
          integral_mono (hint i j) (((hV i).add (hV j)).div_const 2) fun x => (le_abs_self _).trans (hpt i j x)
      _ = (∫ x, ‖V i x‖ ^ 2 ∂μ + ∫ x, ‖V j x‖ ^ 2 ∂μ) / 2 := by
          rw [integral_div, integral_add (hV i) (hV j)]
      _ ≤ v := by linarith [hv i, hv j]
  have hrow : ∀ i, ∑ j, ∫ x, inner ℝ (V i x) (V j x) ∂μ ≤ 2 * v := by
    intro i
    have hv0 : 0 ≤ v := (integral_nonneg fun x => by positivity).trans (hv i)
    rw [← Finset.sum_subset (Finset.subset_univ ({i, σ i} : Finset J)) fun j _ hj => ?_]
    · refine (Finset.sum_le_card_nsmul _ _ v fun j _ => hle i j).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hv0
      exact_mod_cast Finset.card_le_two
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact h0 i j hj.1 hj.2
  calc ∫ x, ‖∑ i, V i x‖ ^ 2 ∂μ = ∫ x, ∑ i, ∑ j, inner ℝ (V i x) (V j x) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
        exact Finset.sum_comm
    _ = ∑ i, ∑ j, ∫ x, inner ℝ (V i x) (V j x) ∂μ := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
        exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hint i j
    _ ≤ ∑ _i : J, 2 * v := Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} (P : Measure Z) [IsProbabilityMeasure P]
  {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]

/-- **Second moment of a product of two centred sums over the same independent sample.** -/
theorem pair_moment (B : Pt K b → Z → H →L[ℝ] G) (a : Pt K b → Z → H) (p : Z → ℝ) {ε m4 : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ z, 0 ≤ p z) (hpi : Integrable (fun z => p z ^ 4) P) (hpm : ∫ z, p z ^ 4 ∂P ≤ m4) (mp : AEStronglyMeasurable p P)
    (mB : ∀ s v, Measurable fun z => B s z v) (ma : ∀ s, Measurable (a s))
    (hB : ∀ s z, ‖B s z‖ ≤ ε * p z) (ha : ∀ s z, ‖a s z‖ ≤ ε * p z)
    (B0 : ∀ s v, ∫ z, B s z v ∂P = 0) (a0 : ∀ s, ∫ z, a s z ∂P = 0) :
    Integrable (fun x => ‖(∑ s, B s (x s)) (∑ s, a s (x s))‖ ^ 2) (sampleLaw K b P) ∧
      ∫ x, ‖(∑ s, B s (x s)) (∑ s, a s (x s))‖ ^ 2 ∂sampleLaw K b P ≤ 6 * ((K : ℝ) * b) ^ 2 * (ε ^ 4 * m4) := by
  classical
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = sampleLaw K b P := ⟨_, rfl⟩
  -- one term of the double sum
  let U : Pt K b → Pt K b → (Pt K b → Z) → G := fun s s' x => B s (x s) (a s' (x s'))
  have hpi1 : Integrable p P := by
    refine ((integrable_const (1 : ℝ)).add hpi).mono' mp (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hp z)]
    show p z ≤ 1 + p z ^ 4
    nlinarith [sq_nonneg (p z ^ 2 - 1), sq_nonneg (p z - 1), sq_nonneg (p z ^ 2)]
  have mU : ∀ s s', Measurable (U s s') := by
    intro s s'
    have h1 : Measurable fun q : Z × H => B s q.1 q.2 := by
      have h := measurable_uncurry_of_continuous_of_measurable (u := fun (v : H) (z : Z) => B s z v)
        (fun z => (B s z).continuous) (fun v => mB s v)
      exact h.comp measurable_swap
    have h2 : Measurable fun x : Pt K b → Z => a s' (x s') := (ma s').comp (measurable_pi_apply s')
    have h3 : Measurable fun x : Pt K b → Z => (x s, a s' (x s')) := (measurable_pi_apply s).prodMk h2
    exact h1.comp h3
  have hU : ∀ s s' x, ‖U s s' x‖ ^ 2 ≤ ε ^ 4 * ((p (x s) ^ 4 + p (x s') ^ 4) / 2) := by
    intro s s' x
    have h1 : ‖U s s' x‖ ≤ (ε * p (x s)) * (ε * p (x s')) :=
      ((B s (x s)).le_opNorm _).trans (mul_le_mul (hB _ _) (ha _ _) (norm_nonneg _) (mul_nonneg hε (hp _)))
    calc ‖U s s' x‖ ^ 2 ≤ ((ε * p (x s)) * (ε * p (x s'))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ε ^ 4 * (p (x s) ^ 2 * p (x s') ^ 2) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [sq_nonneg (p (x s) ^ 2 - p (x s') ^ 2)]
  have iD : ∀ s s', Integrable (fun x : Pt K b → Z => ε ^ 4 * ((p (x s) ^ 4 + p (x s') ^ 4) / 2)) μ := by
    intro s s'
    rw [hμ]
    exact ((((coord_int P s hpi).1).add (coord_int P s' hpi).1).div_const 2).const_mul _
  have iU : ∀ s s', Integrable (fun x => ‖U s s' x‖ ^ 2) μ := fun s s' =>
    (iD s s').mono' ((mU s s').norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hU s s' x)
  have bU : ∀ s s', ∫ x, ‖U s s' x‖ ^ 2 ∂μ ≤ ε ^ 4 * m4 := by
    intro s s'
    refine (integral_mono (iU s s') (iD s s') (hU s s')).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hμ, integral_div, integral_add (coord_int P s hpi).1 (coord_int P s' hpi).1, (coord_int P s hpi).2,
      (coord_int P s' hpi).2]
    linarith
  -- off-diagonal and diagonal parts
  let V : Pt K b × Pt K b → (Pt K b → Z) → G := fun i x => if i.1 = i.2 then 0 else U i.1 i.2 x
  have hm4 : 0 ≤ ε ^ 4 * m4 := mul_nonneg (by positivity) ((integral_nonneg fun z => by positivity).trans hpm)
  have off : ∫ x, ‖∑ i, V i x‖ ^ 2 ∂μ ≤ 2 * Fintype.card (Pt K b × Pt K b) * (ε ^ 4 * m4) := by
    refine integral_norm_sum_sq_le V (fun i => (i.2, i.1)) (fun i => ?_) (fun i => ?_) (fun i => ?_) ?_
    · by_cases h : i.1 = i.2
      · simp only [V, h, ite_true]; exact aestronglyMeasurable_const
      · simp only [V, h, ite_false]; exact (mU _ _).aestronglyMeasurable
    · by_cases h : i.1 = i.2
      · simp only [V, h, ite_true]; simp
      · simp only [V, h, ite_false]; exact iU _ _
    · by_cases h : i.1 = i.2
      · simp only [V, h, ite_true]; simpa using hm4
      · simp only [V, h, ite_false]; exact bU _ _
    · rintro ⟨s, s'⟩ ⟨r, r'⟩ hne hsw
      by_cases h : s = s'
      · simp [V, h]
      by_cases h' : r = r'
      · simp [V, h']
      simp only [V, h, h', ite_false]
      simp only [ne_eq, Prod.mk.injEq, not_and] at hne hsw
      have iB : ∀ s v, Integrable (fun z => B s z v) P := fun s v =>
        ((hpi1.const_mul ε).mul_const ‖v‖).mono' (mB s v).aestronglyMeasurable (ae_of_all _ fun z =>
          ((B s z).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hB s z) (norm_nonneg _)))
      have ia : ∀ s, Integrable (a s) P := fun s =>
        (hpi1.const_mul ε).mono' (ma s).aestronglyMeasurable (ae_of_all _ fun z => ha s z)
      rw [hμ]
      by_cases c1 : s = r ∨ s = r'
      · -- then `s'` is not among `r, r'`
        have c2 : s' ≠ r ∧ s' ≠ r' := by
          rcases c1 with rfl | rfl
          · exact ⟨fun e => h e.symm, fun e => hne rfl e.symm⟩
          · exact ⟨fun e => hsw e.symm rfl, fun e => h e.symm⟩
        refine integral_zero_of_coord P s' fun x => ?_
        have e : ∀ z, inner ℝ (U s s' (Function.update x s' z)) (U r r' (Function.update x s' z))
            = inner ℝ (U r r' x) (B s (x s) (a s' z)) := by
          intro z
          simp only [U, Function.update_self, Function.update_of_ne h, Function.update_of_ne c2.1.symm,
            Function.update_of_ne c2.2.symm]
          exact real_inner_comm _ _
        simp only [e]
        rw [integral_inner (((B s (x s)).integrable_comp (ia s')))]
        rw [ContinuousLinearMap.integral_comp_comm _ (ia s'), a0, map_zero, inner_zero_right]
      · push Not at c1
        refine integral_zero_of_coord P s fun x => ?_
        have e : ∀ z, inner ℝ (U s s' (Function.update x s z)) (U r r' (Function.update x s z))
            = inner ℝ (U r r' x) (B s z (a s' (x s'))) := by
          intro z
          simp only [U, Function.update_self, Function.update_of_ne (Ne.symm h), Function.update_of_ne c1.1.symm,
            Function.update_of_ne c1.2.symm]
          exact real_inner_comm _ _
        simp only [e]
        rw [integral_inner (iB s _), B0, inner_zero_right]
  have cardN : (Fintype.card (Pt K b) : ℝ) = (K : ℝ) * b := by simp [Pt]
  have cardJ : (Fintype.card (Pt K b × Pt K b) : ℝ) = ((K : ℝ) * b) ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, cardN]; ring
  have split : ∀ x, (∑ s, B s (x s)) (∑ s, a s (x s)) = ∑ i, V i x + ∑ s, U s s x := by
    intro x
    have h1 : (∑ s, B s (x s)) (∑ s, a s (x s)) = ∑ s, ∑ s', U s s' x := by
      have h0 := map_sum (ContinuousLinearMap.apply ℝ G (∑ s, a s (x s))) (fun s => B s (x s)) Finset.univ
      simp only [ContinuousLinearMap.apply_apply] at h0
      rw [h0]
      exact Finset.sum_congr rfl fun s _ => by rw [map_sum]
    have h3 : ∑ i, V i x = ∑ s, ∑ s', V (s, s') x := Fintype.sum_prod_type _
    rw [h1, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h2 : U s s x = ∑ s', if s = s' then U s s' x else 0 := by simp
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s' _ => ?_
    by_cases h : s = s' <;> simp [V, h]
  have mV : Measurable fun x => ∑ i, V i x := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    by_cases h : i.1 = i.2
    · simp only [V, h, ite_true]; exact measurable_const
    · simp only [V, h, ite_false]; exact mU _ _
  have mDg : Measurable fun x => ∑ s, U s s x := Finset.measurable_fun_sum _ fun s _ => mU s s
  have hdg : ∀ x, ‖∑ s, U s s x‖ ^ 2 ≤ ((K : ℝ) * b) * ∑ s, ‖U s s x‖ ^ 2 := by
    intro x
    calc ‖∑ s, U s s x‖ ^ 2 ≤ (∑ s, ‖U s s x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (Finset.univ : Finset (Pt K b)).card * ∑ s, ‖U s s x‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = _ := by rw [Finset.card_univ, cardN]
  have iDg' : Integrable (fun x => ((K : ℝ) * b) * ∑ s, ‖U s s x‖ ^ 2) μ :=
    (integrable_finsetSum _ fun s _ => iU s s).const_mul _
  have iDg : Integrable (fun x => ‖∑ s, U s s x‖ ^ 2) μ :=
    iDg'.mono' (mDg.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hdg x)
  have bDg : ∫ x, ‖∑ s, U s s x‖ ^ 2 ∂μ ≤ ((K : ℝ) * b) ^ 2 * (ε ^ 4 * m4) := by
    refine (integral_mono iDg iDg' hdg).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun s _ => iU s s]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => bU s s) (by positivity)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardN]; ring
  have hsq : ∀ x, ‖∑ i, V i x‖ ^ 2 ≤ (((K : ℝ) * b) ^ 2) * ∑ i, ‖V i x‖ ^ 2 := by
    intro x
    calc ‖∑ i, V i x‖ ^ 2 ≤ (∑ i, ‖V i x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (Finset.univ : Finset (Pt K b × Pt K b)).card * ∑ i, ‖V i x‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = _ := by rw [Finset.card_univ, cardJ]
  have iVs : ∀ i, Integrable (fun x => ‖V i x‖ ^ 2) μ := by
    intro i
    by_cases h : i.1 = i.2
    · simp only [V, h, ite_true]; simp
    · simp only [V, h, ite_false]; exact iU _ _
  have iV : Integrable (fun x => ‖∑ i, V i x‖ ^ 2) μ :=
    ((integrable_finsetSum _ fun i _ => iVs i).const_mul (((K : ℝ) * b) ^ 2)).mono'
      (mV.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hsq x)
  have hfin : ∀ x, ‖(∑ s, B s (x s)) (∑ s, a s (x s))‖ ^ 2 ≤ 2 * ‖∑ i, V i x‖ ^ 2 + 2 * ‖∑ s, U s s x‖ ^ 2 := by
    intro x
    rw [split]
    have h1 := norm_add_le (∑ i, V i x) (∑ s, U s s x)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖∑ i, V i x‖ - ‖∑ s, U s s x‖)]
  have iR : Integrable (fun x => 2 * ‖∑ i, V i x‖ ^ 2 + 2 * ‖∑ s, U s s x‖ ^ 2) μ := (iV.const_mul 2).add (iDg.const_mul 2)
  have iF : Integrable (fun x => ‖(∑ s, B s (x s)) (∑ s, a s (x s))‖ ^ 2) μ := by
    refine iR.mono' ?_ (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact hfin x)
    simp only [split]
    exact ((mV.add mDg).norm.pow_const 2).aestronglyMeasurable
  rw [← hμ]
  refine ⟨iF, (integral_mono iF iR hfin).trans ?_⟩
  rw [integral_add (iV.const_mul 2) (iDg.const_mul 2), integral_const_mul, integral_const_mul]
  rw [cardJ] at off
  nlinarith

/-- **Fourth moment of a centred sum in a Hilbert space.** -/
theorem sum_fourth (a : Pt K b → Z → H) (p : Z → ℝ) {ε m4 : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ z, 0 ≤ p z) (hpi : Integrable (fun z => p z ^ 4) P) (hpm : ∫ z, p z ^ 4 ∂P ≤ m4) (mp : AEStronglyMeasurable p P)
    (ma : ∀ s, Measurable (a s)) (ha : ∀ s z, ‖a s z‖ ≤ ε * p z) (a0 : ∀ s, ∫ z, a s z ∂P = 0) :
    Integrable (fun x => ‖∑ s, a s (x s)‖ ^ 4) (sampleLaw K b P) ∧
      ∫ x, ‖∑ s, a s (x s)‖ ^ 4 ∂sampleLaw K b P ≤ 6 * ((K : ℝ) * b) ^ 2 * (ε ^ 4 * m4) := by
  have hpi1 : Integrable p P := by
    refine ((integrable_const (1 : ℝ)).add hpi).mono' mp (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hp z)]
    show p z ≤ 1 + p z ^ 4
    nlinarith [sq_nonneg (p z ^ 2 - 1), sq_nonneg (p z - 1), sq_nonneg (p z ^ 2)]
  have ia : ∀ s, Integrable (a s) P := fun s =>
    (hpi1.const_mul ε).mono' (ma s).aestronglyMeasurable (ae_of_all _ fun z => ha s z)
  have key := pair_moment P (fun s z => innerSL ℝ (a s z)) a p hε hp hpi hpm mp
    (fun s v => by simpa using (ma s).inner measurable_const) ma (fun s z => by simpa using ha s z) ha
    (fun s v => by
      have h : ∀ z, (innerSL ℝ (a s z)) v = inner ℝ v (a s z) := fun z => by simp [real_inner_comm]
      simp only [h]
      rw [integral_inner (ia s), a0, inner_zero_right]) a0
  have e : ∀ x : Pt K b → Z, ‖(∑ s, innerSL ℝ (a s (x s))) (∑ s, a s (x s))‖ ^ 2 = ‖∑ s, a s (x s)‖ ^ 4 := by
    intro x
    rw [← map_sum, innerSL_apply_apply, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (by positivity)]
    ring
  simp only [e] at key
  exact key
end
end CVNet
