import CVNet.NetData
/-! # Readouts of several tokens and their moments -/

open MeasureTheory Finset
open scoped ENNReal

namespace CVNet

/-- `N` tokens of dimension `d`. -/
abbrev Tok (N d : ℕ) := Fin N → EuclideanSpace ℝ (Fin d)

/-- Parameters: the matrix `W ∈ ℝ^{μ × d}` that meets the tokens and the remaining parameters `v
∈ ℝ^ι`. -/
abbrev TPar (d : ℕ) (μ ι : Type) [Fintype μ] [Fintype ι] := WithLp 2 (EuclideanSpace ℝ (μ × Fin d) × EuclideanSpace ℝ ι)
/-- Readout: `W x_p` for every token together with the remaining parameters `v`. -/
abbrev TRd (N : ℕ) (μ ι : Type) [Fintype μ] [Fintype ι] := WithLp 2 (EuclideanSpace ℝ (Fin N × μ) × EuclideanSpace ℝ ι)

section defs
variable {d N : ℕ} {μ ι : Type} [Fintype μ] [Fintype ι]

/-- `W ↦ (W x_p)_p`. -/
noncomputable def tokL (x : Tok N d) : EuclideanSpace ℝ (μ × Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin N × μ) where
  toFun W := WithLp.toLp 2 fun pi => ∑ j, W (pi.2, j) * x pi.1 j
  map_add' W W' := by
    ext pi
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c W := by
    ext pi
    simp [Finset.mul_sum, mul_assoc]

/-- The readout map `(W, v) ↦ ((W x_p)_p, v)`. -/
noncomputable def trdL (x : Tok N d) : TPar d μ ι →L[ℝ] TRd N μ ι :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin N × μ)) (EuclideanSpace ℝ ι)).symm :
      (EuclideanSpace ℝ (Fin N × μ) × EuclideanSpace ℝ ι) →L[ℝ] TRd N μ ι).comp
    (((LinearMap.toContinuousLinearMap (tokL x)).prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (μ × Fin d)) (EuclideanSpace ℝ ι)) :
        TPar d μ ι →L[ℝ] (EuclideanSpace ℝ (μ × Fin d) × EuclideanSpace ℝ ι)))

theorem trdL_fst (x : Tok N d) (θ : TPar d μ ι) (p : Fin N) (i : μ) :
    (trdL x θ).fst (p, i) = ∑ j, θ.fst (i, j) * x p j := rfl
theorem trdL_snd (x : Tok N d) (θ : TPar d μ ι) : (trdL x θ).snd = θ.snd := rfl

/-- The `i`-th row of `W`. -/
noncomputable def trow (θ : TPar d μ ι) (i : μ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j => θ.fst (i, j)

theorem trdL_fst_inner (x : Tok N d) (θ : TPar d μ ι) (p : Fin N) (i : μ) :
    (trdL x θ).fst (p, i) = inner ℝ (x p) (trow θ i) := by
  rw [trdL_fst, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [trow]

theorem trdL_norm_sq (x : Tok N d) (θ : TPar d μ ι) :
    ‖trdL x θ‖ ^ 2 = ∑ p, ∑ i, (inner ℝ (x p) (trow θ i)) ^ 2 + ‖θ.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, trdL_snd, Fintype.sum_prod_type]
  simp only [trdL_fst_inner]

theorem tpar_norm_sq (θ : TPar d μ ι) : ‖θ‖ ^ 2 = ∑ i, ‖trow θ i‖ ^ 2 + ‖θ.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [EuclideanSpace.real_norm_sq_eq, trow]

theorem trow_le (θ : TPar d μ ι) (i : μ) : ‖trow θ i‖ ≤ ‖θ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [tpar_norm_sq θ]
  have h := Finset.single_le_sum (f := fun i => ‖trow θ i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 := sq_nonneg ‖θ.snd‖
  linarith

theorem tsnd_le (θ : TPar d μ ι) : ‖θ.snd‖ ≤ ‖θ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [tpar_norm_sq θ]
  have h : 0 ≤ ∑ i, ‖trow θ i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

theorem continuous_trdL (θ : TPar d μ ι) : Continuous fun x : Tok N d => trdL x θ := by
  refine (WithLp.prod_continuous_toLp 2 _ _).comp (Continuous.prodMk ?_ continuous_const)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun pi => ?_)
  exact continuous_finsetSum _ fun j _ => continuous_const.mul ((PiLp.continuous_apply 2 _ j).comp (continuous_apply pi.1))

end defs

theorem tok_pow_sum_le {κ : Type*} [Fintype κ] [Nonempty κ] (a : κ → ℝ) (ha : ∀ k, 0 ≤ a k) (q : ℕ) :
    (∑ k, a k) ^ q ≤ (Fintype.card κ : ℝ) ^ q * ∑ k, a k ^ q := by
  have hc : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  cases q with
  | zero => simpa using hc
  | succ n =>
    have h := pow_sum_div_card_le_sum_pow (s := (univ : Finset κ)) (f := a) (fun k _ => ha k) n
    rw [card_univ, div_le_iff₀ (by positivity)] at h
    refine h.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (Nat.le_succ n))
      (Finset.sum_nonneg fun k _ => pow_nonneg (ha k) _)

theorem tok_sum_sq_le {κ : Type*} (s : Finset κ) (a : κ → ℝ) (ha : ∀ k, 0 ≤ a k) : ∑ k ∈ s, a k ^ 2 ≤ (∑ k ∈ s, a k) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [sum_insert hk, sum_insert hk]
    have h1 := ha k
    have h2 : 0 ≤ ∑ k ∈ s, a k := sum_nonneg fun k _ => ha k
    nlinarith

/-- Condition on the token law: every token is sub-Gaussian in every direction, `E exp(⟨x_p, u⟩²
/ C₁²) ≤ 2` for `‖u‖ ≤ 1`. The mean need not be zero and the tokens need not be independent. -/
def TokSubG {Z : Type*} [MeasurableSpace Z] {N d : ℕ} (C₁ : ℝ) (P : Measure Z) (feat : Z → Tok N d) : Prop :=
  ∀ (p : Fin N) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ ≤ 1 →
    ∫⁻ z, ENNReal.ofReal (Real.exp ((inner ℝ (feat z p) u) ^ 2 / C₁ ^ 2)) ∂P ≤ 2

/-- The parameters of one row. -/
noncomputable def oneRow {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : Par d 1 0 :=
  WithLp.toLp 2 (WithLp.toLp 2 fun ij => u ij.2, 0)

theorem oneRow_row {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin 1) : feat_row (oneRow u) i = u := by
  ext j
  rfl

theorem oneRow_snd {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : (oneRow u).snd = 0 := rfl

theorem oneRow_norm {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : ‖oneRow u‖ = ‖u‖ := by
  have h := feat_norm_sq (oneRow u)
  simp only [oneRow_row, oneRow_snd, norm_zero, Fin.sum_univ_one] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa using h)

theorem oneRow_rdL {d : ℕ} (x u : EuclideanSpace ℝ (Fin d)) : ‖rdL d 1 0 x (oneRow u)‖ = |inner ℝ x u| := by
  have h := feat_norm_rdL_sq x (oneRow u)
  simp only [oneRow_row, oneRow_snd, norm_zero, Fin.sum_univ_one] at h
  rw [← sq_abs (inner ℝ x u)] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 (by simpa using h)

section moments
variable {Z : Type} [MeasurableSpace Z] {N d : ℕ} {C₁ : ℝ} {P : Measure Z} {feat : Z → Tok N d}

/-- The `p`-th token as a sample with a single token (the label is arbitrary). -/
def asSmp (feat : Z → Tok N d) (p : Fin N) (z : Z) : Smp d := (feat z p, true)

omit [MeasurableSpace Z] in
theorem asSmp_fst (feat : Z → Tok N d) (p : Fin N) (z : Z) : (asSmp feat p z).1 = feat z p := rfl

theorem measurable_asSmp (hf : Measurable feat) (p : Fin N) : Measurable (asSmp feat p) :=
  ((measurable_pi_apply p).comp hf).prodMk measurable_const

theorem TokSubG.subG (h : TokSubG C₁ P feat) (hf : Measurable feat) (p : Fin N) : SubG C₁ (P.map (asSmp feat p)) := by
  intro u hu
  have hm : Measurable fun z : Smp d => ENNReal.ofReal (Real.exp ((inner ℝ z.1 u) ^ 2 / C₁ ^ 2)) :=
    (Real.measurable_exp.comp (((feat_meas_inner u).pow_const 2).div_const _)).ennreal_ofReal
  rw [lintegral_map hm (measurable_asSmp hf p)]
  exact h p u hu

end moments

theorem tok_inner_moment (C₁ : ℝ) (hC₁ : 0 < C₁) (q : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Z : Type} [MeasurableSpace Z] {N d : ℕ} (P : Measure Z) [IsProbabilityMeasure P] (feat : Z → Tok N d),
      Measurable feat → TokSubG C₁ P feat → ∀ (p : Fin N) (u : EuclideanSpace ℝ (Fin d)),
        Integrable (fun z => |(inner ℝ (feat z p) u : ℝ)| ^ q) P ∧ ∫ z, |(inner ℝ (feat z p) u : ℝ)| ^ q ∂P ≤ C * ‖u‖ ^ q := by
  obtain ⟨C, hC1, hC⟩ := subG_dir 1 0 C₁ hC₁ q
  refine ⟨C, hC1, fun P _ feat hf hP p u => ?_⟩
  have hm := measurable_asSmp hf p
  have hpr : IsProbabilityMeasure (P.map (asSmp feat p)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  obtain ⟨h1, h2⟩ := hC _ (P.map (asSmp feat p)) (hP.subG hf p) (oneRow u)
  simp only [oneRow_rdL, oneRow_norm] at h1 h2
  have h3 := (integrable_map_measure h1.aestronglyMeasurable hm.aemeasurable).1 h1
  rw [integral_map hm.aemeasurable h1.aestronglyMeasurable] at h2
  exact ⟨h3, h2⟩

section dir
variable {N d : ℕ} {μ ι : Type} [Fintype μ] [Fintype ι]

/-- Components of the readout norm. -/
noncomputable def tcomp (x : Tok N d) (θ : TPar d μ ι) : Option (Fin N × μ) → ℝ
  | none => ‖θ.snd‖
  | some pi => |inner ℝ (x pi.1) (trow θ pi.2)|

theorem tcomp_nonneg (x : Tok N d) (θ : TPar d μ ι) (o : Option (Fin N × μ)) : 0 ≤ tcomp x θ o := by
  cases o
  · exact norm_nonneg _
  · exact abs_nonneg _

theorem trdL_norm_le (x : Tok N d) (θ : TPar d μ ι) : ‖trdL x θ‖ ≤ ∑ o, tcomp x θ o := by
  refine le_of_sq_le_sq ?_ (sum_nonneg fun o _ => tcomp_nonneg x θ o)
  refine le_trans (le_of_eq ?_) (tok_sum_sq_le univ (tcomp x θ) (tcomp_nonneg x θ))
  rw [trdL_norm_sq, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [tcomp, sq_abs]
  ring

end dir

theorem tok_dir (N : ℕ) (μ ι : Type) [Fintype μ] [Fintype ι] (C₁ : ℝ) (hC₁ : 0 < C₁) (q : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Z : Type} [MeasurableSpace Z] {d : ℕ} (P : Measure Z) [IsProbabilityMeasure P] (feat : Z → Tok N d),
      Measurable feat → TokSubG C₁ P feat → ∀ ϑ : TPar d μ ι,
        Integrable (fun z => ‖trdL (feat z) ϑ‖ ^ q) P ∧ ∫ z, ‖trdL (feat z) ϑ‖ ^ q ∂P ≤ C * ‖ϑ‖ ^ q := by
  obtain ⟨C, hC1, hC⟩ := tok_inner_moment C₁ hC₁ q
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (Fintype.card (Option (Fin N × μ)) : ℝ) := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast Fintype.card_pos
  refine ⟨n ^ q * (n * C), ?_, fun P _ feat hf hP ϑ => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn1) (one_le_mul_of_one_le_of_one_le hn1 hC1)
  have hI : ∀ o, Integrable (fun z => tcomp (feat z) ϑ o ^ q) P ∧ ∫ z, tcomp (feat z) ϑ o ^ q ∂P ≤ C * ‖ϑ‖ ^ q := by
    intro o
    cases o with
    | none =>
      show Integrable (fun _ => ‖ϑ.snd‖ ^ q) P ∧ ∫ _z, ‖ϑ.snd‖ ^ q ∂P ≤ C * ‖ϑ‖ ^ q
      refine ⟨integrable_const _, ?_⟩
      rw [integral_const, probReal_univ, one_smul]
      have h1 : ‖ϑ.snd‖ ^ q ≤ ‖ϑ‖ ^ q := pow_le_pow_left₀ (norm_nonneg _) (tsnd_le ϑ) q
      have h2 : 0 ≤ ‖ϑ‖ ^ q := by positivity
      nlinarith
    | some pi =>
      obtain ⟨h1, h2⟩ := hC P feat hf hP pi.1 (trow ϑ pi.2)
      refine ⟨h1, h2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (trow_le ϑ pi.2) q) (by linarith)
  have hb : ∀ z, ‖trdL (feat z) ϑ‖ ^ q ≤ n ^ q * ∑ o, tcomp (feat z) ϑ o ^ q := fun z => by
    rw [hn]
    exact (pow_le_pow_left₀ (norm_nonneg _) (trdL_norm_le _ _) q).trans (tok_pow_sum_le _ (tcomp_nonneg _ _) q)
  have hS : Integrable (fun z => n ^ q * ∑ o, tcomp (feat z) ϑ o ^ q) P :=
    (integrable_finsetSum _ fun o _ => (hI o).1).const_mul _
  have hm : AEStronglyMeasurable (fun z => ‖trdL (feat z) ϑ‖ ^ q) P :=
    ((((continuous_trdL ϑ).measurable.comp hf).norm).pow_const q).aestronglyMeasurable
  have hint : Integrable (fun z => ‖trdL (feat z) ϑ‖ ^ q) P := by
    refine hS.mono' hm (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb z
  refine ⟨hint, (integral_mono hint hS hb).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun o _ => (hI o).1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_le_sum fun o _ => (hI o).2).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, ← hn, mul_assoc]

section op
variable {Z : Type} [MeasurableSpace Z] {N d K b : ℕ} {μ ι : Type} [Fintype μ] [Fintype ι]

/-- Operator norm of the data matrix of the `p`-th token (through the readout with one token and
one row). -/
noncomputable def tokOp (feat : Z → Tok N d) (p : Fin N) (x : Pt K b → Z) : ℝ :=
  stackNorm (fun z : Smp d => rdL d 1 0 z.1) fun s => asSmp feat p (x s)

omit [MeasurableSpace Z] in
theorem tokOp_sum_le (feat : Z → Tok N d) (p : Fin N) (x : Pt K b → Z) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ s, (inner ℝ (feat (x s) p) u) ^ 2 ≤ tokOp feat p x ^ 2 * ‖u‖ ^ 2 := by
  have h := stack_le (fun z : Smp d => rdL d 1 0 z.1) (fun s => asSmp feat p (x s)) (oneRow u)
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow, oneRow_norm] at h2
  simpa only [oneRow_rdL, asSmp_fst, sq_abs, tokOp] using h2

omit [MeasurableSpace Z] in
theorem tok_stack_le (feat : Z → Tok N d) (x : Pt K b → Z) :
    stackNorm (fun z => (trdL (feat z) : TPar d μ ι →L[ℝ] TRd N μ ι)) x ≤ ∑ p, tokOp feat p x + √((K : ℝ) * b) := by
  have hn : 0 ≤ (K : ℝ) * b := by positivity
  have hS : ∀ p, 0 ≤ tokOp feat p x := fun p => stackNorm_nonneg _ _
  have hS0 : 0 ≤ ∑ p, tokOp feat p x := sum_nonneg fun p _ => hS p
  refine feat_stackNorm_le _ _ fun ϑ hϑ => ?_
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hc : (Fintype.card (Pt K b) : ℝ) = (K : ℝ) * b := by simp [Pt]
  have h1 : ∑ s, ‖trdL (feat (x s)) ϑ‖ ^ 2 ≤ (∑ p, tokOp feat p x ^ 2 + (K : ℝ) * b) * ‖ϑ‖ ^ 2 := by
    calc ∑ s, ‖trdL (feat (x s)) ϑ‖ ^ 2
        = ∑ s, (∑ p, ∑ i, (inner ℝ (feat (x s) p) (trow ϑ i)) ^ 2 + ‖ϑ.snd‖ ^ 2) :=
          Finset.sum_congr rfl fun s _ => trdL_norm_sq _ _
      _ = ∑ p, ∑ i, ∑ s, (inner ℝ (feat (x s) p) (trow ϑ i)) ^ 2 + (K : ℝ) * b * ‖ϑ.snd‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ ≤ ∑ p, ∑ i, tokOp feat p x ^ 2 * ‖trow ϑ i‖ ^ 2 + (K : ℝ) * b * ‖ϑ.snd‖ ^ 2 := by
          gcongr with p _ i _
          exact tokOp_sum_le feat p x _
      _ = (∑ p, tokOp feat p x ^ 2) * ∑ i, ‖trow ϑ i‖ ^ 2 + (K : ℝ) * b * ‖ϑ.snd‖ ^ 2 := by
          rw [Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
      _ ≤ (∑ p, tokOp feat p x ^ 2 + (K : ℝ) * b) * ‖ϑ‖ ^ 2 := by
          rw [tpar_norm_sq]
          have e1 : 0 ≤ ∑ i, ‖trow ϑ i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have e2 : 0 ≤ ‖ϑ.snd‖ ^ 2 := sq_nonneg _
          have e3 : 0 ≤ ∑ p, tokOp feat p x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith [mul_nonneg e3 e2, mul_nonneg hn e1]
  have h2 : 0 ≤ ∑ p, tokOp feat p x ^ 2 + (K : ℝ) * b := by
    have : 0 ≤ ∑ p, tokOp feat p x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  refine h1.trans ((mul_le_of_le_one_right h2 (pow_le_one₀ (norm_nonneg _) hϑ)).trans ?_)
  have h3 := tok_sum_sq_le univ (fun p => tokOp feat p x) hS
  have h4 := Real.sq_sqrt hn
  have h5 := mul_nonneg hS0 (Real.sqrt_nonneg ((K : ℝ) * b))
  nlinarith

end op

theorem tok_op (N : ℕ) (μ ι : Type) [Fintype μ] [Fintype ι] (C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (q : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Z : Type} [MeasurableSpace Z] (K b d : ℕ) (P : Measure Z) [IsProbabilityMeasure P]
      (feat : Z → Tok N d), 1 ≤ K → 1 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → Measurable feat → TokSubG C₁ P feat →
        Integrable (fun x : Pt K b → Z => stackNorm (fun z => (trdL (feat z) : TPar d μ ι →L[ℝ] TRd N μ ι)) x ^ q)
            (sampleLaw K b P) ∧
          ∫ x, stackNorm (fun z => (trdL (feat z) : TPar d μ ι →L[ℝ] TRd N μ ι)) x ^ q ∂sampleLaw K b P
            ≤ C * √((K : ℝ) * b) ^ q := by
  obtain ⟨C, hC1, hC⟩ := subG_op 1 0 C₀ C₁ hC₀ hC₁ q
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (Fintype.card (Option (Fin N)) : ℝ) := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast Fintype.card_pos
  refine ⟨n ^ q * (n * C), ?_, fun K b d P _ feat hK hb hd hf hP => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn1) (one_le_mul_of_one_le_of_one_le hn1 hC1)
  let a : (Pt K b → _) → Option (Fin N) → ℝ := fun x o => o.elim (√((K : ℝ) * b)) fun p => tokOp feat p x
  have ha0 : ∀ x o, 0 ≤ a x o := fun x o => by
    cases o
    · exact Real.sqrt_nonneg _
    · exact stackNorm_nonneg _ _
  have hI : ∀ o, Integrable (fun x => a x o ^ q) (sampleLaw K b P) ∧
      ∫ x, a x o ^ q ∂sampleLaw K b P ≤ C * √((K : ℝ) * b) ^ q := by
    intro o
    cases o with
    | none =>
      show Integrable (fun _ => √((K : ℝ) * b) ^ q) (sampleLaw K b P) ∧
        ∫ _x, √((K : ℝ) * b) ^ q ∂sampleLaw K b P ≤ C * √((K : ℝ) * b) ^ q
      refine ⟨integrable_const _, ?_⟩
      rw [integral_const, probReal_univ, one_smul]
      have h2 : 0 ≤ √((K : ℝ) * b) ^ q := by positivity
      nlinarith
    | some p =>
      have hm := measurable_asSmp hf p
      have hpr : IsProbabilityMeasure (P.map (asSmp feat p)) :=
        (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
      obtain ⟨h1, h2⟩ := hC K b d (P.map (asSmp feat p)) hK hb hd (hP.subG hf p)
      have hmp : MeasurePreserving (fun (x : Pt K b → _) s => asSmp feat p (x s)) (sampleLaw K b P)
          (sampleLaw K b (P.map (asSmp feat p))) :=
        measurePreserving_pi _ _ fun _ => ⟨hm, rfl⟩
      refine ⟨(hmp.integrable_comp h1.aestronglyMeasurable).2 h1, ?_⟩
      have h3 := integral_map (μ := sampleLaw K b P) hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact h1.aestronglyMeasurable)
      rw [hmp.map_eq] at h3
      exact h3.symm.trans_le h2
  have hle : ∀ x : Pt K b → _, stackNorm (fun z => (trdL (feat z) : TPar d μ ι →L[ℝ] TRd N μ ι)) x ≤ ∑ o, a x o := fun x => by
    rw [Fintype.sum_option, add_comm]
    exact tok_stack_le feat x
  have hbd : ∀ x : Pt K b → _, stackNorm (fun z => (trdL (feat z) : TPar d μ ι →L[ℝ] TRd N μ ι)) x ^ q
      ≤ n ^ q * ∑ o, a x o ^ q := fun x => by
    rw [hn]
    exact (pow_le_pow_left₀ (stackNorm_nonneg _ _) (hle x) q).trans (tok_pow_sum_le _ (ha0 x) q)
  have hS : Integrable (fun x => n ^ q * ∑ o, a x o ^ q) (sampleLaw K b P) :=
    (integrable_finsetSum _ fun o _ => (hI o).1).const_mul _
  have hmeas : Measurable fun x : Pt K b → _ => stackNorm (fun z => (trdL (feat z) : TPar d μ ι →L[ℝ] TRd N μ ι)) x :=
    feat_measurable_stackNorm _ fun ϑ => ((continuous_trdL ϑ).measurable.comp hf).norm
  have hint : Integrable (fun x : Pt K b → _ => stackNorm (fun z => (trdL (feat z) : TPar d μ ι →L[ℝ] TRd N μ ι)) x ^ q)
      (sampleLaw K b P) := by
    refine hS.mono' (hmeas.pow_const q).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (stackNorm_nonneg _ _) q)]
    exact hbd x
  refine ⟨hint, (integral_mono hint hS hbd).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun o _ => (hI o).1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_le_sum fun o _ => (hI o).2).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, ← hn, mul_assoc]

end CVNet
