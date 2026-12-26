import CVBasics.Defs.Linear

/-! # Classifiers given by moment rules -/

open MeasureTheory ProbabilityTheory Finset

namespace CVBasics

open Linear

namespace MomentRule
variable {K b d : ℕ}

/-- The training mean `μ̂ = L⁻¹ ∑_{j∈T} z_j` (`L = (K−1)b`). -/
noncomputable def trainMean (T : Finset (Slot K b)) (z : Slot K b → Row d) : Row d :=
  ((trainSize K b : ℕ) : ℝ)⁻¹ • ∑ j ∈ T, z j

/-- The centred covariance `Ĉ = L⁻¹ ∑_{j∈T} z_j z_jᵀ − μ̂ μ̂ᵀ`. -/
noncomputable def trainCov (T : Finset (Slot K b)) (z : Slot K b → Row d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a c => ((trainSize K b : ℕ) : ℝ)⁻¹ * ∑ j ∈ T, z j a * z j c
    - trainMean T z a * trainMean T z c

lemma trainMean_congr (T : Finset (Slot K b)) {z z' : Slot K b → Row d} (h : ∀ i ∈ T, z i = z' i) :
    trainMean T z = trainMean T z' := by
  unfold trainMean; rw [Finset.sum_congr rfl fun i hi => h i hi]

lemma trainCov_congr (T : Finset (Slot K b)) {z z' : Slot K b → Row d} (h : ∀ i ∈ T, z i = z' i) :
    trainCov T z = trainCov T z' := by
  unfold trainCov
  rw [trainMean_congr T h]
  congr 1
  funext a c
  rw [Finset.sum_congr rfl fun i hi => by rw [h i hi]]

lemma measurable_trainMean (T : Finset (Slot K b)) :
    Measurable (fun z : Slot K b → Row d => trainMean T z) := by
  unfold trainMean
  exact (Finset.measurable_sum (f := fun j (z : Slot K b → Row d) => z j) T
    fun j _ => measurable_pi_apply j).const_smul (((trainSize K b : ℕ) : ℝ)⁻¹)

lemma measurable_coord (j : Slot K b) (a : Fin d) :
    Measurable (fun z : Slot K b → Row d => z j a) :=
  (measurable_pi_apply a).comp ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply j))

lemma measurable_trainCov (T : Finset (Slot K b)) :
    Measurable (fun z : Slot K b → Row d => trainCov T z) := by
  refine Matrix.measurable_iff.mpr fun a c => ?_
  have hm : ∀ a : Fin d, Measurable (fun z : Slot K b → Row d => trainMean T z a) := fun a =>
    (measurable_pi_apply a).comp ((WithLp.measurable_ofLp 2 _).comp (measurable_trainMean T))
  show Measurable (fun z : Slot K b → Row d => ((trainSize K b : ℕ) : ℝ)⁻¹ * ∑ j ∈ T, z j a * z j c
    - trainMean T z a * trainMean T z c)
  exact (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    (measurable_coord j a).mul (measurable_coord j c))).sub ((hm a).mul (hm c))

end MomentRule

/-- A coefficient rule: the coefficient `w = dir(μ̂, Ĉ, ξ)` of fold `t` is a measurable function
of the training mean, the centred covariance and the seed; unit length is not required. The test
loss is `e_i = 1{z_iᵀ w < 0}` (zero counts as correct). -/
structure CoefRule (d : ℕ) (Ξ : Type*) [MeasurableSpace Ξ] where
  dir : Row d → Matrix (Fin d) (Fin d) ℝ → Ξ → Row d
  measurable_dir : Measurable fun p : Row d × Matrix (Fin d) (Fin d) ℝ × Ξ => dir p.1 p.2.1 p.2.2

/-- A moment rule: the direction `U = dir(μ̂, Ĉ, ξ)` is a measurable function of the training
mean, the centred covariance and the seed, with unit length. The rule may vary with `n, d`
(statements quantify over every layer). -/
structure MomentRule (d : ℕ) (Ξ : Type*) [MeasurableSpace Ξ] extends CoefRule d Ξ where
  norm_dir : ∀ m S ξ, ‖dir m S ξ‖ = 1

namespace CoefRule
variable {K b d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The coefficient of fold `t` with training set `T`. -/
noncomputable def dirOn (r : CoefRule d Ξ) (T : Finset (Slot K b)) (z : Slot K b → Row d) (ξ : Ξ) :
    Row d :=
  r.dir (MomentRule.trainMean T z) (MomentRule.trainCov T z) ξ

lemma measurable_dirOn (r : CoefRule d Ξ) (T : Finset (Slot K b)) :
    Measurable (fun p : (Slot K b → Row d) × Ξ => r.dirOn T p.1 p.2) := by
  unfold dirOn
  exact r.measurable_dir.comp (((MomentRule.measurable_trainMean T).comp measurable_fst).prodMk
    (((MomentRule.measurable_trainCov T).comp measurable_fst).prodMk measurable_snd))

/-- The learner: fold `t` reads the statistics of `S_t` and its own seed; the fit after a
deletion uses the statistics of `S_t \ {j}` (the denominator is still `L`). -/
noncomputable def learner (r : CoefRule d Ξ) : FoldSeedLearner K b (Row d) Ξ (Row d) where
  fit t z ξ := r.dirOn (trainSet t) z ξ
  fitDel t j z ξ := r.dirOn (trainSet t \ {j}) z ξ
  fit_reads t ξ z z' h := by
    show r.dir _ _ ξ = r.dir _ _ ξ
    rw [MomentRule.trainMean_congr _ h, MomentRule.trainCov_congr _ h]
  fitDel_reads t j ξ z z' h := by
    show r.dir _ _ ξ = r.dir _ _ ξ
    rw [MomentRule.trainMean_congr _ h, MomentRule.trainCov_congr _ h]
  fitDel_of_not_mem t j z ξ hj := by
    show r.dirOn (trainSet t \ {j}) z ξ = r.dirOn (trainSet t) z ξ
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hj]

/-- The problem with one seed per fold: row law `μ`, seed law `νΞ` for every fold, loss `1{zᵀw <
0}`. -/
noncomputable def toFS (r : CoefRule d Ξ) (μ : Measure (Row d)) [IsProbabilityMeasure μ]
    (νΞ : Measure Ξ) [IsProbabilityMeasure νΞ] : FoldSeedProblem K b (Row d) Ξ (Row d) where
  μ := μ
  ν₀ := fun _ => νΞ
  learner := learner r
  loss w z := chi (inner ℝ z w)
  measurable_fit t := measurable_chi.comp (Measurable.inner measurable_snd
      ((r.measurable_dirOn (trainSet t)).comp measurable_fst))
  measurable_fitDel t j := measurable_chi.comp (Measurable.inner measurable_snd
      ((r.measurable_dirOn (trainSet t \ {j})).comp measurable_fst))

/-- The core cross-validation problem (`ofFoldSeeds`: seeds of different folds are independent of
each other and of the data, and fold `t` reads only its own seed). -/
noncomputable def cv (r : CoefRule d Ξ) (μ : Measure (Row d)) [IsProbabilityMeasure μ]
    (νΞ : Measure Ξ) [IsProbabilityMeasure νΞ] : CVProblem K b (Row d) (Fin K → Ξ) (Row d) :=
  CVProblem.ofFoldSeeds (toFS r μ νΞ)

lemma cv_e (r : CoefRule d Ξ) (μ : Measure (Row d)) [IsProbabilityMeasure μ]
    (νΞ : Measure Ξ) [IsProbabilityMeasure νΞ] (i : Slot K b) (ω : Sample K b (Row d) (Fin K → Ξ)) :
    (r.cv μ νΞ).e i ω = chi (inner ℝ (ω.1 i) (r.dirOn (trainSet i.1) ω.1 (ω.2 i.1))) := rfl

end CoefRule

namespace MomentRule
variable {K b d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The cross-validation problem of a moment rule (for standard normal rows take `μ = N_d(0,
I_d)`, see `stdGaussianRow`). -/
noncomputable def cv (r : MomentRule d Ξ) (μ : Measure (Row d)) [IsProbabilityMeasure μ]
    (νΞ : Measure Ξ) [IsProbabilityMeasure νΞ] : CVProblem K b (Row d) (Fin K → Ξ) (Row d) :=
  r.toCoefRule.cv μ νΞ

/-- The first coordinate vector (`d ≥ 1`), the conventional output for a zero vector. -/
noncomputable def e0 (hd : 0 < d) : Row d := EuclideanSpace.single ⟨0, hd⟩ 1

lemma norm_e0 (hd : 0 < d) : ‖e0 hd‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩

/-- Normalisation: `w/‖w‖` for `w ≠ 0`, and a conventional unit vector `e` for `w = 0`. -/
noncomputable def normalizeOr (e w : Row d) : Row d := if w = 0 then e else ‖w‖⁻¹ • w

lemma norm_normalizeOr {e : Row d} (he : ‖e‖ = 1) (w : Row d) : ‖normalizeOr e w‖ = 1 := by
  unfold normalizeOr
  split_ifs with h
  · exact he
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma measurable_normalizeOr (e : Row d) : Measurable (normalizeOr e) := by
  unfold normalizeOr
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_norm.inv.smul measurable_id)

lemma chi_inner_normalizeOr (e : Row d) {w : Row d} (hw : w ≠ 0) (z : Row d) :
    chi (inner ℝ z (normalizeOr e w)) = chi (inner ℝ z w) := by
  unfold normalizeOr chi
  rw [ite_eq_right hw, inner_smul_right]
  have hpos : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw)
  by_cases h : inner ℝ z w < 0
  · rw [ite_eq_left h, ite_eq_left (mul_neg_of_pos_of_neg hpos h)]
  · rw [ite_eq_right h, ite_eq_right (not_lt.mpr (mul_nonneg hpos.le (not_lt.mp h)))]

/-- Normalises a coefficient rule (zero coefficients give `e0`). -/
noncomputable def normalize (r : CoefRule d Ξ) (hd : 0 < d) : MomentRule d Ξ where
  dir m S ξ := normalizeOr (e0 hd) (r.dir m S ξ)
  measurable_dir := (measurable_normalizeOr (e0 hd)).comp r.measurable_dir
  norm_dir _ _ _ := norm_normalizeOr (norm_e0 hd) _

lemma normalize_e (r : CoefRule d Ξ) (hd : 0 < d) (μ : Measure (Row d)) [IsProbabilityMeasure μ]
    (νΞ : Measure Ξ) [IsProbabilityMeasure νΞ] (i : Slot K b) (ω : Sample K b (Row d) (Fin K → Ξ))
    (hw : r.dirOn (trainSet i.1) ω.1 (ω.2 i.1) ≠ 0) :
    ((normalize r hd).cv μ νΞ).e i ω = (r.cv μ νΞ).e i ω :=
  chi_inner_normalizeOr (e0 hd) hw (ω.1 i)

/-- The rule with a fixed direction: all folds use the same deterministic unit vector `u` (no
data, no seed). -/
noncomputable def fixedDir (u : Row d) (hu : ‖u‖ = 1) : MomentRule d Unit where
  dir _ _ _ := u
  measurable_dir := measurable_const
  norm_dir _ _ _ := hu

/-- The normalised mean: `U = μ̂/‖μ̂‖` (and `e0` when `μ̂ = 0`). -/
noncomputable def centroid (hd : 0 < d) : MomentRule d Unit :=
  normalize ⟨fun m _ _ => m, measurable_fst⟩ hd

/-- The coefficient of ridge least squares in closed form: `(XᵀX/L + λI)⁻¹ Xᵀ1/L = (Ĉ + μ̂μ̂ᵀ +
λI)⁻¹ μ̂`. It is the unique minimiser of `L⁻¹‖1 − Xw‖² + λ‖w‖²` (`ridgeLSCoef_isMin`). -/
noncomputable def ridgeLSCoef (lam : ℝ) (m : Row d) (S : Matrix (Fin d) (Fin d) ℝ) : Row d :=
  WithLp.toLp 2 (Matrix.mulVec
    (S + Matrix.vecMulVec (WithLp.ofLp m) (WithLp.ofLp m) + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹
    (WithLp.ofLp m))

/-- The space of real square matrices is second countable (its topology is that of a function
space; Mathlib does not register this instance). -/
instance secondCountable_matrix : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))

lemma measurable_matrix_inv : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ => A⁻¹) := by
  have hdet : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => A.det) := continuous_id.matrix_det
  have hadj : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => A.adjugate) :=
    continuous_id.matrix_adjugate
  have : (fun A : Matrix (Fin d) (Fin d) ℝ => A⁻¹) = fun A => (A.det)⁻¹ • A.adjugate := by
    funext A; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [this]
  exact hdet.measurable.inv.smul hadj.measurable

lemma measurable_ridgeLSCoef (lam : ℝ) :
    Measurable (fun p : Row d × Matrix (Fin d) (Fin d) ℝ => ridgeLSCoef lam p.1 p.2) := by
  have hv : Continuous (fun p : Row d × Matrix (Fin d) (Fin d) ℝ => WithLp.ofLp p.1) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_fst
  have hM : Continuous (fun p : Row d × Matrix (Fin d) (Fin d) ℝ =>
      p.2 + Matrix.vecMulVec (WithLp.ofLp p.1) (WithLp.ofLp p.1) +
        lam • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    (continuous_snd.add (hv.matrix_vecMulVec hv)).add continuous_const
  have hinv := measurable_matrix_inv.comp hM.measurable
  have hmv : Continuous (fun q : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) => Matrix.mulVec q.1 q.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have h := hmv.measurable.comp (hinv.prodMk hv.measurable)
  exact (WithLp.measurable_toLp 2 _).comp h

lemma measurable_coef_triple {f : Row d → Matrix (Fin d) (Fin d) ℝ → Row d}
    (hf : Measurable (fun p : Row d × Matrix (Fin d) (Fin d) ℝ => f p.1 p.2)) :
    Measurable (fun p : Row d × Matrix (Fin d) (Fin d) ℝ × Unit => f p.1 p.2.1) := by
  have h1 : Measurable (fun p : Row d × Matrix (Fin d) (Fin d) ℝ × Unit => (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h2 := hf.comp h1
  exact h2

/-- The coefficient rule of ridge least squares (not normalised). -/
noncomputable def ridgeLSRaw (lam : ℝ) : CoefRule d Unit :=
  ⟨fun m S _ => ridgeLSCoef lam m S, measurable_coef_triple (measurable_ridgeLSCoef lam)⟩

/-- Ridge least squares `LS_λ`: the normalised minimiser. -/
noncomputable def ridgeLS (hd : 0 < d) (lam : ℝ) : MomentRule d Unit :=
  normalize (ridgeLSRaw lam) hd

/-- `(S + μ̂μ̂ᵀ + λI) x = L⁻¹ ∑_{j∈T} ⟨z_j, x⟩ z_j + λx` for the statistics of a training set. -/
lemma mulVec_ridgeMatrix (lam : ℝ) (T : Finset (Slot K b)) (z : Slot K b → Row d) (x : Row d) :
    WithLp.toLp 2 (Matrix.mulVec (trainCov T z
      + Matrix.vecMulVec (WithLp.ofLp (trainMean T z)) (WithLp.ofLp (trainMean T z))
      + lam • (1 : Matrix (Fin d) (Fin d) ℝ)) (WithLp.ofLp x))
      = ((trainSize K b : ℕ) : ℝ)⁻¹ • ∑ j ∈ T, (inner ℝ (z j) x : ℝ) • z j + lam • x := by
  ext a
  have hAe : ∀ e, (trainCov T z
      + Matrix.vecMulVec (WithLp.ofLp (trainMean T z)) (WithLp.ofLp (trainMean T z))
      + lam • (1 : Matrix (Fin d) (Fin d) ℝ)) a e
      = ((trainSize K b : ℕ) : ℝ)⁻¹ * ∑ j ∈ T, z j a * z j e + lam * (if a = e then 1 else 0) := by
    intro e
    simp [trainCov, Matrix.vecMulVec_apply, Matrix.one_apply]
  have hin : ∀ j, (inner ℝ (z j) x : ℝ) = ∑ e, z j e * x e := by
    intro j
    simp [PiLp.inner_apply, mul_comm]
  simp only [Matrix.mulVec, dotProduct, hAe, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hin,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply]
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => by ring
  · simp

/-- `ridgeLSCoef` is the unique minimiser. -/
lemma ridgeLSCoef_isMin (lam : ℝ) (hlam : 0 < lam) (t : Fin K) (z : Slot K b → Row d) :
    let w := ridgeLSCoef lam (trainMean (trainSet t) z) (trainCov (trainSet t) z)
    ∀ v : Row d, v ≠ w →
      ((trainSize K b : ℕ) : ℝ)⁻¹ * ∑ j ∈ trainSet t, (1 - inner ℝ (z j) w) ^ 2 + lam * ‖w‖ ^ 2 <
      ((trainSize K b : ℕ) : ℝ)⁻¹ * ∑ j ∈ trainSet t, (1 - inner ℝ (z j) v) ^ 2 + lam * ‖v‖ ^ 2 := by
  intro w v hv
  set c : ℝ := ((trainSize K b : ℕ) : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  set T := trainSet (b := b) t with hT
  set A : Matrix (Fin d) (Fin d) ℝ := trainCov T z
      + Matrix.vecMulVec (WithLp.ofLp (trainMean T z)) (WithLp.ofLp (trainMean T z))
      + lam • (1 : Matrix (Fin d) (Fin d) ℝ) with hA
  have hmul : ∀ x : Row d, WithLp.toLp 2 (A.mulVec (WithLp.ofLp x))
      = c • ∑ j ∈ T, (inner ℝ (z j) x : ℝ) • z j + lam • x := mulVec_ridgeMatrix lam T z
  have hform : ∀ x y : Row d, (inner ℝ (WithLp.toLp 2 (A.mulVec (WithLp.ofLp x))) y : ℝ)
      = c * ∑ j ∈ T, (inner ℝ (z j) x : ℝ) * inner ℝ (z j) y + lam * inner ℝ x y := by
    intro x y
    rw [hmul, inner_add_left, real_inner_smul_left, real_inner_smul_left, sum_inner]
    simp only [real_inner_smul_left]
  have hinj : Function.Injective A.mulVec := by
    intro p q hpq
    have h0 : A.mulVec (p - q) = 0 := by rw [Matrix.mulVec_sub, hpq, sub_self]
    have h1 := hform (WithLp.toLp 2 (p - q)) (WithLp.toLp 2 (p - q))
    rw [WithLp.ofLp_toLp, h0, WithLp.toLp_zero, inner_zero_left, real_inner_self_eq_norm_sq] at h1
    have h2 : 0 ≤ c * ∑ j ∈ T, (inner ℝ (z j) (WithLp.toLp 2 (p - q)) : ℝ)
        * inner ℝ (z j) (WithLp.toLp 2 (p - q)) :=
      mul_nonneg hc0 (Finset.sum_nonneg fun j _ => mul_self_nonneg _)
    have h3 : ‖(WithLp.toLp 2 (p - q) : Row d)‖ = 0 := by
      by_contra hne
      have : 0 < ‖(WithLp.toLp 2 (p - q) : Row d)‖ ^ 2 := by positivity
      nlinarith
    have h4 := congrArg WithLp.ofLp (norm_eq_zero.mp h3)
    simpa [sub_eq_zero] using h4
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  have hAw : WithLp.toLp 2 (A.mulVec (WithLp.ofLp w)) = trainMean T z := by
    show WithLp.toLp 2 (A.mulVec (A⁻¹.mulVec (WithLp.ofLp (trainMean T z)))) = trainMean T z
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec, WithLp.toLp_ofLp]
  obtain ⟨x, hx⟩ : ∃ x : Row d, x = v - w := ⟨_, rfl⟩
  have hvx : v = w + x := by rw [hx]; abel
  have hx0 : 0 < ‖x‖ ^ 2 := by
    have : x ≠ 0 := by rw [hx]; exact sub_ne_zero.mpr hv
    positivity
  have hE := hform w x
  rw [hAw] at hE
  have hm : (inner ℝ (trainMean T z) x : ℝ) = c * ∑ j ∈ T, (inner ℝ (z j) x : ℝ) := by
    unfold trainMean
    rw [real_inner_smul_left, sum_inner]
  rw [hm] at hE
  have h2 : ‖v‖ ^ 2 = ‖w‖ ^ 2 + 2 * inner ℝ w x + ‖x‖ ^ 2 := by rw [hvx, norm_add_sq_real]
  have h3 : ∑ j ∈ T, (1 - (inner ℝ (z j) v : ℝ)) ^ 2 = ∑ j ∈ T, (1 - (inner ℝ (z j) w : ℝ)) ^ 2
      - 2 * ∑ j ∈ T, (inner ℝ (z j) x : ℝ)
      + 2 * ∑ j ∈ T, (inner ℝ (z j) w : ℝ) * inner ℝ (z j) x
      + ∑ j ∈ T, (inner ℝ (z j) x : ℝ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hvx, inner_add_right]
    ring
  have h4 : 0 ≤ c * ∑ j ∈ T, (inner ℝ (z j) x : ℝ) ^ 2 :=
    mul_nonneg hc0 (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have h5 : 0 < lam * ‖x‖ ^ 2 := mul_pos hlam hx0
  rw [h2, h3]
  linarith

/-- The divisor of feature `h`: `σ̂_h`, replaced by 1 when it is zero (`L` is the number of
training samples). -/
noncomputable def stdDivisor (L : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) (h : Fin d) : ℝ :=
  if Real.sqrt ((L : ℝ) / ((L : ℝ) - 1) * S h h) = 0 then 1
  else Real.sqrt ((L : ℝ) / ((L : ℝ) - 1) * S h h)

/-- The coefficient of ridge regression on standardised features, expressed in the original
units: `D⁻¹ (D⁻¹(Ĉ + μ̂μ̂ᵀ)D⁻¹ + λI)⁻¹ D⁻¹ μ̂`. -/
noncomputable def stdRidgeCoef (L : ℕ) (lam : ℝ) (m : Row d) (S : Matrix (Fin d) (Fin d) ℝ) : Row d :=
  let Dinv : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun h => (stdDivisor L S h)⁻¹
  WithLp.toLp 2 (Matrix.mulVec Dinv (Matrix.mulVec
    (Dinv * (S + Matrix.vecMulVec (WithLp.ofLp m) (WithLp.ofLp m)) * Dinv +
      lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ (Matrix.mulVec Dinv (WithLp.ofLp m))))

lemma measurable_stdRidgeCoef (L : ℕ) (lam : ℝ) :
    Measurable (fun p : Row d × Matrix (Fin d) (Fin d) ℝ => stdRidgeCoef L lam p.1 p.2) := by
  have hσ : ∀ h : Fin d, Measurable (fun S : Matrix (Fin d) (Fin d) ℝ => stdDivisor L S h) := by
    intro h
    have hs : Measurable (fun S : Matrix (Fin d) (Fin d) ℝ =>
        Real.sqrt ((L : ℝ) / ((L : ℝ) - 1) * S h h)) :=
      (measurable_const.mul (Matrix.measurable_apply (i := h) (j := h))).sqrt
    exact Measurable.ite (hs (measurableSet_singleton 0)) measurable_const hs
  have hD : Measurable (fun p : Row d × Matrix (Fin d) (Fin d) ℝ =>
      (Matrix.diagonal fun h => (stdDivisor L p.2 h)⁻¹ : Matrix (Fin d) (Fin d) ℝ)) := by
    refine Matrix.measurable_iff.mpr fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      exact ((hσ i).comp measurable_snd).inv
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact measurable_const
  have hF : Continuous (fun q : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ =>
      ((q.1 * (q.2.2 + Matrix.vecMulVec q.2.1 q.2.1) * q.1 +
        lam • (1 : Matrix (Fin d) (Fin d) ℝ)), Matrix.mulVec q.1 q.2.1)) := by
    have hv : Continuous (fun q : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ =>
        q.2.1) := continuous_fst.comp continuous_snd
    refine Continuous.prodMk ?_ (continuous_fst.matrix_mulVec hv)
    exact ((continuous_fst.matrix_mul ((continuous_snd.comp continuous_snd).add
      (hv.matrix_vecMulVec hv))).matrix_mul continuous_fst).add continuous_const
  have hq : Measurable (fun p : Row d × Matrix (Fin d) (Fin d) ℝ =>
      ((Matrix.diagonal fun h => (stdDivisor L p.2 h)⁻¹ : Matrix (Fin d) (Fin d) ℝ),
        WithLp.ofLp p.1, p.2)) :=
    hD.prodMk (((WithLp.measurable_ofLp 2 _).comp measurable_fst).prodMk measurable_snd)
  have hAB := hF.measurable.comp hq
  have hinv := (measurable_matrix_inv.comp (measurable_fst.comp hAB))
  have hmv : Continuous (fun q : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) => Matrix.mulVec q.1 q.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hw := hmv.measurable.comp (hinv.prodMk (measurable_snd.comp hAB))
  have hout := hmv.measurable.comp (hD.prodMk hw)
  have hfin := (WithLp.measurable_toLp 2 _).comp hout
  exact hfin

/-- The coefficient rule of ridge regression on standardised features (not normalised; `L` is the
number `(K−1)b` of training samples). -/
noncomputable def stdRidgeRaw (L : ℕ) (lam : ℝ) : CoefRule d Unit :=
  ⟨fun m S _ => stdRidgeCoef L lam m S, measurable_coef_triple (measurable_stdRidgeCoef L lam)⟩

/-- The normalised version of ridge regression on standardised features. -/
noncomputable def stdRidgeLS (hd : 0 < d) (L : ℕ) (lam : ℝ) : MomentRule d Unit :=
  normalize (stdRidgeRaw L lam) hd

end MomentRule

end CVBasics
