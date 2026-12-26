import PolyPrice.TrainLaw
import CVNet.DataMoments.OperatorNorm
import CVNet.DataMoments.OperatorMoments
import CVNet.Nondeg.GaussianFeatures
/-! # Both populations of the hard pair satisfy the hypotheses -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet

section
variable {Z Θ E O : Type*} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype O] {K b : ℕ}

lemma sum_add_one_pow_le (a : O → ℝ) (ha : ∀ o, 0 ≤ a o) (q : ℕ) :
    (∑ o, a o + 1) ^ q ≤ ((Fintype.card O : ℝ) + 1) ^ q * (∑ o, a o ^ q + 1) := by
  have e := Fintype.equivFin O
  have h := feat_sum_add_one_pow_le (fun i => a (e.symm i)) (fun i => ha _) q
  rwa [e.symm.sum_comp a, e.symm.sum_comp fun o => a o ^ q] at h

lemma sampleLaw_map' {Z' : Type*} [MeasurableSpace Z'] (P : Measure Z) [IsProbabilityMeasure P] {φ : Z → Z'}
    (hφ : Measurable φ) : sampleLaw K b (P.map φ) = (sampleLaw K b P).map fun x p => φ (x p) := by
  unfold sampleLaw
  have s1 : ∀ _ : Pt K b, SigmaFinite (P.map φ) := fun _ => by
    have : IsProbabilityMeasure (P.map φ) := (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
    infer_instance
  exact (Measure.pi_map_pi (μ := fun _ : Pt K b => P) (f := fun _ => φ) fun _ => hφ.aemeasurable).symm

/-- Puts a vector into the generic sample type (the label slot is unused). -/
def tS {D : ℕ} (x : Fin D → ℝ) : Smp D := (WithLp.toLp 2 x, false)

lemma measurable_tS {D : ℕ} : Measurable (tS : (Fin D → ℝ) → Smp D) :=
  (PiLp.continuous_toLp 2 _).measurable.prodMk measurable_const

lemma inner_tS {D : ℕ} (x : Fin D → ℝ) (u : EuclideanSpace ℝ (Fin D)) : (inner ℝ (tS x).1 u : ℝ) = dot u.ofLp x := by
  rw [PiLp.inner_apply]
  simp [tS, dot]

lemma normsq_toLp {D : ℕ} (w : Fin D → ℝ) : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin D))‖ ^ 2 = dot w w := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dot, _root_.sq]

lemma subG_of_law {D : ℕ} {P : Measure Z} {X : Z → Fin D → ℝ} (mX : Measurable X)
    (law : ∀ w, P.map (fun z => dot w (X z)) = gaussianReal 0 (Real.toNNReal (dot w w))) :
    SubG 2 (P.map fun z => tS (X z)) := by
  intro u hu
  have mf : Measurable fun z : Smp D => ENNReal.ofReal (Real.exp ((inner ℝ z.1 u) ^ 2 / 2 ^ 2)) :=
    (Real.measurable_exp.comp (((feat_meas_inner u).pow_const 2).div_const _)).ennreal_ofReal
  have mp : Measurable fun z => tS (X z) := measurable_tS.comp mX
  rw [lintegral_map mf mp]
  simp only [inner_tS]
  have hle : ((Real.toNNReal (dot u.ofLp u.ofLp) : ℝ≥0) : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal _ (dot_self_nonneg _), ← normsq_toLp]
    exact pow_le_one₀ (norm_nonneg _) hu
  have h := nd_lintegral_exp_sq_gaussian _ hle
  have md : Measurable fun z => dot u.ofLp (X z) := (measurable_dot _).comp mX
  rw [← law, lintegral_map (by fun_prop) md] at h
  refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) h
  norm_num

/-- The readout is controlled by finitely many Gaussian features: `‖read z ϑ‖² ≤ ∑_o ⟨u_o(ϑ),
X_o(z)⟩² + ‖ϑ‖²`, where every linear form of `X_o` is a centred Gaussian and `|u_o(ϑ)| ≤ ‖ϑ‖`. -/
structure GF (P : Measure Z) (read : Z → Θ →L[ℝ] E) (D : O → ℕ) (X : ∀ o, Z → Fin (D o) → ℝ)
    (u : ∀ o, Θ → Fin (D o) → ℝ) : Prop where
  mX : ∀ o, Measurable (X o)
  law : ∀ o w, P.map (fun z => dot w (X o z)) = gaussianReal 0 (Real.toNNReal (dot w w))
  u_le : ∀ o ϑ, dot (u o ϑ) (u o ϑ) ≤ ‖ϑ‖ ^ 2
  read_le : ∀ z ϑ, ‖read z ϑ‖ ^ 2 ≤ ∑ o, dot (u o ϑ) (X o z) ^ 2 + ‖ϑ‖ ^ 2
  mread : ∀ ϑ, Measurable fun z => ‖read z ϑ‖

/-- Constant of the directional moments. -/
noncomputable def Cdr (N q : ℕ) : ℝ := 1 + ((N : ℝ) + 1) ^ q * (N * (((2 : ℝ) ^ 2) ^ q * q.factorial * 2) + 1)
/-- Operator moment constant of one data matrix. -/
noncomputable def Mor (q : ℕ) : ℝ := (4 * (2 : ℝ) ^ 2) ^ q * (2 ^ q * (1 + q.factorial) * (2 * 1 + 1) ^ q)
/-- Constant of the operator moments. -/
noncomputable def Cor (N q : ℕ) : ℝ := 1 + ((N : ℝ) + 1) ^ q * (N * Mor q + 1)

lemma Cdr_nonneg (N q : ℕ) : 0 ≤ Cdr N q := by unfold Cdr; positivity
lemma Mor_nonneg (q : ℕ) : 0 ≤ Mor q := by unfold Mor; positivity
lemma Cor_nonneg (N q : ℕ) : 0 ≤ Cor N q := by have := Mor_nonneg q; unfold Cor; positivity

variable {P : Measure Z} [IsProbabilityMeasure P] {read : Z → Θ →L[ℝ] E} {D : O → ℕ} {X : ∀ o, Z → Fin (D o) → ℝ}
  {u : ∀ o, Θ → Fin (D o) → ℝ}

omit [FiniteDimensional ℝ Θ] in
theorem GF.dir_unit (h : GF P read D X u) (q : ℕ) (ϑ : Θ) (hϑ : ‖ϑ‖ ≤ 1) :
    Integrable (fun z => ‖read z ϑ‖ ^ q) P ∧ ∫ z, ‖read z ϑ‖ ^ q ∂P ≤ Cdr (Fintype.card O) q := by
  have h2 : ‖ϑ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hϑ
  have key : ∀ o, Integrable (fun z => Real.exp (dot (u o ϑ) (X o z) ^ 2 / 2 ^ 2)) P ∧
      ∫ z, Real.exp (dot (u o ϑ) (X o z) ^ 2 / 2 ^ 2) ∂P ≤ 2 := by
    intro o
    have hu : ‖(WithLp.toLp 2 (u o ϑ) : EuclideanSpace ℝ (Fin (D o)))‖ ≤ 1 := by
      have := normsq_toLp (u o ϑ)
      have := h.u_le o ϑ
      nlinarith [norm_nonneg (WithLp.toLp 2 (u o ϑ) : EuclideanSpace ℝ (Fin (D o)))]
    obtain ⟨g1, g2⟩ := feat_exp_int (subG_of_law (h.mX o) (h.law o)) (WithLp.toLp 2 (u o ϑ)) hu
    have mf : Measurable fun z : Smp (D o) => Real.exp ((inner ℝ z.1 (WithLp.toLp 2 (u o ϑ))) ^ 2 / 2 ^ 2) :=
      Real.measurable_exp.comp (((feat_meas_inner _).pow_const 2).div_const _)
    have mp : Measurable fun z => tS (X o z) := measurable_tS.comp (h.mX o)
    rw [integrable_map_measure mf.aestronglyMeasurable mp.aemeasurable] at g1
    rw [integral_map mp.aemeasurable mf.aestronglyMeasurable] at g2
    simp only [inner_tS] at g2
    refine ⟨g1.congr (ae_of_all _ fun z => ?_), g2⟩
    simp only [Function.comp, inner_tS]
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ((2 : ℝ) ^ 2) ^ q * q.factorial := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card O : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have iS : Integrable (fun z => ∑ o, W * Real.exp (dot (u o ϑ) (X o z) ^ 2 / 2 ^ 2)) P :=
    integrable_finsetSum _ fun o _ => (key o).1.const_mul _
  have iS1 : Integrable (fun z => ∑ o, W * Real.exp (dot (u o ϑ) (X o z) ^ 2 / 2 ^ 2) + 1) P := iS.add (integrable_const _)
  have iB : Integrable (fun z => 1 + (N + 1) ^ q * (∑ o, W * Real.exp (dot (u o ϑ) (X o z) ^ 2 / 2 ^ 2) + 1)) P :=
    (integrable_const _).add (iS1.const_mul _)
  have hpt : ∀ z, ‖read z ϑ‖ ^ q ≤ 1 + (N + 1) ^ q * (∑ o, W * Real.exp (dot (u o ϑ) (X o z) ^ 2 / 2 ^ 2) + 1) := by
    intro z
    refine (feat_pow_le_one_add (norm_nonneg _) q).trans ?_
    have h3 : ‖read z ϑ‖ ^ 2 ≤ ∑ o, dot (u o ϑ) (X o z) ^ 2 + 1 := (h.read_le z ϑ).trans (by linarith)
    have h4 := (pow_le_pow_left₀ (sq_nonneg _) h3 q).trans
      (sum_add_one_pow_le (fun o => dot (u o ϑ) (X o z) ^ 2) (fun o => sq_nonneg _) q)
    rw [← hN] at h4
    have h5 : ∑ o, (dot (u o ϑ) (X o z) ^ 2) ^ q ≤ ∑ o, W * Real.exp (dot (u o ϑ) (X o z) ^ 2 / 2 ^ 2) :=
      Finset.sum_le_sum fun o _ => (feat_sq_pow_le (C₁ := 2) two_pos _ q).trans (le_of_eq (by rw [hW]; ring))
    have h6 : (N + 1) ^ q * (∑ o, (dot (u o ϑ) (X o z) ^ 2) ^ q + 1)
        ≤ (N + 1) ^ q * (∑ o, W * Real.exp (dot (u o ϑ) (X o z) ^ 2 / 2 ^ 2) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have iF : Integrable (fun z => ‖read z ϑ‖ ^ q) P :=
    iB.mono' ((h.mread ϑ).pow_const q).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt z)
  refine ⟨iF, (integral_mono iF iB hpt).trans ?_⟩
  rw [integral_add (integrable_const _) (iS1.const_mul _), integral_const_mul, integral_add iS (integrable_const _),
    integral_finsetSum _ fun o _ => (key o).1.const_mul _]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  have h7 : ∑ o, W * ∫ z, Real.exp (dot (u o ϑ) (X o z) ^ 2 / 2 ^ 2) ∂P ≤ N * (W * 2) := by
    refine (Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (key o).2 hW0).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  have h8 : (N + 1) ^ q * (∑ o, W * ∫ z, Real.exp (dot (u o ϑ) (X o z) ^ 2 / 2 ^ 2) ∂P + 1) ≤ (N + 1) ^ q * (N * (W * 2) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold Cdr
  rw [← hN, ← hW]
  linarith

omit [FiniteDimensional ℝ Θ] in
theorem GF.dir_all (h : GF P read D X u) (q : ℕ) (ϑ : Θ) :
    Integrable (fun z => ‖read z ϑ‖ ^ q) P ∧ ∫ z, ‖read z ϑ‖ ^ q ∂P ≤ Cdr (Fintype.card O) q * ‖ϑ‖ ^ q := by
  by_cases h0 : ϑ = 0
  · subst h0
    simp only [map_zero, norm_zero]
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, probReal_univ, one_smul]
    refine le_mul_of_one_le_left (by positivity) ?_
    unfold Cdr
    have : 0 ≤ ((Fintype.card O : ℝ) + 1) ^ q * (Fintype.card O * (((2 : ℝ) ^ 2) ^ q * q.factorial * 2) + 1) := by positivity
    linarith
  · have hn : 0 < ‖ϑ‖ := norm_pos_iff.2 h0
    obtain ⟨i1, l1⟩ := h.dir_unit q (‖ϑ‖⁻¹ • ϑ) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    have e : ∀ z, ‖read z ϑ‖ ^ q = ‖ϑ‖ ^ q * ‖read z (‖ϑ‖⁻¹ • ϑ)‖ ^ q := by
      intro z
      rw [map_smul, norm_smul, norm_inv, norm_norm, ← mul_pow, mul_inv_cancel_left₀ hn.ne']
    simp only [e]
    refine ⟨i1.const_mul _, ?_⟩
    rw [integral_const_mul, mul_comm (Cdr _ q)]
    exact mul_le_mul_of_nonneg_left l1 (by positivity)

omit [IsProbabilityMeasure P] [FiniteDimensional ℝ Θ] in
theorem GF.stack_sq_le (h : GF P read D X u) (x : Pt K b → Z) :
    stackNorm read x ^ 2 ≤ ∑ o, feat_op (fun p => tS (X o (x p))) ^ 2 + (K : ℝ) * b := by
  have h0 : 0 ≤ ∑ o, feat_op (fun p => tS (X o (x p))) ^ 2 + (K : ℝ) * b :=
    add_nonneg (Finset.sum_nonneg fun o _ => sq_nonneg _) (by positivity)
  have hle : stackNorm read x ≤ √(∑ o, feat_op (fun p => tS (X o (x p))) ^ 2 + (K : ℝ) * b) := by
    refine feat_stackNorm_le _ _ fun ϑ hϑ => Real.sqrt_le_sqrt ?_
    have h2 : ‖ϑ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hϑ
    have hc : (Fintype.card (Pt K b) : ℝ) = (K : ℝ) * b := by simp [Pt]
    refine (Finset.sum_le_sum fun p _ => h.read_le (x p) ϑ).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    refine add_le_add (Finset.sum_le_sum fun o _ => ?_) (mul_le_of_le_one_right (by positivity) h2)
    have h3 := feat_sum_inner_le (fun p => tS (X o (x p))) (WithLp.toLp 2 (u o ϑ))
    simp only [inner_tS] at h3
    refine h3.trans ?_
    rw [normsq_toLp]
    exact mul_le_of_le_one_right (sq_nonneg _) ((h.u_le o ϑ).trans h2)
  calc _ ≤ √(∑ o, feat_op (fun p => tS (X o (x p))) ^ 2 + (K : ℝ) * b) ^ 2 := pow_le_pow_left₀ (stackNorm_nonneg _ _) hle 2
    _ = _ := Real.sq_sqrt h0

omit [FiniteDimensional ℝ Θ] in
theorem GF.op_one (h : GF P read D X u) (hn : 1 ≤ (K : ℝ) * b) (o : O) (hD : (D o : ℝ) ≤ (K : ℝ) * b) (q : ℕ) :
    Integrable (fun x : Pt K b → Z => (feat_op (fun p => tS (X o (x p))) ^ 2 / ((K : ℝ) * b)) ^ q) (sampleLaw K b P) ∧
      ∫ x : Pt K b → Z, (feat_op (fun p => tS (X o (x p))) ^ 2 / ((K : ℝ) * b)) ^ q ∂sampleLaw K b P ≤ Mor q := by
  have mp : Measurable fun z => tS (X o z) := measurable_tS.comp (h.mX o)
  have i1 : IsProbabilityMeasure (P.map fun z => tS (X o z)) :=
    (Measure.isProbabilityMeasure_map_iff mp.aemeasurable).2 inferInstance
  obtain ⟨g1, g2⟩ := feat_op_moment (K := K) (b := b) one_pos q (subG_of_law (h.mX o) (h.law o)) hn (by rwa [one_mul])
  have hn0 : 0 < (K : ℝ) * b := by linarith
  have mf : Measurable fun x : Pt K b → Smp (D o) => (feat_op x ^ 2 / (4 * 2 ^ 2)) ^ q :=
    ((feat_op_measurable.pow_const 2).div_const _).pow_const q
  have me : Measurable fun (x : Pt K b → Z) (p : Pt K b) => tS (X o (x p)) :=
    Measurable.of_eval fun p => mp.comp (measurable_pi_apply p)
  rw [sampleLaw_map' P mp, integrable_map_measure mf.aestronglyMeasurable me.aemeasurable] at g1
  rw [sampleLaw_map' P mp, integral_map me.aemeasurable mf.aestronglyMeasurable] at g2
  have e : ∀ x : Pt K b → Z, (feat_op (fun p => tS (X o (x p))) ^ 2 / ((K : ℝ) * b)) ^ q
      = ((4 * 2 ^ 2) ^ q * (((K : ℝ) * b) ^ q)⁻¹) * (feat_op (fun p => tS (X o (x p))) ^ 2 / (4 * 2 ^ 2)) ^ q := by
    intro x
    rw [div_pow, div_pow]; field_simp
  simp only [e]
  refine ⟨g1.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left g2 (by positivity)).trans (le_of_eq ?_)
  unfold Mor
  rw [mul_pow (2 * 1 + 1 : ℝ)]; field_simp

theorem GF.op_all (h : GF P read D X u) (hn : 1 ≤ (K : ℝ) * b) (hD : ∀ o, (D o : ℝ) ≤ (K : ℝ) * b) (q : ℕ) :
    Integrable (fun x : Pt K b → Z => stackNorm read x ^ q) (sampleLaw K b P) ∧
      ∫ x, stackNorm read x ^ q ∂sampleLaw K b P ≤ Cor (Fintype.card O) q * √((K : ℝ) * b) ^ q := by
  have key := fun o => h.op_one (K := K) (b := b) hn o (hD o) q
  have hn0 : 0 < (K : ℝ) * b := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = √((K : ℝ) * b) := ⟨_, rfl⟩
  have hr : 0 < R := by rw [hR]; exact Real.sqrt_pos.2 hn0
  have hRn : R ^ 2 = (K : ℝ) * b := by rw [hR]; exact Real.sq_sqrt hn0.le
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card O : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  let F : O → (Pt K b → Z) → ℝ := fun o x => (feat_op (fun p => tS (X o (x p))) ^ 2 / ((K : ℝ) * b)) ^ q
  have iS : Integrable (fun x => ∑ o, F o x) (sampleLaw K b P) := integrable_finsetSum _ fun o _ => (key o).1
  have iS1 : Integrable (fun x => ∑ o, F o x + 1) (sampleLaw K b P) := iS.add (integrable_const _)
  have iS2 : Integrable (fun x => 1 + (N + 1) ^ q * (∑ o, F o x + 1)) (sampleLaw K b P) :=
    (integrable_const _).add (iS1.const_mul _)
  have iB : Integrable (fun x => R ^ q * (1 + (N + 1) ^ q * (∑ o, F o x + 1))) (sampleLaw K b P) := iS2.const_mul _
  have hpt : ∀ x : Pt K b → Z, stackNorm read x ^ q ≤ R ^ q * (1 + (N + 1) ^ q * (∑ o, F o x + 1)) := by
    intro x
    have hS0 := stackNorm_nonneg read x
    have h1 := h.stack_sq_le (K := K) (b := b) x
    have h2 : stackNorm read x ^ q = R ^ q * (stackNorm read x / R) ^ q := by rw [← mul_pow, mul_div_cancel₀ _ hr.ne']
    rw [h2]
    refine mul_le_mul_of_nonneg_left ((feat_pow_le_one_add (by positivity) q).trans ?_) (by positivity)
    have h3 : (stackNorm read x / R) ^ 2 ≤ ∑ o, feat_op (fun p => tS (X o (x p))) ^ 2 / ((K : ℝ) * b) + 1 := by
      rw [div_pow, hRn, div_le_iff₀ hn0, add_mul, Finset.sum_mul, one_mul]
      refine h1.trans (le_of_eq ?_)
      congr 1
      exact Finset.sum_congr rfl fun o _ => (div_mul_cancel₀ _ hn0.ne').symm
    have h4 := (pow_le_pow_left₀ (sq_nonneg _) h3 q).trans
      (sum_add_one_pow_le (fun o => feat_op (fun p => tS (X o (x p))) ^ 2 / ((K : ℝ) * b)) (fun o => by positivity) q)
    rw [← hN] at h4
    simp only [F]
    linarith
  have ms : Measurable fun x : Pt K b → Z => stackNorm read x ^ q := (feat_measurable_stackNorm _ h.mread).pow_const q
  have iF : Integrable (fun x : Pt K b → Z => stackNorm read x ^ q) (sampleLaw K b P) :=
    iB.mono' ms.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (stackNorm_nonneg _ _) q)]; exact hpt x)
  refine ⟨iF, (integral_mono iF iB hpt).trans ?_⟩
  rw [integral_const_mul, mul_comm (Cor _ q), ← hR]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [integral_add (integrable_const _) (iS1.const_mul _), integral_const_mul, integral_add iS (integrable_const _),
    integral_finsetSum _ fun o _ => (key o).1]
  simp only [integral_const, probReal_univ, one_smul]
  have h7 : ∑ o, ∫ x, F o x ∂sampleLaw K b P ≤ N * Mor q := by
    refine (Finset.sum_le_sum fun o _ => (key o).2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  unfold Cor
  rw [← hN]
  have h8 : (N + 1) ^ q * (∑ o, ∫ x, F o x ∂sampleLaw K b P + 1) ≤ (N + 1) ^ q * (N * Mor q + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end
end PolyPrice.Train
