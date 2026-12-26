import CVNet.Compare.Corollaries
import CVNet.StatD
import CVNet.Variance.SampleVariance
/-! # The disagreement of two fold models concentrates, for gradient-trained networks

The models of folds `k` and `l` are both functions of the same `n = K b` observations. Add one more fold of fresh observations: then both
become the model of that extra fold, trained on all `K` original folds with weight zero on fold `k` (respectively `l`).
Their difference is an instance of the general theorem on `K + 1` folds (`CVNet.Duel`), so its conditional variance at a fresh
observation, which is the disagreement given the data, concentrates at the rate `n^{-1/2}` in mean square, uniformly over the class. -/

open MeasureTheory ProbabilityTheory Finset
set_option linter.unusedSectionVars false

namespace Ladder
open CVNet
universe u

/-! ## Reading a smaller sample off a larger one -/

/-- Selecting coordinates of an i.i.d. sample gives an i.i.d. sample. -/
lemma mp_reindex {α β Z : Type*} [Fintype α] [Fintype β] [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {f : α → β}
    (hf : Function.Injective f) :
    MeasurePreserving (fun (x : β → Z) (a : α) => x (f a)) (Measure.pi fun _ : β => P) (Measure.pi fun _ : α => P) := by
  classical
  have hm : Measurable (fun (x : β → Z) (a : α) => x (f a)) := Measurable.of_eval fun a => measurable_pi_apply (f a)
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h : (fun (x : β → Z) (a : α) => x (f a)) ⁻¹' (Set.univ.pi s)
      = Set.univ.pi fun q => if h : ∃ a, f a = q then s h.choose else Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hx q
      split_ifs with h
      · have := hx h.choose; rw [h.choose_spec] at this; exact this
      · trivial
    · intro hx a
      have h : ∃ a', f a' = f a := ⟨a, rfl⟩
      have h2 := hx (f a)
      split_ifs at h2
      rwa [hf h.choose_spec] at h2
  rw [h, Measure.pi_pi]
  symm
  refine Fintype.prod_of_injective f hf _ _ (fun q hq => ?_) fun a => ?_
  · have h3 : ¬ ∃ a, f a = q := hq
    split_ifs
    exact measure_univ
  · split_ifs with h3
    · rw [hf h3.choose_spec]
    · exact absurd ⟨a, rfl⟩ h3

/-- The first `K` of `K + 1` folds. -/
def firstFolds {Z : Type*} {K b : ℕ} (x : CVNet.Pt (K + 1) b → Z) (p : CVNet.Pt K b) : Z := x (p.1.castSucc, p.2)
/-- The last `K` of `K + 1` folds. -/
def lastFolds {Z : Type*} {K b : ℕ} (x : CVNet.Pt (K + 1) b → Z) (p : CVNet.Pt K b) : Z := x (p.1.succ, p.2)

lemma mp_firstFolds {Z : Type*} [MeasurableSpace Z] (K b : ℕ) (P : Measure Z) [IsProbabilityMeasure P] :
    MeasurePreserving (firstFolds : (CVNet.Pt (K + 1) b → Z) → CVNet.Pt K b → Z) (sampleLaw (K + 1) b P) (sampleLaw K b P) :=
  mp_reindex P (f := fun p : CVNet.Pt K b => ((p.1.castSucc, p.2) : CVNet.Pt (K + 1) b)) fun p q h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Fin.castSucc_injective K h1) h2

lemma mp_lastFolds {Z : Type*} [MeasurableSpace Z] (K b : ℕ) (P : Measure Z) [IsProbabilityMeasure P] :
    MeasurePreserving (lastFolds : (CVNet.Pt (K + 1) b → Z) → CVNet.Pt K b → Z) (sampleLaw (K + 1) b P) (sampleLaw K b P) :=
  mp_reindex P (f := fun p : CVNet.Pt K b => ((p.1.succ, p.2) : CVNet.Pt (K + 1) b)) fun p q h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Fin.succ_injective K h1) h2

/-! ## One extra fold -/
section spec
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

omit [MeasurableSpace Z] in
lemma last_le_sum (hK : 1 ≤ K) (G : Fin (K + 1) → ℝ) (h0 : ∀ j, 0 ≤ G j) : G (Fin.last K) ≤ ∑ j : Fin K, G j.succ := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  exact Finset.single_le_sum (f := fun j : Fin (m + 1) => G j.succ) (fun j _ => h0 _) (Finset.mem_univ (Fin.last m))

/-- The data operator of `K + 1` folds is controlled by those of the first and of the last `K` folds. -/
lemma stackNorm_folds (hK : 1 ≤ K) (read : Z → Θ →L[ℝ] E) (x : CVNet.Pt (K + 1) b → Z) :
    stackNorm read x ≤ stackNorm read (firstFolds x) + stackNorm read (lastFolds x) := by
  have ha := stackNorm_nonneg read (firstFolds x)
  have hc := stackNorm_nonneg read (lastFolds x)
  refine stackNorm_le_of _ _ fun ϑ hϑ => ?_
  have h1 := stack_sq_le read (firstFolds x) ϑ
  have h2 := stack_sq_le read (lastFolds x) ϑ
  have h3 : ∑ s, ‖read (x s) ϑ‖ ^ 2 ≤ ∑ s, ‖read (firstFolds x s) ϑ‖ ^ 2 + ∑ s, ‖read (lastFolds x s) ϑ‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    exact add_le_add le_rfl (last_le_sum hK (fun j => ∑ i : Fin b, ‖read (x (j, i)) ϑ‖ ^ 2)
      fun j => Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h4 : ‖ϑ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg ϑ) hϑ
  have h5 := mul_le_of_le_one_right (sq_nonneg (stackNorm read (firstFolds x))) h4
  have h6 := mul_le_of_le_one_right (sq_nonneg (stackNorm read (lastFolds x))) h4
  have h7 := mul_nonneg ha hc
  rw [Real.sqrt_le_left (add_nonneg ha hc), add_sq]
  linarith

/-- The model of fold `k` as the model of one extra fold: all `K` original folds are trained on, with weight zero on fold `k`. The factor
`K/(K-1)` makes up for the larger denominator. -/
noncomputable def extraSpec (S : GDSpec Z Θ E K b) (k : Fin K) : GDSpec Z Θ E (K + 1) b where
  read := S.read
  grad := S.grad
  score := S.score
  init _ := S.init k
  keep := S.keep
  mom := S.mom
  lr := S.lr
  ext := S.ext
  wt _ t s := Fin.lastCases (motive := fun _ => ℝ) 0
    (fun j => if j = k then 0 else (K : ℝ) / ((K : ℝ) - 1) * S.wt k t (j, s.2)) s.1
  meas_read := S.meas_read
  meas_grad := S.meas_grad
  meas_score := S.meas_score

lemma sum_trainPts {N : ℕ} (k : Fin N) (F : CVNet.Pt N b → Θ) :
    ∑ s ∈ GDSpec.trainPts k (∅ : Finset (CVNet.Pt N b)), F s = ∑ j, ∑ i, if j = k then 0 else F (j, i) := by
  unfold GDSpec.trainPts
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : j = k <;> simp [h]

lemma sum_trainPts_last (F : CVNet.Pt (K + 1) b → Θ) :
    ∑ s ∈ GDSpec.trainPts (Fin.last K) (∅ : Finset (CVNet.Pt (K + 1) b)), F s = ∑ j : Fin K, ∑ i, F (j.castSucc, i) := by
  rw [sum_trainPts, Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_ne_last, ite_false, ite_true, Finset.sum_const_zero, add_zero]

lemma extra_gsum (hK : 2 ≤ K) (hb : 1 ≤ b) (S : GDSpec Z Θ E K b) (k : Fin K) (x : CVNet.Pt (K + 1) b → Z) (t : ℕ) (θ : Θ) :
    (extraSpec S k).gsum x (Fin.last K) ∅ t θ = S.gsum (firstFolds x) k ∅ t θ := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  have hb0 : (b : ℝ) ≠ 0 := by have : b ≠ 0 := by omega
                               exact_mod_cast this
  unfold GDSpec.gsum
  rw [sum_trainPts_last, sum_trainPts, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : (extraSpec S k).wt (Fin.last K) t (j.castSucc, i) = if j = k then 0 else (K : ℝ) / ((K : ℝ) - 1) * S.wt k t (j, i) := by
    show Fin.lastCases (motive := fun _ => ℝ) 0
      (fun j => if j = k then 0 else (K : ℝ) / ((K : ℝ) - 1) * S.wt k t (j, i)) j.castSucc = _
    rw [Fin.lastCases_castSucc]
  rw [hw]
  by_cases h : j = k
  · simp [h]
  · simp only [h, ite_false]
    show ((((K + 1 : ℕ) : ℝ) - 1) * b)⁻¹ • ((K : ℝ) / ((K : ℝ) - 1) * S.wt k t (j, i)) •
        (ContinuousLinearMap.adjoint (S.read (x (j.castSucc, i)))) (S.grad (x (j.castSucc, i)) (S.read (x (j.castSucc, i)) θ))
      = (((K : ℝ) - 1) * b)⁻¹ • S.wt k t (j, i) •
        (ContinuousLinearMap.adjoint (S.read (x (j.castSucc, i)))) (S.grad (x (j.castSucc, i)) (S.read (x (j.castSucc, i)) θ))
    have e : ((K + 1 : ℕ) : ℝ) - 1 = K := by push_cast; ring
    rw [smul_smul, smul_smul, e]
    congr 1
    field_simp

/-- The trajectories coincide. -/
lemma extra_run (hK : 2 ≤ K) (hb : 1 ≤ b) (S : GDSpec Z Θ E K b) (k : Fin K) (x : CVNet.Pt (K + 1) b → Z) (t : ℕ) :
    (extraSpec S k).run x (Fin.last K) ∅ t = S.run (firstFolds x) k ∅ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [GDSpec.run, ih, extra_gsum hK hb S k]; rfl

lemma extra_phi (hK : 2 ≤ K) (hb : 1 ≤ b) (S : GDSpec Z Θ E K b) (k : Fin K) (T : ℕ) (x : CVNet.Pt (K + 1) b → Z) (ζ : Z) :
    (extraSpec S k).phi T x (Fin.last K) ∅ ζ = S.phi T (firstFolds x) k ∅ ζ := by
  unfold GDSpec.phi GDSpec.par
  rw [extra_run hK hb S k]; rfl
end spec

/-! ## The constants stay fixed -/

/-- Constants for the `K + 1` folds: weights up to twice as large, moments of the data operator up to `2^{q+1}` times as large. -/
def pairConst (κ : Const) : Const where
  K := κ.K + 1
  T := κ.T
  c := κ.c
  A := 2 * κ.A
  C₀ := κ.C₀
  C := κ.C
  M := κ.M
  Cp q := 2 ^ (q + 1) * κ.Cp q
  two_le_K := by have := κ.two_le_K; omega
  one_le_A := by linarith [κ.one_le_A]
  one_le_C₀ := κ.one_le_C₀
  one_le_C := κ.one_le_C
  one_le_M := κ.one_le_M
  one_le_Cp q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (κ.one_le_Cp q)

section inst
variable {κ : Const}

lemma extra_hyp (I : Inst.{u} κ) (k : Fin κ.K) :
    GDHyp (extraSpec I.S k) I.P (pairConst κ).T (pairConst κ).A (pairConst κ).C₀ (pairConst κ).C (pairConst κ).M (pairConst κ).c
      (pairConst κ).Cp := by
  have h := I.hyp
  have hA := κ.one_le_A
  have hK2 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  have hA2 : κ.A ≤ 2 * κ.A := by linarith
  have hCp : ∀ q, κ.Cp q ≤ 2 ^ (q + 1) * κ.Cp q := fun q =>
    le_mul_of_one_le_left (zero_le_one.trans (κ.one_le_Cp q)) (one_le_pow₀ one_le_two)
  have h1 := mp_firstFolds κ.K I.b I.P
  have h2 := mp_lastFolds κ.K I.b I.P
  have hbound : ∀ (q : ℕ) (x : CVNet.Pt (κ.K + 1) I.b → I.Z), stackNorm I.S.read x ^ q
      ≤ 2 ^ q * (stackNorm I.S.read (firstFolds x) ^ q + stackNorm I.S.read (lastFolds x) ^ q) := fun q x =>
    (pow_le_pow_left₀ (stackNorm_nonneg _ _) (stackNorm_folds (by have := κ.two_le_K; omega) I.S.read x) q).trans
      (add_pow_le_two _ _ (stackNorm_nonneg _ _) (stackNorm_nonneg _ _) q)
  have i1 : ∀ q : ℕ, Integrable (fun x : CVNet.Pt (κ.K + 1) I.b → I.Z => stackNorm I.S.read (firstFolds x) ^ q)
      (sampleLaw (κ.K + 1) I.b I.P) := fun q => h1.integrable_comp_of_integrable (h.op_int q)
  have i2 : ∀ q : ℕ, Integrable (fun x : CVNet.Pt (κ.K + 1) I.b → I.Z => stackNorm I.S.read (lastFolds x) ^ q)
      (sampleLaw (κ.K + 1) I.b I.P) := fun q => h2.integrable_comp_of_integrable (h.op_int q)
  have i3 : ∀ q : ℕ, Integrable (fun x : CVNet.Pt (κ.K + 1) I.b → I.Z =>
      2 ^ q * (stackNorm I.S.read (firstFolds x) ^ q + stackNorm I.S.read (lastFolds x) ^ q)) (sampleLaw (κ.K + 1) I.b I.P) :=
    fun q => ((i1 q).add (i2 q)).const_mul _
  have hmeas : Measurable fun x : CVNet.Pt (κ.K + 1) I.b → I.Z => stackNorm I.S.read x :=
    measurable_stackNorm_of _ fun ϑ => (I.S.meas_read ϑ).norm
  have hint : ∀ q : ℕ, Integrable (fun x : CVNet.Pt (κ.K + 1) I.b → I.Z => stackNorm I.S.read x ^ q)
      (sampleLaw (κ.K + 1) I.b I.P) := fun q => by
    refine Integrable.mono' (i3 q) (hmeas.pow_const q).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (stackNorm_nonneg _ _) q)]
    exact hbound q x
  exact
    { init_le := fun _ => h.init_le k
      keep_le := fun t ht => (h.keep_le t ht).trans hA2
      mom_le := fun t ht => (h.mom_le t ht).trans hA2
      lr_le := fun t ht => (h.lr_le t ht).trans hA2
      ext_le := fun t ht => (h.ext_le t ht).trans hA2
      wt_le := fun _ t ht s => by
        have hA0 : (0 : ℝ) ≤ 2 * κ.A := by linarith
        obtain ⟨j, i⟩ := s
        induction j using Fin.lastCases with
        | last =>
          show |Fin.lastCases (motive := fun _ => ℝ) 0
            (fun j => if j = k then 0 else (κ.K : ℝ) / ((κ.K : ℝ) - 1) * I.S.wt k t (j, i)) (Fin.last κ.K)| ≤ 2 * κ.A
          rw [Fin.lastCases_last, abs_zero]; exact hA0
        | cast j =>
          show |Fin.lastCases (motive := fun _ => ℝ) 0
            (fun j => if j = k then 0 else (κ.K : ℝ) / ((κ.K : ℝ) - 1) * I.S.wt k t (j, i)) j.castSucc| ≤ 2 * κ.A
          rw [Fin.lastCases_castSucc]
          by_cases hj : j = k
          · simp only [hj, ite_true, abs_zero]; exact hA0
          · simp only [hj, ite_false]
            have hr : (κ.K : ℝ) / ((κ.K : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
            have hr0 : 0 ≤ (κ.K : ℝ) / ((κ.K : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
            rw [abs_mul, abs_of_nonneg hr0]
            exact mul_le_mul hr (h.wt_le k t ht (j, i)) (abs_nonneg _) (by norm_num)
      grad_smooth := h.grad_smooth
      grad_le := h.grad_le
      score_smooth := h.score_smooth
      score_le := h.score_le
      score_bdd := h.score_bdd
      dir_int := h.dir_int
      dir_mom := fun q ϑ => (h.dir_mom q ϑ).trans (mul_le_mul_of_nonneg_right (hCp q) (pow_nonneg (norm_nonneg _) _))
      op_int := hint
      op_mom := fun q => by
        have e1 : ∫ x, stackNorm I.S.read (firstFolds x) ^ q ∂sampleLaw (κ.K + 1) I.b I.P
            = ∫ x, stackNorm I.S.read x ^ q ∂sampleLaw κ.K I.b I.P := by
          have h3 := integral_map h1.measurable.aemeasurable (f := fun y => stackNorm I.S.read y ^ q)
            (by rw [h1.map_eq]; exact (h.op_int q).aestronglyMeasurable)
          rw [h1.map_eq] at h3; exact h3.symm
        have e2 : ∫ x, stackNorm I.S.read (lastFolds x) ^ q ∂sampleLaw (κ.K + 1) I.b I.P
            = ∫ x, stackNorm I.S.read x ^ q ∂sampleLaw κ.K I.b I.P := by
          have h3 := integral_map h2.measurable.aemeasurable (f := fun y => stackNorm I.S.read y ^ q)
            (by rw [h2.map_eq]; exact (h.op_int q).aestronglyMeasurable)
          rw [h2.map_eq] at h3; exact h3.symm
        have hb0 : (0 : ℝ) ≤ I.b := Nat.cast_nonneg _
        have h5 : √((κ.K : ℝ) * I.b) ≤ √(((κ.K + 1 : ℕ) : ℝ) * I.b) := by
          refine Real.sqrt_le_sqrt ?_
          push_cast; nlinarith
        have h6 := h.op_mom q
        have hCp0 : 0 ≤ κ.Cp q := zero_le_one.trans (κ.one_le_Cp q)
        calc ∫ x, stackNorm I.S.read x ^ q ∂sampleLaw (κ.K + 1) I.b I.P
            ≤ ∫ x, 2 ^ q * (stackNorm I.S.read (firstFolds x) ^ q + stackNorm I.S.read (lastFolds x) ^ q)
                ∂sampleLaw (κ.K + 1) I.b I.P := integral_mono (hint q) (i3 q) (hbound q)
          _ = 2 ^ (q + 1) * ∫ x, stackNorm I.S.read x ^ q ∂sampleLaw κ.K I.b I.P := by
              rw [integral_const_mul, integral_add (i1 q) (i2 q), e1, e2]; ring
          _ ≤ 2 ^ (q + 1) * (κ.Cp q * √((κ.K : ℝ) * I.b) ^ q) := mul_le_mul_of_nonneg_left h6 (by positivity)
          _ ≤ 2 ^ (q + 1) * (κ.Cp q * √(((κ.K + 1 : ℕ) : ℝ) * I.b) ^ q) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 q) hCp0) (by positivity)
          _ = 2 ^ (q + 1) * κ.Cp q * √(((κ.K + 1 : ℕ) : ℝ) * I.b) ^ q := by ring }

/-- The models of folds `k` and `l` side by side, as two procedures scored on one extra fold. -/
noncomputable def pairDuel (I : Inst.{u} κ) (k l : Fin κ.K) : Duel.{u} (pairConst κ) (pairConst κ) where
  b := I.b
  two_le_b := I.two_le_b
  Z := I.Z
  Θ := I.Θ
  E := I.E
  P := I.P
  S := extraSpec I.S k
  hyp := extra_hyp I k
  Θ' := I.Θ
  E' := I.E
  S' := extraSpec I.S l
  hyp' := extra_hyp I l

end inst

/-! ## Concentration -/

/-- The disagreement of the models of folds `k` and `l` at a fresh observation, given the data. -/
noncomputable def condGap {Z : Type*} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z) (k l : Fin K)
    (x : CVNet.Pt K b → Z) : ℝ := ∫ ζ, ((A.φ x k ∅ ζ - A.risk P x k ∅) - (A.φ x l ∅ ζ - A.risk P x l ∅)) ^ 2 ∂P

section conc
variable {κ : Const}

/-- The difference of the two models as one procedure on `K + 1` folds. -/
noncomputable def pairArr (I : Inst.{u} κ) (k l : Fin κ.K) : CVArray I.Z (κ.K + 1) I.b :=
  ((extraSpec I.S k).toCV κ.T).sub ((extraSpec I.S l).toCV κ.T)

lemma pairArr_eq (I : Inst.{u} κ) (k l : Fin κ.K) : (pairDuel I k l).diff = pairArr I k l := rfl

lemma pairArr_phi (I : Inst.{u} κ) (k l : Fin κ.K) (x : CVNet.Pt (κ.K + 1) I.b → I.Z) (ζ : I.Z) :
    (pairArr I k l).φ x (Fin.last κ.K) ∅ ζ = I.cv.φ (firstFolds x) k ∅ ζ - I.cv.φ (firstFolds x) l ∅ ζ := by
  have hb : 1 ≤ I.b := Nat.le_of_succ_le I.two_le_b
  show (extraSpec I.S k).phi κ.T x (Fin.last κ.K) ∅ ζ - (extraSpec I.S l).phi κ.T x (Fin.last κ.K) ∅ ζ = _
  rw [extra_phi κ.two_le_K hb, extra_phi κ.two_le_K hb]; rfl

lemma pairArr_condVar (I : Inst.{u} κ) (k l : Fin κ.K) (x : CVNet.Pt (κ.K + 1) I.b → I.Z) :
    (pairArr I k l).condVar I.P x (Fin.last κ.K) ∅ = condGap I.cv I.P k l (firstFolds x) := by
  have hB := cond_bdd κ I
  have e2 : (pairArr I k l).risk I.P x (Fin.last κ.K) ∅
      = I.cv.risk I.P (firstFolds x) k ∅ - I.cv.risk I.P (firstFolds x) l ∅ := by
    unfold CVArray.risk
    simp only [pairArr_phi]
    exact integral_sub (I.cv.bm_phi hB _ _ _).integrable (I.cv.bm_phi hB _ _ _).integrable
  unfold CVArray.condVar condGap
  rw [e2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  simp only [pairArr_phi]
  ring

/-- **The disagreement concentrates**, uniformly over the class: mean square deviation `O(n^{-1/2})`. -/
theorem condGap_L2 (κ : Const) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (k l : Fin κ.K),
    ∫ x, (condGap I.cv I.P k l x - ∫ y, condGap I.cv I.P k l y ∂I.law) ^ 2 ∂I.law ≤ C * I.n ^ (-(1 / 2) : ℝ) := by
  set κ' := (pairConst κ).duel (pairConst κ) with hκ'
  obtain ⟨C₁, hC₁, hS⟩ := stab_of_training.{u} κ' (ε := 1 / 2) (by norm_num)
  obtain ⟨C₂, hC₂, hV⟩ := condVar_L2.{u} κ'.K κ'.two_le_K κ'.M
  refine ⟨C₂ * C₁, by positivity, fun I k l => ?_⟩
  have h1 := hS (pairDuel I k l).toInstDiff
  rw [Duel.toInstDiff_cv] at h1
  have h1' : (pairArr I k l).Stab I.P κ'.M (C₁ * (((κ.K + 1 : ℕ) : ℝ) * I.b) ^ (1 / 2 : ℝ)) := h1
  have h2 : ∫ x, ((pairArr I k l).condVar I.P x (Fin.last κ.K) ∅
        - ∫ y, (pairArr I k l).condVar I.P y (Fin.last κ.K) ∅ ∂sampleLaw (κ.K + 1) I.b I.P) ^ 2 ∂sampleLaw (κ.K + 1) I.b I.P
      ≤ C₂ * (C₁ * (((κ.K + 1 : ℕ) : ℝ) * I.b) ^ (1 / 2 : ℝ)) / (((κ.K + 1 : ℕ) : ℝ) * I.b) :=
    hV I.b I.Z I.P (pairArr I k l) _ I.two_le_b h1' (Fin.last κ.K)
  have hm := mp_firstFolds κ.K I.b I.P
  have hB := cond_bdd κ I
  have hn : 0 < I.n := I.n_pos
  have hb0 : (0 : ℝ) < I.b := by have := I.two_le_b; exact_mod_cast (by omega : 0 < I.b)
  set g : (CVNet.Pt κ.K I.b → I.Z) → ℝ := condGap I.cv I.P k l with hg
  have mg : Measurable g := by
    have mφ : ∀ j : Fin κ.K, Measurable fun q : (CVNet.Pt κ.K I.b → I.Z) × I.Z => I.cv.φ q.1 j ∅ q.2 - I.cv.risk I.P q.1 j ∅ :=
      fun j => (I.cv.meas j ∅).sub ((I.cv.measurable_risk I.P j ∅).comp measurable_fst)
    have h3 : Measurable fun q : (CVNet.Pt κ.K I.b → I.Z) × I.Z =>
        ((I.cv.φ q.1 k ∅ q.2 - I.cv.risk I.P q.1 k ∅) - (I.cv.φ q.1 l ∅ q.2 - I.cv.risk I.P q.1 l ∅)) ^ 2 :=
      ((mφ k).sub (mφ l)).pow_const 2
    exact (h3.stronglyMeasurable.integral_prod_right' (ν := I.P)).measurable
  have e0 : ∀ x : CVNet.Pt (κ.K + 1) I.b → I.Z, (pairArr I k l).condVar I.P x (Fin.last κ.K) ∅ = g (firstFolds x) :=
    pairArr_condVar I k l
  have e1 : ∫ y, (pairArr I k l).condVar I.P y (Fin.last κ.K) ∅ ∂sampleLaw (κ.K + 1) I.b I.P = ∫ y, g y ∂I.law := by
    have h3 := integral_map hm.measurable.aemeasurable (f := g) (by rw [hm.map_eq]; exact mg.aestronglyMeasurable)
    rw [hm.map_eq] at h3
    rw [h3]
    exact integral_congr_ae (Filter.Eventually.of_forall e0)
  have e2 : ∫ x, ((pairArr I k l).condVar I.P x (Fin.last κ.K) ∅
        - ∫ y, (pairArr I k l).condVar I.P y (Fin.last κ.K) ∅ ∂sampleLaw (κ.K + 1) I.b I.P) ^ 2 ∂sampleLaw (κ.K + 1) I.b I.P
      = ∫ x, (g x - ∫ y, g y ∂I.law) ^ 2 ∂I.law := by
    rw [e1]
    have h3 := integral_map hm.measurable.aemeasurable (f := fun x => (g x - ∫ y, g y ∂I.law) ^ 2)
      (by rw [hm.map_eq]; exact ((mg.sub_const _).pow_const 2).aestronglyMeasurable)
    rw [hm.map_eq] at h3
    rw [h3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show _ = (g (firstFolds x) - _) ^ 2
    rw [← e0]
  have h4 : ∫ x, (g x - ∫ y, g y ∂I.law) ^ 2 ∂I.law
      ≤ C₂ * (C₁ * (((κ.K + 1 : ℕ) : ℝ) * I.b) ^ (1 / 2 : ℝ)) / (((κ.K + 1 : ℕ) : ℝ) * I.b) := by
    rw [← e2]; exact h2
  refine h4.trans ?_
  set n' : ℝ := ((κ.K + 1 : ℕ) : ℝ) * I.b with hn'
  have hnn : I.n ≤ n' := by
    show (κ.K : ℝ) * I.b ≤ n'
    rw [hn']; push_cast; nlinarith
  have hn0 : 0 < n' := lt_of_lt_of_le hn hnn
  calc C₂ * (C₁ * n' ^ (1 / 2 : ℝ)) / n' = C₂ * C₁ * (n' ^ (1 / 2 : ℝ) / n' ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = C₂ * C₁ * n' ^ (-(1 / 2) : ℝ) := by rw [← Real.rpow_sub hn0]; norm_num
    _ ≤ C₂ * C₁ * I.n ^ (-(1 / 2) : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_nonpos hn hnn (by norm_num)

end conc
end Ladder
