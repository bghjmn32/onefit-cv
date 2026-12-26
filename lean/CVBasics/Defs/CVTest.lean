import CVBasics.Defs.CV
import CVBasics.Lib.Resample

/-! # Checks on the definitions, and `s² = D + C` -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace CVBasics

section Folds
variable {K b : ℕ}

lemma card_testFold (t : Fin K) : (testFold (b := b) t).card = b := by
  classical
  unfold testFold
  rw [show (univ.filter fun i : Slot K b => i.1 = t) = ({t} : Finset (Fin K)) ×ˢ univ by
    ext ⟨s, r⟩; simp [eq_comm]]
  simp

lemma card_trainSet (t : Fin K) : (trainSet (b := b) t).card = (K - 1) * b := by
  classical
  unfold trainSet
  rw [show (univ.filter fun i : Slot K b => i.1 ≠ t) = (univ.erase t) ×ˢ (univ : Finset (Fin b)) by
    ext ⟨s, r⟩; simp]
  simp [Finset.card_erase_of_mem]

lemma card_slot : Fintype.card (Slot K b) = K * b := by simp

lemma card_pairSet : (pairSet K b).card = (K * b) * ((K - 1) * b) := by
  classical
  unfold pairSet
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_boole]
  have : ∀ x : Slot K b, (univ.filter fun y : Slot K b => x.1 ≠ y.1).card = (K - 1) * b := by
    intro x
    have h := card_trainSet (b := b) x.1
    unfold trainSet at h
    rw [← h]; congr 1; ext y; simp [eq_comm]
  simp only [Nat.cast_id]
  rw [Finset.sum_congr rfl fun x _ => this x]
  simp

end Folds

namespace CVProblem
variable {K b : ℕ} {𝒵 𝒰 H : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
variable (P : CVProblem K b 𝒵 𝒰 H)

/-- `R̂` is the average of the held-out means of the folds. -/
instance : IsProbabilityMeasure P.law := by unfold law; infer_instance

lemma RHat_eq_avg_rHat (ω : Sample K b 𝒵 𝒰) :
    P.RHat ω = (K : ℝ)⁻¹ * ∑ t, P.rHat t ω := by
  classical
  unfold RHat rHat
  rw [← Finset.mul_sum]
  have hsplit : ∑ i, P.e i ω = ∑ t, ∑ i ∈ testFold (b := b) t, P.e i ω := by
    rw [← Finset.sum_fiberwise (s := univ) (g := fun i : Slot K b => i.1)]
    rfl
  rw [hsplit, Nat.cast_mul, mul_inv, mul_assoc]

lemma measurable_foldLoss (t : Fin K) :
    Measurable (Function.uncurry (P.foldLoss t)) := by
  exact P.measurable_fit t

lemma measurable_R (t : Fin K) : Measurable (P.R t) :=
  (P.measurable_foldLoss t).stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_e (i : Slot K b) : Measurable (P.e i) :=
  (P.measurable_foldLoss i.1).comp (measurable_id.prodMk ((measurable_pi_apply i).comp measurable_fst))

lemma measurable_J (i : Slot K b) : Measurable (P.J i) :=
  (P.measurable_e i).sub (P.measurable_R i.1)

lemma foldLoss_update (t : Fin K) {i : Slot K b} (hi : i.1 = t) (z : Slot K b → 𝒵) (u : 𝒰)
    (y x : 𝒵) : P.foldLoss t (Function.update z i y, u) x = P.foldLoss t (z, u) x := by
  unfold foldLoss
  congr 1
  apply P.learner.fit_reads t u
  intro k hk
  have hk' : k ≠ i := by
    rintro rfl; simp [trainSet, hi] at hk
  simp [Function.update_of_ne hk']

lemma R_update (t : Fin K) {i : Slot K b} (hi : i.1 = t) (z : Slot K b → 𝒵) (u : 𝒰)
    (y : 𝒵) : P.R t (Function.update z i y, u) = P.R t (z, u) := by
  unfold R
  simp_rw [P.foldLoss_update t hi]

/-- A bounded loss satisfies the moment conditions of all orders. -/
instance : IsProbabilityMeasure P.fitLaw := by
  unfold fitLaw; infer_instance

lemma lossMemLp_of_bounded {M : ℝ} (hB : P.BoundedLoss M) (p : ℝ≥0∞) : P.LossMemLp p := by
  refine ⟨fun t => ?_, fun t j => ?_⟩
  · exact MemLp.of_bound (P.measurable_fit t).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hB _ _)
  · exact MemLp.of_bound (P.measurable_fitDel t j).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hB _ _)

lemma law_prod_eq_fitLaw : P.law.prod P.μ = P.fitLaw := rfl

lemma measurePreserving_resample (i : Slot K b) :
    MeasurePreserving (fun q : Sample K b 𝒵 𝒰 × 𝒵 => ((Function.update q.1.1 i q.2, q.1.2) : Sample K b 𝒵 𝒰))
      (P.law.prod P.μ) P.law := by
  unfold law sampleLaw
  exact Lib.measurePreserving_resample_prod (fun _ : Slot K b => P.μ) P.ν i

lemma memLp_e_iff (i : Slot K b) {p : ℝ≥0∞} :
    MemLp (P.e i) p P.law ↔
      MemLp (fun q : ((Slot K b → 𝒵) × 𝒰) × 𝒵 => P.loss (P.learner.fit i.1 q.1.1 q.1.2) q.2) p
        P.fitLaw := by
  have hΦ := P.measurePreserving_resample i
  have h1 := memLp_map_measure_iff (p := p) (g := P.e i)
    (by rw [hΦ.map_eq]; exact (P.measurable_e i).aestronglyMeasurable) hΦ.measurable.aemeasurable
  rw [hΦ.map_eq] at h1
  rw [h1, ← P.law_prod_eq_fitLaw]
  have : P.e i ∘ (fun q : Sample K b 𝒵 𝒰 × 𝒵 =>
      ((Function.update q.1.1 i q.2, q.1.2) : Sample K b 𝒵 𝒰)) =
      (fun q : ((Slot K b → 𝒵) × 𝒰) × 𝒵 => P.loss (P.learner.fit i.1 q.1.1 q.1.2) q.2) := by
    funext q
    simp only [Function.comp, e]
    rw [P.foldLoss_update i.1 rfl]
    simp [foldLoss]
  rw [this]

lemma memLp_e {p : ℝ≥0∞} (hL : P.LossMemLp p) (i : Slot K b) : MemLp (P.e i) p P.law :=
  (P.memLp_e_iff i).2 (hL.1 i.1)

lemma memLp_foldLoss {p : ℝ≥0∞} (hL : P.LossMemLp p) (t : Fin K) :
    MemLp (Function.uncurry (P.foldLoss t)) p (P.law.prod P.μ) :=
  hL.1 t

lemma memLp_R (hL : P.LossMemLp 2) (t : Fin K) : MemLp (P.R t) 2 P.law :=
  Lib.memLp_two_integral_right (P.measurable_foldLoss t) (P.memLp_foldLoss hL t)

lemma memLp_J (hL : P.LossMemLp 2) (i : Slot K b) : MemLp (P.J i) 2 P.law :=
  (P.memLp_e hL i).sub (P.memLp_R hL i.1)

lemma integrable_condVar (hL : P.LossMemLp 2) (t : Fin K) : Integrable (P.condVar t) P.law := by
  have := Lib.integrable_integral_sq_sub (P.measurable_foldLoss t) (P.memLp_foldLoss hL t)
  simp only [Function.uncurry_apply_pair] at this
  unfold condVar R
  exact this

lemma integrable_J_mul (hL : P.LossMemLp 2) (i j : Slot K b) :
    Integrable (fun ω => P.J i ω * P.J j ω) P.law :=
  (P.memLp_J hL i).integrable_mul (P.memLp_J hL j)

lemma integral_J_mul_eq_zero (hL : P.LossMemLp 2) (i : Slot K b) (G : Sample K b 𝒵 𝒰 → ℝ)
    (hG : MemLp G 2 P.law) (hGi : ∀ z u y, G (Function.update z i y, u) = G (z, u)) :
    ∫ ω, P.J i ω * G ω ∂P.law = 0 := by
  have hint : Integrable (fun ω => P.J i ω * G ω) P.law := (P.memLp_J hL i).integrable_mul hG
  have key := Lib.integral_mul_of_not_read' P.μ P.ν i
    (fun ω x => P.foldLoss i.1 ω x - P.R i.1 ω) G hint
    (fun z u y x => by simp only [P.foldLoss_update i.1 rfl, P.R_update i.1 rfl])
    hGi
  unfold law sampleLaw
  simp only [J, e] at key ⊢
  rw [key]
  have hint0 : ∀ ω : Sample K b 𝒵 𝒰, ∫ x, (P.foldLoss i.1 ω x - P.R i.1 ω) ∂P.μ = 0 :=
    fun ω => Lib.integral_sub_integral_self P.μ (P.foldLoss i.1 ω)
  simp [hint0]

lemma integral_J_sq (hL : P.LossMemLp 2) (i : Slot K b) :
    ∫ ω, P.J i ω * P.J i ω ∂P.law = ∫ ω, P.condVar i.1 ω ∂P.law := by
  have hint : Integrable (fun ω => (P.foldLoss i.1 ω (ω.1 i) - P.R i.1 ω) ^ 2 * 1) P.law := by
    simpa [J, e, sq] using P.integrable_J_mul hL i i
  have key := Lib.integral_mul_of_not_read' P.μ P.ν i
    (fun ω x => (P.foldLoss i.1 ω x - P.R i.1 ω) ^ 2) (fun _ => (1 : ℝ)) hint
    (fun z u y x => by simp only [P.foldLoss_update i.1 rfl, P.R_update i.1 rfl])
    (fun _ _ _ => rfl)
  unfold law sampleLaw
  simp only [mul_one] at key
  simp only [J, e, condVar, ← sq]
  exact key

omit [MeasurableSpace 𝒵] [MeasurableSpace 𝒰] in
lemma sum_pairSet_eq (f : Slot K b → Slot K b → ℝ) :
    ∑ i, ∑ j ∈ univ.filter (fun j : Slot K b => i.1 ≠ j.1), f i j =
      ∑ p ∈ pairSet K b, f p.1 p.2 := by
  classical
  unfold pairSet
  rw [Finset.sum_filter,
    Fintype.sum_prod_type' (f := fun i j : Slot K b => if i.1 ≠ j.1 then f i j else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]

lemma RHat_sub_RBar (hK : 0 < K) (hb : 0 < b) (ω : Sample K b 𝒵 𝒰) :
    P.RHat ω - P.RBar ω = ((K * b : ℕ) : ℝ)⁻¹ * ∑ i, P.J i ω := by
  classical
  unfold RHat RBar J
  rw [Finset.sum_sub_distrib, mul_sub]
  congr 1
  have : ∑ i : Slot K b, P.R i.1 ω = (b : ℝ) * ∑ t, P.R t ω := by
    rw [Fintype.sum_prod_type]; simp [Finset.mul_sum]
  rw [this]
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast
  field_simp

lemma F_eq (hK : 0 < K) (hb : 0 < b) (ω : Sample K b 𝒵 𝒰) :
    P.F ω = (Real.sqrt (K * b))⁻¹ * ∑ i, P.J i ω := by
  unfold F
  rw [P.RHat_sub_RBar hK hb]
  have hn : (0 : ℝ) < K * b := by positivity
  have hs : Real.sqrt (K * b) ^ 2 = K * b := Real.sq_sqrt hn.le
  have hs0 : Real.sqrt (K * b) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  push_cast
  field_simp
  rw [hs]

theorem integral_F_eq_zero (hL : P.LossMemLp 2) (hK : 0 < K) (hb : 0 < b) :
    ∫ ω, P.F ω ∂P.law = 0 := by
  simp_rw [P.F_eq hK hb]
  rw [integral_const_mul, integral_finsetSum]
  · rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    have := P.integral_J_mul_eq_zero hL i (fun _ => 1) (memLp_const 1) (fun _ _ _ => rfl)
    simpa using this
  · intro i _
    exact (P.memLp_J hL i).integrable one_le_two

lemma integral_J_mul_sameFold (hL : P.LossMemLp 2) {i j : Slot K b} (hij : i ≠ j) (hfold : i.1 = j.1) :
    ∫ ω, P.J i ω * P.J j ω ∂P.law = 0 := by
  refine P.integral_J_mul_eq_zero hL i (P.J j) (P.memLp_J hL j) ?_
  intro z u y
  unfold J e
  simp only
  rw [Function.update_of_ne hij.symm, P.foldLoss_update j.1 hfold, P.R_update j.1 hfold]

theorem sSq_eq_D_add_C (hL : P.LossMemLp 2) (hK : 0 < K) (hb : 0 < b) : P.sSq = P.D + P.C := by
  classical
  have hn : (0 : ℝ) < K * b := by positivity
  have hsq : ∀ ω, P.F ω ^ 2 = ((K * b : ℕ) : ℝ)⁻¹ * ∑ i, ∑ j, P.J i ω * P.J j ω := by
    intro ω
    rw [P.F_eq hK hb, mul_pow, inv_pow, Real.sq_sqrt hn.le, sq, Finset.sum_mul_sum]
    push_cast; ring
  unfold sSq
  simp_rw [hsq]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => P.integrable_J_mul hL i j)]
  simp_rw [integral_finsetSum _ (fun j _ => P.integrable_J_mul hL _ j)]
  have hsplit : ∀ i : Slot K b, ∑ j, ∫ ω, P.J i ω * P.J j ω ∂P.law =
      ∫ ω, P.condVar i.1 ω ∂P.law +
        ∑ j ∈ univ.filter (fun j : Slot K b => i.1 ≠ j.1), ∫ ω, P.J i ω * P.J j ω ∂P.law := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Slot K b => i.1 ≠ j.1)]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single_of_mem i (by simp)]
    · exact P.integral_J_sq hL i
    · intro j hj hji
      simp only [Finset.mem_filter, mem_univ, true_and, not_not] at hj
      exact P.integral_J_mul_sameFold hL (Ne.symm hji) hj
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, mul_add]
  congr 1
  ·
    unfold D DStar
    rw [integral_const_mul, integral_finsetSum]
    · rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
      push_cast
      field_simp
    · intro t _
      exact P.integrable_condVar hL t
  · unfold C pairSet
    congr 1
    exact sum_pairSet_eq _

lemma memLp_F (hL : P.LossMemLp 2) (hK : 0 < K) (hb : 0 < b) : MemLp P.F 2 P.law := by
  have : P.F = fun ω => (Real.sqrt (K * b))⁻¹ * ∑ i, P.J i ω := funext (P.F_eq hK hb)
  rw [this]
  exact (memLp_finsetSum _ fun i _ => P.memLp_J hL i).const_mul _

theorem variance_F_eq_D_add_C (hL : P.LossMemLp 2) (hK : 0 < K) (hb : 0 < b) :
    variance P.F P.law = P.D + P.C := by
  rw [variance_eq_sub (P.memLp_F hL hK hb), P.integral_F_eq_zero hL hK hb]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  rw [← P.sSq_eq_D_add_C hL hK hb]
  rfl

theorem integral_F_eq_zero_of_bounded {M : ℝ} (hB : P.BoundedLoss M) (hK : 0 < K) (hb : 0 < b) :
    ∫ ω, P.F ω ∂P.law = 0 := P.integral_F_eq_zero (P.lossMemLp_of_bounded hB 2) hK hb

theorem sSq_eq_D_add_C_of_bounded {M : ℝ} (hB : P.BoundedLoss M) (hK : 0 < K) (hb : 0 < b) :
    P.sSq = P.D + P.C := P.sSq_eq_D_add_C (P.lossMemLp_of_bounded hB 2) hK hb

theorem variance_F_eq_D_add_C_of_bounded {M : ℝ} (hB : P.BoundedLoss M) (hK : 0 < K) (hb : 0 < b) :
    variance P.F P.law = P.D + P.C := P.variance_F_eq_D_add_C (P.lossMemLp_of_bounded hB 2) hK hb

end CVProblem

end CVBasics
