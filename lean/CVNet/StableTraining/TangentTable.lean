import CVNet.AnyLearner.SampledMain
import CVNet.ReadTable.Index
import CVNet.StableTraining.FoldRuns
import CVNet.StableTraining.TameReadings
import CVNet.StableTraining.TangentDeviation
/-! # The deletion table read off the stored training runs

`tangentTable` replaces every refit by one linearised pass through the stored run of the fold: the
gradient of the deleted sample is propagated by the tangent recursion `GDSpec.tan`, with the term of that
sample left out of the linearisation. No model is trained again. When training is stable, its entries
agree with the true deletion differences up to `O(1 / n)`, and the variance estimates built from the two
tables, with all sources or with sampled sources, agree up to `O(1 / √n)`, up to powers of the
amplification and of the reading level. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

section Tables
variable {K b : ℕ} {M N : Pt K b → Pt K b → ℝ} {B₁ B₂ : ℝ}

theorem center_sub_center (M N : Pt K b → Pt K b → ℝ) (p q : Pt K b) :
    center M p q - center N p q = center (fun p q => M p q - N p q) p q := by
  unfold center
  rw [Finset.sum_sub_distrib]
  ring

theorem abs_swap_prod_sub_le (hM : ∀ p q, |M p q| ≤ B₁) (hN : ∀ p q, |N p q| ≤ B₁) (hd : ∀ p q, |M p q - N p q| ≤ B₂)
    (p q : Pt K b) : |M p q * M q p - N p q * N q p| ≤ 2 * (B₁ * B₂) := by
  have e : M p q * M q p - N p q * N q p = (M p q - N p q) * M q p + N p q * (M q p - N q p) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (hd p q) (hM q p) (abs_nonneg _) ((abs_nonneg _).trans (hd p q))
  have h2 := mul_le_mul (hN p q) (hd q p) (abs_nonneg _) ((abs_nonneg _).trans (hN p q))
  linarith

/-- The quadratic form of two tables whose entries are close. -/
theorem abs_Qform_sub_le (hn : 0 < (K : ℝ) * b) (h1 : 0 ≤ B₁) (h2 : 0 ≤ B₂) (hM : ∀ p q, |M p q| ≤ B₁)
    (hN : ∀ p q, |N p q| ≤ B₁) (hd : ∀ p q, |M p q - N p q| ≤ B₂) :
    |Qform M - Qform N| ≤ 2 * ((K : ℝ) * b) * (B₁ * B₂) := by
  unfold Qform
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn, ← Finset.sum_sub_distrib]
  have h : ∀ p : Pt K b, |(∑ q : Pt K b, if p.1 = q.1 then 0 else M p q * M q p)
      - ∑ q : Pt K b, if p.1 = q.1 then 0 else N p q * N q p| ≤ (K : ℝ) * b * (2 * (B₁ * B₂)) := by
    intro p
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q _ => ?_).trans (le_of_eq (sum_const_pt _)))
    split_ifs
    · rw [sub_zero, abs_zero]; positivity
    · exact abs_swap_prod_sub_le hM hN hd p q
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => h p).trans (le_of_eq ?_))
  rw [sum_const_pt]; ring

/-- The same for the reading from sampled sources. -/
theorem abs_sampledForm_sub_le (hn : 0 < (K : ℝ) * b) (_h1 : 0 ≤ B₁) (_h2 : 0 ≤ B₂) (hM : ∀ p q, |M p q| ≤ B₁)
    (hN : ∀ p q, |N p q| ≤ B₁) (hd : ∀ p q, |M p q - N p q| ≤ B₂) {h : ℕ} (hh : 1 ≤ h) {a : Fin K → Finset (Fin b)}
    (ha : ∀ l, (a l).card = h) (e : Pt K b → Bool) :
    |sampledForm false h M a e - sampledForm false h N a e| ≤ 2 * ((K : ℝ) * b) * (B₁ * B₂) := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hcard : ((srcPts a).card : ℝ) = (K : ℝ) * h := by
    rw [tbl_card_srcPts]; simp [ha]
  unfold sampledForm
  simp only [Bool.false_eq_true, ite_false]
  rw [← sub_div, ← mul_sub, abs_div, abs_of_pos hn, abs_mul, abs_of_nonneg (sq_nonneg _), div_le_iff₀ hn]
  have h3 : |(∑ i ∈ srcPts a, ∑ j ∈ srcPts a, M i j * M j i) - ∑ i ∈ srcPts a, ∑ j ∈ srcPts a, N i j * N j i|
      ≤ (K : ℝ) * h * ((K : ℝ) * h * (2 * (B₁ * B₂))) := by
    rw [← Finset.sum_sub_distrib]
    have h4 : ∀ i ∈ srcPts a, |∑ j ∈ srcPts a, M i j * M j i - ∑ j ∈ srcPts a, N i j * N j i|
        ≤ (K : ℝ) * h * (2 * (B₁ * B₂)) := by
      intro i _
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => abs_swap_prod_sub_le hM hN hd i j).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h4).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans (le_of_eq ?_)
  field_simp

/-- The same for the average over rounds. -/
theorem abs_avgReading_sub_le (hn : 0 < (K : ℝ) * b) (h1 : 0 ≤ B₁) (h2 : 0 ≤ B₂) (hM : ∀ p q, |M p q| ≤ B₁)
    (hN : ∀ p q, |N p q| ≤ B₁) (hd : ∀ p q, |M p q - N p q| ≤ B₂) {h R : ℕ} (hh : 1 ≤ h) (hR : 1 ≤ R)
    {ω : Fin R → Round K b} (hω : ∀ ρ l, ((ω ρ).src l).card = h) :
    |CVArray.avgReading false h M ω - CVArray.avgReading false h N ω| ≤ 2 * ((K : ℝ) * b) * (B₁ * B₂) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  unfold CVArray.avgReading
  rw [← sub_div, abs_div, abs_of_pos hR0, div_le_iff₀ hR0, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ρ _ =>
    abs_sampledForm_sub_le hn h1 h2 hM hN hd hh (hω ρ) (ω ρ).sign).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Tables

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

open StableTraining

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- **The deletion table without retraining.** Entry `(i, j)`, for points of different folds: the derivative of the loss at
`i` in the direction in which the parameters of the fold model of `i` move, to first order, when `j` is
deleted. It uses the data and the stored run of that fold only. Compare `CVArray.delTable`, which refits. -/
noncomputable def tangentTable (T : ℕ) (x : Pt K b → Z) (i j : Pt K b) : ℝ :=
  if i.1 = j.1 then 0 else
    fderiv ℝ (S.score (x i)) (S.read (x i) (S.par x i.1 ∅ T)) (S.read (x i) (S.tan 1 x i.1 {j} j T).1)

/-- Variance estimate without retraining, all points as sources. -/
noncomputable def tangentVhat (T : ℕ) (x : Pt K b → Z) : ℝ :=
  (S.toCV T).Dhat x + Qform (center (S.tangentTable T x))

/-- Variance estimate without retraining, `h` sampled sources per fold in each of `R` rounds: one tangent pass per
sampled source and fold model. -/
noncomputable def sampledTangentVhat (T h : ℕ) {R : ℕ} (x : Pt K b → Z) (ω : Fin R → Round K b) : ℝ :=
  (S.toCV T).Dhat x + CVArray.avgReading false h (center (S.tangentTable T x)) ω

/-- True effect of deleting `j` on the parameters of fold `k`, minus the first-order effect. -/
noncomputable def tangentGap (T : ℕ) (x : Pt K b → Z) (k : Fin K) (j : Pt K b) : Θ :=
  S.par x k ∅ T - S.par x k {j} T - (S.tan 1 x k {j} j T).1

/-- Every held-out sample reads the remainder of the first-order effect at a level at most `u`. -/
def TameGap (T : ℕ) (u : ℝ) (x : Pt K b → Z) : Prop :=
  ∀ i j : Pt K b, i.1 ≠ j.1 → ‖S.read (x i) (S.tangentGap T x i.1 j)‖ ≤ u * ‖S.tangentGap T x i.1 j‖

theorem measurable_tangentGap (hd : ∀ z, Differentiable ℝ (S.grad z)) (T : ℕ) (k : Fin K) (j : Pt K b) :
    Measurable fun x : Pt K b → Z => S.tangentGap T x k j :=
  ((S.measurable_par k ∅ T).sub (S.measurable_par k {j} T)).sub
    (S.tang_measurable_tanF hd 1 k {j} (fun x t => S.force x k t j) (fun t => S.tang_measurable_force k t j) T).fst

theorem tangentGap_update (T : ℕ) (x : Pt K b → Z) {i j : Pt K b} (hij : i.1 ≠ j.1) (z : Z) :
    S.tangentGap T (Function.update x i z) i.1 j = S.tangentGap T x i.1 j := by
  have hx : ∀ p : Pt K b, p.1 ≠ i.1 → Function.update x i z p = x p := fun p hp => by
    refine Function.update_of_ne ?_ _ _
    rintro rfl
    exact hp rfl
  have h1 : S.tan 1 (Function.update x i z) i.1 {j} j T = S.tan 1 x i.1 {j} j T :=
    S.tang_tanF_congr 1 i.1 {j} hx (fun t => S.tang_force_congr i.1 hx t j (Ne.symm hij)) T
  unfold tangentGap
  rw [S.par_update x (Or.inl rfl) z T, S.par_update x (Or.inl rfl) z T, h1]

/-- The remainders are read at the level `u` with high probability. -/
theorem prob_not_tameGap_le {P : Measure Z} [IsProbabilityMeasure P] {Cx u : ℝ} {T : ℕ}
    (h : SubGaussianReading S.read P Cx) (hd : ∀ z, Differentiable ℝ (S.grad z)) (hK : 1 ≤ K) (hb : 1 ≤ b) (hu0 : 0 ≤ u)
    (hu : Cx * (((4 : ℕ) : ℝ) + 8) * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ≤ u ^ 2) :
    (sampleLaw K b P).real {x | ¬ S.TameGap T u x} ≤ 1 * Cx / ((K : ℝ) * b) ^ 8 := by
  classical
  obtain ⟨hn1, -⟩ := size_facts (K := K) (b := b) hK hb
  let I : Finset (Pt K b × Pt K b) := univ.filter fun q => q.1.1 ≠ q.2.1
  let a : Pt K b × Pt K b → (Pt K b → Z) → Θ := fun q x => S.tangentGap T x q.1.1 q.2
  have h1 := h.tail_family S.meas_read I (fun q => q.1) a (fun q _ => S.measurable_tangentGap hd T q.1.1 q.2)
    (fun q hq x z => S.tangentGap_update T x (Finset.mem_filter.1 hq).2 z) hu0
  have hsub : {x | ¬ S.TameGap T u x} ⊆ {x | ∃ q ∈ I, u * ‖a q x‖ < ‖S.read (x q.1) (a q x)‖} := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hcon
    exact hx fun i j hij => hcon (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have hn0 : 0 < (K : ℝ) * b := by linarith
  have hnN : (K : ℝ) * b ≤ (K : ℝ) * b * (T + 1) := le_mul_of_one_le_right hn0.le hT1
  have hN1 : 1 ≤ (K : ℝ) * b * (T + 1) := hn1.trans hnN
  have hc : (I.card : ℝ) ≤ 1 * ((K : ℝ) * b * (T + 1)) ^ 4 := by
    have c1 : (I.card : ℝ) ≤ (Fintype.card (Pt K b × Pt K b) : ℝ) := by exact_mod_cast Finset.card_le_univ I
    refine c1.trans ?_
    rw [Fintype.card_prod, Nat.cast_mul, card_pt', one_mul, ← sq]
    exact (pow_le_pow_left₀ hn0.le hnN 2).trans (pow_le_pow_right₀ hN1 (by norm_num))
  refine (measureReal_mono hsub).trans (h1.trans ((card_mul_tail_le h.nonneg zero_le_one hN1 hc hu).trans ?_))
  exact div_le_div_of_nonneg_left (by have := h.nonneg; positivity) (by positivity) (pow_le_pow_left₀ hn0.le hnN 8)

variable {S}

/-- For plain gradient descent the tangent recursion of the library is the first-order effect of a deletion. -/
theorem tan_eq_tanDev {A : ℝ} (hS : S.PlainGD A) (x : Pt K b → Z) (k : Fin K) (j : Pt K b) (t : ℕ) :
    (S.tan 1 x k {j} j t).1 = (foldRuns hS x k).tanDev j t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show S.keep t • (S.tan 1 x k {j} j t).1 - S.lr t • (S.mom t • (S.tan 1 x k {j} j t).2
        + ((1 : ℝ) • S.curv x k {j} t (S.tan 1 x k {j} j t).1 + S.force x k t j))
      - S.ext t • ((1 : ℝ) • S.curv x k {j} t (S.tan 1 x k {j} j t).1 + S.force x k t j) = _
    rw [hS.mom_zero, hS.ext_zero, zero_smul, zero_smul, zero_add, sub_zero, one_smul, ih]
    show _ = S.keep t • (foldRuns hS x k).tanDev j t - (S.lr t * (((K : ℝ) - 1) * b)⁻¹) •
      (∑ s ∈ trainPts k ∅ \ {j}, (ContinuousLinearMap.adjoint (S.read (x s)))
          (fderiv ℝ (fun e => S.wt k t s • S.grad (x s) e) (S.read (x s) (S.par x k ∅ t))
            (S.read (x s) ((foldRuns hS x k).tanDev j t)))
        + (ContinuousLinearMap.adjoint (S.read (x j))) (S.wt k t j • S.grad (x j) (S.read (x j) (S.par x k ∅ t))))
    have h1 : ∀ s : Pt K b, fderiv ℝ (fun e => S.wt k t s • S.grad (x s) e) (S.read (x s) (S.par x k ∅ t))
        = S.wt k t s • fderiv ℝ (S.grad (x s)) (S.read (x s) (S.par x k ∅ t)) := fun s =>
      fderiv_const_smul (((hS.grad_smooth (x s)).differentiable (by norm_num)) _) _
    simp only [h1, _root_.smul_apply, map_smul]
    unfold curv force
    rw [trainPts_eq_sdiff k {j}, ← smul_add, smul_smul]

theorem tangentGap_eq {A : ℝ} (hS : S.PlainGD A) (T : ℕ) (x : Pt K b → Z) (k : Fin K) (j : Pt K b) :
    S.tangentGap T x k j = (foldRuns hS x k).gap j T := by
  unfold tangentGap RunFam.gap RunFam.ξ
  rw [tan_eq_tanDev hS, insert_empty_eq]
  rfl

/-- **The table read off the stored runs is close to the table of true deletion differences**, entry by entry. -/
theorem tangentTable_entries {A : ℝ} (hS : S.PlainGD A) (hK : 2 ≤ K) (hb : 1 ≤ b) {T : ℕ} {ϱ Λ τ : ℝ} {x : Pt K b → Z}
    (hΛ : 1 ≤ Λ) (hτ : 1 ≤ τ) (hsm : 40800 * hbd A ϱ ^ 16 * Λ ^ 6 * τ ^ 2 ≤ √((K : ℝ) * b))
    (hx : ∀ k, S.StableAt T ϱ Λ τ x k) (hg : S.TameGap T τ x) (i j : Pt K b) :
    |(S.toCV T).delTable x i j| ≤ 4 * hbd A ϱ ^ 3 * Λ * τ ^ 3 / √((K : ℝ) * b) ∧
      |S.tangentTable T x i j| ≤ 4 * hbd A ϱ ^ 3 * Λ * τ ^ 3 / √((K : ℝ) * b) ∧
      |(S.toCV T).delTable x i j - S.tangentTable T x i j|
        ≤ 7000 * hbd A ϱ ^ 17 * Λ ^ 7 * τ ^ 5 / √((K : ℝ) * b) ^ 2 := by
  have hH := one_le_hbd A ϱ
  set H := hbd A ϱ with hHd
  set s := √((K : ℝ) * b) with hs
  have hH0 : 0 < H := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hτ0 : 0 < τ := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hsm
  have p1 : 0 ≤ 4 * H ^ 3 * Λ * τ ^ 3 / s := by positivity
  have p2 : 0 ≤ 7000 * H ^ 17 * Λ ^ 7 * τ ^ 5 / s ^ 2 := by positivity
  by_cases hij : i.1 = j.1
  · simp only [CVArray.delTable, tangentTable, hij, ite_true, sub_zero, abs_zero]
    exact ⟨p1, p1, p2⟩
  · obtain ⟨w, C⟩ := foldRuns_ctl hS x i.1 hK hb hΛ hτ hsm (hx i.1)
    have Q := foldRuns_heldOut hS x i.1 hK hb (hx i.1)
    have hi : i ∈ univ.filter fun p : Pt K b => p.1 = i.1 := by simp
    have hj : j ∈ (foldRuns hS x i.1).J := by
      show j ∈ trainPts i.1 ∅
      simp [trainPts, Ne.symm hij]
    have h1 := C.eval_entry Q (D := ∅) (by simp) hi (by rwa [Finset.sdiff_empty])
    have h2 := C.eval_tangent_le Q hi hj (by rw [← tangentGap_eq hS]; exact hg i j hij)
    rw [insert_empty_eq] at h1
    have e1 : (S.toCV T).delTable x i j
        = (foldRuns hS x i.1).eval T (fun p => S.score (x p)) ∅ i - (foldRuns hS x i.1).eval T (fun p => S.score (x p)) {j} i := by
      simp only [CVArray.delTable, hij, ite_false]; rfl
    have e2 : S.tangentTable T x i j = fderiv ℝ (S.score (x i)) ((foldRuns hS x i.1).X i ((foldRuns hS x i.1).θ ∅ T))
        ((foldRuns hS x i.1).X i ((foldRuns hS x i.1).tanDev j T)) := by
      simp only [tangentTable, hij, ite_false, tan_eq_tanDev hS]; rfl
    rw [← e1] at h1
    rw [← e1, ← e2] at h2
    have h3 : 3 * H ^ 3 * Λ * τ / s ≤ 3 * H ^ 3 * Λ * τ ^ 3 / s := by
      refine div_le_div_of_nonneg_right ?_ hs0.le
      have := le_self_pow₀ hτ (show (3 : ℕ) ≠ 0 by norm_num)
      gcongr
    have h4 : 7000 * H ^ 17 * Λ ^ 7 * τ ^ 5 / s ^ 2 ≤ H ^ 3 * Λ * τ ^ 3 / s := by
      have e : 7000 * H ^ 17 * Λ ^ 7 * τ ^ 5 / s ^ 2 = H * Λ * τ ^ 3 / s * (7000 * H ^ 16 * Λ ^ 6 * τ ^ 2 / s) := by
        field_simp
      have h5 : 7000 * H ^ 16 * Λ ^ 6 * τ ^ 2 / s ≤ 1 := by
        rw [div_le_one hs0]
        refine le_trans ?_ hsm
        gcongr
        norm_num
      rw [e]
      refine (mul_le_of_le_one_right (by positivity) h5).trans (div_le_div_of_nonneg_right ?_ hs0.le)
      have := le_self_pow₀ hH (show (3 : ℕ) ≠ 0 by norm_num)
      gcongr
    have h6 : 3 * H ^ 3 * Λ * τ ^ 3 / s + H ^ 3 * Λ * τ ^ 3 / s = 4 * H ^ 3 * Λ * τ ^ 3 / s := by ring
    have h7 : 0 ≤ H ^ 3 * Λ * τ ^ 3 / s := by positivity
    refine ⟨by linarith, ?_, h2⟩
    have h8 : S.tangentTable T x i j = (S.toCV T).delTable x i j - ((S.toCV T).delTable x i j - S.tangentTable T x i j) := by ring
    rw [h8]
    exact (abs_sub _ _).trans (by linarith)

/-- **The two variance estimates are close** on a data set where training is stable, with all sources and with sampled sources. -/
theorem abs_tangentVhat_sub_le {A : ℝ} (hS : S.PlainGD A) (hK : 2 ≤ K) (hb : 2 ≤ b) {T : ℕ} {ϱ Λ τ : ℝ} {x : Pt K b → Z}
    (hΛ : 1 ≤ Λ) (hτ : 1 ≤ τ) (hsm : 40800 * hbd A ϱ ^ 16 * Λ ^ 6 * τ ^ 2 ≤ √((K : ℝ) * b))
    (hx : ∀ k, S.StableAt T ϱ Λ τ x k) (hg : S.TameGap T τ x) :
    |S.tangentVhat T x - (S.toCV T).Vhat x| ≤ 224000 * hbd A ϱ ^ 20 * Λ ^ 8 * τ ^ 8 / √((K : ℝ) * b) ∧
      ∀ (h R : ℕ), 1 ≤ h → 1 ≤ R → ∀ ω : Fin R → Round K b, (∀ ρ l, ((ω ρ).src l).card = h) →
        |S.sampledTangentVhat T h x ω - (S.toCV T).sampledVhat false h x ω|
          ≤ 224000 * hbd A ϱ ^ 20 * Λ ^ 8 * τ ^ 8 / √((K : ℝ) * b) := by
  have key := S.tangentTable_entries hS hK (by omega) hΛ hτ hsm hx hg
  have hH := one_le_hbd A ϱ
  have hn4 := four_le_size hK hb
  set H := hbd A ϱ with hHd
  set n : ℝ := (K : ℝ) * b with hn
  have hn0 : 0 < n := by linarith
  set s := √n with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hn0
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn0.le
  have hH0 : 0 < H := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hτ0 : 0 < τ := by linarith
  set B₁ := 4 * H ^ 3 * Λ * τ ^ 3 / s with hB₁
  set B₂ := 7000 * H ^ 17 * Λ ^ 7 * τ ^ 5 / s ^ 2 with hB₂
  have p1 : 0 ≤ 2 * B₁ := by positivity
  have p2 : 0 ≤ 2 * B₂ := by positivity
  have c1 := abs_center_entry_le hb fun p q => (key p q).2.1
  have c2 := abs_center_entry_le hb fun p q => (key p q).1
  have c3 : ∀ p q, |center (S.tangentTable T x) p q - center ((S.toCV T).delTable x) p q| ≤ 2 * B₂ := by
    intro p q
    rw [center_sub_center]
    exact abs_center_entry_le hb (fun p q => by rw [abs_sub_comm]; exact (key p q).2.2) p q
  have e : 2 * n * (2 * B₁ * (2 * B₂)) = 224000 * H ^ 20 * Λ ^ 8 * τ ^ 8 / s := by
    rw [hB₁, hB₂, ← hs2]; field_simp; ring
  constructor
  · have h1 := abs_Qform_sub_le hn0 p1 p2 c1 c2 c3
    rw [e] at h1
    unfold tangentVhat CVArray.Vhat
    rwa [add_sub_add_left_eq_sub]
  · intro h R hh hR ω hω
    have h1 := abs_avgReading_sub_le hn0 p1 p2 c1 c2 c3 hh hR hω
    rw [e] at h1
    unfold sampledTangentVhat CVArray.sampledVhat
    rwa [add_sub_add_left_eq_sub]

end GDSpec
end
end CVNet
