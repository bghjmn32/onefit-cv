import NoSignal.SelLim
import NoSignal.Final

/-! The rule in the original variables: features `X a j`, labels `y j`. -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory Filter Topology

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {fold : ι → κ}

/-- score of point `i`: feature `a` has weight `T (fold i) (y · X a)` -/
noncomputable def selScore {p : ℕ} (fold : ι → κ) (T : κ → (ι → ℝ) → ℝ) (X : Fin p → ι → ℝ)
    (y : ι → ℝ) (i : ι) : ℝ := ∑ a, X a i * T (fold i) (fun j => y j * X a j)

/-- error rate, a zero score counted as half an error -/
noncomputable def selErr {p : ℕ} (fold : ι → κ) (T : κ → (ι → ℝ) → ℝ) (X : Fin p → ι → ℝ)
    (y : ι → ℝ) : ℝ :=
  (∑ i, (1 / 2 - 1 / 2 * (y i * sgn (selScore fold T X y i)))) / Fintype.card ι

/-- weights divided by their root mean square -/
noncomputable def normT (ν : Measure ℝ) (T : κ → (ι → ℝ) → ℝ) (l : κ) (w : ι → ℝ) : ℝ :=
  T l w / √(∫ w, T l w ^ 2 ∂colLaw ι ν)

/-- the assumptions on an unnormalized rule: `T l` is a square integrable, not almost surely zero,
symmetric function of the coordinates outside fold `l` -/
structure RawRule (fold : ι → κ) (ν : Measure ℝ) (T : κ → (ι → ℝ) → ℝ) : Prop where
  meas : ∀ l, Measurable (T l)
  sq : ∀ l, Integrable (fun w => T l w ^ 2) (colLaw ι ν)
  pos : ∀ l, 0 < ∫ w, T l w ^ 2 ∂colLaw ι ν
  train : ∀ l w w', (∀ j, fold j ≠ l → w j = w' j) → T l w = T l w'
  symm : ∀ l w x y, fold x ≠ l → fold y ≠ l → T l (w ∘ Equiv.swap x y) = T l w

omit [IsProbabilityMeasure ν] in
lemma RawRule.selRule {T : κ → (ι → ℝ) → ℝ} (h : RawRule fold ν T) : SelRule fold ν (normT ν T) := by
  refine ⟨fun l => (h.meas l).div_const _, fun l => ?_, fun l => ?_, fun l w i x hi => ?_,
    fun l w x y hxy => ?_⟩
  · unfold normT
    simp_rw [div_pow]
    exact (h.sq l).div_const _
  · unfold normT
    simp_rw [div_pow]
    rw [integral_div, Real.sq_sqrt (h.pos l).le, div_self (h.pos l).ne']
  · unfold normT
    rw [h.train l (Function.update w i x) w]
    intro j hj
    rw [Function.update_of_ne]
    rintro rfl; exact hj hi
  · unfold normT
    congr 1
    by_cases hx : fold x = l
    · have hy := hxy.1 hx
      refine h.train l _ _ fun j hj => ?_
      have h1 : j ≠ x := by rintro rfl; exact hj hx
      have h2 : j ≠ y := by rintro rfl; exact hj hy
      simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · exact h.symm l w x y hx fun hy => hx (hxy.2 hy)

lemma sgn_pos_mul {c : ℝ} (hc : 0 < c) (z : ℝ) : sgn (c * z) = sgn z := by
  unfold sgn; rw [sign_mul, sign_pos hc, one_mul]

lemma sgn_sign_mul {u : ℝ} (hu : u = 1 ∨ u = -1) (z : ℝ) : u * sgn z = sgn (u * z) := by
  rcases hu with rfl | rfl
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, sgn_neg]

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] [IsProbabilityMeasure ν] in
/-- the error rate in terms of the signed scores -/
lemma selErr_eq [Nonempty ι] {T : κ → (ι → ℝ) → ℝ} (hpos : ∀ l, 0 < ∫ w, T l w ^ 2 ∂colLaw ι ν)
    {p : ℕ} (hp : 1 ≤ p) (X : Fin p → ι → ℝ) {y : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) :
    selErr fold T X y - 1 / 2 = -(1 / (2 * Fintype.card ι)) *
      ∑ i, sgn (zs fold (normT ν T) (fun a j => y j * X a j) i) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp0 : (0:ℝ) < √(p:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp)
  have h1 : ∀ i, y i * sgn (selScore fold T X y i) =
      sgn (zs fold (normT ν T) (fun a j => y j * X a j) i) := by
    intro i
    rw [sgn_sign_mul (hy i)]
    have hc : 0 < √(∫ w, T (fold i) w ^ 2 ∂colLaw ι ν) := Real.sqrt_pos.2 (hpos _)
    have e : y i * selScore fold T X y i = (√(∫ w, T (fold i) w ^ 2 ∂colLaw ι ν) * √(p:ℝ)) *
        zs fold (normT ν T) (fun a j => y j * X a j) i := by
      unfold selScore zs Ac normT
      rw [mul_sum, mul_assoc, mul_div_cancel₀ _ hp0.ne', mul_sum]
      refine sum_congr rfl fun a _ => ?_
      field_simp
    rw [e, sgn_pos_mul (mul_pos hc hp0)]
  unfold selErr
  simp_rw [h1]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → Ω → ℝ}

/-- multiplying the features by the labels does not change their law -/
lemma int_signed (hν : SymLaw ν) (hy : FairSigns P y) {p : ℕ} {G : (Fin p → ι → ℝ) → ℝ}
    (hG : Measurable G) {c : ℝ} (hc : ∀ W, |G W| ≤ c) :
    ∫ q : (Fin p → ι → ℝ) × Ω, G (fun a j => y j q.2 * q.1 a j) ∂((matLaw ι ν p).prod P) =
      ∫ W, G W ∂matLaw ι ν p := by
  have hm : Measurable fun q : (Fin p → ι → ℝ) × Ω => G (fun a j => y j q.2 * q.1 a j) := by
    refine hG.comp (measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun j => ?_)
    exact ((hy.meas j).comp measurable_snd).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply a).comp measurable_fst))
  have hi : Integrable (fun q : (Fin p → ι → ℝ) × Ω => G (fun a j => y j q.2 * q.1 a j))
      ((matLaw ι ν p).prod P) := Integrable.of_bound hm.aestronglyMeasurable c
        (ae_of_all _ fun q => hc _)
  rw [integral_prod_symm _ hi]
  have h1 : ∀ᵐ ω ∂P, ∫ X : Fin p → ι → ℝ, G (fun a j => y j ω * X a j) ∂matLaw ι ν p =
      ∫ W, G W ∂matLaw ι ν p := by
    filter_upwards [ae_eq_sg hy] with ω hω
    have hmp : MeasurePreserving (fun X : Fin p → ι → ℝ => fun a => sflip (pat y ω) (X a))
        (matLaw ι ν p) (matLaw ι ν p) :=
      measurePreserving_pi (fun _ => colLaw ι ν) (fun _ => colLaw ι ν)
        (f := fun _ => sflip (pat y ω)) fun _ => mp_sflip hν _
    rw [← PolyPrice.mp_int hmp hG.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    show G (fun a j => y j ω * X a j) = G (fun a => sflip (pat y ω) (X a))
    congr 1; funext a j
    unfold sflip; rw [hω j]
  rw [integral_congr_ae h1]
  simp

/-- `4 n Var` of the error rate, over features and labels -/
theorem variance_selErr [Nonempty ι] (hν : SymLaw ν) (hy : FairSigns P y) {T : κ → (ι → ℝ) → ℝ}
    (hT : RawRule fold ν T) {p : ℕ} (hp : 1 ≤ p) :
    ∫ q : (Fin p → ι → ℝ) × Ω, selErr fold T q.1 (fun i => y i q.2) ∂((matLaw ι ν p).prod P) = 1 / 2 ∧
    4 * Fintype.card ι * variance (fun q : (Fin p → ι → ℝ) × Ω => selErr fold T q.1 (fun i => y i q.2))
      ((matLaw ι ν p).prod P) = v4 fold (normT ν T) ν p := by
  have hT' := hT.selRule
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  set G : (Fin p → ι → ℝ) → ℝ := fun W => ∑ i, sgn (zs fold (normT ν T) W i) with hG
  have hGm : Measurable G :=
    Finset.measurable_sum _ fun i _ => measurable_sgn.comp (measurable_zs hT' i)
  have hGb : ∀ W, |G W| ≤ n := fun W => by
    calc _ ≤ ∑ i, |sgn (zs fold (normT ν T) W i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, (1:ℝ) := sum_le_sum fun i _ => abs_sgn_le_one _
      _ = n := by simp [hndef]
  have hn0 : 0 ≤ n := (abs_nonneg _).trans (hGb 0)
  have hG0 : ∫ W, G W ∂matLaw ι ν p = 0 := by
    have hi : ∀ i, Integrable (fun W : Fin p → ι → ℝ => sgn (zs fold (normT ν T) W i))
        (matLaw ι ν p) := fun i => Integrable.of_bound
      (measurable_sgn.comp (measurable_zs hT' i)).aestronglyMeasurable 1
      (ae_of_all _ fun W => abs_sgn_le_one _)
    simp only [hG]
    rw [integral_finsetSum _ fun i _ => hi i]
    refine sum_eq_zero fun i _ => ?_
    have hm : Measurable fun W : Fin p → ι → ℝ => sgn (zs fold (normT ν T) W i) :=
      measurable_sgn.comp (measurable_zs hT' i)
    have h := PolyPrice.mp_int (mp_flipAt hν p i) hm.aestronglyMeasurable
    simp_rw [zs_flip_self hT', sgn_neg] at h
    rw [integral_neg] at h
    linarith
  set μ := (matLaw ι ν p).prod P with hμ
  set R : (Fin p → ι → ℝ) × Ω → ℝ := fun q => selErr fold T q.1 (fun i => y i q.2) with hR
  set Y : (Fin p → ι → ℝ) × Ω → (Fin p → ι → ℝ) := fun q a j => y j q.2 * q.1 a j with hY
  have hYm : Measurable Y := measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun j =>
    ((hy.meas j).comp measurable_snd).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply a).comp measurable_fst))
  have hae : ∀ᵐ q ∂μ, R q = 1 / 2 + -(1 / (2 * n)) * G (Y q) := by
    have h1 : ∀ᵐ q ∂μ, ∀ i, y i q.2 = 1 ∨ y i q.2 = -1 :=
      Measure.quasiMeasurePreserving_snd.ae (fair_ae hy)
    filter_upwards [h1] with q hq
    have := selErr_eq (fold := fold) (ν := ν) hT.pos hp q.1 hq
    simp only [hR, hG, hY]
    linarith
  have hGYi : Integrable (fun q => G (Y q)) μ :=
    Integrable.of_bound (hGm.comp hYm).aestronglyMeasurable n (ae_of_all _ fun q => hGb _)
  have hmean : ∫ q, R q ∂μ = 1 / 2 := by
    rw [integral_congr_ae hae, integral_add (integrable_const _) (hGYi.const_mul _),
      integral_const_mul, int_signed hν hy hGm hGb, hG0]
    simp
  refine ⟨hmean, ?_⟩
  have hRm : AEMeasurable R μ :=
    ⟨fun q => 1 / 2 + -(1 / (2 * n)) * G (Y q),
      measurable_const.add ((hGm.comp hYm).const_mul _), hae⟩
  rw [variance_eq_integral hRm, hmean]
  have h2 : ∫ q, (R q - 1 / 2) ^ 2 ∂μ = (1 / (2 * n)) ^ 2 * ∫ W, G W ^ 2 ∂matLaw ι ν p := by
    have h3 := int_signed (p := p) hν hy (hGm.pow_const 2) (c := n ^ 2) fun W => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hGb W) 2
    rw [← h3, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with q hq
    rw [hq]
    show (1 / 2 + -(1 / (2 * n)) * G (Y q) - 1 / 2) ^ 2 = (1 / (2 * n)) ^ 2 * G (Y q) ^ 2
    ring
  rw [h2]
  unfold v4
  rw [← hndef]
  field_simp
  ring

end NoSignal
