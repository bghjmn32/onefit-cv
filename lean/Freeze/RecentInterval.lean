import Freeze.RecentCoverage
import Freeze.Perturb
/-! # Coverage of the standard interval when the models depend on few data points: conclusion -/

open MeasureTheory ProbabilityTheory Finset CVNet Freeze.VaryingTerms

namespace Freeze
universe u

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {P : Measure Z} [IsProbabilityMeasure P] {F : Fitted Z K b}
  {S : Finset (Pt K b)} {h : (Pt K b → Z) → Fin K → Z → ℝ} {A₀ c₀ D₁ : ℝ}

/-- Distance between the statistic and the sum of independent terms. -/
noncomputable def centreGap (n A₀ D₁ q : ℝ) : ℝ := (2 * D₁ + 2 * A₀ * q) / √n

/-- Distance between the variance estimate and the mean of the squares. -/
noncomputable def varGap (K n A₀ D₁ q t : ℝ) : ℝ :=
  (16 * A₀ * D₁ + (2 * A₀) ^ 2 * (2 * K + 5 * q)) / n + 4 * K ^ 2 * t ^ 2 / n ^ 2

/-- Coverage given the points of `S`: the fitted models are then almost fixed. -/
theorem Recent.coverage_given (H : Recent P F S h A₀ c₀ D₁) (hK : 2 ≤ K) (hb : 2 ≤ b) (hc : 0 < c₀)
    (hq : (S.card : ℝ) ≤ (K : ℝ) * b / 2) (x : Pt K b → Z) {ε : ℝ}
    (hcov : ∀ z α : ℝ, IsTwoSided z α → |(sampleLaw K b P).real
      {y | |tot (resid P S (h x)) y| ≤ z * √(msq (resid P S (h x)) y)} - (1 - α)| ≤ ε) {z α : ℝ} (hz : IsTwoSided z α) :
    |(sampleLaw K b P).real {y | |F.stat P (mix S x y)| ≤ z * √(F.Dhat (mix S x y))} - (1 - α)|
      ≤ (ε + 16 * (2 * A₀) ^ 4 / c₀ ^ 2 * (1 / ((K : ℝ) * b)) + 0
          + centreGap ((K : ℝ) * b) A₀ D₁ S.card / √(c₀ / 2 / 2))
        + 16 * (2 * A₀) ^ 4 / c₀ ^ 2 * (1 / ((K : ℝ) * b))
        + K * (2 * Real.exp (-Real.log (Real.exp 1 * ((K : ℝ) * b))))
        + 4 / (c₀ / 2) * varGap K ((K : ℝ) * b) A₀ D₁ S.card (foldLevel K b A₀) := by
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hA := H.nonneg
  have hD := H.D_nonneg
  have hr : 0 < √(c₀ / 2 / 2) := Real.sqrt_pos.mpr (by linarith)
  have hsmall := H.prob_small hK hb hc hq x
  have hφ : 0 ≤ centreGap ((K : ℝ) * b) A₀ D₁ S.card := by unfold centreGap; positivity
  have hθ : 0 ≤ varGap K ((K : ℝ) * b) A₀ D₁ S.card (foldLevel K b A₀) := by unfold varGap; positivity
  have h1 : ∀ z α : ℝ, IsTwoSided z α → |(sampleLaw K b P).real
      {y | |F.stat P (mix S x y)| ≤ z * √(msq (resid P S (h x)) y)} - (1 - α)|
        ≤ ε + 16 * (2 * A₀) ^ 4 / c₀ ^ 2 * (1 / ((K : ℝ) * b)) + 0
          + centreGap ((K : ℝ) * b) A₀ D₁ S.card / √(c₀ / 2 / 2) := by
    intro z α hz
    refine coverage_perturb_centre (sampleLaw K b P) (F := fun y => tot (resid P S (h x)) y)
      (F' := fun y => F.stat P (mix S x y)) (v := fun y => msq (resid P S (h x)) y) (c := c₀ / 2)
      (φ := centreGap ((K : ℝ) * b) A₀ D₁ S.card) (div_nonneg hφ hr.le) (le_of_eq (div_mul_cancel₀ _ hr.ne').symm)
      hcov hsmall ?_ hz
    have e : {y | centreGap ((K : ℝ) * b) A₀ D₁ S.card < |F.stat P (mix S x y) - tot (resid P S (h x)) y|} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact H.abs_stat_sub_le hn x y
    rw [e]; simp
  refine coverage_perturb (sampleLaw K b P) (F := fun y => F.stat P (mix S x y))
    (v := fun y => msq (resid P S (h x)) y) (w := fun y => F.Dhat (mix S x y)) (c := c₀ / 2) (by linarith) hθ h1 hsmall ?_ hz
  refine le_trans (measureReal_mono fun y hy => ?_) (H.prob_fold_sum hK hb x)
  by_contra h2
  have h3 : ∀ k : Fin K, |∑ i : Fin b, resid P S (h x) (k, i) (y (k, i))| ≤ foldLevel K b A₀ := by
    intro k
    by_contra h4
    exact h2 ⟨k, not_le.mp h4⟩
  exact absurd (H.abs_Dhat_sub_le hK hb x y h3) (not_le.mpr hy)

/-- The constant of the bound below. -/
noncomputable def recentConst (K C₁ A₀ c₀ D₁ : ℝ) : ℝ :=
  1 + C₁ + 2 * (16 * (2 * A₀) ^ 4 / c₀ ^ 2) + (2 * D₁ + 2 * A₀) / √(c₀ / 2 / 2) + 2 * K
    + 4 / (c₀ / 2) * (16 * A₀ * D₁ + (2 * A₀) ^ 2 * (2 * K + 5) + 8 * K ^ 2 * (2 * A₀ + 1) ^ 2)

/-- Arithmetic: adding up the errors. -/
theorem recent_errors_le {K n A₀ c₀ D₁ q L C₁ ε e t : ℝ} (hK : 0 ≤ K) (hn : 4 ≤ n) (hA : 0 ≤ A₀) (hc : 0 < c₀)
    (hD : 0 ≤ D₁) (hq : 0 ≤ q) (hL : 1 ≤ L) (hC : 0 ≤ C₁) (hε : ε ≤ C₁ * (L / √n)) (he : e ≤ 1 / n)
    (ht : t ^ 2 = (2 * A₀ + 1) ^ 2 * (2 * L) * n) :
    (ε + 16 * (2 * A₀) ^ 4 / c₀ ^ 2 * (1 / n) + 0 + centreGap n A₀ D₁ q / √(c₀ / 2 / 2))
        + 16 * (2 * A₀) ^ 4 / c₀ ^ 2 * (1 / n) + K * (2 * e) + 4 / (c₀ / 2) * varGap K n A₀ D₁ q t
      ≤ recentConst K C₁ A₀ c₀ D₁ * ((1 + q + L) / √n) := by
  have hn0 : 0 < n := by linarith
  have hs := Real.sqrt_pos.mpr hn0
  have hs1 : 1 ≤ √n := Real.one_le_sqrt.mpr (by linarith)
  have hss : √n * √n = n := Real.mul_self_sqrt hn0.le
  have hr : 0 < √(c₀ / 2 / 2) := Real.sqrt_pos.mpr (by linarith)
  have hsn : √n ≤ n := by nlinarith
  set r := (1 + q + L) / √n with hr'
  have hr0 : 0 ≤ r := by positivity
  have r1 : ∀ u : ℝ, 0 ≤ u → u ≤ 1 + q + L → u / n ≤ r := fun u hu hu2 =>
    (div_le_div_of_nonneg_left hu hs hsn).trans (div_le_div_of_nonneg_right hu2 hs.le)
  have a1 : 1 / n ≤ r := r1 1 zero_le_one (by linarith)
  have a2 : L / √n ≤ r := div_le_div_of_nonneg_right (by linarith) hs.le
  have b1 : ε ≤ C₁ * r := hε.trans (mul_le_mul_of_nonneg_left a2 hC)
  have b2 : 16 * (2 * A₀) ^ 4 / c₀ ^ 2 * (1 / n) ≤ 16 * (2 * A₀) ^ 4 / c₀ ^ 2 * r :=
    mul_le_mul_of_nonneg_left a1 (by positivity)
  have b3 : centreGap n A₀ D₁ q / √(c₀ / 2 / 2) ≤ (2 * D₁ + 2 * A₀) / √(c₀ / 2 / 2) * r := by
    have h1 : centreGap n A₀ D₁ q ≤ (2 * D₁ + 2 * A₀) * r := by
      rw [hr', centreGap, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hs.le
      nlinarith [mul_nonneg hD hq, mul_nonneg hD (by linarith : 0 ≤ L), mul_nonneg hA (by linarith : 0 ≤ L)]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h1 hr.le
  have b4 : K * (2 * e) ≤ 2 * K * r := by
    nlinarith [mul_le_mul_of_nonneg_left (he.trans a1) hK]
  have b5 : varGap K n A₀ D₁ q t ≤ (16 * A₀ * D₁ + (2 * A₀) ^ 2 * (2 * K + 5) + 8 * K ^ 2 * (2 * A₀ + 1) ^ 2) * r := by
    have h1 : (16 * A₀ * D₁ + (2 * A₀) ^ 2 * (2 * K + 5 * q)) / n ≤ (16 * A₀ * D₁ + (2 * A₀) ^ 2 * (2 * K + 5)) * r := by
      have h2 : 16 * A₀ * D₁ + (2 * A₀) ^ 2 * (2 * K + 5 * q)
          ≤ (16 * A₀ * D₁ + (2 * A₀) ^ 2 * (2 * K + 5)) * (1 + q) := by
        nlinarith [mul_nonneg (mul_nonneg hA hD) hq, mul_nonneg (mul_nonneg (sq_nonneg (2 * A₀)) hK) hq,
          sq_nonneg (2 * A₀)]
      calc (16 * A₀ * D₁ + (2 * A₀) ^ 2 * (2 * K + 5 * q)) / n
          ≤ (16 * A₀ * D₁ + (2 * A₀) ^ 2 * (2 * K + 5)) * (1 + q) / n := div_le_div_of_nonneg_right h2 hn0.le
        _ = (16 * A₀ * D₁ + (2 * A₀) ^ 2 * (2 * K + 5)) * ((1 + q) / n) := by rw [mul_div_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (r1 (1 + q) (by linarith) (by linarith)) (by positivity)
    have h3 : 4 * K ^ 2 * t ^ 2 / n ^ 2 ≤ 8 * K ^ 2 * (2 * A₀ + 1) ^ 2 * r := by
      have h4 : 4 * K ^ 2 * t ^ 2 / n ^ 2 = 8 * K ^ 2 * (2 * A₀ + 1) ^ 2 * (L / n) := by
        rw [ht]; field_simp; ring
      rw [h4]
      exact mul_le_mul_of_nonneg_left (r1 L (by linarith) (by linarith)) (by positivity)
    rw [varGap, add_mul]
    exact add_le_add h1 h3
  have b6 : 4 / (c₀ / 2) * varGap K n A₀ D₁ q t
      ≤ 4 / (c₀ / 2) * ((16 * A₀ * D₁ + (2 * A₀) ^ 2 * (2 * K + 5) + 8 * K ^ 2 * (2 * A₀ + 1) ^ 2) * r) :=
    mul_le_mul_of_nonneg_left b5 (by positivity)
  rw [recentConst]
  linarith [mul_assoc (4 / (c₀ / 2)) (16 * A₀ * D₁ + (2 * A₀) ^ 2 * (2 * K + 5) + 8 * K ^ 2 * (2 * A₀ + 1) ^ 2) r]

/-- Coverage of the standard interval when, up to `D₁ / n`, the fitted models depend only on the points of `S`:
the error is at most a constant times `(1 + |S| + log (e n)) / √n`. -/
theorem recent_coverage (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ D₁ : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (b : ℕ), 2 ≤ b → ∀ (P : Measure Z) [IsProbabilityMeasure P] (F : Fitted Z K b)
      (S : Finset (Pt K b)) (h : (Pt K b → Z) → Fin K → Z → ℝ), Recent P F S h A₀ c₀ D₁ →
      ∀ z α : ℝ, IsTwoSided z α → |(sampleLaw K b P).real {x | |F.stat P x| ≤ z * √(F.Dhat x)} - (1 - α)|
        ≤ C * ((1 + S.card + Real.log (Real.exp 1 * ((K : ℝ) * b))) / √((K : ℝ) * b)) := by
  obtain ⟨C₁, hC₁, hV⟩ := varying_coverage.{0, u} (2 * A₀) (c₀ / 2) (by linarith)
  refine ⟨|recentConst K C₁ A₀ c₀ D₁|, abs_nonneg _, ?_⟩
  intro Z _ b hb P _ F S h H z α hz
  have hn4 := four_le_size hK hb
  have hn : 0 < (K : ℝ) * b := by linarith
  have hs := Real.sqrt_pos.mpr hn
  have hA := H.nonneg
  have hD := H.D_nonneg
  have : Nonempty (Pt K b) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨hL1, hL2, hL3⟩ := log_size_nonneg hK hb
  have hr : 0 < √(c₀ / 2 / 2) := Real.sqrt_pos.mpr (by linarith)
  have hC2 : 1 ≤ recentConst K C₁ A₀ c₀ D₁ := by
    have h1 : 0 ≤ C₁ + 2 * (16 * (2 * A₀) ^ 4 / c₀ ^ 2) + (2 * D₁ + 2 * A₀) / √(c₀ / 2 / 2) + 2 * (K : ℝ)
      + 4 / (c₀ / 2) * (16 * A₀ * D₁ + (2 * A₀) ^ 2 * (2 * K + 5) + 8 * (K : ℝ) ^ 2 * (2 * A₀ + 1) ^ 2) := by positivity
    unfold recentConst; linarith
  rw [show |recentConst (K : ℝ) C₁ A₀ c₀ D₁| = recentConst K C₁ A₀ c₀ D₁ from abs_of_pos (by linarith)]
  rcases le_or_gt (S.card : ℝ) ((K : ℝ) * b / 2) with hq | hq
  · have bD : BM fun x => F.Dhat x := by
      have bF : ∀ k, BM fun q : (Pt K b → Z) × Z => F.f q.1 k q.2 := fun k => ⟨F.meas k, A₀, fun q => H.bddF q.1 k q.2⟩
      have b0 : ∀ p : Pt K b, BM fun x : Pt K b → Z => F.f x p.1 (x p) := fun p =>
        (bF p.1).comp (measurable_id.prodMk (measurable_pi_apply p))
      unfold Fitted.Dhat
      exact (BM.sum _ fun k _ => (BM.sum _ fun i _ => ((b0 (k, i)).sub
        ((BM.sum _ fun u _ => b0 (k, u)).div_const _)).pow 2).div_const _).div_const _
    have hE : MeasurableSet {x : Pt K b → Z | |F.stat P x| ≤ z * √(F.Dhat x)} :=
      measurableSet_le (F.bm_stat P H.bddF).1.abs (bD.1.sqrt.const_mul z)
    refine abs_prob_sub_le_of_mix P S hE fun x => ?_
    have h1 := H.coverage_given hK hb hc hq x (ε := C₁ * (√(1 + Real.log ((K : ℝ) * b)) / √((K : ℝ) * b))) (fun z α hz => by
      have h2 := hV (Pt K b) Z P (resid P S (h x)) (fun p => (H.resid_facts x p).1) (fun p => (H.resid_facts x p).2.1)
        (fun p => (H.resid_facts x p).2.2) (H.var_ge hn hc hq x) z α hz
      rw [card_pt] at h2
      exact h2) hz
    refine h1.trans (recent_errors_le (Nat.cast_nonneg K) hn4 hA hc hD (Nat.cast_nonneg _) hL1 hC₁ ?_ hL3 ?_)
    · rw [← hL2]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hs.le) hC₁
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    · unfold foldLevel
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hn.le]
  · have p1 : 0 ≤ 1 - α ∧ 1 - α ≤ 1 := by rw [← hz.2]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
    have p2 : 0 ≤ (sampleLaw K b P).real {x | |F.stat P x| ≤ z * √(F.Dhat x)} := measureReal_nonneg
    have p3 : (sampleLaw K b P).real {x | |F.stat P x| ≤ z * √(F.Dhat x)} ≤ 1 := measureReal_le_one
    have h1 : |(sampleLaw K b P).real {x | |F.stat P x| ≤ z * √(F.Dhat x)} - (1 - α)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [p1.2], by linarith [p1.1]⟩
    have h2 : 1 ≤ (1 + S.card + Real.log (Real.exp 1 * ((K : ℝ) * b))) / √((K : ℝ) * b) := by
      rw [le_div_iff₀ hs, one_mul]
      have h3 : √((K : ℝ) * b) ≤ (K : ℝ) * b / 2 := by
        have h4 : 2 ≤ √((K : ℝ) * b) := Real.le_sqrt_of_sq_le (by linarith)
        nlinarith [Real.mul_self_sqrt hn.le]
      linarith
    exact h1.trans (h2.trans (le_mul_of_one_le_left (by linarith) hC2))

end

end Freeze
