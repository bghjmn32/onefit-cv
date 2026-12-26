import CVNet.Nondeg.Hajek
/-! # Label noise and a lower bound for the true variance -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

/-- Numerical value of a label (the same definition as `lab` in `CVNet.NetDef`, repeated so that
this file does not depend on the network). -/
def lab01 (y : Bool) : ℝ := if y then 1 else 0

theorem nd_lab01_sq (y : Bool) : lab01 y ^ 2 = lab01 y := by cases y <;> simp [lab01]
theorem nd_abs_lab01_le (y : Bool) : |lab01 y| ≤ 1 := by cases y <;> simp [lab01]
theorem nd_measurable_lab01 : Measurable lab01 := measurable_of_countable _

/-- `π` is a version of the conditional probability of the label 1 given the features. -/
structure LabelProb {X : Type*} [MeasurableSpace X] (π : X → ℝ) (P : Measure (X × Bool)) : Prop where
  meas : Measurable π
  nonneg : ∀ x, 0 ≤ π x
  le_one : ∀ x, π x ≤ 1
  cond : ∀ h : X → ℝ, BM h → ∫ z, h z.1 * lab01 z.2 ∂P = ∫ z, h z.1 * π z.1 ∂P

section
variable {X : Type*} [MeasurableSpace X] {P : Measure (X × Bool)} [IsProbabilityMeasure P]

theorem exists_labelProb (P : Measure (X × Bool)) [IsProbabilityMeasure P] : ∃ π : X → ℝ, LabelProb π P := by
  refine ⟨fun x => (P.condKernel x).real {true}, ?_, fun _ => measureReal_nonneg, fun _ => measureReal_le_one, ?_⟩
  · exact (Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal
  · intro h hh
    have hπm : Measurable fun x => (P.condKernel x).real {true} :=
      (Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal
    have b1 : BM fun z : X × Bool => h z.1 * lab01 z.2 :=
      (hh.comp measurable_fst).mul ⟨nd_measurable_lab01.comp measurable_snd, 1, fun z => nd_abs_lab01_le z.2⟩
    have b2 : BM fun z : X × Bool => h z.1 * (P.condKernel z.1).real {true} :=
      (hh.comp measurable_fst).mul ⟨hπm.comp measurable_fst, 1, fun z => by
        rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one⟩
    rw [← Measure.integral_condKernel b1.integrable, ← Measure.integral_condKernel b2.integrable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show ∫ y, h x * lab01 y ∂P.condKernel x = ∫ _y, h x * (P.condKernel x).real {true} ∂P.condKernel x
    rw [integral_const_mul, integral_const]
    have : (fun y : Bool => lab01 y) = Set.indicator {true} (fun _ => (1 : ℝ)) := by
      funext y; cases y <;> simp [lab01]
    rw [this, integral_indicator (measurableSet_singleton true), setIntegral_const, probReal_univ,
      smul_eq_mul, mul_one, one_smul]

theorem LabelProb.var_ge {π : X → ℝ} (h : LabelProb π P) {G : X × Bool → ℝ} (hG : BM G) (m : ℝ) :
    ∫ z, π z.1 * (1 - π z.1) * (G (z.1, true) - G (z.1, false)) ^ 2 ∂P ≤ ∫ z, (G z - m) ^ 2 ∂P := by
  have hπ : BM π := ⟨h.meas, 1, fun x => abs_le.mpr ⟨by linarith [h.nonneg x], h.le_one x⟩⟩
  have ht : BM fun x : X => G (x, true) := hG.comp (measurable_id.prodMk measurable_const)
  have hf : BM fun x : X => G (x, false) := hG.comp (measurable_id.prodMk measurable_const)
  set a : X → ℝ := fun x => G (x, true) - G (x, false) with ha
  have bA : BM a := ht.sub hf
  set r : X → ℝ := fun x => G (x, false) - m + a x * π x with hr
  have br : BM r := (hf.sub (BM.const m)).add (bA.mul hπ)
  have hy : BM fun z : X × Bool => lab01 z.2 := ⟨nd_measurable_lab01.comp measurable_snd, 1, fun z => nd_abs_lab01_le z.2⟩
  have hexp : ∀ z : X × Bool, (G z - m) ^ 2
      = r z.1 ^ 2 + ((2 * r z.1 * a z.1 + a z.1 ^ 2 * (1 - 2 * π z.1)) * lab01 z.2
          - (2 * r z.1 * a z.1 + a z.1 ^ 2 * (1 - 2 * π z.1)) * π z.1) + π z.1 * (1 - π z.1) * a z.1 ^ 2 := by
    rintro ⟨x, y⟩
    cases y
    · simp only [hr, ha, lab01, Bool.false_eq_true, ite_false]; ring
    · simp only [hr, ha, lab01, ite_true]; ring
  have bw : BM fun x => 2 * r x * a x + a x ^ 2 * (1 - 2 * π x) :=
    ((br.const_mul 2).mul bA).add ((bA.pow 2).mul ((BM.const 1).sub (hπ.const_mul 2)))
  have c1 : BM fun z : X × Bool => r z.1 ^ 2 := (br.comp measurable_fst).pow 2
  have c2 : BM fun z : X × Bool => (2 * r z.1 * a z.1 + a z.1 ^ 2 * (1 - 2 * π z.1)) * lab01 z.2 :=
    (bw.comp measurable_fst).mul hy
  have c3 : BM fun z : X × Bool => (2 * r z.1 * a z.1 + a z.1 ^ 2 * (1 - 2 * π z.1)) * π z.1 :=
    (bw.comp measurable_fst).mul (hπ.comp measurable_fst)
  have c4 : BM fun z : X × Bool => π z.1 * (1 - π z.1) * a z.1 ^ 2 :=
    ((hπ.comp measurable_fst).mul ((BM.const 1).sub (hπ.comp measurable_fst))).mul ((bA.comp measurable_fst).pow 2)
  have hz : ∫ z, ((2 * r z.1 * a z.1 + a z.1 ^ 2 * (1 - 2 * π z.1)) * lab01 z.2
          - (2 * r z.1 * a z.1 + a z.1 ^ 2 * (1 - 2 * π z.1)) * π z.1) ∂P = 0 := by
    rw [integral_sub c2.integrable c3.integrable, h.cond _ bw, sub_self]
  simp only [hexp]
  rw [integral_add (c1.add (c2.sub c3)).integrable c4.integrable,
    integral_add c1.integrable (c2.sub c3).integrable, hz, add_zero]
  have : 0 ≤ ∫ z, r z.1 ^ 2 ∂P := integral_nonneg fun z => sq_nonneg _
  linarith

namespace CVArray
variable {K b : ℕ} (A : CVArray (X × Bool) K b)

/-- Difference of the mean losses under the two labels. -/
noncomputable def labGap (P : Measure (X × Bool)) (k : Fin K) (ξ : X) : ℝ :=
  A.meanLoss P k (ξ, true) - A.meanLoss P k (ξ, false)

theorem s2_ge_label {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hK : K ≠ 0) (hb : b ≠ 0)
    {π : X → ℝ} (h : LabelProb π P) :
    (∑ k, ∫ z, π z.1 * (1 - π z.1) * A.labGap P k z.1 ^ 2 ∂P) / K ≤ A.s2 P := by
  refine le_trans ?_ (A.s2_ge_varMean P hM hK hb)
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg K)
  exact h.var_ge (A.nd_bm_meanLoss P hM k) _

theorem nd_integral_Rhat {Z : Type*} [MeasurableSpace Z] (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P]
    {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hb : b ≠ 0) :
    ∫ x, A.Rhat x ∂sampleLaw K b P = (∑ k, ∫ ζ, A.meanLoss P k ζ ∂P) / K := by
  have hbr : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have h1 : ∀ p : Pt K b, ∫ x, A.loss x p ∅ ∂sampleLaw K b P = ∫ ζ, A.meanLoss P p.1 ζ ∂P := by
    intro p
    have h2 := A.integral_J_mul P hM p ∅ (g := fun _ => 1) measurable_const (G := 1) (fun _ => by simp)
      (fun _ _ => rfl)
    simp only [mul_one] at h2
    have h3 : ∫ x, A.J P x p ∅ ∂sampleLaw K b P
        = ∫ x, A.loss x p ∅ ∂sampleLaw K b P - ∫ x, A.risk P x p.1 ∅ ∂sampleLaw K b P := by
      unfold CVArray.J
      exact integral_sub (A.bm_loss hM p ∅).integrable (A.bm_risk P hM p.1 ∅).integrable
    have h4 : ∫ x, A.risk P x p.1 ∅ ∂sampleLaw K b P = ∫ ζ, A.meanLoss P p.1 ζ ∂P := by
      have hBM : BM fun q : (Pt K b → Z) × Z => A.φ q.1 p.1 ∅ q.2 := ⟨A.meas p.1 ∅, M, fun q => hM q.1 p.1 ∅ q.2⟩
      exact integral_integral_swap (f := fun x ζ => A.φ x p.1 ∅ ζ) hBM.integrable
    linarith
  unfold CVArray.Rhat
  rw [integral_div, integral_finsetSum _ fun p _ => (A.bm_loss hM p ∅).integrable]
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_comm (K : ℝ) b, mul_div_mul_left _ _ hbr]

end CVArray
end
end CVNet
