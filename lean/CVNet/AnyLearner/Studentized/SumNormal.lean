import CVNet.AnyLearner.Studentized.Pointwise
/-! # Normal approximation of the sum, with rate -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet.AnyLearner

section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- The Kolmogorov distance to the standard normal law, as a least upper bound. -/
theorem exists_kolm (W : X → ℝ) : ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧
    (∀ u : ℝ, |μ.real {x | W x ≤ u} - (gaussianReal 0 1).real (Set.Iic u)| ≤ d) ∧
    ∀ D : ℝ, (∀ u : ℝ, |μ.real {x | W x ≤ u} - (gaussianReal 0 1).real (Set.Iic u)| ≤ D) → d ≤ D := by
  have h1 : ∀ u : ℝ, |μ.real {x | W x ≤ u} - (gaussianReal 0 1).real (Set.Iic u)| ≤ 1 := fun u => by
    have a1 : 0 ≤ μ.real {x | W x ≤ u} := measureReal_nonneg
    have a2 : μ.real {x | W x ≤ u} ≤ 1 := measureReal_le_one
    have a3 : 0 ≤ (gaussianReal 0 1).real (Set.Iic u) := measureReal_nonneg
    have a4 : (gaussianReal 0 1).real (Set.Iic u) ≤ 1 := measureReal_le_one
    rw [abs_le]; constructor <;> linarith
  have hb : BddAbove (Set.range fun u : ℝ => |μ.real {x | W x ≤ u} - (gaussianReal 0 1).real (Set.Iic u)|) :=
    ⟨1, by rintro _ ⟨u, rfl⟩; exact h1 u⟩
  refine ⟨⨆ u : ℝ, |μ.real {x | W x ≤ u} - (gaussianReal 0 1).real (Set.Iic u)|, ?_, ciSup_le h1, fun u => le_ciSup hb u, fun D hD => ciSup_le hD⟩
  exact (abs_nonneg _).trans (le_ciSup hb 0)

/-- `E |f| ≤ r` if `E f² ≤ r²`. -/
theorem integral_abs_le_of_sq {f : X → ℝ} (hf : BM f) {r : ℝ} (hr : 0 < r) (h : ∫ x, f x ^ 2 ∂μ ≤ r ^ 2) :
    ∫ x, |f x| ∂μ ≤ r := by
  have h1 : ∫ x, |f x| ∂μ ≤ ∫ x, (1 / (2 * r) * f x ^ 2 + r / 2) ∂μ := by
    refine integral_mono (hf.abs.integrable) (((hf.pow 2).const_mul _).add (BM.const _)).integrable fun x => ?_
    show |f x| ≤ 1 / (2 * r) * f x ^ 2 + r / 2
    have h2 : 0 ≤ (|f x| - r) ^ 2 / (2 * r) := by positivity
    have h3 : (|f x| - r) ^ 2 / (2 * r) = 1 / (2 * r) * f x ^ 2 + r / 2 - |f x| := by
      rw [sub_sq, sq_abs]; field_simp; ring
    linarith
  refine h1.trans ?_
  rw [integral_add ((hf.pow 2).const_mul _).integrable (BM.const _).integrable, integral_const_mul, integral_const,
    probReal_univ, one_smul]
  have h4 : 1 / (2 * r) * ∫ x, f x ^ 2 ∂μ ≤ 1 / (2 * r) * r ^ 2 := mul_le_mul_of_nonneg_left h (by positivity)
  have h5 : 1 / (2 * r) * r ^ 2 = r / 2 := by field_simp
  linarith

theorem integral_ind_le {W : X → ℝ} (hW : Measurable W) {d : ℝ}
    (hd : ∀ u : ℝ, |μ.real {x | W x ≤ u} - (gaussianReal 0 1).real (Set.Iic u)| ≤ d) (t : ℝ) {e y : ℝ}
    (he : 0 < e) (hy : 0 ≤ y) :
    BM (fun x => ind (gap t e (W x)) y) ∧ ∫ x, ind (gap t e (W x)) y ∂μ ≤ e + 2 * y + 2 * d := by
  have hm : MeasurableSet {x | gap t e (W x) ≤ y} := measurableSet_le ((measurable_gap t e).comp hW) measurable_const
  have hind : (fun x => ind (gap t e (W x)) y) = {x | gap t e (W x) ≤ y}.indicator 1 := by
    funext x; simp only [ind, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  refine ⟨⟨by rw [hind]; exact measurable_one.indicator hm, 1, fun x => ?_⟩, ?_⟩
  · rw [abs_of_nonneg (ind_nonneg _ _)]; exact ind_le_one _ _
  · rw [hind, integral_indicator_one hm]; exact prob_gap_le μ hW hd t he hy

end

section
variable {t e : ℝ} {g g' : ℝ → ℝ} (H : SteinSol t e g g') (he : 0 < e)
include H he

/-- The main term: on the good event the leave-one-out differences of the statistic produce the
Stein kernel. -/
theorem main_part {ι : Type*} [Fintype ι] {J F' : ι → ℝ} {x A r γ G sn : ℝ} (hJ : ∀ i, |J i| ≤ A)
    (hx : ∀ i, |x - F' i| ≤ r) (hγ : 0 < γ) (hγG : γ ≤ G) (hsn : 0 < sn) (hcard : (Fintype.card ι : ℝ) = sn * sn) (S : ℝ) :
    |g' (x * γ) - (∑ i, J i * (γ * g (x * γ) - γ * g (F' i * γ))) / sn - (1 - S * γ ^ 2) * g' (x * γ)|
      ≤ 3 * G ^ 2 * |(∑ i, J i * (x - F' i)) / sn - S|
        + sn * A * (G ^ 3 * r ^ 2 * (2 + 3 * G * |x| + 1 / e * ind (gap t e (x * γ)) (G * r))) := by
  have hG : 0 < G := hγ.trans_le hγG
  set E := G ^ 3 * r ^ 2 * (2 + 3 * G * |x| + 1 / e * ind (gap t e (x * γ)) (G * r)) with hE
  have hE0 : 0 ≤ E := by have := ind_nonneg (gap t e (x * γ)) (G * r); positivity
  set ρ : ι → ℝ := fun i => γ * g (x * γ) - γ * g (F' i * γ) - γ ^ 2 * (x - F' i) * g' (x * γ) with hρ
  have hρE : ∀ i, |ρ i| ≤ E := fun i => shift_bound H he hγ hγG (hx i)
  have e1 : ∑ i, J i * (γ * g (x * γ) - γ * g (F' i * γ)) = γ ^ 2 * g' (x * γ) * (∑ i, J i * (x - F' i)) + ∑ i, J i * ρ i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hρ]; ring
  have e2 : g' (x * γ) - (∑ i, J i * (γ * g (x * γ) - γ * g (F' i * γ))) / sn - (1 - S * γ ^ 2) * g' (x * γ)
      = -(γ ^ 2 * g' (x * γ) * ((∑ i, J i * (x - F' i)) / sn - S)) + -((∑ i, J i * ρ i) / sn) := by
    rw [e1]; ring
  rw [e2]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg (sq_nonneg γ)]
    calc γ ^ 2 * |g' (x * γ)| ≤ G ^ 2 * 3 := mul_le_mul (pow_le_pow_left₀ hγ.le hγG 2) (H.le' _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [abs_neg, abs_div, abs_of_pos hsn, div_le_iff₀ hsn]
    calc |∑ i, J i * ρ i| ≤ ∑ i, |J i * ρ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, A * E := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul (hJ i) (hρE i) (abs_nonneg _) ((abs_nonneg _).trans (hJ i))
      _ = sn * A * E * sn := by rw [Finset.sum_const, card_univ, nsmul_eq_mul, hcard]; ring

/-- A crude bound that holds everywhere. -/
theorem crude_bound {ι : Type*} [Fintype ι] {J a a' : ι → ℝ} {y A G sn : ℝ} (hJ : ∀ i, |J i| ≤ A)
    (ha : ∀ i, |a i| ≤ G * 2) (ha' : ∀ i, |a' i| ≤ G * 2) (hsn : 0 < sn) (hcard : (Fintype.card ι : ℝ) = sn * sn) :
    |g' y - (∑ i, J i * (a i - a' i)) / sn| ≤ 3 + 4 * A * G * sn := by
  refine (abs_sub _ _).trans (add_le_add (H.le' _) ?_)
  rw [abs_div, abs_of_pos hsn, div_le_iff₀ hsn]
  calc |∑ i, J i * (a i - a' i)| ≤ ∑ i, |J i * (a i - a' i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, A * (G * 2 + G * 2) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hJ i) ((abs_sub _ _).trans (add_le_add (ha i) (ha' i))) (abs_nonneg _) ((abs_nonneg _).trans (hJ i))
    _ = _ := by rw [Finset.sum_const, card_univ, nsmul_eq_mul, hcard]; ring

end

section
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
  {J : ι → (ι → Z) → ℝ} {F : (ι → Z) → ℝ} {F' : ι → (ι → Z) → ℝ} {G : Set (ι → Z)} {A c₀ r : ℝ}

namespace LeaveOneOut

omit [IsProbabilityMeasure P] in
theorem bm_J (h : LeaveOneOut P J F F' G A c₀ r) (i : ι) : BM (J i) := ⟨h.meas_J i, A, h.abs_J_le i⟩

omit [IsProbabilityMeasure P] in
theorem bm_F (h : LeaveOneOut P J F F' G A c₀ r) : BM F := by
  have e1 : F = fun x => (∑ i, J i x) / √(Fintype.card ι) := funext h.F_eq
  rw [e1]; exact (BM.sum _ fun i _ => h.bm_J i).div_const _

omit [IsProbabilityMeasure P] in
theorem card_pos (h : LeaveOneOut P J F F' G A c₀ r) : 0 < Fintype.card ι := by
  rw [Fintype.card_pos_iff]
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h1 : ∀ x, F x = 0 := fun x => by rw [h.F_eq x]; simp
  have h2 := h.s2_ge
  unfold secondMoment at h2
  simp only [h1] at h2
  simp at h2
  linarith [h.c₀_pos]

omit [IsProbabilityMeasure P] in
theorem one_le_sqrt (h : LeaveOneOut P J F F' G A c₀ r) : 1 ≤ √(Fintype.card ι : ℝ) := by
  rw [Real.one_le_sqrt]; exact_mod_cast h.card_pos

omit [IsProbabilityMeasure P] in
theorem card_eq (_h : LeaveOneOut P J F F' G A c₀ r) : (Fintype.card ι : ℝ) = √(Fintype.card ι : ℝ) * √(Fintype.card ι : ℝ) :=
  (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm

theorem A_nonneg (h : LeaveOneOut P J F F' G A c₀ r) : 0 ≤ A := by
  have : Nonempty Z := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact (IsProbabilityMeasure.ne_zero P) (Measure.eq_zero_of_isEmpty P)
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp h.card_pos
  exact (abs_nonneg _).trans (h.abs_J_le i fun _ => z)

/-- `E J_i ψ = 0` for every `ψ` that does not use observation `i`. -/
theorem integral_J_mul (h : LeaveOneOut P J F F' G A c₀ r) (i : ι) {ψ : (ι → Z) → ℝ} (hψ : BM ψ)
    (hf : ∀ x z, ψ (Function.update x i z) = ψ x) : ∫ x, J i x * ψ x ∂(Measure.pi fun _ : ι => P) = 0 := by
  rw [integral_resample P i ((h.bm_J i).mul hψ)]
  simp only [hf, integral_mul_const, h.centered i, zero_mul, integral_zero]

theorem integral_abs_F_le (h : LeaveOneOut P J F F' G A c₀ r) :
    ∫ x, |F x| ∂(Measure.pi fun _ : ι => P) ≤ 1 + A ^ 2 := by
  have h1 : ∫ x, |F x| ∂(Measure.pi fun _ : ι => P) ≤ ∫ x, (1 + F x ^ 2) ∂(Measure.pi fun _ : ι => P) := by
    refine integral_mono h.bm_F.abs.integrable ((BM.const 1).add (h.bm_F.pow 2)).integrable fun x => ?_
    show |F x| ≤ 1 + F x ^ 2
    nlinarith [sq_nonneg (|F x| - 1), sq_abs (F x), abs_nonneg (F x)]
  refine h1.trans ?_
  rw [integral_add (BM.const 1).integrable (h.bm_F.pow 2).integrable, integral_const, probReal_univ, one_smul]
  exact add_le_add le_rfl h.s2_le

end LeaveOneOut

end

end CVNet.AnyLearner
