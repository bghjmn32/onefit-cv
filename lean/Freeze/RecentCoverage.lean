import Freeze.RecentData
/-! # Coverage of the standard interval when the models depend on few data points -/

open MeasureTheory ProbabilityTheory Finset CVNet Freeze.VaryingTerms

namespace Freeze
universe u

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {P : Measure Z} [IsProbabilityMeasure P] {F : Fitted Z K b}
  {S : Finset (Pt K b)} {h : (Pt K b → Z) → Fin K → Z → ℝ} {A₀ c₀ D₁ : ℝ}

/-- Size allowed for the sum of the terms of one fold. -/
noncomputable def foldLevel (K b : ℕ) (A₀ : ℝ) : ℝ :=
  (2 * A₀ + 1) * √(2 * Real.log (Real.exp 1 * ((K : ℝ) * b))) * √((K : ℝ) * b)

theorem log_size_nonneg (hK : 2 ≤ K) (hb : 2 ≤ b) : 1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b))
    ∧ Real.log (Real.exp 1 * ((K : ℝ) * b)) = 1 + Real.log ((K : ℝ) * b)
    ∧ Real.exp (-Real.log (Real.exp 1 * ((K : ℝ) * b))) ≤ 1 / ((K : ℝ) * b) := by
  have hn4 := four_le_size hK hb
  have hn : 0 < (K : ℝ) * b := by linarith
  have e1 : Real.log (Real.exp 1 * ((K : ℝ) * b)) = 1 + Real.log ((K : ℝ) * b) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hn.ne', Real.log_exp]
  have h1 : 0 ≤ Real.log ((K : ℝ) * b) := Real.log_nonneg (by linarith)
  refine ⟨by linarith, e1, ?_⟩
  rw [Real.exp_neg, Real.exp_log (by positivity), ← one_div]
  exact one_div_le_one_div_of_le hn (le_mul_of_one_le_left hn.le (Real.one_le_exp zero_le_one))

/-- Hoeffding's bound for the sums of the terms of each fold. -/
theorem Recent.prob_fold_sum (H : Recent P F S h A₀ c₀ D₁) (hK : 2 ≤ K) (hb : 2 ≤ b) (x : Pt K b → Z) :
    (sampleLaw K b P).real {y | ∃ k : Fin K, foldLevel K b A₀ < |∑ i : Fin b, resid P S (h x) (k, i) (y (k, i))|}
      ≤ K * (2 * Real.exp (-Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  have hn4 := four_le_size hK hb
  have hn : 0 < (K : ℝ) * b := by linarith
  have hs := Real.sqrt_pos.mpr hn
  have : Nonempty (Pt K b) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨hL1, -, -⟩ := log_size_nonneg hK hb
  unfold foldLevel
  set L := Real.log (Real.exp 1 * ((K : ℝ) * b)) with hL
  have hA := H.nonneg
  have hA1 : 0 < 2 * A₀ + 1 := by linarith
  have h1 : ∀ k : Fin K, (sampleLaw K b P).real {y | (2 * A₀ + 1) * √(2 * L) * √((K : ℝ) * b)
      < |∑ i : Fin b, resid P S (h x) (k, i) (y (k, i))|} ≤ 2 * Real.exp (-L) := by
    intro k
    set f : Pt K b → Z → ℝ := fun p ζ => if p.1 = k then resid P S (h x) p ζ else 0 with hf
    have hfm : ∀ p, Measurable (f p) := fun p => by
      by_cases hp : p.1 = k
      · have e : f p = resid P S (h x) p := by funext ζ; exact ite_eq_left hp
        rw [e]; exact (H.resid_facts x p).1
      · have e : f p = fun _ => 0 := by funext ζ; exact ite_eq_right hp
        rw [e]; exact measurable_const
    have hfA : ∀ p ζ, |f p ζ| ≤ 2 * A₀ + 1 := fun p ζ => by
      by_cases hp : p.1 = k
      · rw [show f p ζ = resid P S (h x) p ζ from ite_eq_left hp]
        linarith [(H.resid_facts x p).2.1 ζ]
      · rw [show f p ζ = 0 from ite_eq_right hp, abs_zero]; exact hA1.le
    have hf0 : ∀ p, ∫ ζ, f p ζ ∂P = 0 := fun p => by
      by_cases hp : p.1 = k
      · have e : f p = resid P S (h x) p := by funext ζ; exact ite_eq_left hp
        rw [e]; exact (H.resid_facts x p).2.2
      · have e : f p = fun _ => 0 := by funext ζ; exact ite_eq_right hp
        rw [e]; simp
    have h2 := tot_tail (ι := Pt K b) (P := P) hfm hA1 hfA hf0 (ℓ := (2 * A₀ + 1) * √(2 * L)) (by positivity)
    have e1 : ∀ y : Pt K b → Z, tot f y = (∑ i : Fin b, resid P S (h x) (k, i) (y (k, i))) / √((K : ℝ) * b) := by
      intro y
      unfold tot
      rw [card_pt, Fintype.sum_prod_type (γ := ℝ), Finset.sum_eq_single k]
      · congr 1
        exact Finset.sum_congr rfl fun i _ => ite_eq_left rfl
      · intro k' _ hk'
        exact Finset.sum_eq_zero fun i _ => ite_eq_right hk'
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    have e2 : -((2 * A₀ + 1) * √(2 * L)) ^ 2 / (2 * (2 * A₀ + 1) ^ 2) = -L := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; field_simp
    rw [e2] at h2
    refine le_trans (measureReal_mono fun y hy => ?_) h2
    show ¬ |tot f y| ≤ (2 * A₀ + 1) * √(2 * L)
    rw [e1, abs_div, abs_of_pos hs, div_le_iff₀ hs, not_le]
    exact hy
  have e3 : {y : Pt K b → Z | ∃ k : Fin K, (2 * A₀ + 1) * √(2 * L) * √((K : ℝ) * b)
      < |∑ i : Fin b, resid P S (h x) (k, i) (y (k, i))|}
      = ⋃ k ∈ (univ : Finset (Fin K)), {y | (2 * A₀ + 1) * √(2 * L) * √((K : ℝ) * b)
        < |∑ i : Fin b, resid P S (h x) (k, i) (y (k, i))|} := by
    ext y; simp
  rw [e3]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h1 k).trans (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [IsProbabilityMeasure P] in
/-- The average variance of the independent terms, when at most half of the points are in `S`. -/
theorem Recent.var_ge (H : Recent P F S h A₀ c₀ D₁) (hn : 0 < (K : ℝ) * b) (hc : 0 < c₀) (hq : (S.card : ℝ) ≤ (K : ℝ) * b / 2)
    (x : Pt K b → Z) : c₀ / 2 ≤ (∑ p : Pt K b, ∫ ζ, resid P S (h x) p ζ ^ 2 ∂P) / Fintype.card (Pt K b) := by
  rw [card_pt, le_div_iff₀ hn]
  have h1 : ∀ p : Pt K b, c₀ - (if p ∈ S then c₀ else 0) ≤ ∫ ζ, resid P S (h x) p ζ ^ 2 ∂P := by
    intro p
    by_cases hp : p ∈ S
    · rw [ite_eq_left hp, sub_self]; exact integral_nonneg fun ζ => sq_nonneg _
    · rw [ite_eq_right hp, sub_zero]
      have e : (fun ζ => resid P S (h x) p ζ ^ 2) = fun ζ => (h x p.1 ζ - ∫ ζ', h x p.1 ζ' ∂P) ^ 2 := by
        funext ζ; rw [show resid P S (h x) p ζ = _ from ite_eq_right hp]
      rw [e]; exact H.var x p.1
  refine le_trans ?_ (Finset.sum_le_sum fun p _ => h1 p)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_pt, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  nlinarith

/-- The mean of the squares is rarely small. -/
theorem Recent.prob_small (H : Recent P F S h A₀ c₀ D₁) (hK : 2 ≤ K) (hb : 2 ≤ b) (hc : 0 < c₀)
    (hq : (S.card : ℝ) ≤ (K : ℝ) * b / 2) (x : Pt K b → Z) :
    (sampleLaw K b P).real {y | msq (resid P S (h x)) y < c₀ / 2 / 2} ≤ 16 * (2 * A₀) ^ 4 / c₀ ^ 2 * (1 / ((K : ℝ) * b)) := by
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  have : Nonempty (Pt K b) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hv := H.var_ge hn hc hq x
  have bf : ∀ p, BM (resid P S (h x) p) := fun p => ⟨(H.resid_facts x p).1, 2 * A₀, (H.resid_facts x p).2.1⟩
  have h1 := integral_msq_sub_sq_le (ι := Pt K b) (P := P) bf fun p => (H.resid_facts x p).2.1
  set s2 := (∑ p : Pt K b, ∫ ζ, resid P S (h x) p ζ ^ 2 ∂P) / Fintype.card (Pt K b) with hs2
  have h2 := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw K b P)
    (ae_of_all _ fun y => sq_nonneg (msq (resid P S (h x)) y - s2)) (((bm_msq bf).sub (BM.const s2)).pow 2).integrable
    ((c₀ / 4) ^ 2)
  have h3 : (sampleLaw K b P).real {y | msq (resid P S (h x)) y < c₀ / 2 / 2}
      ≤ (sampleLaw K b P).real {y | (c₀ / 4) ^ 2 ≤ (msq (resid P S (h x)) y - s2) ^ 2} := by
    refine measureReal_mono fun y hy => ?_
    have h4 : msq (resid P S (h x)) y < c₀ / 2 / 2 := hy
    show (c₀ / 4) ^ 2 ≤ (msq (resid P S (h x)) y - s2) ^ 2
    nlinarith
  rw [card_pt] at h1
  have h5 := (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (c₀ / 4) ^ 2)).trans (h2.trans h1)
  have h6 : ∀ r : ℝ, r = 16 / c₀ ^ 2 * ((c₀ / 4) ^ 2 * r) := fun r => by field_simp; norm_num
  calc (sampleLaw K b P).real {y | msq (resid P S (h x)) y < c₀ / 2 / 2}
      = 16 / c₀ ^ 2 * ((c₀ / 4) ^ 2 * (sampleLaw K b P).real {y | msq (resid P S (h x)) y < c₀ / 2 / 2}) := h6 _
    _ ≤ 16 / c₀ ^ 2 * ((2 * A₀) ^ 4 / ((K : ℝ) * b)) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

end

end Freeze
