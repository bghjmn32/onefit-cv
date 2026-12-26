import NetPrice.Gs
import PolyPrice.Mo
/-! # Shifting a standard Gaussian vector

`tvLe_shift1`: `N(a, 1)` and `N(0, 1)` differ by at most `|a|` in total variation; `tvLe_shift`: the same for vectors, with `∑ |μ_i|`. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Ladder.Fresh
open PriceOfTable NetPrice PolyPrice

lemma shift1_pos {a : ℝ} (ha : 0 ≤ a) : TVLe (gaussianReal a 1) (gaussianReal 0 1) a := by
  refine tvLe_of_one_sided fun S hS => ?_
  obtain ⟨H, hH⟩ : ∃ H : Set ℝ, H = Set.Ioi (a / 2) := ⟨_, rfl⟩
  have mH : MeasurableSet H := hH ▸ measurableSet_Ioi
  have h10 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  -- densities
  have hin : ∀ x ∈ H, gaussianPDF 0 1 x ≤ gaussianPDF a 1 x := fun x hx => by
    rw [hH] at hx
    have hx' : a / 2 < x := hx
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gaussianPDFReal_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : (x - a) ^ 2 ≤ (x - 0) ^ 2 := by nlinarith
    simp only [NNReal.coe_one, mul_one]
    linarith
  have hout : ∀ x ∉ H, gaussianPDF a 1 x ≤ gaussianPDF 0 1 x := fun x hx => by
    rw [hH] at hx
    have hx' : x ≤ a / 2 := not_lt.1 hx
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gaussianPDFReal_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : (x - 0) ^ 2 ≤ (x - a) ^ 2 := by nlinarith
    simp only [NNReal.coe_one, mul_one]
    linarith
  have c1 : ∀ A : Set ℝ, MeasurableSet A → A ⊆ H → (gaussianReal 0 1).real A ≤ (gaussianReal a 1).real A := fun A mA hA => by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [gaussianReal_apply 0 h10, gaussianReal_apply a h10]
    exact setLIntegral_mono' mA fun x hx => hin x (hA hx)
  have c2 : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Hᶜ → (gaussianReal a 1).real A ≤ (gaussianReal 0 1).real A := fun A mA hA => by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [gaussianReal_apply 0 h10, gaussianReal_apply a h10]
    exact setLIntegral_mono' mA fun x hx => hout x (hA hx)
  -- the half line
  have hP : (gaussianReal a 1).real H = (gaussianReal 0 1).real (Set.Ioi (-(a / 2))) := by
    have h := gaussianReal_map_add_const (μ := 0) (v := 1) a
    rw [zero_add] at h
    rw [← h, map_measureReal_apply (measurable_add_const a) mH, hH]
    congr 1
    ext x
    show a / 2 < x + a ↔ -(a / 2) < x
    constructor <;> intro h <;> linarith
  have hQ : (gaussianReal 0 1).real (Set.Ioi (-(a / 2))) - (gaussianReal 0 1).real H ≤ a := by
    have hsub : H ⊆ Set.Ioi (-(a / 2)) := by rw [hH]; exact Set.Ioi_subset_Ioi (by linarith)
    rw [← measureReal_sdiff hsub mH]
    have e : Set.Ioi (-(a / 2)) \ H = Set.Ioc (-(a / 2)) (a / 2) := by rw [hH, Set.Ioi_sdiff_Ioi]
    rw [e, measureReal_def, gaussianReal_apply 0 h10]
    have b1 : ∫⁻ x in Set.Ioc (-(a / 2)) (a / 2), gaussianPDF 0 1 x ≤ ∫⁻ _ in Set.Ioc (-(a / 2)) (a / 2), (1 : ℝ≥0∞) := by
      refine setLIntegral_mono' measurableSet_Ioc fun x _ => ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [gaussianPDFReal_def]
      have h1 : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := by
        refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
        have := Real.pi_gt_three
        simp only [NNReal.coe_one, mul_one]; linarith
      have h2 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
        refine Real.exp_le_one_iff.2 ?_
        simp only [NNReal.coe_one, mul_one]
        have := sq_nonneg (x - 0)
        linarith
      calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [setLIntegral_one, Real.volume_Ioc] at b1
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top b1).trans (le_of_eq ?_)
    rw [ENNReal.toReal_ofReal (by linarith)]; ring
  -- together
  have d1 := measureReal_inter_add_sdiff (μ := gaussianReal a 1) (s := S) mH
  have d2 := measureReal_inter_add_sdiff (μ := gaussianReal 0 1) (s := S) mH
  have d3 := measureReal_inter_add_sdiff (μ := gaussianReal a 1) (s := H) hS
  have d4 := measureReal_inter_add_sdiff (μ := gaussianReal 0 1) (s := H) hS
  have k1 := c1 (H \ S) (mH.diff hS) Set.sdiff_subset
  have k2 := c2 (S \ H) (hS.diff mH) fun x hx => hx.2
  rw [Set.inter_comm] at d3 d4
  linarith

/-- **A shift on the line.** -/
lemma tvLe_shift1 (a : ℝ) : TVLe (gaussianReal a 1) (gaussianReal 0 1) |a| := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]; exact shift1_pos h
  · rw [abs_of_nonpos h]
    have h1 := ((shift1_pos (a := -a) (by linarith)).map (measurable_add_const a)).symm
    rwa [gaussianReal_map_add_const, gaussianReal_map_add_const, neg_add_cancel, zero_add] at h1

/-- **A shift of a standard Gaussian vector.** -/
theorem tvLe_shift {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) :
    TVLe ((gs ι).map fun y i => y i + μ i) (gs ι) (∑ i, |μ i|) := by
  have key : ∀ S : Finset ι, TVLe ((gs ι).map fun y i => y i + if i ∈ S then μ i else 0) (gs ι) (∑ i ∈ S, |μ i|) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using TVLe.refl (gs ι) le_rfl
    | insert j S hj ih =>
      rw [Finset.sum_insert hj]
      refine TVLe.trans ?_ ih
      have mp := mp_update (μ := gaussianReal 0 1) j
      obtain ⟨G, hG⟩ : ∃ G : (ι → ℝ) × ℝ → ι → ℝ, G = fun q => Function.update (fun i => q.1 i + if i ∈ S then μ i else 0) j q.2 := ⟨_, rfl⟩
      have mG : Measurable G := by
        rw [hG]
        refine Measurable.of_eval fun i => ?_
        by_cases h : i = j
        · subst h; simp only [Function.update_self]; exact measurable_snd
        · simp only [Function.update_of_ne h]
          exact ((measurable_pi_apply i).comp measurable_fst).add_const _
      have m1 : Measurable fun (y : ι → ℝ) i => y i + if i ∈ insert j S then μ i else 0 :=
        Measurable.of_eval fun i => (measurable_pi_apply i).add_const _
      have m2 : Measurable fun (y : ι → ℝ) i => y i + if i ∈ S then μ i else 0 :=
        Measurable.of_eval fun i => (measurable_pi_apply i).add_const _
      have e1 : (gs ι).map (fun y i => y i + if i ∈ insert j S then μ i else 0) = ((gs ι).prod (gaussianReal (μ j) 1)).map G := by
        have h0 : gaussianReal (μ j) 1 = (gaussianReal 0 1).map (· + μ j) := by rw [gaussianReal_map_add_const, zero_add]
        have h1 : (gs ι).prod (gaussianReal (μ j) 1) = ((gs ι).prod (gaussianReal 0 1)).map (Prod.map id (· + μ j)) := by
          rw [h0, ← Measure.map_prod_map _ _ measurable_id (measurable_add_const _), Measure.map_id]
        rw [h1, Measure.map_map mG (measurable_id.prodMap (measurable_add_const _))]
        conv_lhs => rw [show gs ι = Measure.pi fun _ : ι => gaussianReal 0 1 from rfl, ← mp.map_eq]
        rw [Measure.map_map m1 mp.measurable]
        congr 1
        funext q i
        rw [hG]
        simp only [Function.comp, Prod.map]
        by_cases h : i = j
        · subst h; simp
        · simp [Finset.mem_insert, h]
      have e2 : (gs ι).map (fun y i => y i + if i ∈ S then μ i else 0) = ((gs ι).prod (gaussianReal 0 1)).map G := by
        conv_lhs => rw [show gs ι = Measure.pi fun _ : ι => gaussianReal 0 1 from rfl, ← mp.map_eq]
        rw [Measure.map_map m2 mp.measurable]
        congr 1
        funext q i
        rw [hG]
        simp only [Function.comp]
        by_cases h : i = j
        · subst h; simp [hj]
        · simp [h]
      rw [e1, e2]
      exact TVLe.map (NetPrice.TVLe.prod_left (tvLe_shift1 (μ j)) (gs ι)) mG
  have h := key univ
  simpa using h
end Ladder.Fresh
