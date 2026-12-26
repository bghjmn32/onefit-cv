import Ladder.NetReading
/-! # The interval that uses the disagreement of the final models covers

`disagreement_cover`: with `V = gapVar c (freshGap x w) (Dhat x) K`, the standardized error is below `z √V` with probability at least
`1 - α - η`, uniformly over the class, as soon as `s² ≤ (1+c) D + r` and both `b` and the number `m` of fresh points are large. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
set_option linter.unusedSectionVars false

namespace Ladder
open CVNet
universe u

/-- The probability of a set in a product is the average of the probabilities of its slices. -/
lemma prod_real_slices {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] (μ : Measure X) (π : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] {S : Set (X × W)} (hS : MeasurableSet S) :
    Integrable (fun w => μ.real {x | (x, w) ∈ S}) π ∧ (μ.prod π).real S = ∫ w, μ.real {x | (x, w) ∈ S} ∂π := by
  have h1 : Integrable (S.indicator fun _ => (1 : ℝ)) (μ.prod π) := (integrable_const (1 : ℝ)).indicator hS
  have e : ∀ w, ∫ x, S.indicator (fun _ => (1 : ℝ)) (x, w) ∂μ = μ.real {x | (x, w) ∈ S} := fun w => by
    have hw : MeasurableSet {x | (x, w) ∈ S} := measurable_prodMk_right hS
    have e1 : (fun x => S.indicator (fun _ => (1 : ℝ)) (x, w)) = {x | (x, w) ∈ S}.indicator fun _ => (1 : ℝ) := by
      funext x; by_cases hx : (x, w) ∈ S
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ {x | (x, w) ∈ S} from hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ {x | (x, w) ∈ S} from hx)]
    rw [e1, integral_indicator hw, setIntegral_const, smul_eq_mul, mul_one]
  have h2 : Integrable (fun w => ∫ x, S.indicator (fun _ => (1 : ℝ)) (x, w) ∂μ) π := h1.integral_prod_right
  have h3 : ∫ q, S.indicator (fun _ => (1 : ℝ)) q ∂μ.prod π = ∫ w, ∫ x, S.indicator (fun _ => (1 : ℝ)) (x, w) ∂μ ∂π :=
    integral_prod_symm _ h1
  have h4 : ∫ q, S.indicator (fun _ => (1 : ℝ)) q ∂μ.prod π = (μ.prod π).real S := by
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
  simp only [e] at h2 h3
  exact ⟨h2, by rw [← h4, h3]⟩

lemma integral_affine2 {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (a b r : ℝ) : ∫ x, (a * f x + b * g x + r) ∂μ = a * ∫ x, f x ∂μ + b * ∫ x, g x ∂μ + r := by
  have h1 : Integrable (fun x => a * f x + b * g x) μ := (hf.const_mul a).add (hg.const_mul b)
  rw [integral_add h1 (integrable_const r), integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]

section array
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ}
  (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
include hM

/-- The envelope of the general theory, in the notation of the library. -/
lemma array_s2_le (hK : 2 ≤ K) (hb : 1 ≤ b) :
    A.s2 P ≤ A.Dn P + ((K : ℝ) - 1) / 2 * pairMean (fun k l => ∫ x, condGap A P k l x ∂sampleLaw K b P) := by
  have h := (ofArray A).s2_le (P := P) (ν := noise) (ofArray_sqInt A P hM) hK hb
  rw [ofArray_s2, ofArray_D A P hM, KFold.meanGap_eq] at h
  have e : (ofArray A).gap P noise = fun k l => ∫ x, condGap A P k l x ∂sampleLaw K b P := by
    funext k l; exact ofArray_gap A P hM k l
  rwa [e] at h
end array

/-- The disagreement of two fold models varies little with the data. -/
lemma condGap_L1 (κ : Const) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (k l : Fin κ.K),
    ∫ x, |condGap I.cv I.P k l x - ∫ y, condGap I.cv I.P k l y ∂I.law| ∂I.law ≤ C * I.n ^ (-(1 / 4) : ℝ) := by
  obtain ⟨C, hC, h⟩ := condGap_L2.{u} κ
  refine ⟨√C, Real.sqrt_nonneg _, fun I k l => ?_⟩
  have hn := I.n_pos
  have hM := cond_bdd κ I
  set c := ∫ y, condGap I.cv I.P k l y ∂I.law with hc
  have hL : MemLp (fun x => condGap I.cv I.P k l x - c) 2 I.law :=
    MemLp.of_bound ((measurable_condGap I.cv I.P k l).sub_const c).aestronglyMeasurable ((4 * κ.M) ^ 2 + |c|)
      (Filter.Eventually.of_forall fun x => (abs_sub _ _).trans (add_le_add (abs_condGap_le I.cv I.P hM k l x) le_rfl))
  have h1 := sq_integral_le hL.abs
  simp only [Pi.abs_apply, sq_abs] at h1
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hn.le _))
  have e : (I.n ^ (-(1 / 4) : ℝ)) ^ 2 = I.n ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num
  rw [mul_pow, Real.sq_sqrt hC, e]
  exact h1.trans (h I k l)

/-- **The interval that uses the disagreement of the final models covers**, uniformly over the class. The condition is that the true
variance is at most `(1+c) D + r`; nothing is asked of how much the models disagree. -/
theorem disagreement_cover (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {cb : ℝ} (hcb : 0 ≤ cb)
    {η : ℝ} (hη : 0 < η) : ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
      ∀ c, 0 ≤ c → c ≤ cb → I.cv.s2 I.P ≤ (1 + c) * I.cv.Dn I.P + r → ∀ m : ℕ, N ≤ m →
        1 - α - η ≤ (I.law.prod (Measure.pi fun _ : Fin m => I.P)).real
          {q | |√(I.n) * (I.cv.Rhat q.1 - I.cv.Rbar I.P q.1)| ≤ z * √(gapVar c (freshGap I.cv q.1 q.2) (I.cv.Dhat q.1) κ.K)} := by
  obtain ⟨δ, hδ, H⟩ := cover_of_L1.{u} κ.K κ.two_le_K κ.M σ hσ hz (η / 2) (half_pos hη)
  obtain ⟨C₁, hC₁1, hS⟩ := stab_of_training.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨C₂, hC₂0, hL⟩ := Dhat_L1.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨C₃, hC₃0, hG⟩ := condGap_L1.{u} κ
  have hK2 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  set h : ℝ := ((κ.K : ℝ) - 1) / 2 with hh
  have hh0 : 0 ≤ h := by rw [hh]; linarith
  set r : ℝ := δ * (η / 8) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨N₁, hN₁⟩ := NetPrice.small_n.{u} κ (c := C₁) (y := 1 / 4) (by linarith) (by norm_num) hδ
  obtain ⟨N₂, hN₂⟩ := NetPrice.small_n.{u} κ (c := (1 + cb) * C₂) (y := 1 / 4) (by positivity) (by norm_num) hr0
  obtain ⟨N₃, hN₃⟩ := NetPrice.small_n.{u} κ (c := h * C₃) (y := 1 / 4) (by positivity) (by norm_num) hr0
  obtain ⟨N₄, hN₄⟩ := Pooled.exists_nat_rpow_le (h * (2 * (2 * κ.M) ^ 2)) (y := 1 / 2) (by norm_num) hr0
  refine ⟨r, hr0, max (max N₁ N₂) (max N₃ (max N₄ 1)), fun I hNb hs2 c hc hcc hle m hNm => ?_⟩
  have hn := I.n_pos
  have hM := cond_bdd κ I
  have b1 : N₁ ≤ I.b := ((le_max_left _ _).trans (le_max_left _ _)).trans hNb
  have b2 : N₂ ≤ I.b := ((le_max_right _ _).trans (le_max_left _ _)).trans hNb
  have b3 : N₃ ≤ I.b := ((le_max_left _ _).trans (le_max_right _ _)).trans hNb
  have m4 : N₄ ≤ m := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hNm
  have m1 : 1 ≤ m := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hNm
  have hΛ : C₁ * I.n ^ (1 / 4 : ℝ) / √((κ.K : ℝ) * I.b) ≤ δ := by
    refine le_trans (le_of_eq ?_) (hN₁ I b1)
    change C₁ * I.n ^ (1 / 4 : ℝ) / √(I.n) = _
    rw [mul_div_assoc, Real.sqrt_eq_rpow, ← Real.rpow_sub hn]; norm_num
  obtain ⟨iD, hD⟩ := hL I
  set D := I.cv.Dn I.P with hDdef
  set s := I.cv.s2 I.P with hsdef
  set π : Measure (Fin m → I.Z) := Measure.pi fun _ : Fin m => I.P with hπ
  set G := pairMean (fun k l => ∫ y, condGap I.cv I.P k l y ∂I.law) with hGdef
  have hsG : s ≤ D + h * G := array_s2_le I.cv I.P hM κ.two_le_K (Nat.le_of_succ_le I.two_le_b)
  set V : I.Ω → (Fin m → I.Z) → ℝ := fun x w => gapVar c (freshGap I.cv x w) (I.cv.Dhat x) κ.K with hV
  have mDh : Measurable fun x : I.Ω => I.cv.Dhat x := (I.cv.bm_Dhat hM).1
  have mF : Measurable fun q : I.Ω × (Fin m → I.Z) => freshGap I.cv q.1 q.2 := measurable_freshGap I.cv
  have mV : Measurable fun q : I.Ω × (Fin m → I.Z) => V q.1 q.2 := by
    have m1 : Measurable fun q : I.Ω × (Fin m → I.Z) => I.cv.Dhat q.1 := mDh.comp measurable_fst
    exact m1.add ((m1.const_mul c).min (mF.const_mul h))
  have mR : Measurable fun x : I.Ω => √(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x) := by
    have h1 : Measurable I.cv.Rhat := (Finset.measurable_fun_sum _ fun p _ => I.cv.measurable_loss p ∅).div_const _
    have h2 : Measurable (I.cv.Rbar I.P) := (Finset.measurable_fun_sum _ fun k _ => I.cv.measurable_risk I.P k ∅).div_const _
    exact (h1.sub h2).const_mul _
  -- the shortfall
  set E : I.Ω × (Fin m → I.Z) → ℝ := fun q => max (s - V q.1 q.2) 0 with hE
  have iA : Integrable (fun q : I.Ω × (Fin m → I.Z) => |I.cv.Dhat q.1 - D|) (I.law.prod π) :=
    (measurePreserving_fst (μ := I.law) (ν := π)).integrable_comp_of_integrable (iD.sub (integrable_const D)).abs
  have mB : Measurable fun q : I.Ω × (Fin m → I.Z) => max (G - freshGap I.cv q.1 q.2) 0 := (measurable_const.sub mF).max measurable_const
  have iB : Integrable (fun q : I.Ω × (Fin m → I.Z) => max (G - freshGap I.cv q.1 q.2) 0) (I.law.prod π) := by
    refine Integrable.of_bound mB.aestronglyMeasurable (|G| + (2 * κ.M) ^ 2) (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    have := abs_freshGap_le I.cv hM κ.two_le_K m1 q.1 q.2
    linarith [le_abs_self G, (abs_le.1 this).1]
  have iU : Integrable (fun q : I.Ω × (Fin m → I.Z) => (1 + c) * |I.cv.Dhat q.1 - D| + h * max (G - freshGap I.cv q.1 q.2) 0 + r)
      (I.law.prod π) := ((iA.const_mul _).add (iB.const_mul _)).add (integrable_const r)
  have pt : ∀ q, E q ≤ (1 + c) * |I.cv.Dhat q.1 - D| + h * max (G - freshGap I.cv q.1 q.2) 0 + r := fun q => by
    refine max_le (gapVar_short hc κ.two_le_K hsG hle hr0.le) ?_
    have := abs_nonneg (I.cv.Dhat q.1 - D)
    have := le_max_right (G - freshGap I.cv q.1 q.2) 0
    positivity
  have mE : Measurable E := (measurable_const.sub mV).max measurable_const
  have iE : Integrable E (I.law.prod π) := iU.mono' mE.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
    rw [Real.norm_of_nonneg (le_max_right _ _)]; exact pt q)
  have hEm : ∫ q, E q ∂I.law.prod π ≤ 4 * r := by
    refine (integral_mono iE iU pt).trans ?_
    rw [integral_affine2 iA iB (1 + c) h r]
    have e1 : ∫ q : I.Ω × (Fin m → I.Z), |I.cv.Dhat q.1 - D| ∂I.law.prod π = ∫ x, |I.cv.Dhat x - D| ∂I.law :=
      mp_integral (f := fun x => |I.cv.Dhat x - D|) (measurePreserving_fst (μ := I.law) (ν := π))
        (iD.sub (integrable_const D)).abs.aestronglyMeasurable
    have t1 : (1 + c) * ∫ q : I.Ω × (Fin m → I.Z), |I.cv.Dhat q.1 - D| ∂I.law.prod π ≤ r := by
      rw [e1]
      have h5 : (0 : ℝ) ≤ C₂ * I.n ^ (-(1 / 2 : ℝ) + 1 / 4) := mul_nonneg hC₂0 (Real.rpow_nonneg hn.le _)
      calc (1 + c) * ∫ x, |I.cv.Dhat x - D| ∂I.law ≤ (1 + c) * (C₂ * I.n ^ (-(1 / 2 : ℝ) + 1 / 4)) :=
            mul_le_mul_of_nonneg_left hD (by linarith)
        _ ≤ (1 + cb) * (C₂ * I.n ^ (-(1 / 2 : ℝ) + 1 / 4)) := mul_le_mul_of_nonneg_right (by linarith) h5
        _ = (1 + cb) * C₂ * I.n ^ (-(1 / 4) : ℝ) := by
            rw [show (-(1 / 2 : ℝ) + 1 / 4) = -(1 / 4) by norm_num]; ring
        _ ≤ r := hN₂ I b2
    have t2 : h * ∫ q : I.Ω × (Fin m → I.Z), max (G - freshGap I.cv q.1 q.2) 0 ∂I.law.prod π ≤ r + r := by
      have h6 := reading_short (m := m) I.cv I.P hM κ.two_le_K m1 (hG I)
      have h7 := hN₃ I b3
      have h8 := hN₄ m m4
      have h9 : 2 * (2 * κ.M) ^ 2 / √(m : ℝ) = 2 * (2 * κ.M) ^ 2 * (m : ℝ) ^ (-(1 / 2) : ℝ) := by
        rw [Real.rpow_neg (Nat.cast_nonneg m), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
      calc h * ∫ q : I.Ω × (Fin m → I.Z), max (G - freshGap I.cv q.1 q.2) 0 ∂I.law.prod π
          ≤ h * (C₃ * I.n ^ (-(1 / 4) : ℝ) + 2 * (2 * κ.M) ^ 2 / √m) := mul_le_mul_of_nonneg_left h6 hh0
        _ = h * C₃ * I.n ^ (-(1 / 4) : ℝ) + h * (2 * (2 * κ.M) ^ 2) * (m : ℝ) ^ (-(1 / 2) : ℝ) := by rw [h9]; ring
        _ ≤ r + r := add_le_add h7 h8
    linarith
  -- slices
  set S : Set (I.Ω × (Fin m → I.Z)) := {q | |√(I.n) * (I.cv.Rhat q.1 - I.cv.Rbar I.P q.1)| ≤ z * √(V q.1 q.2)} with hSdef
  have hSm : MeasurableSet S := measurableSet_le (mR.comp measurable_fst).abs (mV.sqrt.const_mul z)
  obtain ⟨iS, eS⟩ := prod_real_slices I.law π hSm
  have iE' : Integrable (fun w => ∫ x, E (x, w) ∂I.law) π := iE.integral_prod_right
  have eE : ∫ q, E q ∂I.law.prod π = ∫ w, ∫ x, E (x, w) ∂I.law ∂π := integral_prod_symm _ iE
  have slice : ∀ w, 1 - α - η / 2 - (∫ x, E (x, w) ∂I.law) / δ ≤ I.law.real {x | (x, w) ∈ S} := fun w => by
    have mVw : Measurable fun x => V x w := by
      have h1 : Measurable fun x : I.Ω => (x, w) := measurable_prodMk_right
      have h2 := mV.comp h1
      exact h2
    have iVw : Integrable (fun x => min (V x w) s) I.law := by
      have b1 : ∀ x, |freshGap I.cv x w| ≤ (2 * κ.M) ^ 2 := fun x => abs_freshGap_le I.cv hM κ.two_le_K m1 x w
      have iF : Integrable (fun x => freshGap I.cv x w) I.law := by
        have h1 : Measurable fun x : I.Ω => (x, w) := measurable_prodMk_right
        have h2 := mF.comp h1
        exact Integrable.of_bound (f := fun x => freshGap I.cv x w) h2.aestronglyMeasurable _ (Filter.Eventually.of_forall b1)
      have iV : Integrable (fun x => V x w) I.law := iD.add ((iD.const_mul c).inf (iF.const_mul h))
      exact iV.inf (integrable_const s)
    have h1 := H I.b I.Z I.P I.cv (C₁ * I.n ^ (1 / 4 : ℝ)) I.two_le_b (hS I) hs2 hΛ (fun x => min (V x w) s) iVw
    have e1 : ∀ x, |min (V x w) s - s| = E (x, w) := fun x => by
      show |min (V x w) s - s| = max (s - V x w) 0
      rcases le_total (V x w) s with hx | hx
      · rw [min_eq_left hx, abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
      · rw [min_eq_right hx, sub_self, abs_zero, max_eq_right (by linarith)]
    have h2 : I.law.real {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(min (V x w) s)}
        ≤ I.law.real {x | (x, w) ∈ S} := by
      refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
      exact le_trans hx (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) hz.1.le)
    have h3 := (abs_le.1 h1).1
    have h4 : ∫ x, |min (V x w) s - s| ∂sampleLaw κ.K I.b I.P = ∫ x, E (x, w) ∂I.law :=
      integral_congr_ae (Filter.Eventually.of_forall e1)
    rw [h4] at h3
    have h5 : -(η / 2 + (∫ x, E (x, w) ∂I.law) / δ)
      ≤ I.law.real {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(min (V x w) s)} - (1 - α) := h3
    linarith
  have hfin : ∫ w, (1 - α - η / 2 - (∫ x, E (x, w) ∂I.law) / δ) ∂π ≤ ∫ w, I.law.real {x | (x, w) ∈ S} ∂π :=
    integral_mono ((integrable_const _).sub (iE'.div_const δ)) iS slice
  rw [integral_sub (integrable_const _) (iE'.div_const δ), integral_const, probReal_univ, one_smul, integral_div, ← eE, ← eS] at hfin
  have h6 : (∫ q, E q ∂I.law.prod π) / δ ≤ η / 2 := by
    rw [div_le_iff₀ hδ]; refine hEm.trans (le_of_eq ?_); rw [hr]; ring
  show 1 - α - η ≤ (I.law.prod π).real S
  linarith
end Ladder
