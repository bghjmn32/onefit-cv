import NetPrice.Two
import Mathlib.MeasureTheory.Function.JacobianOneDim
/-! # Methods that see the whole sample: arbitrary measurable confidence sets -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace NetPrice
open CVNet
universe u v

section defs
variable {κ : Const} (I : Inst.{u} κ) {𝒰 : Type v} [MeasurableSpace 𝒰]

/-- Probability that the confidence set `C`, which sees the whole sample and possibly an
independent seed `ν`, covers `R̄`: having seen the sample `y` and the seed `w`, it reports `{r |
((y, w), r) ∈ C}`. -/
noncomputable def dataCover (ν : Measure 𝒰) (C : Set ((I.Ω × 𝒰) × ℝ)) : ℝ :=
  (I.law.prod ν).real {q | (q, I.cv.Rbar I.P q.1) ∈ C}

/-- Expected length (Lebesgue measure) of the same confidence set, with values in `[0, ∞]`. -/
noncomputable def dataSize (ν : Measure 𝒰) (C : Set ((I.Ω × 𝒰) × ℝ)) : ℝ≥0∞ :=
  ∫⁻ q, volume {r : ℝ | (q, r) ∈ C} ∂I.law.prod ν

/-- The true width `2 z_{α/2} √(s²/n)`. -/
noncomputable def trueWidth (α : ℝ) : ℝ := 2 * PriceOfTable.zq (α / 2) * √(I.cv.s2 I.P / I.n)

lemma trueWidth_le_ruler {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : trueWidth I α ≤ ruler I α := by
  have hz : 0 < PriceOfTable.zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  unfold trueWidth ruler
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (le_max_right _ _) I.n_pos.le)) (by positivity)

lemma dataCover_interval (ν : Measure 𝒰) (A B : I.Ω × 𝒰 → ℝ) :
    dataCover I ν {w | A w.1 ≤ w.2 ∧ w.2 ≤ B w.1} = fullCover I ν A B := rfl

lemma dataSize_interval (ν : Measure 𝒰) (A B : I.Ω × 𝒰 → ℝ) :
    dataSize I ν {w | A w.1 ≤ w.2 ∧ w.2 ≤ B w.1} = fullWidth I ν A B :=
  lintegral_congr fun q => Real.volume_Icc (a := A q) (b := B q)

end defs

/-- Seeing the whole sample, the factor `ρ` is attainable on the subclass `𝒞` at `b` samples per
fold: for every training procedure there is a measurable confidence set (possibly with a seed)
such that, for every population for which the instance lies in `𝒞` and `s² ≥ σ²`, the coverage is
at least `1-α` and the expected length at most `ρ` times the true width. -/
def DataOn (κ : Const) (𝒞 : Inst.{0} κ → Prop) (σ α ρ : ℝ) (b : ℕ) : Prop :=
  ∀ I₀ : Inst.{0} κ, I₀.b = b →
    ∃ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰) (_ : IsProbabilityMeasure ν)
      (C : Set (((Pt κ.K I₀.b → I₀.Z) × 𝒰) × ℝ)), MeasurableSet C ∧
        ∀ (P : Measure I₀.Z) [IsProbabilityMeasure P] (h : GDHyp I₀.S P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp),
          𝒞 (swap I₀ P h) → σ ^ 2 ≤ (swap I₀ P h).cv.s2 P →
            1 - α ≤ dataCover (swap I₀ P h) ν C ∧
            dataSize (swap I₀ P h) ν C ≤ ENNReal.ofReal (ρ * trueWidth (swap I₀ P h) α)

/-- The price of methods that see the whole sample and report arbitrary measurable confidence
sets, in units of the true width. -/
noncomputable def priceData (κ : Const) (𝒞 : Inst.{0} κ → Prop) (α : ℝ) : ℝ :=
  sInf {ρ : ℝ | ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ b, N ≤ b → DataOn κ 𝒞 σ α ρ b}

theorem dataOn_sub {κ : Const} {𝒞 𝒞' : Inst.{0} κ → Prop} (h : ∀ I, 𝒞 I → 𝒞' I) {σ α ρ : ℝ} {b : ℕ} :
    DataOn κ 𝒞' σ α ρ b → DataOn κ 𝒞 σ α ρ b := fun H I₀ hb => by
  obtain ⟨𝒰, m, ν, hν, C, mC, G⟩ := H I₀ hb
  exact ⟨𝒰, m, ν, hν, C, mC, fun P _ hh hc hs => G P hh (h _ hc) hs⟩

theorem dataOn_upper (κ : Const) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ N : ℕ, ∀ b, N ≤ b → DataOn κ (fun _ => True) σ α ρ b := by
  obtain ⟨z, _, N, hN16, H⟩ := trace_full.{0} κ hσ h0 h1 hρ
  refine ⟨N, fun b hb I₀ hI => ?_⟩
  subst hI
  obtain ⟨g1, _, g3⟩ := size_h (hN16.trans hb)
  obtain ⟨h, hh⟩ : ∃ h, h = ⌈(I₀.b : ℝ) ^ (1 / 4 : ℝ)⌉₊ := ⟨_, rfl⟩
  rw [← hh] at g1 g3
  have hh1 : 1 ≤ h := by
    have hb1 : (1 : ℝ) ≤ I₀.b := by exact_mod_cast (Nat.le_of_succ_le I₀.two_le_b)
    have : (1 : ℝ) ≤ h := (Real.one_le_rpow hb1 (by norm_num)).trans g1
    exact_mod_cast this
  have mA := measurable_loF I₀ hh1 g3 z
  have mB := measurable_hiF I₀ hh1 g3 z
  refine ⟨Seed κ.K I₀.b h, inferInstance, seedM κ.K I₀.b h, seedM_prob g3,
    {w | loF I₀ h z w.1 ≤ w.2 ∧ w.2 ≤ hiF I₀ h z w.1},
    (measurableSet_le (mA.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (mB.comp measurable_fst)), fun P hP hyp _ hs => ?_⟩
  obtain ⟨k1, k2⟩ := H (swap I₀ P hyp) hb hs h hh
  exact ⟨k1, (dataSize_interval (swap I₀ P hyp) (seedM κ.K I₀.b h) (loF I₀ h z) (hiF I₀ h z)).le.trans k2⟩

lemma volume_pull {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (hx1 : x ≤ 1) {V : Set ℝ} (hV : MeasurableSet V) :
    volume {r : ℝ | |r| ≤ 1 ∧ c * sl x r ∈ V} ≤ ENNReal.ofReal (c * Real.cos x)⁻¹ * volume V := by
  let f : ℝ → ℝ := fun r => c * sl x r
  let s : Set ℝ := {r | |r| ≤ 1 ∧ f r ∈ V}
  have hcos : 0 < Real.cos x := Real.cos_pos_of_le_one (by rw [abs_of_pos hx]; exact hx1)
  have hcc : 0 < c * Real.cos x := mul_pos hc hcos
  have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have mf : Measurable f := (measurable_sl x).const_mul c
  have hs : MeasurableSet s := (measurableSet_le measurable_id.abs measurable_const).inter (mf hV)
  have hd : ∀ r, HasDerivAt f (c * Real.cos (x * r)) r := fun r => by
    have h1 : HasDerivAt (fun r => x * r) x r := by simpa using (hasDerivAt_id r).const_mul x
    have h2 := ((h1.sin).div_const x).const_mul c
    refine h2.congr_deriv ?_
    field_simp
  have hr1 : ∀ r ∈ s, |x * r| ≤ x := fun r hr => by
    rw [abs_mul, abs_of_pos hx]; exact mul_le_of_le_one_right hx.le hr.1
  have hinj : Set.InjOn f s := by
    intro r hr r' hr' he
    have h1 := abs_le.1 (hr1 r hr)
    have h2 := abs_le.1 (hr1 r' hr')
    have h3 : Real.sin (x * r) = Real.sin (x * r') := by
      have h4 : c * (Real.sin (x * r) / x) = c * (Real.sin (x * r') / x) := he
      have h5 := mul_left_cancel₀ hc.ne' h4
      rwa [div_left_inj₀ hx.ne'] at h5
    have h6 := Real.injOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h3
    exact mul_left_cancel₀ hx.ne' h6
  have h1 : ∫⁻ r in f '' s, (1 : ℝ≥0∞) = ∫⁻ r in s, ENNReal.ofReal |c * Real.cos (x * r)| * 1 :=
    lintegral_image_eq_lintegral_abs_deriv_mul hs (fun r _ => (hd r).hasDerivWithinAt) hinj fun _ => 1
  have h2 : ENNReal.ofReal (c * Real.cos x) * volume s ≤ ∫⁻ r in s, ENNReal.ofReal |c * Real.cos (x * r)| * 1 := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hs fun r hr => ?_
    rw [mul_one]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [← Real.cos_abs (x * r)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.two_le_pi]) (hr1 r hr)
  have h3 : ∫⁻ r in f '' s, (1 : ℝ≥0∞) ≤ volume V := by
    rw [setLIntegral_one]
    refine measure_mono ?_
    rintro _ ⟨r, hr, rfl⟩
    exact hr.2
  have h4 := h2.trans (h1.symm.le.trans h3)
  have h5 : ENNReal.ofReal (c * Real.cos x)⁻¹ * ENNReal.ofReal (c * Real.cos x) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hcc.le), inv_mul_cancel₀ hcc.ne', ENNReal.ofReal_one]
  calc volume s = ENNReal.ofReal (c * Real.cos x)⁻¹ * (ENNReal.ofReal (c * Real.cos x) * volume s) := by
        rw [← mul_assoc, h5, one_mul]
    _ ≤ _ := by gcongr

section core
variable {K b : ℕ} {𝒰 : Type v} [MeasurableSpace 𝒰]

theorem size_core {n : ℝ} (hn : n = (K : ℝ) * b) (hn0 : 0 < n) {δ x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hδ : 0 < δ) {α W : ℝ}
    (hW : 0 ≤ W) (ν : Measure 𝒰) [IsProbabilityMeasure ν] {C : Set (((Pt K b → ℝ × Bool) × 𝒰) × ℝ)}
    (hC : MeasurableSet C) (hcov : ∀ m : ℝ, 1 - α ≤ ((sampleLaw K b (Pn m)).prod ν).real {q | (q, tg δ x m) ∈ C})
    (hlen : ∀ m : ℝ, ∫⁻ q, volume {r : ℝ | (q, r) ∈ C} ∂(sampleLaw K b (Pn m)).prod ν ≤ ENNReal.ofReal W) :
    2 * √(1 / (n * (1 + x))) * PriceOfTable.zq ((α + 1 / (x * n)) / 2)
      ≤ (δ * Real.exp (-(x ^ 2 / 2)) * Real.cos x)⁻¹ * W := by
  obtain ⟨c, hc⟩ : ∃ c, c = δ * Real.exp (-(x ^ 2 / 2)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; have := Real.exp_pos (-(x ^ 2 / 2)); positivity
  have hcos : 0 < Real.cos x := Real.cos_pos_of_le_one (by rw [abs_of_pos hx]; exact hx1)
  have htg : ∀ m, tg δ x m = c * sl x m := fun m => by rw [hc]; rfl
  rw [← hc]
  obtain ⟨β, hβd⟩ : ∃ β, β = √(1 / (x * n)) := ⟨_, rfl⟩
  have hβ : β ^ 2 = 1 / (x * n) := by rw [hβd]; exact Real.sq_sqrt (by positivity)
  let ν' : Measure ((Pt K b → Bool) × 𝒰) := (coins K b).prod ν
  let S : Set (((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰)) := {r | (zp (r.1.1, r.2), tg δ x r.1.2) ∈ C}
  let C₁ : Set (((Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰)) × ℝ) := {w | |w.2| ≤ 1 ∧ (zp w.1, c * sl x w.2) ∈ C}
  let S₁ : Set (((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰)) := {r | ((r.1.1, r.2), r.1.2) ∈ C₁}
  let Bad : Set (((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰)) :=
    {r | ENNReal.ofReal 1 ≤ ENNReal.ofReal (1 * r.1.2 ^ 2)}
  have mpr : Measurable fun r : ((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰) => (r.1.1, r.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have mm : Measurable fun r : ((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰) => r.1.2 := measurable_snd.comp measurable_fst
  have mt : Measurable (tg δ x) := (measurable_sl x).const_mul _
  have hS : MeasurableSet S := ((measurable_zp.comp mpr).prodMk (mt.comp mm)) hC
  have mC₁ : Measurable fun w : ((Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰)) × ℝ => (zp w.1, c * sl x w.2) :=
    (measurable_zp.comp measurable_fst).prodMk (((measurable_sl x).const_mul c).comp measurable_snd)
  have hC₁ : MeasurableSet C₁ := (measurableSet_le measurable_snd.abs measurable_const).inter (mC₁ hC)
  have hmp := mp_shift (K := K) (b := b) β ν'
  have h1 : ENNReal.ofReal (1 - α) ≤ ((Jm K b β).prod ν') S := by
    rw [← hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply (hmp.measurable hS)]
    have e1 : ENNReal.ofReal (1 - α) = ∫⁻ _ζ : Unit → ℝ, ENNReal.ofReal (1 - α) ∂gs Unit := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [e1]
    refine lintegral_mono fun ζ => ?_
    have mT : MeasurableSet {q : (Pt K b → ℝ × Bool) × 𝒰 | (q, tg δ x (β * ζ ())) ∈ C} := measurable_prodMk_right hC
    have h2 := (mp_inst (K := K) (b := b) (β * ζ ()) ν).measure_preimage mT.nullMeasurableSet
    have h3 : ENNReal.ofReal (1 - α) ≤ ((sampleLaw K b (Pn (β * ζ ()))).prod ν)
        {q | (q, tg δ x (β * ζ ())) ∈ C} := ENNReal.ofReal_le_of_le_toReal (hcov _)
    rw [← h2] at h3
    exact h3
  have h4 : ((Jm K b β).prod ν') Bad ≤ ENNReal.ofReal (1 / (x * n)) := by
    have mf : Measurable fun r : ((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰) => ENNReal.ofReal (1 * r.1.2 ^ 2) :=
      ((mm.pow_const 2).const_mul 1).ennreal_ofReal
    have h5 := meas_ge_le_lintegral_div (μ := (Jm K b β).prod ν') mf.aemeasurable
      (ε := ENNReal.ofReal 1) (by simp) ENNReal.ofReal_ne_top
    refine h5.trans ?_
    rw [lintegral_shift β 1 zero_le_one ν', ← ENNReal.ofReal_div_of_pos one_pos, hβ, one_mul, div_one]
  have h6 : S ⊆ S₁ ∪ Bad := by
    intro r hr
    by_cases hb : ENNReal.ofReal 1 ≤ ENNReal.ofReal (1 * r.1.2 ^ 2)
    · exact Or.inr hb
    · refine Or.inl ⟨?_, ?_⟩
      · have h7 : 1 * r.1.2 ^ 2 < 1 := by
          by_contra hge
          exact hb (ENNReal.ofReal_le_ofReal (not_lt.1 hge))
        change |r.1.2| ≤ 1
        rw [← sq_le_one_iff_abs_le_one]; linarith
      · have h8 : (zp (r.1.1, r.2), tg δ x r.1.2) ∈ C := hr
        rw [htg] at h8
        exact h8
  have h9 : 1 - (α + 1 / (x * n)) ≤ ((Jm K b β).prod ν').real S₁ := by
    have k1 : 1 - α ≤ ((Jm K b β).prod ν').real S := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h1
    have k2 : ((Jm K b β).prod ν').real Bad ≤ 1 / (x * n) := ENNReal.toReal_le_of_le_ofReal (by positivity) h4
    have k3 := (measureReal_mono (μ := (Jm K b β).prod ν') h6 (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    linarith
  have hv : Real.toNNReal (1 / (n * (1 + x))) ≠ 0 := by
    have : 0 < 1 / (n * (1 + x)) := by positivity
    exact (Real.toNNReal_pos.2 this).ne'
  have iQ : IsProbabilityMeasure ((Jm K b β).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have mg : Measurable fun y : Pt K b → ℝ => 1 / (1 + x) * ((∑ p, y p) / n) := by fun_prop
  have hG : PriceOfTable.TVLe (Jm K b β) (PriceOfTable.gaussTarget ((Jm K b β).map Prod.fst)
      (fun y => 1 / (1 + x) * ((∑ p, y p) / n)) (Real.toNNReal (1 / (n * (1 + x))))) 0 := by
    rw [← Jm_gauss hn hn0 hx hβ]; exact PriceOfTable.TVLe.refl _ le_rfl
  have h10 := PriceOfTable.width_lower_bound ((Jm K b β).map Prod.fst) ((Jm K b β).map Prod.fst) (Jm K b β) ν' mg hv
    (PriceOfTable.TVLe.refl _ le_rfl) hG hC₁ h9
  rw [Real.coe_toNNReal _ (by positivity), add_zero, add_zero] at h10
  let F : (Pt K b → ℝ × Bool) × 𝒰 → ℝ≥0∞ := fun q => volume {r : ℝ | (q, r) ∈ C}
  have mF : Measurable F := measurable_measure_prodMk_left hC
  have h11 : ∫⁻ p, volume {r : ℝ | (p, r) ∈ C₁} ∂((Jm K b β).map Prod.fst).prod ν'
      ≤ ENNReal.ofReal ((c * Real.cos x)⁻¹ * W) := by
    have s1 : ∀ p : (Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰),
        volume {r : ℝ | (p, r) ∈ C₁} ≤ ENNReal.ofReal (c * Real.cos x)⁻¹ * F (zp p) := fun p =>
      volume_pull hc0 hx hx1 (V := {r : ℝ | (zp p, r) ∈ C}) (measurable_prodMk_left hC)
    refine (lintegral_mono s1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (inv_nonneg.2 (mul_pos hc0 hcos).le)]
    refine mul_le_mul_right ?_ _
    have mW : Measurable fun p : (Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰) => F (zp p) := mF.comp measurable_zp
    have p1 : MeasurePreserving (Prod.map Prod.fst id : ((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰) → _)
        ((Jm K b β).prod ν') (((Jm K b β).map Prod.fst).prod ν') :=
      MeasurePreserving.prod ⟨measurable_fst, rfl⟩ (MeasurePreserving.id ν')
    let G : (Unit → ℝ) × ((Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰)) → ℝ≥0∞ := fun a =>
      F (zp ((fun p => a.2.1 p + β * a.1 ()), a.2.2))
    have mG : Measurable G := mW.comp (p1.comp hmp).measurable
    have p2 : ∫⁻ a, G a ∂(gs Unit).prod ((gs (Pt K b)).prod ν')
        = ∫⁻ p, F (zp p) ∂((Jm K b β).map Prod.fst).prod ν' := (p1.comp hmp).lintegral_comp mW
    rw [← p2, lintegral_prod _ mG.aemeasurable]
    have e1 : ENNReal.ofReal W = ∫⁻ _ζ : Unit → ℝ, ENNReal.ofReal W ∂gs Unit := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [e1]
    refine lintegral_mono fun ζ => ?_
    have q1 := (mp_inst (K := K) (b := b) (β * ζ ()) ν).lintegral_comp mF
    have q2 := hlen (β * ζ ())
    change ∫⁻ q, F q ∂(sampleLaw K b (Pn (β * ζ ()))).prod ν ≤ _ at q2
    rw [← q1] at q2
    exact q2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.2 (mul_pos hc0 hcos).le) hW)).1 (h10.trans h11)

end core

lemma exists_small' {α ρ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hρ : ρ < 1) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ α + x < 1 ∧
      ρ * PriceOfTable.zq (α / 2) * √(1 + x ^ 2) * Real.exp (x ^ 2 / 2) / Real.cos x
        < PriceOfTable.zq ((α + x) / 2) / √(1 + x) := by
  have hz : 0 < PriceOfTable.zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  let G : ℝ → ℝ := fun x => PriceOfTable.zq ((α + x) / 2) / √(1 + x)
    - ρ * PriceOfTable.zq (α / 2) * √(1 + x ^ 2) * Real.exp (x ^ 2 / 2) / Real.cos x
  have c1 : ContinuousAt (fun x : ℝ => PriceOfTable.zq ((α + x) / 2)) 0 := by
    refine ContinuousAt.comp (g := PriceOfTable.zq) (f := fun x : ℝ => (α + x) / 2) ?_ (by fun_prop)
    simp only [add_zero]
    exact PriceOfTable.zq_continuousAt (by linarith) (by linarith)
  have c2 : ContinuousAt (fun x : ℝ => ρ * PriceOfTable.zq (α / 2) * √(1 + x ^ 2) * Real.exp (x ^ 2 / 2)) 0 := by fun_prop
  have c3 : ContinuousAt (fun x : ℝ => ρ * PriceOfTable.zq (α / 2) * √(1 + x ^ 2) * Real.exp (x ^ 2 / 2) / Real.cos x) 0 :=
    c2.div Real.continuous_cos.continuousAt (by simp)
  have hG : ContinuousAt G 0 := (c1.div (by fun_prop) (by simp)).sub c3
  have hG0 : 0 < G 0 := by
    change 0 < PriceOfTable.zq ((α + 0) / 2) / √(1 + 0)
      - ρ * PriceOfTable.zq (α / 2) * √(1 + 0 ^ 2) * Real.exp (0 ^ 2 / 2) / Real.cos 0
    norm_num
    nlinarith
  obtain ⟨d, hd, H⟩ := Metric.continuousAt_iff.1 hG (G 0) hG0
  obtain ⟨x, hx⟩ : ∃ x, x = min (d / 2) (min (1 / 2) ((1 - α) / 2)) := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  have x1 : x ≤ d / 2 := by rw [hx]; exact min_le_left _ _
  have x2 : x ≤ 1 / 2 := by rw [hx]; exact (min_le_right _ _).trans (min_le_left _ _)
  have x3 : x ≤ (1 - α) / 2 := by rw [hx]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨x, x0, by linarith, by linarith, ?_⟩
  have h2 := H (x := x) (by rw [Real.dist_eq, sub_zero, abs_of_pos x0]; linarith)
  rw [Real.dist_eq] at h2
  have h3 := (abs_lt.1 h2).1
  have h4 : 0 < G x := by linarith
  change 0 < PriceOfTable.zq ((α + x) / 2) / √(1 + x)
    - ρ * PriceOfTable.zq (α / 2) * √(1 + x ^ 2) * Real.exp (x ^ 2 / 2) / Real.cos x at h4
  linarith

theorem not_dataOn {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ N : ℕ, ∀ κ : Const, ∀ σ : ℝ, 0 ≤ σ → σ ≤ σ₀ → ∀ b, N ≤ b → ¬ DataOn κ Plain σ α ρ b := by
  obtain ⟨ρ', hρd⟩ : ∃ ρ', ρ' = max ρ 0 := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ' := by rw [hρd]; exact le_max_right _ _
  have hρ1 : ρ' < 1 := by rw [hρd]; exact max_lt hρ one_pos
  have hρρ : ρ ≤ ρ' := by rw [hρd]; exact le_max_left _ _
  have hz : 0 < PriceOfTable.zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, hx1, hαx, hxx⟩ := exists_small' h0 h1 hρ1
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = (1 / x + x)⁻¹ := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδd]; positivity
  have hδ1 : δ * (1 / x + x) ≤ 1 := by rw [hδd]; exact (inv_mul_cancel₀ (by positivity)).le
  refine ⟨δ * x, by positivity, max 2 ⌈1 / x ^ 2⌉₊, fun κ σ hσ0 hσ b hb H => ?_⟩
  have hb2 : 2 ≤ b := (le_max_left _ _).trans hb
  have hbx : 1 / x ^ 2 ≤ (b : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hb)
  obtain ⟨𝒰, _, ν, _, C, mC, G₀⟩ := H (nullInst κ b hb2 hx hδ.le hδ1 0) rfl
  have G : ∀ m : ℝ, Plain (nullInst κ b hb2 hx hδ.le hδ1 m) → σ ^ 2 ≤ ((nullSpec κ.T δ x κ.K b).toCV κ.T).s2 (Pn m) →
      1 - α ≤ dataCover (nullInst κ b hb2 hx hδ.le hδ1 m) ν C ∧ dataSize (nullInst κ b hb2 hx hδ.le hδ1 m) ν C
        ≤ ENNReal.ofReal (ρ * trueWidth (nullInst κ b hb2 hx hδ.le hδ1 m) α) := fun m =>
    @G₀ (Pn m) (inferInstanceAs (IsProbabilityMeasure (Pn m))) (null_hyp κ b hx hδ.le hδ1 (Pn m))
  have hK : 0 < κ.K := lt_of_lt_of_le two_pos κ.two_le_K
  have hK1 : (1 : ℝ) ≤ κ.K := by exact_mod_cast hK
  obtain ⟨n, hn⟩ : ∃ n, n = (κ.K : ℝ) * b := ⟨_, rfl⟩
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hn0 : 0 < n := by rw [hn]; positivity
  have hnb : (b : ℝ) ≤ n := by rw [hn]; nlinarith
  obtain ⟨s, hs⟩ : ∃ s, s = √n := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 hn0
  have key : ∀ m : ℝ,
      1 - α ≤ ((sampleLaw κ.K b (Pn m)).prod ν).real {q | (q, tg δ x m) ∈ C} ∧
      ∫⁻ q, volume {r : ℝ | (q, r) ∈ C} ∂(sampleLaw κ.K b (Pn m)).prod ν
        ≤ ENNReal.ofReal (ρ' * (2 * PriceOfTable.zq (α / 2) * (δ * √(1 + x ^ 2) / s))) := by
    intro m
    obtain ⟨v1, v2⟩ := var_psi hx hδ.le hδ1 m
    have dD := null_Dn (T := κ.T) (b := b) hK hx hδ.le hδ1 m
    have dC := null_Cn (T := κ.T) (K := κ.K) (b := b) (δ := δ) (x := x) m
    have dS : ((nullSpec κ.T δ x κ.K b).toCV κ.T).s2 (Pn m) = ∫ z, (psi δ x z - tg δ x m) ^ 2 ∂Pn m := by
      have h2 := (s2_decomp κ.two_le_K (by omega : 1 ≤ b) (Pn m) ((nullSpec κ.T δ x κ.K b).toCV κ.T)
        (cond_bdd κ (nullInst κ b hb2 hx hδ.le hδ1 m))).1
      rw [h2, dC, dD, add_zero]
    have hpl : Plain (nullInst κ b hb2 hx hδ.le hδ1 m) :=
      ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    obtain ⟨g1, g2⟩ := G m hpl (by
      rw [dS]
      refine (pow_le_pow_left₀ hσ0 hσ 2).trans (le_trans (le_of_eq ?_) v1)
      ring)
    constructor
    · have e1 : dataCover (nullInst κ b hb2 hx hδ.le hδ1 m) ν C
          = ((sampleLaw κ.K b (Pn m)).prod ν).real {q | (q, tg δ x m) ∈ C} := by
        change ((sampleLaw κ.K b (Pn m)).prod ν).real
          {q | (q, ((nullSpec κ.T δ x κ.K b).toCV κ.T).Rbar (Pn m) q.1) ∈ C} = _
        simp only [null_Rbar hK hx hδ.le hδ1 m]
      rw [← e1]; exact g1
    · refine le_trans g2 (ENNReal.ofReal_le_ofReal ?_)
      have e2 : trueWidth (nullInst κ b hb2 hx hδ.le hδ1 m) α
          = 2 * PriceOfTable.zq (α / 2) * √((∫ z, (psi δ x z - tg δ x m) ^ 2 ∂Pn m) / n) := by
        change 2 * PriceOfTable.zq (α / 2) * √(((nullSpec κ.T δ x κ.K b).toCV κ.T).s2 (Pn m) / ((κ.K : ℝ) * b)) = _
        rw [dS, hn]
      rw [e2]
      have e3 : √((∫ z, (psi δ x z - tg δ x m) ^ 2 ∂Pn m) / n) ≤ δ * √(1 + x ^ 2) / s := by
        rw [Real.sqrt_div' _ hn0.le, ← hs]
        refine div_le_div_of_nonneg_right ?_ hs0.le
        refine (Real.sqrt_le_sqrt v2).trans (le_of_eq ?_)
        rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
      have e4 := Real.sqrt_nonneg ((∫ z, (psi δ x z - tg δ x m) ^ 2 ∂Pn m) / n)
      gcongr
  have hW : 0 ≤ ρ' * (2 * PriceOfTable.zq (α / 2) * (δ * √(1 + x ^ 2) / s)) := by positivity
  have hcore := size_core hn hn0 hx hx1.le hδ hW ν mC (fun m => (key m).1) fun m => (key m).2
  have t1 : 1 / (x * n) ≤ x := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ n * x ^ 2 := by rw [← div_le_iff₀ (by positivity)]; exact hbx.trans hnb
    nlinarith
  have t2 : PriceOfTable.zq ((α + x) / 2) ≤ PriceOfTable.zq ((α + 1 / (x * n)) / 2) :=
    zq_anti (by have : 0 < 1 / (x * n) := by positivity
                linarith) (by linarith) (by linarith)
  obtain ⟨q, hq⟩ : ∃ q, q = √(1 + x) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact Real.sqrt_pos.2 (by linarith)
  have t3 : √(1 / (n * (1 + x))) = 1 / (s * q) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_mul hn0.le, ← hs, ← hq]
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (x ^ 2 / 2) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have t4 : Real.exp (-(x ^ 2 / 2)) = E⁻¹ := by rw [hE, Real.exp_neg]
  obtain ⟨y, hy⟩ : ∃ y, y = Real.cos x := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; exact Real.cos_pos_of_le_one (by rw [abs_of_pos hx]; exact hx1.le)
  rw [t3, t4, ← hy] at hcore
  have t5 : 2 * (1 / (s * q)) * PriceOfTable.zq ((α + x) / 2)
      ≤ (δ * E⁻¹ * y)⁻¹ * (ρ' * (2 * PriceOfTable.zq (α / 2) * (δ * √(1 + x ^ 2) / s))) :=
    (mul_le_mul_of_nonneg_left t2 (by positivity)).trans hcore
  have t6 : 2 * (1 / (s * q)) * PriceOfTable.zq ((α + x) / 2) = 2 / s * (PriceOfTable.zq ((α + x) / 2) / q) := by
    field_simp
  have t7 : (δ * E⁻¹ * y)⁻¹ * (ρ' * (2 * PriceOfTable.zq (α / 2) * (δ * √(1 + x ^ 2) / s)))
      = 2 / s * (ρ' * PriceOfTable.zq (α / 2) * √(1 + x ^ 2) * E / y) := by
    field_simp
  rw [t6, t7] at t5
  have t8 := le_of_mul_le_mul_left t5 (by positivity)
  rw [← hq, ← hE, ← hy] at hxx
  linarith

theorem data_lower {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ N : ℕ, ∀ κ : Const, ∀ b, N ≤ b → ∃ I₀ : Inst.{0} κ, I₀.b = b ∧
      ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (C : Set (((Pt κ.K I₀.b → I₀.Z) × 𝒰) × ℝ)), MeasurableSet C →
        ∃ (P : Measure I₀.Z) (_ : IsProbabilityMeasure P) (h : GDHyp I₀.S P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp),
          Plain (swap I₀ P h) ∧ σ₀ ^ 2 ≤ (swap I₀ P h).cv.s2 P ∧
          (1 - α ≤ dataCover (swap I₀ P h) ν C →
            ENNReal.ofReal (ρ * trueWidth (swap I₀ P h) α) < dataSize (swap I₀ P h) ν C) := by
  obtain ⟨σ₀, hσ₀, N, H⟩ := not_dataOn h0 h1 hρ
  refine ⟨σ₀, hσ₀, N, fun κ b hb => ?_⟩
  by_contra hcon
  refine H κ σ₀ hσ₀.le le_rfl b hb fun I₀ hI => ?_
  by_contra hno
  refine hcon ⟨I₀, hI, fun 𝒰 m𝒰 ν hν C mC => ?_⟩
  by_contra hP
  exact hno ⟨𝒰, m𝒰, ν, hν, C, mC, fun P hP' hh hpl hs => by
    by_contra hbad
    exact hP ⟨P, hP', hh, hpl, hs, fun hc => lt_of_not_ge fun hle => hbad ⟨hc, hle⟩⟩⟩

/-- For methods that see the whole sample and report arbitrary measurable confidence sets, the
price in units of the true width is exactly 1, for every table of constants (any number of folds
`K ≥ 2`, any number of steps `T`), every `α ∈ (0,1)` and every subclass that contains plain
gradient descent. -/
theorem price_data (κ : Const) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {𝒞 : Inst.{0} κ → Prop} (hP : ∀ I, Plain I → 𝒞 I) :
    priceData κ 𝒞 α = 1 := by
  refine sInf_eq_of (fun ρ hρ => ?_) fun ρ hρ σ hσ => ?_
  · by_contra hlt
    obtain ⟨σ₀, hσ₀, N₁, H₁⟩ := not_dataOn h0 h1 (not_le.1 hlt)
    obtain ⟨N₂, H₂⟩ := hρ σ₀ hσ₀
    exact H₁ κ σ₀ hσ₀.le le_rfl (max N₁ N₂) (le_max_left _ _) (dataOn_sub hP (H₂ _ (le_max_right _ _)))
  · obtain ⟨N, H⟩ := dataOn_upper κ hσ h0 h1 hρ
    exact ⟨N, fun b hb => dataOn_sub (fun _ _ => trivial) (H b hb)⟩

theorem table_and_data_one_step (K : ℕ) (hK : 2 ≤ K) {κ : Const} (hκ : Below (κU K 1 hK) κ) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) {𝒞 : Inst.{0} κ → Prop} (hP : ∀ I, Plain I → 𝒞 I) : priceTab κ 𝒞 α = √2 ∧ priceData κ 𝒞 α = 1 :=
  ⟨(two_prices_one_step K hK hκ h0 h1 hP).1, price_data κ h0 h1 hP⟩

end NetPrice
