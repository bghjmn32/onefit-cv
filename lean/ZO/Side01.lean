import ZO.Price01
import ZO.Iic01
import PriceLean.Class
/-! # Sequences of classification problems belong to the class -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

/-- Five conditions on a population at fold size `b`, all with error `κ`; `v` is the limiting
variance in units of `λ`. -/
structure SideOK (K b : ℕ) (v : ℝ≥0) (κ : ℝ) {Z : Type} [MeasurableSpace Z] (ℓ : Rule Z) (P : Measure Z) : Prop where
  up : ∀ x : ℝ, (sampleLaw K b P).real {y | th K b * (K * b) * (Rhat (lossTable ℓ y) - Rbar ℓ P y) ≤ x}
    ≤ (gaussianReal 0 v).real (Iic (x + κ)) + κ
  lo : ∀ x : ℝ, (gaussianReal 0 v).real (Iic (x - κ))
    ≤ (sampleLaw K b P).real {y | th K b * (K * b) * (Rhat (lossTable ℓ y) - Rbar ℓ P y) ≤ x} + κ
  dn : |Dn K b ℓ P - lam b| ≤ κ * lam b
  sn : |Dn K b ℓ P + Cn K b ℓ P - v * lam b| ≤ κ * lam b
  dh : (sampleLaw K b P).real {x | κ * lam b < |Dhat (lossTable ℓ x) - lam b|} ≤ κ

lemma dh_num {K b : ℕ} (hK : 2 ≤ K) (hb : 0 < b) {κ : ℝ} (k0 : 0 < κ) (h1 : 14 * (rr b)⁻¹ ≤ κ)
    (h2 : 24 * K * (rr b)⁻¹ ≤ κ * (κ / 2)) (h3 : (rr b)⁻¹ ≤ κ / 2) {Z : Type} [MeasurableSpace Z] {ℓ : Rule Z} {P : Measure Z}
    [IsProbabilityMeasure P]
    (H : ∀ c y : ℝ, 0 < c → 0 < y →
      (sampleLaw K b P).real {x | 6 * y + 4 * pr K b ^ 2 + 2 * pr K b / b < |Dhat (lossTable ℓ x) - pr K b|}
        ≤ K * (((b * pr K b / c + c) / 2 + b * del b) / b / y) + epsN K b) :
    (sampleLaw K b P).real {x | κ * lam b < |Dhat (lossTable ℓ x) - lam b|} ≤ κ := by
  obtain ⟨dl, ll, _, eN, _⟩ := rates hK hb
  have r1 := one_le_rr hb
  have r0 : 0 < rr b := by linarith
  have ρ0 : 0 < (rr b)⁻¹ := inv_pos.2 r0
  have l0 := lam_pos hb
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have p0 := pr_nonneg K b
  have ple := pr_le_lam K b
  have pge := pr_ge (K := K) hb
  have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have y0 : 0 < κ * lam b / 12 := by positivity
  have h := H (rr b ^ 2) (κ * lam b / 12) (by positivity) y0
  have l2 : lam b ^ 2 ≤ lam b * (rr b)⁻¹ := by rw [sq]; exact mul_le_mul_of_nonneg_left ll l0.le
  have binv : (b : ℝ)⁻¹ ≤ (rr b)⁻¹ := by rw [← rr_pow b]; exact inv_anti₀ r0 (le_self_pow₀ r1 (by norm_num))
  have p2 : pr K b ^ 2 ≤ lam b ^ 2 := pow_le_pow_left₀ p0 ple 2
  have pb : 2 * pr K b / b ≤ 2 * (lam b * (rr b)⁻¹) := by
    rw [mul_div_assoc, div_eq_mul_inv]
    have : pr K b * (b : ℝ)⁻¹ ≤ lam b * (rr b)⁻¹ := mul_le_mul ple binv (by positivity) l0.le
    linarith
  have kl : 14 * (lam b * (rr b)⁻¹) ≤ κ * lam b := by
    calc 14 * (lam b * (rr b)⁻¹) = 14 * (rr b)⁻¹ * lam b := by ring
      _ ≤ κ * lam b := mul_le_mul_of_nonneg_right h1 l0.le
  have sub : {x : Pt K b → Z | κ * lam b < |Dhat (lossTable ℓ x) - lam b|}
      ⊆ {x | 6 * (κ * lam b / 12) + 4 * pr K b ^ 2 + 2 * pr K b / b < |Dhat (lossTable ℓ x) - pr K b|} := fun x hx => by
    have hx' : κ * lam b < |Dhat (lossTable ℓ x) - lam b| := hx
    have tri := abs_sub_le (Dhat (lossTable ℓ x)) (pr K b) (lam b)
    have pl : |pr K b - lam b| ≤ lam b ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (lam b)]
    show 6 * (κ * lam b / 12) + 4 * pr K b ^ 2 + 2 * pr K b / b < |Dhat (lossTable ℓ x) - pr K b|
    linarith
  refine (measureReal_mono sub (measure_ne_top _ _)).trans (h.trans ?_)
  have bp : (b : ℝ) * pr K b ≤ rr b ^ 4 := b_pr_le hb
  have q1 : (b * pr K b / rr b ^ 2 + rr b ^ 2) / 2 + b * del b ≤ 2 * rr b ^ 3 := by
    have e1 : b * pr K b / rr b ^ 2 ≤ rr b ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; calc _ ≤ rr b ^ 4 := bp
        _ = _ := by ring
    have e2 : (b : ℝ) * del b = rr b ^ 3 := by
      unfold del; rw [show (b : ℝ) = rr b ^ 8 from (rr_pow b).symm]; field_simp
    have e3 : rr b ^ 2 ≤ rr b ^ 3 := pow_le_pow_right₀ r1 (by norm_num)
    rw [e2]; linarith
  have q2 : ((b * pr K b / rr b ^ 2 + rr b ^ 2) / 2 + b * del b) / b / (κ * lam b / 12) ≤ 24 * (rr b)⁻¹ / κ := by
    calc _ ≤ 2 * rr b ^ 3 / b / (κ * lam b / 12) := by gcongr
      _ = 24 * (rr b)⁻¹ / κ := by
          unfold lam; rw [show (b : ℝ) = rr b ^ 8 from (rr_pow b).symm]; field_simp; norm_num
  have q3 : (K : ℝ) * (24 * (rr b)⁻¹ / κ) ≤ κ / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ k0]; linarith
  have q4 : epsN K b ≤ κ / 2 := (eN.trans (mul_le_of_le_one_left ρ0.le (lam_le_one b))).trans h3
  have q5 := mul_le_mul_of_nonneg_left q2 K0.le
  linarith

theorem side_ev {K : ℕ} (hK : 2 ≤ K) {κ : ℝ} (k0 : 0 < κ) : ∀ᶠ b : ℕ in atTop,
    ∀ {Z : Type} [MeasurableSpace Z] (ℓ : Rule Z) (P₀ P₁ : Measure Z) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁],
      Real2 K b (qq K b) (del b) (epsN K b) ℓ P₀ P₁ → SideOK K b 1 κ ℓ P₀ ∧ SideOK K b (vH K) κ ℓ P₁ := by
  have t1 : Tendsto (fun b => (14 + 24 * K * (2 / κ) + 2) * (rr b ^ 1)⁻¹) atTop (𝓝 0) := by
    simpa using (rinv_tendsto (k := 1) (by norm_num)).const_mul (14 + 24 * K * (2 / κ) + 2 : ℝ)
  have small := t1.eventually (ge_mem_nhds k0)
  have hmu : ∀ᶠ b : ℕ in atTop, |mu K b - muLim K| ≤ κ / 3 := by
    filter_upwards [Metric.tendsto_nhds.1 (mu_tendsto hK) (κ / 3) (by positivity)] with b hb
    exact (Real.dist_eq _ _ ▸ hb).le
  filter_upwards [small, hmu, big_ev hK k0 k0 (show muLim K < muLim K + 1 by linarith),
    dc_ev hK (show 0 < κ / 3 by positivity), eventually_ge_atTop 2] with b hs hm B dc hb2
  intro Z _ ℓ P₀ P₁ _ _ r
  obtain ⟨D0, D1, C0, C1⟩ := dc ℓ P₀ P₁ r
  obtain ⟨_, _, _, _, eN0⟩ := rates hK B.hb
  have l0 := lam_pos B.hb
  have ρ0 : 0 < (rr b)⁻¹ := inv_pos.2 (by linarith [one_le_rr B.hb])
  have K0 : 0 < K := by omega
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have h := B.par
  have er := B.err
  have p0 := pp_nonneg (K := K) (b := b) h.q0 h.q1
  have p1 : pp K b (qq K b) ≤ 1 := pr_le_one K b
  have x1 : 0 ≤ K * (rr b ^ 2 + 1) / (del b * (b + 1)) := by have := h.d0; positivity
  have x2 : 0 ≤ K * b * del b * pp K b (qq K b) := by have := h.d0; positivity
  have x3 : 0 ≤ 9 * (th K b ^ 2 * K ^ 2 * b * (mm K b * qq K b) ^ 2) / κ ^ 2 := by positivity
  have x4 : (9 : ℝ) * 0 / κ ^ 2 = 0 := by simp
  have tv0 := r.tv0
  have tv1 := r.tv1
  rw [idLaw_false] at tv0
  rw [idLaw_true] at tv1
  unfold errT at er
  rw [pow_one] at hs
  have s1 : (14 + 24 * K * (2 / κ) + 2) * (rr b)⁻¹ = 14 * (rr b)⁻¹ + 24 * K * (rr b)⁻¹ * (2 / κ) + 2 * (rr b)⁻¹ := by ring
  rw [s1] at hs
  have s2 : 0 ≤ 24 * K * (rr b)⁻¹ * (2 / κ) := by positivity
  have s3 : 24 * K * (rr b)⁻¹ ≤ κ * (κ / 2) := by
    have : 24 * K * (rr b)⁻¹ * (2 / κ) ≤ κ := by linarith
    have e : 24 * K * (rr b)⁻¹ * (2 / κ) = 24 * K * (rr b)⁻¹ / (κ / 2) := by field_simp
    rwa [e, div_le_iff₀ (by positivity)] at this
  refine ⟨?_, ?_⟩
  · have dist := dist_side h.easy K0 B.hb p0 h.θ0 h.d0.le h.d1 h.η0 h.hsm r.meas r.risk0 tv0
    refine ⟨fun x => (dist x).1.trans ?_, fun x => (dist x).2.trans ?_, by nlinarith, ?_, ?_⟩
    · rw [x4]; linarith
    · rw [x4]; linarith
    · have e : ((1 : ℝ≥0) : ℝ) = 1 := rfl
      rw [e, one_mul]
      have := abs_add_le (Dn K b ℓ P₀ - lam b) (Cn K b ℓ P₀)
      have e2 : Dn K b ℓ P₀ - lam b + Cn K b ℓ P₀ = Dn K b ℓ P₀ + Cn K b ℓ P₀ - lam b := by ring
      rw [e2] at this
      nlinarith
    · exact dh_num hK B.hb k0 (by linarith) s3 (by linarith) fun c y hc hy =>
        Dhat_side h.easy K0 hb2 p0 p1 h.d0.le r.meas r.risk0 tv0 hc hy
  · have dist := dist_side h.hard K0 B.hb p0 h.θ0 h.d0.le h.d1 h.η0 h.hsm r.meas r.risk1 tv1
    refine ⟨fun x => (dist x).1.trans ?_, fun x => (dist x).2.trans ?_, by nlinarith, ?_, ?_⟩
    · linarith
    · linarith
    · rw [vH_coe hK]
      have h1 : |mu K b * lam b - muLim K * lam b| ≤ κ / 3 * lam b := by
        rw [← sub_mul, abs_mul, abs_of_pos l0]; exact mul_le_mul_of_nonneg_right hm l0.le
      rw [abs_le] at D1 C1 h1 ⊢
      constructor <;> linarith [D1.1, D1.2, C1.1, C1.2, h1.1, h1.2]
    · exact dh_num hK B.hb k0 (by linarith) s3 (by linarith) fun c y hc hy =>
        Dhat_side h.hard K0 hb2 p0 p1 h.d0.le r.meas r.risk1 tv1 hc hy

lemma normal_cont {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ κ > 0, ∀ s h : ℝ, |s - v| ≤ κ → |h| ≤ κ → |(gaussianReal 0 v).real (Iic (t * √s + h)) - Phi t| ≤ e := by
  have s0 : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  let F : ℝ × ℝ → ℝ := fun x => Phi ((t * √x.1 + x.2) / √(v : ℝ))
  have cF : ContinuousAt F ((v : ℝ), 0) := by
    refine Phi_continuous.continuousAt.comp ?_
    have : Continuous fun x : ℝ × ℝ => (t * √x.1 + x.2) / √(v : ℝ) := by fun_prop
    exact this.continuousAt
  have F0 : F ((v : ℝ), 0) = Phi t := by
    simp only [F, add_zero]; rw [mul_div_assoc, div_self s0.ne', mul_one]
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.continuousAt_iff.1 cF e he
  refine ⟨ρ / 2, by positivity, fun s h hs hh => ?_⟩
  have d : dist (s, h) ((v : ℝ), 0) < ρ := by
    rw [Prod.dist_eq]; simp only [Real.dist_eq, sub_zero]
    exact max_lt (by linarith) (by linarith)
  have := hρ d
  rw [F0, Real.dist_eq] at this
  rw [gauss_Iic hv]
  exact this.le

theorem inClass_of_side {K : ℕ} (hK : 2 ≤ K) {v : ℝ≥0} (hv : v ≠ 0) {b : ℕ → ℕ} (size : Tendsto b atTop atTop)
    (two : ∀ m, 2 ≤ b m) {Z : ℕ → Type} [∀ m, MeasurableSpace (Z m)] {ℓ : ∀ m, Rule (Z m)} {P : ∀ m, Measure (Z m)}
    (prob : ∀ m, IsProbabilityMeasure (P m)) (meas : ∀ m, Measurable (lossTable (K := K) (b := b m) (ℓ m)))
    (h01 : ∀ m S z, ℓ m S z = 0 ∨ ℓ m S z = 1) (posD : ∀ m, 0 < Dn K (b m) (ℓ m) (P m))
    (posS : ∀ m, 0 < Dn K (b m) (ℓ m) (P m) + Cn K (b m) (ℓ m) (P m))
    (side : ∀ κ : ℝ, 0 < κ → ∀ᶠ m in atTop, SideOK K (b m) v κ (ℓ m) (P m)) : InClass K b ℓ P where
  prob := prob
  size := size
  two := two
  meas := meas
  sq m p := by
    have := prob m
    refine MemLp.of_bound ((measurable_pi_apply p).comp (meas m)).aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    rcases h01 m (trainSet x p.1) (x p) with h | h
    · rw [show lossTable (ℓ m) x p = 0 from h]; simp
    · rw [show lossTable (ℓ m) x p = 1 from h]; simp
  posD := posD
  posS := posS
  consistent s hs := by
    refine Metric.tendsto_nhds.2 fun e he => ?_
    obtain ⟨κ, k0, k1, k2, k3⟩ : ∃ κ > 0, κ ≤ e / 2 ∧ κ ≤ 1 / 2 ∧ κ ≤ s / 4 :=
      ⟨min (e / 2) (min (1 / 2) (s / 4)), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    filter_upwards [side κ k0] with m h
    have := prob m
    have l0 := lam_pos (show 0 < b m by have := two m; omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    refine lt_of_le_of_lt ((measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans h.dh) (by linarith)
    have hx' : s * Dn K (b m) (ℓ m) (P m) < |Dhat (lossTable (ℓ m) x) - Dn K (b m) (ℓ m) (P m)| := hx
    have tri := abs_sub_le (Dhat (lossTable (ℓ m) x)) (lam (b m)) (Dn K (b m) (ℓ m) (P m))
    have d1 := h.dn
    have d2 := abs_le.1 d1
    rw [abs_sub_comm (lam (b m))] at tri
    show κ * lam (b m) < |Dhat (lossTable (ℓ m) x) - lam (b m)|
    have k4 : κ * lam (b m) ≤ 1 / 2 * lam (b m) := mul_le_mul_of_nonneg_right k2 l0.le
    have k5 : κ * lam (b m) ≤ s / 4 * lam (b m) := mul_le_mul_of_nonneg_right k3 l0.le
    have d3 : lam (b m) / 2 ≤ Dn K (b m) (ℓ m) (P m) := by linarith [d2.1]
    have d4 := mul_le_mul_of_nonneg_left d3 hs.le
    linarith
  normal t := by
    refine Metric.tendsto_nhds.2 fun e he => ?_
    obtain ⟨κ', k', H⟩ := normal_cont hv t (show 0 < e / 4 by positivity)
    obtain ⟨κ, k0, k1, k2⟩ : ∃ κ > 0, κ ≤ κ' ∧ κ ≤ e / 4 := ⟨min κ' (e / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
    filter_upwards [side κ k0] with m h
    have hb : 0 < b m := by have := two m; omega
    have l0 := lam_pos hb
    have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have b0 : (0 : ℝ) < b m := by exact_mod_cast hb
    have θ0 := th_pos hK hb
    set S := Dn K (b m) (ℓ m) (P m) + Cn K (b m) (ℓ m) (P m) with hS
    have near : |S / lam (b m) - v| ≤ κ' := by
      have e : S / lam (b m) - v = (S - v * lam (b m)) / lam (b m) := by field_simp
      rw [e, abs_div, abs_of_pos l0, div_le_iff₀ l0]
      exact h.sn.trans (mul_le_mul_of_nonneg_right k1 l0.le)
    have ev : {x : Pt K (b m) → Z m | Rhat (lossTable (ℓ m) x) - Rbar (ℓ m) (P m) x ≤ t * √(S / ((K : ℝ) * b m))}
        = {y : Pt K (b m) → Z m | th K (b m) * (K * b m) * (Rhat (lossTable (ℓ m) y) - Rbar (ℓ m) (P m) y) ≤ t * √(S / lam (b m))} := by
      ext x
      have c0 : 0 < th K (b m) * (K * b m) := by positivity
      simp only [mem_ofPred_eq]
      rw [← scale_eq hK hb S, show t * (th K (b m) * (K * b m) * √(S / (K * b m)))
        = th K (b m) * (K * b m) * (t * √(S / (K * b m))) by ring]
      exact (mul_le_mul_iff_right₀ c0).symm
    rw [ev, Real.dist_eq]
    have u := h.up (t * √(S / lam (b m)))
    have l := h.lo (t * √(S / lam (b m)))
    have u' := abs_le.1 (H (S / lam (b m)) κ near (by rw [abs_of_pos k0]; exact k1))
    have l' := abs_le.1 (H (S / lam (b m)) (-κ) near (by rw [abs_neg, abs_of_pos k0]; exact k1))
    rw [← sub_eq_add_neg] at l'
    rw [abs_lt]; constructor <;> linarith [u'.1, u'.2, l'.1, l'.2]

end PriceOfTable.ZO
