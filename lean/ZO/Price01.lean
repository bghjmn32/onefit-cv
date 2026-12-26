import ZO.Wrap01
import ZO.DC01
import ZO.Suff01
/-! # The price for the misclassification loss -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

lemma scale_eq {K b : ℕ} (hK : 2 ≤ K) (hb : 0 < b) (D : ℝ) :
    th K b * (K * b) * √(D / (K * b)) = √(D / lam b) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have r0 : 0 < rr b := by linarith [one_le_rr hb]
  have t0 := th_nonneg K b
  have e : th K b * (K * b) = √((th K b * (K * b)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
  rw [e, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  rw [mul_pow, th_sq]
  unfold lam
  have hbr : (b : ℝ) = rr b ^ 8 := (rr_pow b).symm
  rw [hbr]
  field_simp

lemma sqrt_near {x κ : ℝ} (hx : |x - 1| ≤ κ) : |√x - 1| ≤ κ := by
  rcases le_or_gt 0 x with h | h
  · refine le_trans ?_ hx
    have s0 := Real.sqrt_nonneg x
    have e : x - 1 = (√x - 1) * (√x + 1) := by nlinarith [Real.mul_self_sqrt h]
    rw [e, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ √x + 1 by linarith)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  · rw [Real.sqrt_eq_zero_of_nonpos h.le]
    rw [abs_le] at hx
    rw [abs_le]; constructor <;> linarith [hx.1]

lemma low_cont {v : ℝ≥0} {α η η₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (h₀ : η₀ < η * zq (α / 2)) :
    ∃ κ > 0, ∀ g m e : ℝ, |g - 1| ≤ κ → |m - √(v : ℝ)| ≤ κ → |e| ≤ κ →
      α + e < 1 ∧ (m - η) * (2 * zq (α / 2) * g) + 2 * η₀ ≤ 2 * √(v : ℝ) * zq ((α + e) / 2) := by
  set z := zq (α / 2) with hz
  set s := √(v : ℝ) with hs
  let F : ℝ × ℝ × ℝ → ℝ := fun x => 2 * s * zq ((α + x.2.2) / 2) - ((x.2.1 - η) * (2 * z * x.1) + 2 * η₀)
  have cz : ContinuousAt (fun x : ℝ × ℝ × ℝ => zq ((α + x.2.2) / 2)) (1, s, 0) := by
    have c1 : ContinuousAt zq ((α + 0) / 2) := zq_continuousAt (by linarith) (by linarith)
    have c2 : ContinuousAt (fun x : ℝ × ℝ × ℝ => (α + x.2.2) / 2) (1, s, 0) := by fun_prop
    exact ContinuousAt.comp (f := fun x : ℝ × ℝ × ℝ => (α + x.2.2) / 2) (g := zq) c1 c2
  have cF : ContinuousAt F (1, s, 0) := by
    have c3 : ContinuousAt (fun x : ℝ × ℝ × ℝ => (x.2.1 - η) * (2 * z * x.1) + 2 * η₀) (1, s, 0) := by fun_prop
    exact (cz.const_mul (2 * s)).sub c3
  have F0 : 0 < F (1, s, 0) := by
    simp only [F, add_zero]
    rw [← hz]; nlinarith
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff.1 (cF.eventually (lt_mem_nhds F0))
  refine ⟨min (ρ / 2) ((1 - α) / 2), by have : 0 < 1 - α := by linarith
                                        positivity, fun g m e hg hm he => ?_⟩
  have h1 := min_le_left (ρ / 2) ((1 - α) / 2)
  have h2 := min_le_right (ρ / 2) ((1 - α) / 2)
  have d : dist (g, m, e) (1, s, 0) < ρ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero]
    refine max_lt (by linarith) (max_lt (by linarith) (by linarith))
  have f := hρ d
  simp only [F] at f
  exact ⟨by have := (abs_le.1 he).2; linarith, by linarith⟩

lemma up_cont {v : ℝ≥0} (hv : v ≠ 0) {α η η₀ : ℝ} (hα : 0 < α) (hα1 : α < 1) (h₀ : η₀ < η * zq (α / 2)) :
    ∃ κ > 0, ∀ g m e : ℝ, |g - 1| ≤ κ → |m - √(v : ℝ)| ≤ κ → e ≤ κ →
      0 ≤ (m + η) * (zq (α / 2) * g) - η₀ ∧
      1 - α + e ≤ (gaussianReal 0 v).real
        (Icc (-((m + η) * (zq (α / 2) * g) - η₀)) ((m + η) * (zq (α / 2) * g) - η₀)) := by
  have z0 : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  set z := zq (α / 2) with hz
  have s0 : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  set s := √(v : ℝ) with hs
  obtain ⟨T, hT1, hT2⟩ := exists_between (show s * z < (s + η) * (z * 1) - η₀ by nlinarith)
  have c1 : ContinuousAt (fun β => s * zq β) (α / 2) := (zq_continuousAt (by linarith) (by linarith)).const_mul s
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff.1 (c1.eventually (gt_mem_nhds (show s * zq (α / 2) < T from hT1)))
  set β := α / 2 - min (ρ / 2) (α / 4) with hβ
  have m1 := min_le_left (ρ / 2) (α / 4)
  have m2 := min_le_right (ρ / 2) (α / 4)
  have m0 : 0 < min (ρ / 2) (α / 4) := by positivity
  have b0 : 0 < β := by rw [hβ]; linarith
  have b1 : β < 1 / 2 := by rw [hβ]; linarith
  have hb : s * zq β < T := hρ (by rw [Real.dist_eq, hβ, sub_sub_cancel_left, abs_neg, abs_of_pos m0]; linarith)
  have zb : 0 < zq β := zq_pos_iff.2 ⟨b0, b1⟩
  have c2 : ContinuousAt (fun x : ℝ × ℝ => (x.2 + η) * (z * x.1) - η₀) (1, s) := by fun_prop
  obtain ⟨ρ', ρ0', hρ'⟩ := Metric.eventually_nhds_iff.1 (c2.eventually (lt_mem_nhds hT2))
  refine ⟨min (ρ' / 2) (α - 2 * β), lt_min (by linarith) (by rw [hβ]; linarith), fun g m e hg hm he => ?_⟩
  have h1 := min_le_left (ρ' / 2) (α - 2 * β)
  have h2 := min_le_right (ρ' / 2) (α - 2 * β)
  have d : dist (g, m) (1, s) < ρ' := by
    rw [Prod.dist_eq]
    simp only [Real.dist_eq]
    exact max_lt (by linarith) (by linarith)
  have f := hρ' d
  simp only at f
  have y0 : s * zq β ≤ (m + η) * (z * g) - η₀ := by linarith
  refine ⟨le_trans (by positivity) y0, ?_⟩
  have mass : (gaussianReal 0 v).real (Icc (-(s * zq β)) (s * zq β)) = 1 - 2 * β := by
    rw [measureReal_def, gauss_central_mass hv b0 b1, ENNReal.toReal_ofReal (by linarith)]
  calc 1 - α + e ≤ 1 - 2 * β := by linarith
    _ = (gaussianReal 0 v).real (Icc (-(s * zq β)) (s * zq β)) := mass.symm
    _ ≤ _ := measureReal_mono (Icc_subset_Icc (neg_le_neg y0) y0) (measure_ne_top _ _)

/-- The conclusions in one place: a classification rule `f`, an easy population `P₀`, a hard
population `P₁`, `K` folds of `b` points, level `1-α`, error `η`. -/
structure TablePrice (K b : ℕ) (α η : ℝ) {X : Type} [MeasurableSpace X] (f : Clf X) (P₀ P₁ : Measure (X × Bool)) :
    Prop where
  /-- both populations are probability laws, and the loss table and the fold risks are measurable -/
  prob₀ : IsProbabilityMeasure P₀
  prob₁ : IsProbabilityMeasure P₁
  meas : Measurable (lossTable (K := K) (b := b) (err01 f))
  risk₀ : Measurable (foldRisk (K := K) (b := b) (err01 f) P₀)
  risk₁ : Measurable (foldRisk (K := K) (b := b) (err01 f) P₁)
  /-- both values of `D` are positive and differ by a relative error of at most `η` -/
  D_pos₀ : 0 < Dn K b (err01 f) P₀
  D_pos₁ : 0 < Dn K b (err01 f) P₁
  D_near : |Dn K b (err01 f) P₁ - Dn K b (err01 f) P₀| ≤ η * Dn K b (err01 f) P₀
  /-- `C ≈ 0` on the easy side and `C ≈ μ_{K,b}·D` on the hard side -/
  C_easy : |Cn K b (err01 f) P₀| ≤ η * Dn K b (err01 f) P₀
  C_hard : |Cn K b (err01 f) P₁ - mu K b * Dn K b (err01 f) P₁| ≤ η * Dn K b (err01 f) P₁
  /-- the lower bound: every measurable interval that reads only the loss table (possibly with an
  independent seed) and has coverage at least `1-α` on the hard side has expected width at least
  `(√(1+μ_{K,b})-η)·2z_{α/2}√(D/n)` on the easy side -/
  lower : ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (A B : (Pt K b → ℝ) × 𝒰 → ℝ),
    Measurable A → Measurable B →
    1 - α ≤ coverage K b (err01 f) P₁ ν {x | A x.1 ≤ x.2 ∧ x.2 ≤ B x.1} →
    ENNReal.ofReal ((√(1 + mu K b) - η) * (2 * zq (α / 2) * √(Dn K b (err01 f) P₀ / (K * b))))
      ≤ meanWidth K b (err01 f) P₀ ν {x | A x.1 ≤ x.2 ∧ x.2 ≤ B x.1}
  /-- the textbook width suffices on the easy side: `R̂ ± (1+η)z_{α/2}√(D/n)` has coverage at
  least `1-α` -/
  easy_ok : 1 - α ≤ (sampleLaw K b P₀).real {x | |Rhat (lossTable (err01 f) x) - Rbar (err01 f) P₀ x|
    ≤ (1 + η) * (zq (α / 2) * √(Dn K b (err01 f) P₀ / (K * b)))}
  /-- widening by the factor `√(1+μ_{K,b})+η` suffices on the hard side, so the premise of the
  lower bound is not empty and the lower bound is attained up to `η` -/
  hard_ok : 1 - α ≤ (sampleLaw K b P₁).real {x | |Rhat (lossTable (err01 f) x) - Rbar (err01 f) P₁ x|
    ≤ (√(1 + mu K b) + η) * (zq (α / 2) * √(Dn K b (err01 f) P₀ / (K * b)))}

lemma lower_of {K b : ℕ} (hK : 2 ≤ K) (hb : 0 < b) {α η η₀ s ε : ℝ} {c : ℕ} {q δ εN : ℝ} (hα : 0 < α)
    {Z : Type} [MeasurableSpace Z] {ℓ : Rule Z} {P₀ P₁ : Measure Z} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h : Par K b q δ (th K b) η₀ s ε c (vH K)) (r : Real2 K b q δ εN ℓ P₀ P₁)
    (hβ : α + (errT K b q δ (th K b) η₀ s ε + 2 * εN) < 1)
    (hz : 0 ≤ zq (α / 2))
    (hlow : (√(1 + mu K b) - η) * (2 * zq (α / 2) * √(Dn K b ℓ P₀ / lam b)) + 2 * η₀
      ≤ 2 * √(vH K : ℝ) * zq ((α + (errT K b q δ (th K b) η₀ s ε + 2 * εN)) / 2))
    {𝒰 : Type} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] {A B : (Pt K b → ℝ) × 𝒰 → ℝ}
    (hA : Measurable A) (hB : Measurable B)
    (hcov : 1 - α ≤ coverage K b ℓ P₁ ν {x | A x.1 ≤ x.2 ∧ x.2 ≤ B x.1}) :
    ENNReal.ofReal ((√(1 + mu K b) - η) * (2 * zq (α / 2) * √(Dn K b ℓ P₀ / (K * b))))
      ≤ meanWidth K b ℓ P₀ ν {x | A x.1 ≤ x.2 ∧ x.2 ≤ B x.1} := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  rcases le_or_gt (√(1 + mu K b) - η) 0 with neg | pos
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg neg (by positivity))]; exact zero_le
  have w := width_01 h r ν hA hB hα hβ hcov
  have t0 := h.θ0
  have s0 : 0 < th K b * (K * b) := by positivity
  set x := (√(1 + mu K b) - η) * (2 * zq (α / 2) * √(Dn K b ℓ P₀ / (K * b))) with hx
  have x0 : 0 ≤ x := by have := pos.le; positivity
  have ex : (√(1 + mu K b) - η) * (2 * zq (α / 2) * √(Dn K b ℓ P₀ / lam b)) = th K b * (K * b) * x := by
    rw [← scale_eq hK hb, hx]; ring
  rw [ex] at hlow
  have w2 := (ENNReal.ofReal_le_ofReal hlow).trans w
  rw [ENNReal.ofReal_add (by positivity) (by linarith [h.η0]), ENNReal.ofReal_mul s0.le] at w2
  have w3 := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 w2
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 s0).ne' ENNReal.ofReal_ne_top).1 w3

lemma dc_num {D0 D1 C0 C1 l κ η M m : ℝ} (l0 : 0 < l) (k0 : 0 < κ) (k4 : κ ≤ 1 / 2) (k5 : κ * (4 * (1 + M)) ≤ η)
    (M0 : 0 < M) (m0 : 0 ≤ m) (mM : m ≤ M) (h0 : |D0 - l| ≤ κ * l) (h1 : |D1 - l| ≤ κ * l) (c0 : |C0| ≤ κ * l)
    (c1 : |C1 - m * l| ≤ κ * l) :
    0 < D0 ∧ 0 < D1 ∧ |D1 - D0| ≤ η * D0 ∧ |C0| ≤ η * D0 ∧ |C1 - m * D1| ≤ η * D1 := by
  have kl : κ * l ≤ 1 / 2 * l := mul_le_mul_of_nonneg_right k4 l0.le
  have a0 := abs_le.1 h0
  have a1 := abs_le.1 h1
  have d0 : l ≤ 2 * D0 := by linarith [a0.1]
  have d1 : l ≤ 2 * D1 := by linarith [a1.1]
  have D0p : 0 < D0 := by linarith
  have D1p : 0 < D1 := by linarith
  have kM : 0 ≤ κ * M := by positivity
  have k4η : 4 * κ ≤ η := by linarith
  have e0 : 2 * (κ * l) ≤ η * D0 := by
    have x1 : 2 * κ * l ≤ 2 * κ * (2 * D0) := mul_le_mul_of_nonneg_left d0 (by positivity)
    have x2 : 4 * κ * D0 ≤ η * D0 := mul_le_mul_of_nonneg_right k4η D0p.le
    linarith
  have kl0 : 0 ≤ κ * l := by positivity
  refine ⟨D0p, D1p, ?_, by linarith, ?_⟩
  · rw [abs_le]; constructor <;> linarith [a0.1, a0.2, a1.1, a1.2]
  · have x1 : |m * l - m * D1| ≤ M * (κ * l) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg m0, abs_sub_comm]
      exact mul_le_mul mM h1 (abs_nonneg _) M0.le
    have tri := abs_sub_le C1 (m * l) (m * D1)
    have x2 : (1 + M) * κ * l ≤ (1 + M) * κ * (2 * D1) := mul_le_mul_of_nonneg_left d1 (by positivity)
    have x3 : κ * (4 * (1 + M)) * D1 ≤ η * D1 := mul_le_mul_of_nonneg_right k5 D1p.le
    have x4 : 0 ≤ (1 + M) * κ * D1 := by positivity
    linarith

/-- All numerical requirements on a fold size `b` that is large enough (`κ` is the common small
quantity, `η₀` the relaxation of the standardised interval). -/
structure Big (K b : ℕ) (κ η₀ M : ℝ) : Prop where
  hb : 0 < b
  err : errT K b (qq K b) (del b) (th K b) η₀ (rr b ^ 2) (κ / 2) + 2 * epsN K b ≤ κ
  mle : mu K b ≤ M
  sq : |√(1 + mu K b) - √(vH K : ℝ)| ≤ κ
  par : Par K b (qq K b) (del b) (th K b) η₀ (rr b ^ 2) (κ / 2) ⌊(b : ℝ) * pp K b (qq K b)⌋₊ (vH K)

lemma big_ev {K : ℕ} (hK : 2 ≤ K) {κ η₀ M : ℝ} (k0 : 0 < κ) (e0 : 0 < η₀) (hM : muLim K < M) :
    ∀ᶠ b : ℕ in atTop, Big K b κ η₀ M := by
  have hr : Tendsto (fun b => (6 * K + 18 * K / η₀ ^ 2 + 2) * (rr b ^ 1)⁻¹) atTop (𝓝 0) := by
    simpa using (rinv_tendsto (k := 1) (by norm_num)).const_mul (6 * K + 18 * K / η₀ ^ 2 + 2 : ℝ)
  have small := hr.eventually (ge_mem_nhds (show 0 < κ / 2 by positivity))
  have hmu := (mu_tendsto hK).eventually (ge_mem_nhds hM)
  have hsq : ∀ᶠ b : ℕ in atTop, |√(1 + mu K b) - √(vH K : ℝ)| ≤ κ := by
    have t : Tendsto (fun b : ℕ => √(1 + mu K b)) atTop (𝓝 √(vH K : ℝ)) := by
      rw [vH_coe hK]; exact (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (mu_tendsto hK))
    have := Metric.tendsto_nhds.1 t κ k0
    filter_upwards [this] with b hb
    exact (Real.dist_eq _ _ ▸ hb).le
  filter_upwards [small, hmu, hsq, par_ev hK e0 (show 0 < κ / 2 by positivity), eventually_gt_atTop 0]
    with b hs hmub hm par hb
  obtain ⟨_, _, _, eN, _⟩ := rates hK hb
  have ρ0 : 0 < (rr b)⁻¹ := inv_pos.2 (by linarith [one_le_rr hb])
  rw [pow_one] at hs
  have err1 := errT_le (ε := κ / 2) hK hb e0
  have eN' : epsN K b ≤ (rr b)⁻¹ := eN.trans (mul_le_of_le_one_left ρ0.le (lam_le_one b))
  have e : (6 * K + 18 * K / η₀ ^ 2 + 2) * (rr b)⁻¹ = (6 * K + 18 * K / η₀ ^ 2) * (rr b)⁻¹ + 2 * (rr b)⁻¹ := by ring
  exact ⟨hb, by linarith, hmub, hm, par⟩

section
variable {K b : ℕ} {κ η₀ M α η : ℝ} {Z : Type} [MeasurableSpace Z] {ℓ : Rule Z} {P₀ P₁ : Measure Z}
  [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]

lemma scale' (hK : 2 ≤ K) (hb : 0 < b) (D m z : ℝ) :
    th K b * (K * b) * (m * (z * √(D / (K * b)))) = m * (z * √(D / lam b)) := by rw [← scale_eq hK hb]; ring

lemma g_near (hb : 0 < b) {D : ℝ} (h : |D - lam b| ≤ κ * lam b) : |√(D / lam b) - 1| ≤ κ := by
  have l0 := lam_pos hb
  refine sqrt_near ?_
  have e : D / lam b - 1 = (D - lam b) / lam b := by field_simp
  rw [e, abs_div, abs_of_pos l0, div_le_iff₀ l0]; exact h

lemma easy_of (hK : 2 ≤ K) (B : Big K b κ η₀ M) (r : Real2 K b (qq K b) (del b) (epsN K b) ℓ P₀ P₁) (k0 : 0 < κ)
    (hD : |Dn K b ℓ P₀ - lam b| ≤ κ * lam b)
    (H : ∀ g m e : ℝ, |g - 1| ≤ κ → |m - √((1 : ℝ≥0) : ℝ)| ≤ κ → e ≤ κ →
      0 ≤ (m + η) * (zq (α / 2) * g) - η₀ ∧
      1 - α + e ≤ (gaussianReal 0 1).real
        (Icc (-((m + η) * (zq (α / 2) * g) - η₀)) ((m + η) * (zq (α / 2) * g) - η₀))) :
    1 - α ≤ (sampleLaw K b P₀).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P₀ x|
      ≤ (1 + η) * (zq (α / 2) * √(Dn K b ℓ P₀ / (K * b)))} := by
  obtain ⟨_, _, _, _, eN0⟩ := rates hK B.hb
  have er := B.err
  obtain ⟨x1, x2⟩ := H (√(Dn K b ℓ P₀ / lam b)) 1
    (errT K b (qq K b) (del b) (th K b) η₀ (rr b ^ 2) (κ / 2) + epsN K b) (g_near B.hb hD) (by simp; exact k0.le) (by linarith)
  have hw := scale' (K := K) hK B.hb (Dn K b ℓ P₀) (1 + η) (zq (α / 2))
  have c := cov_easy B.par r (w := (1 + η) * (zq (α / 2) * √(Dn K b ℓ P₀ / (K * b)))) (by rw [hw]; linarith)
  rw [hw] at c
  linarith

lemma hard_of (hK : 2 ≤ K) (B : Big K b κ η₀ M) (r : Real2 K b (qq K b) (del b) (epsN K b) ℓ P₀ P₁)
    (hD : |Dn K b ℓ P₀ - lam b| ≤ κ * lam b)
    (H : ∀ g m e : ℝ, |g - 1| ≤ κ → |m - √(vH K : ℝ)| ≤ κ → e ≤ κ →
      0 ≤ (m + η) * (zq (α / 2) * g) - η₀ ∧
      1 - α + e ≤ (gaussianReal 0 (vH K)).real
        (Icc (-((m + η) * (zq (α / 2) * g) - η₀)) ((m + η) * (zq (α / 2) * g) - η₀))) :
    1 - α ≤ (sampleLaw K b P₁).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P₁ x|
      ≤ (√(1 + mu K b) + η) * (zq (α / 2) * √(Dn K b ℓ P₀ / (K * b)))} := by
  obtain ⟨_, _, _, _, eN0⟩ := rates hK B.hb
  have er := B.err
  obtain ⟨x1, x2⟩ := H (√(Dn K b ℓ P₀ / lam b)) (√(1 + mu K b))
    (errT K b (qq K b) (del b) (th K b) η₀ (rr b ^ 2) (κ / 2) + epsN K b) (g_near B.hb hD) B.sq (by linarith)
  have hw := scale' (K := K) hK B.hb (Dn K b ℓ P₀) (√(1 + mu K b) + η) (zq (α / 2))
  have c := cov_hard B.par r (w := (√(1 + mu K b) + η) * (zq (α / 2) * √(Dn K b ℓ P₀ / (K * b)))) (by rw [hw]; linarith)
  rw [hw] at c
  linarith

lemma low_of (hK : 2 ≤ K) (hα : 0 < α) (hz : 0 ≤ zq (α / 2)) (BB : Big K b κ η₀ M)
    (r : Real2 K b (qq K b) (del b) (epsN K b) ℓ P₀ P₁) (hD : |Dn K b ℓ P₀ - lam b| ≤ κ * lam b)
    (H : ∀ g m e : ℝ, |g - 1| ≤ κ → |m - √(vH K : ℝ)| ≤ κ → |e| ≤ κ →
      α + e < 1 ∧ (m - η) * (2 * zq (α / 2) * g) + 2 * η₀ ≤ 2 * √(vH K : ℝ) * zq ((α + e) / 2))
    {𝒰 : Type} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] {A B : (Pt K b → ℝ) × 𝒰 → ℝ}
    (hA : Measurable A) (hB : Measurable B)
    (hcov : 1 - α ≤ coverage K b ℓ P₁ ν {x | A x.1 ≤ x.2 ∧ x.2 ≤ B x.1}) :
    ENNReal.ofReal ((√(1 + mu K b) - η) * (2 * zq (α / 2) * √(Dn K b ℓ P₀ / (K * b))))
      ≤ meanWidth K b ℓ P₀ ν {x | A x.1 ≤ x.2 ∧ x.2 ≤ B x.1} := by
  obtain ⟨_, _, _, _, eN0⟩ := rates hK BB.hb
  have err0 := errT_nonneg BB.par
  obtain ⟨x1, x2⟩ := H (√(Dn K b ℓ P₀ / lam b)) (√(1 + mu K b))
    (errT K b (qq K b) (del b) (th K b) η₀ (rr b ^ 2) (κ / 2) + 2 * epsN K b) (g_near BB.hb hD) BB.sq
    (by rw [abs_of_nonneg (by linarith)]; exact BB.err)
  exact lower_of hK BB.hb hα BB.par r x1 hz x2 ν hA hB hcov

end

theorem price_of_real2 {K : ℕ} (hK : 2 ≤ K) {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    ∀ᶠ b : ℕ in atTop, ∀ {X : Type} [MeasurableSpace X] (f : Clf X) (P₀ P₁ : Measure (X × Bool))
      [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁],
      Real2 K b (qq K b) (del b) (epsN K b) (err01 f) P₀ P₁ → TablePrice K b α η f P₀ P₁ := by
  have z0 : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨η₀, e0, e1⟩ := exists_between (mul_pos hη z0)
  obtain ⟨κ₁, k1, H1⟩ := low_cont (v := vH K) hα hα1 e1
  obtain ⟨κ₂, k2, H2⟩ := up_cont (vH_ne hK) hα hα1 e1
  obtain ⟨κ₃, k3, H3⟩ := up_cont (one_ne_zero (α := ℝ≥0)) hα hα1 e1
  obtain ⟨M, hM⟩ : ∃ M, muLim K < M := ⟨muLim K + 1, by linarith⟩
  have M0 : 0 < M := (muLim_pos hK).trans hM
  obtain ⟨κ, k0, kk1, kk2, kk3, kk4, kk5⟩ : ∃ κ > 0, κ ≤ κ₁ ∧ κ ≤ κ₂ ∧ κ ≤ κ₃ ∧ κ ≤ 1 / 2 ∧ κ * (4 * (1 + M)) ≤ η := by
    refine ⟨min (min κ₁ (min κ₂ κ₃)) (min (1 / 2) (η / (4 * (1 + M)))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have := (min_le_right (min κ₁ (min κ₂ κ₃)) (min (1 / 2) (η / (4 * (1 + M))))).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  filter_upwards [big_ev hK k0 e0 hM, dc_ev hK k0] with b B dc
  intro X _ f P₀ P₁ _ _ r
  obtain ⟨D0, D1, C0, C1⟩ := dc (err01 f) P₀ P₁ r
  obtain ⟨a1, a2, a3, a4, a5⟩ := dc_num (lam_pos B.hb) k0 kk4 kk5 M0 (mu_pos hK B.hb).le B.mle D0 D1 C0 C1
  exact { prob₀ := inferInstance, prob₁ := inferInstance, meas := r.meas, risk₀ := r.risk0, risk₁ := r.risk1
          D_pos₀ := a1, D_pos₁ := a2, D_near := a3, C_easy := a4, C_hard := a5
          lower := fun 𝒰 _ ν _ A B' hA hB hcov => low_of hK hα z0.le B r D0
            (fun g m e h1 h2 h3 => H1 g m e (h1.trans kk1) (h2.trans kk1) (h3.trans kk1)) ν hA hB hcov
          easy_ok := easy_of hK B r k0 D0 fun g m e h1 h2 h3 => H3 g m e (h1.trans kk3) (h2.trans kk3) (h3.trans kk3)
          hard_ok := hard_of hK B r D0 fun g m e h1 h2 h3 => H2 g m e (h1.trans kk2) (h2.trans kk2) (h3.trans kk2) }

theorem price_zero_one {K : ℕ} (hK : 2 ≤ K) {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ (X : Type) (_ : MeasurableSpace X) (f : Clf X) (P₀ P₁ : Measure (X × Bool)),
      TablePrice K b α η f P₀ P₁ := by
  obtain ⟨b₀, h⟩ := eventually_atTop.1 ((price_of_real2 hK hα hα1 hη).and (eventually_gt_atTop 0))
  refine ⟨b₀, fun b hbb => ?_⟩
  obtain ⟨h1, hb⟩ := h b hbb
  have hN : (K * b) ^ 4 ≠ 0 := pow_ne_zero _ (Nat.mul_ne_zero (by omega) (by omega))
  have : NeZero ((K * b) ^ 4) := ⟨hN⟩
  refine ⟨Inp ((K * b) ^ 4), inferInstance, clf K ((K * b) ^ 4) (qq K b) (pp K b (qq K b)) (del b),
    pop ((K * b) ^ 4) false, pop ((K * b) ^ 4) true, h1 _ _ _ ?_⟩
  exact real2_wrap hK hb (qq_nonneg K b) (qq_le_one K b) (del_pos hb).le (del_le_one hb)

end PriceOfTable.ZO
