import PolyPrice.Usual
import PolyPrice.ReadLow
import CVNet.DeployedMeas
/-! # The trace-reading interval covers the risk of the deployed model

`cover_shift`: uniformly over the class of a table `κ`, the reading `R̂ ± z√(V̂/n)` keeps its coverage when the deviation
`√n (R̂ - R̄)` is moved by any error `√n y` with a small first moment. No property of `y` other than its size is used.

`deployed_read`: for the rules of the class that are balanced and whose single samples have the moments `Rp`, the same interval, with the
same width, covers the risk of the model trained on all the data, and covers both targets at once. The moments `Rp` do not depend on the sample
size, so the statement is about families whose effective feature dimension stays bounded. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open CVNet
open PriceOfTable (zq zq_pos_iff Phi Phi_continuous)
universe u

section
variable {κ : Const} (I : Inst.{u} κ)

/-- Coverage of a target `g`, a function of the sample, by the reading interval `R̂ ± z√(V̂/n)`; same average over the data, the sampled
sources and the signs as in `readCover`, which is the case `g = R̄`. -/
noncomputable def readCoverOf (g : I.Ω → ℝ) (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) : ℝ :=
  srcMean h fun a => signMean fun e => I.law.real
    {x | I.cv.Rhat x - z * √(I.Vtr h w all a e x / I.n) ≤ g x ∧ g x ≤ I.cv.Rhat x + z * √(I.Vtr h w all a e x / I.n)}

/-- Probability that one and the same reading interval covers both `R̄` and the target `g`. -/
noncomputable def readCoverTwo (g : I.Ω → ℝ) (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) : ℝ :=
  srcMean h fun a => signMean fun e => I.law.real
    {x | (I.cv.Rhat x - z * √(I.Vtr h w all a e x / I.n) ≤ I.cv.Rbar I.P x ∧
        I.cv.Rbar I.P x ≤ I.cv.Rhat x + z * √(I.Vtr h w all a e x / I.n)) ∧
      (I.cv.Rhat x - z * √(I.Vtr h w all a e x / I.n) ≤ g x ∧ g x ≤ I.cv.Rhat x + z * √(I.Vtr h w all a e x / I.n))}

lemma readCoverOf_Rbar (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) : readCoverOf I (I.cv.Rbar I.P) h w all z = readCover I h w all z := rfl

end

/-- `gIn` is continuous at positive points, with room on both sides. -/
lemma gIn_room {z η : ℝ} (hz : 0 < z) (hη : 0 < η) : ∃ τ : ℝ, 0 < τ ∧ τ < z ∧ gIn z - η ≤ gIn (z - τ) ∧ gIn (z + τ) ≤ gIn z + η := by
  obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.mp (Phi_continuous.continuousAt (x := z)) (η / 2) (half_pos hη)
  have hm : 0 < min (d / 2) (z / 2) := lt_min (half_pos hd) (half_pos hz)
  have h1 : min (d / 2) (z / 2) ≤ d / 2 := min_le_left _ _
  have h2 : min (d / 2) (z / 2) ≤ z / 2 := min_le_right _ _
  refine ⟨min (d / 2) (z / 2), hm, by linarith, ?_, ?_⟩
  · have := h (x := z - min (d / 2) (z / 2)) (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hm]; linarith)
    rw [Real.dist_eq] at this
    rw [gIn_eq hz.le, gIn_eq (by linarith)]
    linarith [(abs_lt.1 this).1]
  · have := h (x := z + min (d / 2) (z / 2)) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hm]; linarith)
    rw [Real.dist_eq] at this
    rw [gIn_eq hz.le, gIn_eq (by linarith)]
    linarith [(abs_lt.1 this).2]

/-- **The coverage of the reading does not feel a small move of the deviation.** `A a e` is any family of events between
"the moved deviation is within `z√V̂`" and "the moved and the original deviations are both within `z√V̂`". The allowed size `t` of the
move is chosen from `α`, `σ`, `η` alone, before the table `κ`. -/
theorem cover_shift {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ (κ : Const) {ρ : ℝ}, 0 < ρ → ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool) (y : I.Ω → ℝ)
      (A : (Fin κ.K → Finset (Fin I.b)) → (Pt κ.K I.b → Bool) → Set I.Ω),
      N ≤ I.b → ReadOK ρ I.b h w → σ ^ 2 ≤ I.cv.s2 I.P → Integrable y I.law → √(I.n) * ∫ x, |y x| ∂I.law ≤ t →
      (∀ a e, ∀ x ∈ A a e, |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x) - √(I.n) * y x| ≤ zq (α / 2) * √(I.Vtr h w all a e x)) →
      (∀ a e x, |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x) - √(I.n) * y x| ≤ zq (α / 2) * √(I.Vtr h w all a e x) →
        |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ zq (α / 2) * √(I.Vtr h w all a e x) → x ∈ A a e) →
      |srcMean h (fun a => signMean fun e => I.law.real (A a e)) - (1 - α)| ≤ η := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hgz := gIn_zq h0 h1
  obtain ⟨z, hzd⟩ : ∃ z, z = zq (α / 2) := ⟨_, rfl⟩
  rw [← hzd] at hz hgz ⊢
  obtain ⟨τ, hτ, hτz, g1, g2⟩ := gIn_room hz (show 0 < η / 4 by positivity)
  refine ⟨η * (τ * σ) / 8, by positivity, fun κ ρ hρ => ?_⟩
  have tw : ∀ u, 0 < u → IsTwoSided u (1 - gIn u) := fun u hu => ⟨hu, by unfold gIn; ring⟩
  obtain ⟨δ₁, hδ₁, H₁⟩ := cover_of_L1.{u} κ.K κ.two_le_K κ.M σ hσ (tw (z - τ) (by linarith)) (η / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, H₂⟩ := cover_of_L1.{u} κ.K κ.two_le_K κ.M σ hσ (tw (z + τ) (by linarith)) (η / 4) (by positivity)
  obtain ⟨C₁, hC₁1, hS⟩ := stab_of_training.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := NetPrice.small_n.{u} κ (c := C₁) (y := 1 / 4) (by linarith) (by norm_num) (lt_min hδ₁ hδ₂)
  -- combined rate
  obtain ⟨r, hr⟩ : ∃ r, r = 1 / δ₁ + 1 / δ₂ + 2 / σ ^ 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  obtain ⟨N₂, hN₂⟩ := read_L1.{u} κ hρ (show 0 < η / (4 * r) by positivity)
  refine ⟨max N₁ N₂, fun I h w all y A hNb hR hs2 iy hy hA1 hA2 => ?_⟩
  have hn := I.n_pos
  have hrn : 0 < √(I.n) := Real.sqrt_pos.2 hn
  obtain ⟨hh, hhb⟩ := hR.range hρ (le_trans one_le_two I.two_le_b)
  have hΛ : C₁ * I.n ^ (1 / 4 : ℝ) / √((κ.K : ℝ) * I.b) ≤ min δ₁ δ₂ := by
    refine le_trans (le_of_eq ?_) (hN₁ I ((le_max_left _ _).trans hNb))
    change C₁ * I.n ^ (1 / 4 : ℝ) / √(I.n) = _
    rw [mul_div_assoc, Real.sqrt_eq_rpow, ← Real.rpow_sub hn]; norm_num
  have hE := hN₂ I h w all ((le_max_right _ _).trans hNb) hR
  -- one design, one pattern of signs
  have one : ∀ a ∈ srcs κ.K I.b h, ∀ e : Pt κ.K I.b → Bool,
      |I.law.real (A a e) - (1 - α)| ≤ 3 * η / 4 + (∫ x, |I.Vtr h w all a e x - I.cv.s2 I.P| ∂I.law) / (1 / r) := by
    intro a ha e
    obtain ⟨V, hV⟩ : ∃ V, V = I.Vtr h w all a e := ⟨_, rfl⟩
    have iV : Integrable V I.law := by
      rw [hV]; exact (Pooled.am_Vtr I ⟨h, a, w, all, hh, hhb, Pooled.mem_srcs.1 ha, hR.2.2⟩ e).integrable
    have k1 := H₁ I.b I.Z I.P I.cv (C₁ * I.n ^ (1 / 4 : ℝ)) I.two_le_b (hS I) hs2 (hΛ.trans (min_le_left _ _)) V iV
    have k2 := H₂ I.b I.Z I.P I.cv (C₁ * I.n ^ (1 / 4 : ℝ)) I.two_le_b (hS I) hs2 (hΛ.trans (min_le_right _ _)) V iV
    have a1 := hA1 a e
    have a2 := hA2 a e
    rw [← hV] at a1 a2 ⊢
    obtain ⟨X, hX⟩ : ∃ X : I.Ω → ℝ, X = fun x => √(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x) := ⟨_, rfl⟩
    have k1' : |I.law.real {x | |X x| ≤ (z - τ) * √(V x)} - gIn (z - τ)| ≤ η / 4 + (∫ x, |V x - I.cv.s2 I.P| ∂I.law) / δ₁ := by
      have e0 : 1 - (1 - gIn (z - τ)) = gIn (z - τ) := by ring
      rw [← e0, hX]; exact k1
    have k2' : |I.law.real {x | |X x| ≤ (z + τ) * √(V x)} - gIn (z + τ)| ≤ η / 4 + (∫ x, |V x - I.cv.s2 I.P| ∂I.law) / δ₂ := by
      have e0 : 1 - (1 - gIn (z + τ)) = gIn (z + τ) := by ring
      rw [← e0, hX]; exact k2
    have hXx : ∀ x, √(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x) = X x := fun x => by rw [hX]
    simp only [hXx] at a1 a2
    obtain ⟨s, hs⟩ : ∃ s, s = I.cv.s2 I.P := ⟨_, rfl⟩
    rw [← hs] at k1' k2' hs2 ⊢
    obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, |V x - s| ∂I.law := ⟨_, rfl⟩
    rw [← hm] at k1' k2' ⊢
    -- the exceptional event
    obtain ⟨B₁, hB₁⟩ : ∃ B₁ : Set I.Ω, B₁ = {x | τ * σ / 2 ≤ √(I.n) * |y x|} := ⟨_, rfl⟩
    obtain ⟨B₂, hB₂⟩ : ∃ B₂ : Set I.Ω, B₂ = {x | σ ^ 2 / 2 ≤ |V x - s|} := ⟨_, rfl⟩
    have p1 : I.law.real B₁ ≤ η / 4 := by
      have h2 := mul_meas_ge_le_integral_of_nonneg (μ := I.law) (f := fun x => √(I.n) * |y x|)
        (ae_of_all _ fun x => mul_nonneg hrn.le (abs_nonneg _)) (iy.abs.const_mul _) (τ * σ / 2)
      rw [integral_const_mul, ← hB₁] at h2
      have h3 : 0 < τ * σ / 2 := by positivity
      have h4 : τ * σ / 2 * I.law.real B₁ ≤ τ * σ / 2 * (η / 4) := (h2.trans hy).trans (le_of_eq (by ring))
      exact le_of_mul_le_mul_left h4 h3
    have p2 : I.law.real B₂ ≤ 2 / σ ^ 2 * m := by
      have h2 := mul_meas_ge_le_integral_of_nonneg (μ := I.law) (f := fun x => |V x - s|)
        (ae_of_all _ fun x => abs_nonneg _) (iV.sub (integrable_const _)).abs (σ ^ 2 / 2)
      rw [← hB₂, ← hm] at h2
      have h3 : 0 < σ ^ 2 := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ h3]
      have h5 : σ ^ 2 / 2 * I.law.real B₂ ≤ m := h2
      linarith
    have good : ∀ x, x ∉ B₁ → x ∉ B₂ → √(I.n) * |y x| ≤ τ * √(V x) := by
      intro x hx1 hx2
      rw [hB₁] at hx1; rw [hB₂] at hx2
      simp only [Set.mem_ofPred_eq, not_le] at hx1 hx2
      have h2 : σ ^ 2 / 2 ≤ V x := by linarith [(abs_lt.1 hx2).1]
      have h3 : σ / 2 ≤ √(V x) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg σ])
      nlinarith [mul_le_mul_of_nonneg_left h3 hτ.le]
    have hyabs : ∀ x, |√(I.n) * y x| = √(I.n) * |y x| := fun x => by rw [abs_mul, abs_of_pos hrn]
    have up : I.law.real (A a e) ≤ I.law.real {x | |X x| ≤ (z + τ) * √(V x)} + (I.law.real B₁ + I.law.real B₂) := by
      refine (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans ((measureReal_union_le _ (B₁ ∪ B₂)).trans
        (add_le_add le_rfl (measureReal_union_le _ _)))
      by_cases hx1 : x ∈ B₁
      · exact Or.inr (Or.inl hx1)
      by_cases hx2 : x ∈ B₂
      · exact Or.inr (Or.inr hx2)
      refine Or.inl ?_
      have h2 := a1 x hx
      have h3 := good x hx1 hx2
      rw [← hyabs] at h3
      have h4 := abs_add_le (X x - √(I.n) * y x) (√(I.n) * y x)
      rw [sub_add_cancel] at h4
      show |X x| ≤ (z + τ) * √(V x)
      linarith
    have lo : I.law.real {x | |X x| ≤ (z - τ) * √(V x)} ≤ I.law.real (A a e) + (I.law.real B₁ + I.law.real B₂) := by
      refine (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans ((measureReal_union_le _ (B₁ ∪ B₂)).trans
        (add_le_add le_rfl (measureReal_union_le _ _)))
      by_cases hx1 : x ∈ B₁
      · exact Or.inr (Or.inl hx1)
      by_cases hx2 : x ∈ B₂
      · exact Or.inr (Or.inr hx2)
      refine Or.inl ?_
      have h2 : |X x| ≤ (z - τ) * √(V x) := hx
      have h3 := good x hx1 hx2
      rw [← hyabs] at h3
      have h4 := abs_sub (X x) (√(I.n) * y x)
      have h5 := mul_nonneg hτ.le (Real.sqrt_nonneg (V x))
      exact a2 x (by linarith) (by linarith)
    have m0 : 0 ≤ m := by rw [hm]; exact integral_nonneg fun x => abs_nonneg _
    have e1 : m / (1 / r) = m / δ₁ + m / δ₂ + 2 / σ ^ 2 * m := by rw [hr]; field_simp
    have q1 : 0 ≤ m / δ₁ := by positivity
    have q2 : 0 ≤ m / δ₂ := by positivity
    rw [e1, abs_le]
    have j1 := (abs_le.1 k1').1
    have j2 := (abs_le.1 k2').2
    constructor <;> linarith
  have h4 : ∀ a ∈ srcs κ.K I.b h, |signMean (fun e => I.law.real (A a e)) - (1 - α)|
      ≤ 3 * η / 4 + signMean (fun e => ∫ x, |I.Vtr h w all a e x - I.cv.s2 I.P| ∂I.law) / (1 / r) := by
    intro a ha
    rw [Pooled.signMean_eq, Pooled.signMean_eq]
    exact Pooled.avg_abs_sub_le ⟨fun _ => true, Finset.mem_univ _⟩ fun e _ => one a ha e
  have h5 := Pooled.avg_abs_sub_le (Pooled.srcs_nonempty (K := κ.K) hhb) h4
  rw [← Pooled.srcMean_eq, ← Pooled.srcMean_eq] at h5
  refine h5.trans ?_
  have h6 : srcMean h (fun a => signMean fun e => ∫ x, |I.Vtr h w all a e x - I.cv.s2 I.P| ∂I.law) / (1 / r) ≤ η / 4 := by
    rw [div_le_iff₀ (by positivity)]
    refine hE.trans (le_of_eq ?_)
    field_simp
  linarith

/-- **The reading covers every target that is close to `R̄`**, and covers `R̄` and that target at once. -/
theorem read_cover_of {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ (κ : Const) {ρ : ℝ}, 0 < ρ → ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool) (g : I.Ω → ℝ),
      N ≤ I.b → ReadOK ρ I.b h w → σ ^ 2 ≤ I.cv.s2 I.P → Integrable (fun x => g x - I.cv.Rbar I.P x) I.law →
      √(I.n) * ∫ x, |g x - I.cv.Rbar I.P x| ∂I.law ≤ t →
      |readCoverOf I g h w all (zq (α / 2)) - (1 - α)| ≤ η ∧ |readCoverTwo I g h w all (zq (α / 2)) - (1 - α)| ≤ η := by
  obtain ⟨t, ht, H'⟩ := cover_shift.{u} h0 h1 hσ hη
  refine ⟨t, ht, fun κ ρ hρ => ?_⟩
  obtain ⟨N, H⟩ := H' κ hρ
  refine ⟨N, fun I h w all g hNb hR hs2 ig hg => ?_⟩
  have e : ∀ x, √(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x) - √(I.n) * (g x - I.cv.Rbar I.P x) = √(I.n) * (I.cv.Rhat x - g x) :=
    fun x => by ring
  constructor
  · refine H I h w all _ (fun a e => {x | I.cv.Rhat x - zq (α / 2) * √(I.Vtr h w all a e x / I.n) ≤ g x ∧
      g x ≤ I.cv.Rhat x + zq (α / 2) * √(I.Vtr h w all a e x / I.n)}) hNb hR hs2 ig hg (fun a e' x hx => ?_) fun a e' x hx _ => ?_
    · rw [e]; exact (cover_iff I.n_pos _ _ _ _).1 hx
    · rw [e] at hx; exact (cover_iff I.n_pos _ _ _ _).2 hx
  · refine H I h w all _ (fun a e => {x | (I.cv.Rhat x - zq (α / 2) * √(I.Vtr h w all a e x / I.n) ≤ I.cv.Rbar I.P x ∧
        I.cv.Rbar I.P x ≤ I.cv.Rhat x + zq (α / 2) * √(I.Vtr h w all a e x / I.n)) ∧
      (I.cv.Rhat x - zq (α / 2) * √(I.Vtr h w all a e x / I.n) ≤ g x ∧
        g x ≤ I.cv.Rhat x + zq (α / 2) * √(I.Vtr h w all a e x / I.n))}) hNb hR hs2 ig hg (fun a e' x hx => ?_) fun a e' x hx hx' => ?_
    · rw [e]; exact (cover_iff I.n_pos _ _ _ _).1 hx.2
    · rw [e] at hx; exact ⟨(cover_iff I.n_pos _ _ _ _).2 hx', (cover_iff I.n_pos _ _ _ _).2 hx⟩

/-- **The trace-reading interval is also right for the model trained on all the data.** Uniformly over the balanced rules of the class
`κ` whose single samples have the moments `Rp`: the coverage of `riskAll` tends to `1-α`, the probability of covering `R̄` and `riskAll`
at once tends to `1-α`, and the width is that of the exact interval for `R̄`. The threshold depends on `κ`, `Rp`, `α`, `σ`, `ρ`, `η` only. -/
theorem deployed_read (κ : Const) (Rp : ℕ → ℝ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool), N ≤ I.b → I.Balanced → RowHyp I.S I.P Rp → ReadOK ρ I.b h w →
      σ ^ 2 ≤ I.cv.s2 I.P →
      |readCoverOf I I.riskAll h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
      |readCoverTwo I I.riskAll h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
      ENNReal.ofReal ((1 - η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n))) ≤ readWidth I h w all (zq (α / 2)) ∧
      readWidth I h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n))) := by
  obtain ⟨t, ht, H'⟩ := read_cover_of.{u} h0 h1 hσ hη
  obtain ⟨N₁, H⟩ := H' κ hρ
  obtain ⟨N₂, H₂⟩ := read_ratio.{u} κ h0 h1 hσ hρ hη
  obtain ⟨C, hC, HG⟩ := deployed_gap_L1.{u} κ Rp
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge (C / t ^ 2)
  refine ⟨max N₁ (max N₂ N₃), fun I h w all hNb hB hRow hR hs2 => ?_⟩
  have hb1 : N₁ ≤ I.b := (le_max_left _ _).trans hNb
  have hb2 : N₂ ≤ I.b := ((le_max_left _ _).trans (le_max_right _ _)).trans hNb
  have hb3 : N₃ ≤ I.b := ((le_max_right _ _).trans (le_max_right _ _)).trans hNb
  have hb : (0 : ℝ) < I.b := by have := I.two_le_b; exact_mod_cast (by omega : 0 < I.b)
  have hg : √(I.n) * ∫ x, |I.riskAll x - I.cv.Rbar I.P x| ∂I.law ≤ t := by
    refine (HG I hB hRow).trans (Real.sqrt_le_iff.2 ⟨ht.le, ?_⟩)
    have h2 : C / t ^ 2 ≤ I.b := hN₃.trans (by exact_mod_cast hb3)
    rw [div_le_iff₀ (by positivity)] at h2
    rw [div_le_iff₀ hb]; linarith
  obtain ⟨c1, c2⟩ := H I h w all I.riskAll hb1 hR hs2 I.gap_integrable hg
  exact ⟨c1, c2, (H₂ I h w all hb2 hR hs2).2⟩

end PolyPrice
