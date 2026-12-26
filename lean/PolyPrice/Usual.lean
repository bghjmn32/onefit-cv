import PolyPrice.Price
/-! # The textbook interval on the two populations -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PolyPrice
open CVNet
open PriceOfTable (zq zq_pos_iff Phi)
universe u v

/-! ## `P(|N(0,1)| ≤ u)` -/

/-- Probability that a standard normal falls into `[-u, u]`. -/
noncomputable def gIn (u : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Icc (-u) u)

lemma gIn_eq {u : ℝ} (hu : 0 ≤ u) : gIn u = 2 * Phi u - 1 := by
  have hna : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal PriceOfTable.gauss_one_ne_zero
  have e2 := PriceOfTable.Phi_neg u
  have e3 : (gaussianReal 0 1).real (Set.Iio (-u)) = Phi (-u) := measureReal_congr Iio_ae_eq_Iic
  have e4 : Set.Iio (-u) ∪ Set.Icc (-u) u = Set.Iic u := Set.Iio_union_Icc_eq_Iic (by linarith)
  have hd : Disjoint (Set.Iio (-u)) (Set.Icc (-u) u) := Set.disjoint_left.2 fun x hx hx' => absurd hx'.1 (not_le.2 hx)
  have e5 := measureReal_union (μ := gaussianReal 0 1) hd measurableSet_Icc
  rw [e4, e3] at e5
  have e6 : (gaussianReal 0 1).real (Set.Iic u) = Phi u := rfl
  unfold gIn
  linarith

lemma gIn_zq {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : gIn (zq (α / 2)) = 1 - α := (isTwoSided_zq h0 h1).2

lemma gIn_lt {u w : ℝ} (hu : 0 ≤ u) (h : u < w) : gIn u < gIn w := by
  rw [gIn_eq hu, gIn_eq (hu.trans h.le)]; linarith [PriceOfTable.Phi_strictMono h]

theorem gIn_short {K : ℕ} (hK : 2 ≤ K) (T : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : gIn (zq (α / 2) / √(1 + cKT K T)) < 1 - α := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  rw [← gIn_zq h0 h1]
  exact gIn_lt (by positivity) (div_lt_self hz (one_lt_price hK T))

lemma gIn_cont {z ρ : ℝ} (hz : 0 < z) (hρ : 0 < ρ) : ContinuousAt (fun r : ℝ => gIn (z / √r)) ρ := by
  have h1 : (fun r : ℝ => gIn (z / √r)) = fun r => 2 * Phi (z / √r) - 1 := by
    funext r; exact gIn_eq (by positivity)
  have h2 : ContinuousAt (fun r : ℝ => z / √r) ρ :=
    continuousAt_const.div Real.continuous_sqrt.continuousAt (Real.sqrt_pos.2 hρ).ne'
  have h3 : ContinuousAt (fun r : ℝ => Phi (z / √r)) ρ :=
    ContinuousAt.comp (g := Phi) (f := fun r : ℝ => z / √r) PriceOfTable.Phi_continuous.continuousAt h2
  rw [h1]
  exact (continuousAt_const.mul h3).sub continuousAt_const

/-- Coverage of the textbook interval `R̂ ± z_{α/2}√(D̂/n)`. -/
noncomputable def usualCover {κ : Const} (I : Inst.{u} κ) (α : ℝ) : ℝ :=
  tableCover I (Measure.dirac ()) (NetPrice.loT (zq (α / 2)) 1 : _ × Unit → ℝ) (NetPrice.hiT (zq (α / 2)) 1)

theorem usual_cover (κ : Const) {σ : ℝ} (hσ : 0 < σ) {α ρ : ℝ} (hz : 0 < zq (α / 2)) (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
      (I.cv.s2 I.P ≤ ρ * I.cv.Dn I.P → gIn (zq (α / 2) / √ρ) - η ≤ usualCover I α) ∧
      (ρ * I.cv.Dn I.P ≤ I.cv.s2 I.P → usualCover I α ≤ gIn (zq (α / 2) / √ρ) + η) := by
  obtain ⟨z, hzd⟩ : ∃ z, z = zq (α / 2) := ⟨_, rfl⟩
  have hr : 0 < √ρ := Real.sqrt_pos.2 hρ
  have hz' : 0 < z := hzd ▸ hz
  have hz2 : 0 < z / √ρ := div_pos hz' hr
  have h2 : IsTwoSided (z / √ρ) (1 - gIn (z / √ρ)) := ⟨hz2, by unfold gIn; ring⟩
  obtain ⟨δ, hδ, H⟩ := cover_of_L1.{u} κ.K κ.two_le_K κ.M σ hσ h2 (η / 2) (half_pos hη)
  obtain ⟨C₁, hC₁1, hS⟩ := stab_of_training.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨C₂, hC₂0, hL⟩ := Dhat_L1.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := NetPrice.small_n.{u} κ (c := C₁) (y := 1 / 4) (by linarith) (by norm_num) hδ
  obtain ⟨N₂, hN₂⟩ := NetPrice.small_n.{u} κ (c := ρ * C₂) (y := 1 / 4) (by positivity) (by norm_num)
    (show 0 < δ * (η / 2) by positivity)
  refine ⟨max N₁ N₂, fun I hNb hs2 => ?_⟩
  have hn := I.n_pos
  have hΛ : C₁ * I.n ^ (1 / 4 : ℝ) / √((κ.K : ℝ) * I.b) ≤ δ := by
    refine le_trans (le_of_eq ?_) (hN₁ I ((le_max_left _ _).trans hNb))
    change C₁ * I.n ^ (1 / 4 : ℝ) / √(I.n) = _
    rw [mul_div_assoc, Real.sqrt_eq_rpow, ← Real.rpow_sub hn]; norm_num
  obtain ⟨iD, hD⟩ := hL I
  obtain ⟨D, hDd⟩ : ∃ D, D = I.cv.Dn I.P := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = I.cv.s2 I.P := ⟨_, rfl⟩
  rw [← hDd] at hD
  have iV : Integrable (fun x => s + ρ * (I.cv.Dhat x - D)) I.law :=
    (integrable_const _).add ((iD.sub (integrable_const _)).const_mul ρ)
  have hE : ∫ x, |s + ρ * (I.cv.Dhat x - D) - s| ∂I.law ≤ δ * (η / 2) := by
    have h1 : ∀ x, |s + ρ * (I.cv.Dhat x - D) - s| = ρ * |I.cv.Dhat x - D| := fun x => by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ]
    simp only [h1]
    rw [integral_const_mul]
    calc ρ * ∫ x, |I.cv.Dhat x - D| ∂I.law ≤ ρ * (C₂ * I.n ^ (-(1 / 2 : ℝ) + 1 / 4)) := mul_le_mul_of_nonneg_left hD hρ.le
      _ = ρ * C₂ * I.n ^ (-(1 / 4) : ℝ) := by
          rw [show (-(1 / 2 : ℝ) + 1 / 4) = -(1 / 4) by norm_num]; ring
      _ ≤ _ := hN₂ I ((le_max_right _ _).trans hNb)
  have h := H I.b I.Z I.P I.cv (C₁ * I.n ^ (1 / 4 : ℝ)) I.two_le_b (hS I) hs2 hΛ _ iV
  rw [← hsd] at h
  have h6 : (∫ x, |s + ρ * (I.cv.Dhat x - D) - s| ∂I.law) / δ ≤ η / 2 := by rw [div_le_iff₀ hδ]; linarith
  have h7 := abs_le.1 h
  have cr : usualCover I α = I.law.real {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(1 * I.cv.Dhat x)} := by
    rw [hzd]; exact NetPrice.cover_rule I (Measure.dirac ())
  -- `z√D̂ = (z/√ρ)√(ρ D̂)`
  have e : ∀ x, z * √(1 * I.cv.Dhat x) = z / √ρ * √(ρ * I.cv.Dhat x) := fun x => by
    rw [one_mul, Real.sqrt_mul hρ.le, ← mul_assoc, div_mul_cancel₀ _ hr.ne']
  rw [← hDd, ← hsd, cr, ← hzd]
  constructor
  · intro hle
    have hsub : I.law.real {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z / √ρ * √(s + ρ * (I.cv.Dhat x - D))}
        ≤ I.law.real {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(1 * I.cv.Dhat x)} := by
      refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [e]
      exact le_trans hx (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hz2.le)
    have h9 : -(η / 2 + (∫ x, |s + ρ * (I.cv.Dhat x - D) - s| ∂I.law) / δ)
        ≤ I.law.real {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z / √ρ * √(s + ρ * (I.cv.Dhat x - D))}
          - (1 - (1 - gIn (z / √ρ))) := h7.1
    linarith
  · intro hle
    have hsub : I.law.real {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(1 * I.cv.Dhat x)}
        ≤ I.law.real {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z / √ρ * √(s + ρ * (I.cv.Dhat x - D))} := by
      refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [e] at hx
      exact le_trans hx (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hz2.le)
    have h9 : I.law.real {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z / √ρ * √(s + ρ * (I.cv.Dhat x - D))}
          - (1 - (1 - gIn (z / √ρ))) ≤ η / 2 + (∫ x, |s + ρ * (I.cv.Dhat x - D) - s| ∂I.law) / δ := h7.2
    linarith

lemma exists_ratio {z c ε : ℝ} (hz : 0 < z) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ x, 0 < x ∧ x < 1 / 2 ∧ x ≤ ε ∧ gIn (z / √1) - ε ≤ gIn (z / √(1 + x)) ∧ gIn (z / √(1 - x)) ≤ gIn (z / √1) + ε ∧
      gIn (z / √(1 + c)) - ε ≤ gIn (z / √((1 + c + x) / (1 - x))) ∧ gIn (z / √((1 + c - x) / (1 + x))) ≤ gIn (z / √(1 + c)) + ε := by
  have k1 : ContinuousAt (fun x : ℝ => gIn (z / √(1 + x))) 0 :=
    ContinuousAt.comp (g := fun r : ℝ => gIn (z / √r)) (f := fun x : ℝ => 1 + x) (by simpa using gIn_cont hz one_pos) (by fun_prop)
  have k2 : ContinuousAt (fun x : ℝ => gIn (z / √(1 - x))) 0 :=
    ContinuousAt.comp (g := fun r : ℝ => gIn (z / √r)) (f := fun x : ℝ => 1 - x) (by simpa using gIn_cont hz one_pos) (by fun_prop)
  have hc1 : 0 < 1 + c := by linarith
  have f3 : ContinuousAt (fun x : ℝ => (1 + c + x) / (1 - x)) 0 := by
    have i1 : ContinuousAt (fun x : ℝ => 1 + c + x) 0 := by fun_prop
    have i2 : ContinuousAt (fun x : ℝ => 1 - x) 0 := by fun_prop
    exact i1.div i2 (by norm_num)
  have f4 : ContinuousAt (fun x : ℝ => (1 + c - x) / (1 + x)) 0 := by
    have i1 : ContinuousAt (fun x : ℝ => 1 + c - x) 0 := by fun_prop
    have i2 : ContinuousAt (fun x : ℝ => 1 + x) 0 := by fun_prop
    exact i1.div i2 (by norm_num)
  have k3 : ContinuousAt (fun x : ℝ => gIn (z / √((1 + c + x) / (1 - x)))) 0 :=
    ContinuousAt.comp (g := fun r : ℝ => gIn (z / √r)) (f := fun x : ℝ => (1 + c + x) / (1 - x)) (by simpa using gIn_cont hz hc1)
      f3
  have k4 : ContinuousAt (fun x : ℝ => gIn (z / √((1 + c - x) / (1 + x)))) 0 :=
    ContinuousAt.comp (g := fun r : ℝ => gIn (z / √r)) (f := fun x : ℝ => (1 + c - x) / (1 + x)) (by simpa using gIn_cont hz hc1)
      f4
  have t1 : ∀ᶠ x in 𝓝 (0 : ℝ), gIn (z / √1) - ε < gIn (z / √(1 + x)) := k1.eventually (lt_mem_nhds (by simp only [add_zero]; linarith))
  have t2 : ∀ᶠ x in 𝓝 (0 : ℝ), gIn (z / √(1 - x)) < gIn (z / √1) + ε := k2.eventually (gt_mem_nhds (by simp only [sub_zero]; linarith))
  have t3 : ∀ᶠ x in 𝓝 (0 : ℝ), gIn (z / √(1 + c)) - ε < gIn (z / √((1 + c + x) / (1 - x))) :=
    k3.eventually (lt_mem_nhds (by simp only [add_zero, sub_zero, div_one]; linarith))
  have t4 : ∀ᶠ x in 𝓝 (0 : ℝ), gIn (z / √((1 + c - x) / (1 + x))) < gIn (z / √(1 + c)) + ε :=
    k4.eventually (gt_mem_nhds (by simp only [add_zero, sub_zero, div_one]; linarith))
  have t5 : ∀ᶠ x in 𝓝 (0 : ℝ), x < 1 / 2 := gt_mem_nhds (by norm_num)
  have t6 : ∀ᶠ x in 𝓝 (0 : ℝ), x < ε := gt_mem_nhds hε
  have t := (((t1.and t2).and (t3.and t4)).and (t5.and t6)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨x, ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5, a6⟩, a7⟩ := (t.and self_mem_nhdsWithin).exists
  exact ⟨x, a7, a5, a6.le, a1.le, a2.le, a3.le, a4.le⟩

/-- The loss tables do not separate the two populations; the textbook error bar is accurate on
one of them and too short on the other; covering on both costs the factor `√(1+c)`. For every
number of folds `K ≥ 2`, number of steps `T ≥ 1`, level `α` and accuracy `ε` there are a table of
constants and a sequence of hard pairs `D b` (step size 1) such that the following holds. (1) The
laws of all `T+1` loss tables along the training path differ by at most `ε` between the two
populations (`PathAlike`). (2) For large sample sizes the coverage of the textbook interval `R̂ ±
z_{α/2}√(D̂/n)` is within `ε` of `1-α` on the easy population and within `ε` of `gIn
(z_{α/2}/√(1+c))` on the hard one; the latter number is strictly smaller than `1-α`
(`gIn_short`). (3) Every measurable confidence set that reads these tables and has coverage at
least `1-α-δ` on the hard population has expected length at least `√(1+c) - ε` times the true
width on the easy population. -/
theorem usual_interval (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Duo κ b), 0 < δ ∧
      (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S.lr t = 1) ∧ (D b hb).Near (cKT K T) ε ∧ PathAlike.{v} (D b hb) ε ∧
        PathPaysTrue.{v} (D b hb) α δ (√(1 + cKT K T) - ε)) ∧
      ∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b →
        |usualCover (D b hb).easy α - (1 - α)| ≤ ε ∧
        |usualCover (D b hb).hard α - gIn (zq (α / 2) / √(1 + cKT K T))| ≤ ε := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hc := cKT_nonneg hK T
  obtain ⟨y, hy, hyε, hy2⟩ := exists_unit (one_lt_price hK T) hε
  obtain ⟨x, hx, hx1, hxe, r1, r2, r3, r4⟩ := exists_ratio hz hc (half_pos hε)
  obtain ⟨κ, h1, h2, δ, hδ, h⟩ := headline_alike.{v} K T hK hT hα hα1 (lt_min hx hy)
  choose D hD using h
  have m1 : min x y ≤ x := min_le_left _ _
  have m2 : min x y ≤ y := min_le_right _ _
  have m3 : min x y ≤ ε := m2.trans hyε
  refine ⟨κ, h1, h2, δ, D, hδ, fun b hb => ?_, ?_⟩
  · obtain ⟨d1, d2, d3, d4⟩ := hD b hb
    have hm : 0 < min x y := lt_min hx hy
    refine ⟨d1, d2.mono m3, d4.mono m3, d3.true_width hz.le d2 ?_⟩
    rcases le_or_gt 0 (√(1 + cKT K T) - ε) with hs | hs
    · calc (√(1 + cKT K T) - ε) * (1 + min x y) ≤ (√(1 + cKT K T) - ε) * (1 + y) := mul_le_mul_of_nonneg_left (by linarith) hs
        _ ≤ √(1 + cKT K T) - y := hy2
        _ ≤ _ := by linarith
    · nlinarith
  · have p1 : (0 : ℝ) < 1 - x := by linarith
    have p2 : (0 : ℝ) < 1 + x := by linarith
    have p3 : (0 : ℝ) < 1 + cKT K T + x := by linarith
    have p4 : (0 : ℝ) < 1 + cKT K T - x := by linarith
    obtain ⟨N₁, g1⟩ := usual_cover.{0} κ one_pos hz p2 (half_pos hε)
    obtain ⟨N₂, g2⟩ := usual_cover.{0} κ one_pos hz p1 (half_pos hε)
    obtain ⟨N₃, g3⟩ := usual_cover.{0} κ one_pos hz (div_pos p3 p1) (half_pos hε)
    obtain ⟨N₄, g4⟩ := usual_cover.{0} κ one_pos hz (div_pos p4 p2) (half_pos hε)
    refine ⟨max (max N₁ N₂) (max N₃ N₄), fun b hb hN => ?_⟩
    have n1 : N₁ ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
    have n2 : N₂ ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
    have n3 : N₃ ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    have n4 : N₄ ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    have near := (hD b hb).2.1
    have sE : (1 : ℝ) ^ 2 ≤ (D b hb).easy.cv.s2 (D b hb).easy.P := by rw [one_pow]; exact near.s2E_ge
    have sH : (1 : ℝ) ^ 2 ≤ (D b hb).hard.cv.s2 (D b hb).hard.P := by rw [one_pow]; exact near.s2H_ge
    have a1 := abs_le.1 (near.s2E_dE.trans m1)
    have a2 := abs_le.1 (near.s2H.trans m1)
    have a3 := abs_le.1 (near.dH.trans m1)
    have a4 := near.dE_ge
    have q1 : (D b hb).s2E ≤ (1 + x) * (D b hb).dE := by nlinarith
    have q2 : (1 - x) * (D b hb).dE ≤ (D b hb).s2E := by nlinarith
    have q3 : (D b hb).s2H ≤ (1 + cKT K T + x) / (1 - x) * (D b hb).dH := by
      rw [div_mul_eq_mul_div, le_div_iff₀ p1]
      calc (D b hb).s2H * (1 - x) ≤ (1 + cKT K T + x) * (1 - x) := mul_le_mul_of_nonneg_right (by linarith) p1.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) p3.le
    have q4 : (1 + cKT K T - x) / (1 + x) * (D b hb).dH ≤ (D b hb).s2H := by
      rw [div_mul_eq_mul_div, div_le_iff₀ p2]
      calc (1 + cKT K T - x) * (D b hb).dH ≤ (1 + cKT K T - x) * (1 + x) := mul_le_mul_of_nonneg_left (by linarith) p4.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) p2.le
    have u1 := (g1 (D b hb).easy n1 sE).1 q1
    have u2 := (g2 (D b hb).easy n2 sE).2 q2
    have u3 := (g3 (D b hb).hard n3 sH).1 q3
    have u4 := (g4 (D b hb).hard n4 sH).2 q4
    have e0 : gIn (zq (α / 2) / √1) = 1 - α := by rw [Real.sqrt_one, div_one]; exact gIn_zq hα hα1
    rw [e0] at r1 r2
    constructor
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith

end PolyPrice
