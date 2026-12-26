import BW.LiftGen
import BW.MemberSide
import BW.Final01
/-! # One layer: two families, all levels at once -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

lemma side_mono {K b : ℕ} {v : ℝ≥0} {κ κ' : ℝ} {Z : Type} [MeasurableSpace Z] {ℓ : Rule Z} {P : Measure Z}
    [IsProbabilityMeasure P] (hb : 0 < b) (h : κ ≤ κ') (s : SideOK K b v κ ℓ P) : SideOK K b v κ' ℓ P := by
  have l0 := lam_pos hb
  have kl : κ * lam b ≤ κ' * lam b := mul_le_mul_of_nonneg_right h l0.le
  refine ⟨fun x => (s.up x).trans (add_le_add (gIic_mono (by linarith)) h),
    fun x => (gIic_mono (by linarith)).trans ((s.lo x).trans (add_le_add le_rfl h)),
    s.dn.trans kl, s.sn.trans kl, (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans (s.dh.trans h)⟩
  exact lt_of_le_of_lt kl hx

lemma zq_anti {q q' : ℝ} (h0 : 0 < q) (h : q ≤ q') (h1 : q' < 1) : zq q' ≤ zq q := by
  rcases h.eq_or_lt with e | h
  · rw [e]
  · exact (zq_strictAnti h0 h h1).le

theorem base_low {K : ℕ} (hK : 2 ≤ K) {κ : ℝ} (k0 : 0 < κ) : ∀ᶠ b : ℕ in atTop,
    ∀ {Z : Type} [MeasurableSpace Z] (ℓ : Rule Z) (P₀ P₁ : Measure Z) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁],
      Real2 K b (qq K b) (del b) (epsN K b) ℓ P₀ P₁ → ∀ α : ℝ, 0 < α → α + κ < 1 →
      ∀ (𝒱 : Type) [MeasurableSpace 𝒱] (ν' : Measure 𝒱) [IsProbabilityMeasure ν'] (A B : (Pt K b → ℝ) × 𝒱 → ℝ),
        Measurable A → Measurable B → 1 - α ≤ coverage K b ℓ P₁ ν' (Reg A B) →
        ENNReal.ofReal ((2 * √(vH K : ℝ) * zq ((α + κ) / 2) - κ) * √(lam b / (K * b)))
          ≤ meanWidth K b ℓ P₀ ν' (Reg A B) := by
  filter_upwards [big_ev hK k0 (show 0 < κ / 2 by positivity) (show muLim K < muLim K + 1 by linarith)] with b B
  intro Z _ ℓ P₀ P₁ _ _ r α hα hα1 𝒱 _ ν' _ A B' hA hB hcov
  obtain ⟨_, _, _, _, eN0⟩ := rates hK B.hb
  have er := B.err
  have e0 := errT_nonneg B.par
  have w := width_01 B.par r ν' hA hB hα (by linarith) hcov
  obtain ⟨e, he⟩ : ∃ e, e = errT K b (qq K b) (del b) (th K b) (κ / 2) (rr b ^ 2) (κ / 2) + 2 * epsN K b := ⟨_, rfl⟩
  rw [← he] at w er
  have e1 : 0 ≤ e := by rw [he]; positivity
  have z1 : zq ((α + κ) / 2) ≤ zq ((α + e) / 2) := zq_anti (by linarith) (by linarith) (by linarith)
  have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have b0 : (0 : ℝ) < b := by exact_mod_cast B.hb
  have l0 := lam_pos B.hb
  have a0 : 0 < th K b * (K * b) := mul_pos (th_pos hK B.hb) (by positivity)
  have ag : th K b * (K * b) * √(lam b / (K * b)) = 1 := by rw [scale_eq hK B.hb, div_self l0.ne', Real.sqrt_one]
  rcases le_or_gt (2 * √(vH K : ℝ) * zq ((α + κ) / 2) - κ) 0 with neg | pos
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg neg (Real.sqrt_nonneg _))]; exact zero_le
  obtain ⟨x, hx⟩ : ∃ x, x = (2 * √(vH K : ℝ) * zq ((α + κ) / 2) - κ) * √(lam b / (K * b)) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; exact mul_nonneg pos.le (Real.sqrt_nonneg _)
  have ex : th K b * (K * b) * x + 2 * (κ / 2) = 2 * √(vH K : ℝ) * zq ((α + κ) / 2) := by
    rw [hx, show th K b * (K * b) * ((2 * √(vH K : ℝ) * zq ((α + κ) / 2) - κ) * √(lam b / (K * b)))
      = (2 * √(vH K : ℝ) * zq ((α + κ) / 2) - κ) * (th K b * (K * b) * √(lam b / (K * b))) by ring, ag]; ring
  have h2 : 2 * √(vH K : ℝ) * zq ((α + κ) / 2) ≤ 2 * √(vH K : ℝ) * zq ((α + e) / 2) :=
    mul_le_mul_of_nonneg_left z1 (by positivity)
  rw [← ex] at h2
  have w2 := (ENNReal.ofReal_le_ofReal h2).trans w
  rw [ENNReal.ofReal_add (by positivity) (by linarith), ENNReal.ofReal_mul a0.le] at w2
  have w3 := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 w2
  rw [← hx]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 a0).ne' ENNReal.ofReal_ne_top).1 w3

/-- One layer: input space `X`, easy family `E`, hard family `Hd`, error `κ`. -/
structure Level (K b : ℕ) (κ : ℝ) {X : Type} [MeasurableSpace X] (E Hd : Set (BProb X)) : Prop where
  ne₀ : E.Nonempty
  ne₁ : Hd.Nonempty
  prob₀ : ∀ q ∈ E, IsProbabilityMeasure q.law
  prob₁ : ∀ q ∈ Hd, IsProbabilityMeasure q.law
  /-- for every easy member the standardised error is approximately `N(0,1)`, `D ≈ λ`, `D+C ≈ λ`
  and `D̂ ≈ λ` -/
  side₀ : ∀ q ∈ E, SideOK K b 1 κ (err01 q.rule) q.law
  /-- for every hard member the standardised error is approximately `N(0,1+μ_K)`, `D ≈ λ`, `D+C ≈
  (1+μ_K)λ` and `D̂ ≈ λ` -/
  side₁ : ∀ q ∈ Hd, SideOK K b (vH K) κ (err01 q.rule) q.law
  /-- the lower bound for all levels -/
  low : ∀ α : ℝ, 0 < α → α + κ < 1 → ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (lo hi : ObsSpace K b X Bool Bool × 𝒰 → ℝ), Measurable lo → Measurable hi →
    (∀ q ∈ Hd, ENNReal.ofReal (1 - α) ≤ bbCover q.rule ev01 q.law ν (Reg lo hi)) →
    ∃ q ∈ E, ENNReal.ofReal ((2 * √(vH K : ℝ) * zq ((α + κ) / 2) - κ) * √(lam b / (K * b)))
      ≤ bbWidth q.rule q.law ν (Reg lo hi)

lemma exists_good_of {M H : ℕ} [NeZero M] [NeZero H] {𝒵 : Type} [MeasurableSpace 𝒵] (P : Measure 𝒵)
    [IsProbabilityMeasure P] {B : Set (Fin M → 𝒵)} {ρ : ℝ} (h : (Measure.pi fun _ : Fin M => P).real B ≤ ρ) (h1 : ρ < 1) :
    ∃ ω : Om M H 𝒵, ω.1 ∉ B := by
  by_contra hno
  push Not at hno
  have all : B = univ := eq_univ_of_forall fun Z => hno (Z, fun _ => false, fun _ => (0, fun _ _ => false))
  rw [all, probReal_univ] at h
  linarith

lemma exists_MHU (K b c : ℕ) {t κ ρ : ℝ} (ρ0 : 0 < ρ) :
    ∃ (M H : ℕ) (_ : NeZero M) (_ : NeZero H), badU K b M κ c ≤ ρ ∧ 4 * K ^ 3 * b / M / t ^ 2 ≤ ρ ∧
      ((K * b : ℕ) : ℝ) ^ 2 / M ≤ ρ ∧ epsH K M H ≤ ρ := by
  have i : ∀ c : ℝ, Tendsto (fun M : ℕ => c / (M : ℝ)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have e1 := (badU_tendsto K b κ c).eventually (ge_mem_nhds ρ0)
  have e2 : ∀ᶠ M : ℕ in atTop, 4 * (K : ℝ) ^ 3 * b / M / t ^ 2 ≤ ρ := by
    have := (i (4 * (K : ℝ) ^ 3 * b)).div_const (t ^ 2)
    rw [zero_div] at this
    exact this.eventually (ge_mem_nhds ρ0)
  have e3 := (i (((K * b : ℕ) : ℝ) ^ 2)).eventually (ge_mem_nhds ρ0)
  obtain ⟨M, h1, h2, h3, h4⟩ := (e1.and (e2.and (e3.and (eventually_gt_atTop 0)))).exists
  have e4 : Tendsto (fun H : ℕ => epsH K M H) atTop (𝓝 0) := by
    have a := (Real.continuous_sqrt.tendsto 0).comp (i (2 ^ (K + 1)))
    rw [Real.sqrt_zero] at a
    have := a.const_mul (M : ℝ)
    rw [mul_zero] at this
    exact this
  obtain ⟨H, h5, h6⟩ := ((e4.eventually (ge_mem_nhds ρ0)).and (eventually_gt_atTop 0)).exists
  exact ⟨M, H, ⟨h4.ne'⟩, ⟨h6.ne'⟩, h1, h2, h3, h5⟩

lemma level_pick2 {a n l κ₀ : ℝ} (a0 : 0 < a) (n0 : 0 < n) (l0 : 0 < l) (k0 : 0 < κ₀) :
    ∃ t > 0, ∃ κ' > 0, a * t = κ₀ ∧ (2 * n + 1) * κ' ≤ κ₀ * l ∧ (2 + 1 / t) * κ' ≤ κ₀ := by
  obtain ⟨t, ht⟩ : ∃ t, t = κ₀ / a := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have p1 : 0 < 2 * n + 1 := by linarith
  have p2 : 0 < 2 + 1 / t := by positivity
  refine ⟨t, t0, min (κ₀ * l / (2 * n + 1)) (κ₀ / (2 + 1 / t)), by positivity, by rw [ht]; field_simp, ?_, ?_⟩
  · rw [mul_comm]; exact (le_div_iff₀ p1).1 (min_le_left _ _)
  · rw [mul_comm]; exact (le_div_iff₀ p2).1 (min_le_right _ _)

theorem level_of {K b : ℕ} (hK : 2 ≤ K) (hb : 0 < b) {κ κ₀ : ℝ} (k0 : 0 < κ₀) (hk : 8 * κ₀ ≤ κ) {𝒵 : Type}
    [MeasurableSpace 𝒵] {β : Multiset 𝒵 → 𝒵 → Bool} (P₀ P₁ : Measure 𝒵) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hβ : MeasB K b β) (mr₀ : Measurable (foldRisk (ellB β) P₀ : (Pt K b → 𝒵) → Fin K → ℝ))
    (mr₁ : Measurable (foldRisk (ellB β) P₁ : (Pt K b → 𝒵) → Fin K → ℝ))
    (s₀ : SideOK K b 1 κ₀ (ellB β) P₀) (s₁ : SideOK K b (vH K) κ₀ (ellB β) P₁)
    (hlow : ∀ α : ℝ, 0 < α → α + κ₀ < 1 →
      ∀ (𝒱 : Type) [MeasurableSpace 𝒱] (ν' : Measure 𝒱) [IsProbabilityMeasure ν'] (A B : (Pt K b → ℝ) × 𝒱 → ℝ),
        Measurable A → Measurable B → 1 - α ≤ coverage K b (ellB β) P₁ ν' (Reg A B) →
        ENNReal.ofReal ((2 * √(vH K : ℝ) * zq ((α + κ₀) / 2) - κ₀) * √(lam b / (K * b)))
          ≤ meanWidth K b (ellB β) P₀ ν' (Reg A B)) :
    ∃ (M H : ℕ) (_ : NeZero M) (_ : NeZero H) (E Hd : Set (BProb (Xin M H))), Level K b κ E Hd := by
  classical
  have hK0 : 0 < K := by omega
  have kp : 0 < κ := by linarith
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK0
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have n0 : (0 : ℝ) < K * b := by positivity
  have l0 := lam_pos hb
  have a0 : 0 < th K b * (K * b) := mul_pos (th_pos hK hb) n0
  obtain ⟨g, hg⟩ : ∃ g, g = √(lam b / (K * b)) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; exact Real.sqrt_pos.2 (by positivity)
  obtain ⟨t, t0, κ', k', at', h1, h2⟩ := level_pick2 a0 n0 l0 k0
  obtain ⟨G, hG⟩ := grid_exists (th K b * (K * b)) k0
  obtain ⟨s, hs⟩ : ∃ s, s = κ * g / 32 := ⟨_, rfl⟩
  have sp : 0 < s := by rw [hs]; positivity
  obtain ⟨ρ, ρ0, r1, r2⟩ : ∃ ρ > 0, ρ ≤ κ / 8 ∧ ρ ≤ s := ⟨min (κ / 8) s, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ρ', p0, p1, p2⟩ : ∃ ρ' > 0, ρ' ≤ ρ ∧ ρ' < 1 := ⟨min ρ (1 / 2), by positivity, min_le_left _ _,
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  obtain ⟨M, H, iM, iH, q1, q2, q3, q4⟩ := exists_MHU K b (Fintype.card (Option (Bool × G))) (t := s) (κ := κ') p0
  have mE := fun i => measurableSet_Ev K b (th K b * (K * b)) (lam b) κ₀ G i
  have B₀ := (prob_BadU (M := M) (P := P₀) hb hK0 hβ mr₀ mE k').trans q1
  have B₁ := (prob_BadU (M := M) (P := P₁) hb hK0 hβ mr₁ mE k').trans q1
  have m₀ := measurableSet_BadU (M := M) (P := P₀) hβ mr₀ mE κ'
  have m₁ := measurableSet_BadU (M := M) (P := P₁) hβ mr₁ mE κ'
  obtain ⟨S₀, hS₀⟩ : ∃ S, S = (BadU K b β P₀ (Ev K b (th K b * (K * b)) (lam b) κ₀ G) κ' : Set (Fin M → 𝒵)) := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S, S = (BadU K b β P₁ (Ev K b (th K b * (K * b)) (lam b) κ₀ G) κ' : Set (Fin M → 𝒵)) := ⟨_, rfl⟩
  have g₀ : ∀ ω : Om M H 𝒵, ω.1 ∉ S₀ → SideOK K b 1 κ (err01 (bbR β ω)) (popB ω) := fun ω hω =>
    side_mono hb (by linarith) (member_side P₀ hb hK hβ mr₀ k0 t0 s₀ at' hG h1 h2 (by rwa [hS₀] at hω))
  have g₁ : ∀ ω : Om M H 𝒵, ω.1 ∉ S₁ → SideOK K b (vH K) κ (err01 (bbR β ω)) (popB ω) := fun ω hω =>
    side_mono hb (by linarith) (member_side P₁ hb hK hβ mr₁ k0 t0 s₁ at' hG h1 h2 (by rwa [hS₁] at hω))
  rw [← hS₀] at B₀ m₀
  rw [← hS₁] at B₁ m₁
  refine ⟨M, H, iM, iH, {q | ∃ ω : Om M H 𝒵, ω.1 ∉ S₀ ∧ q = prob β ω}, {q | ∃ ω : Om M H 𝒵, ω.1 ∉ S₁ ∧ q = prob β ω}, ?_⟩
  obtain ⟨ω₀, hω₀⟩ := exists_good_of (H := H) P₀ B₀ p2
  obtain ⟨ω₁, hω₁⟩ := exists_good_of (H := H) P₁ B₁ p2
  refine ⟨⟨_, ω₀, hω₀, rfl⟩, ⟨_, ω₁, hω₁, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro q ⟨ω, -, rfl⟩; exact (inferInstance : IsProbabilityMeasure (popB ω))
  · rintro q ⟨ω, -, rfl⟩; exact (inferInstance : IsProbabilityMeasure (popB ω))
  · rintro q ⟨ω, hω, rfl⟩; exact g₀ ω hω
  · rintro q ⟨ω, hω, rfl⟩; exact g₁ ω hω
  · intro α hα hα1 𝒰 _ ν _ lo hi hl hh hcov
    rw [← hg]
    rcases lt_or_ge ((2 * √(vH K : ℝ) * zq ((α + κ) / 2) - κ) * g) 0 with neg | pos
    · refine ⟨_, ⟨ω₀, hω₀, rfl⟩, ?_⟩
      rw [ENNReal.ofReal_of_nonpos neg.le]; exact zero_le
    have low := hlow (α + κ / 2) (by linarith) (by linarith)
    rw [← hg] at low
    have z1 : zq ((α + κ) / 2) ≤ zq ((α + κ / 2 + κ₀) / 2) := zq_anti (by linarith) (by linarith) (by linarith)
    have z2 : 2 * √(vH K : ℝ) * zq ((α + κ) / 2) ≤ 2 * √(vH K : ℝ) * zq ((α + κ / 2 + κ₀) / 2) :=
      mul_le_mul_of_nonneg_left z1 (by positivity)
    have z3 : (2 * √(vH K : ℝ) * zq ((α + κ) / 2) - κ) * g + κ / 2 * g
        ≤ (2 * √(vH K : ℝ) * zq ((α + κ / 2 + κ₀) / 2) - κ₀) * g := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) g0.le
    have hc : ∀ ω : Om M H 𝒵, ω.1 ∉ S₁ → ENNReal.ofReal (1 - α) ≤ bbCover (bbR β ω) ev01 (popB ω) ν (Reg lo hi) :=
      fun ω hω => hcov (prob β ω) ⟨ω, hω, rfl⟩
    obtain ⟨ω, hω, hw⟩ := lift_gen (M := M) (H := H) ν P₀ P₁ hb hK0 hβ mr₀ mr₁ (α := α) (α₁ := α + κ / 2) (ρ := ρ')
      (t := s) sp p0.le hα.le pos m₀ m₁ B₀ B₁ low (by linarith) (by rw [hs] at r2 ⊢; linarith) hl hh hc
    exact ⟨prob β ω, ⟨ω, hω, rfl⟩, hw⟩

theorem level_ev {K : ℕ} (hK : 2 ≤ K) {κ : ℝ} (k0 : 0 < κ) : ∀ᶠ b : ℕ in atTop,
    ∃ (X : Type) (_ : Fintype X) (_ : MeasurableSpace X) (_ : MeasurableSingletonClass X) (E Hd : Set (BProb X)),
      Level K b κ E Hd := by
  have k8 : 0 < κ / 8 := by positivity
  filter_upwards [side_ev hK k8, base_low hK k8, eventually_gt_atTop 0] with b h1 h2 hb
  have hN : (K * b) ^ 4 ≠ 0 := pow_ne_zero _ (Nat.mul_ne_zero (by omega) (by omega))
  have : NeZero ((K * b) ^ 4) := ⟨hN⟩
  have r := real2_wrap (N := (K * b) ^ 4) hK hb (qq_nonneg K b) (qq_le_one K b) (del_pos hb).le (del_le_one hb)
  have mB : MeasB K b (betaF (clf K ((K * b) ^ 4) (qq K b) (pp K b (qq K b)) (del b))) := measB_clf _ _ _
  have hℓ := ellB_betaF (clf K ((K * b) ^ 4) (qq K b) (pp K b (qq K b)) (del b))
  obtain ⟨β, eβ⟩ : ∃ β, β = betaF (clf K ((K * b) ^ 4) (qq K b) (pp K b (qq K b)) (del b)) := ⟨_, rfl⟩
  rw [← eβ] at mB hℓ
  rw [← hℓ] at r
  obtain ⟨s₀, s₁⟩ := h1 _ _ _ r
  obtain ⟨M, H, _, _, E, Hd, L⟩ := level_of (κ := κ) hK hb k8 (by linarith) (ZO.pop ((K * b) ^ 4) false) (ZO.pop ((K * b) ^ 4) true)
    mB r.risk0 r.risk1 s₀ s₁ (h2 _ _ _ r)
  exact ⟨Xin M H, inferInstance, inferInstance, inferInstance, E, Hd, L⟩

end PriceOfTable.BW
