import BW.BlackBox01
/-! # The lifting theorem -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

section
variable {K b M H : ℕ} [NeZero M] [NeZero H] {𝒵 : Type} [MeasurableSpace 𝒵] {β : Multiset 𝒵 → 𝒵 → Bool}

/-- The black-box problem given by the hidden table `ω`. -/
noncomputable def prob (β : Multiset 𝒵 → 𝒵 → Bool) (ω : Om M H 𝒵) : BProb (Xin M H) := ⟨bbR β ω, popB ω⟩

lemma cov_mono (ω : Om M H 𝒵) {w w' : ℝ} (h : w ≤ w') : (prob β ω).cov K b w ≤ (prob β ω).cov K b w' :=
  measureReal_mono (μ := sampleLaw K b (popB ω)) (fun _ hd => le_trans (show |_| ≤ w from hd) h) (measure_ne_top _ _)

lemma member_facts (P : Measure 𝒵) [IsProbabilityMeasure P] (hb : 0 < b) (hK : 0 < K) (hβ : MeasB K b β)
    (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ)) {w κ t τ α α₂ : ℝ} (t0 : 0 < t)
    (h1 : (2 * (K * b) + 1) * κ ≤ τ) (h2 : (2 + 1 / t) * κ ≤ α - α₂)
    (h3 : 1 - α₂ ≤ (sampleLaw K b P).real (Ecov β P w)) {ω : Om M H 𝒵} (hω : ω.1 ∉ Bad K b β P w κ) :
    |(prob β ω).D K b - Dn K b (ellB β) P| ≤ τ ∧ |(prob β ω).C K b - Cn K b (ellB β) P| ≤ τ ∧
      1 - α ≤ (prob β ω).cov K b (w + t) := by
  obtain ⟨a1, a2, a3⟩ := good_member P hb hK hβ mr t0 hω
  exact ⟨a1.trans h1, a2.trans h1, le_trans (by linarith) a3⟩

end

section
variable {D0 D1 C1 D C m τ η ζ S s : ℝ}

lemma num_dc (D00 : 0 < D0) (z0 : 0 < ζ) (h4 : ζ ≤ 1 / 4) (hη : 0 < η) (m0 : 0 ≤ m) (hm : m + 1 ≤ S ^ 2)
    (H2 : ζ * (S ^ 2 + 3) ≤ η / 2) (h01 : |D1 - D0| ≤ ζ * D0) (hD : |D - D1| ≤ ζ * D0) (hC : |C - C1| ≤ ζ * D0)
    (hC1 : |C1 - m * D1| ≤ ζ * D1) : |C - m * D| ≤ η * D := by
  have b1 := abs_le.1 h01
  have b2 := abs_le.1 hD
  have b3 := abs_le.1 hC
  have b4 := abs_le.1 hC1
  have zD : 0 < ζ * D0 := by positivity
  have e1 : ζ * D1 ≤ 2 * (ζ * D0) := by nlinarith
  have e2 : D0 / 2 ≤ D := by nlinarith
  have e3 : ζ * D0 * (m + 4) ≤ η / 2 * D0 := by
    have : ζ * (m + 4) ≤ η / 2 := le_trans (mul_le_mul_of_nonneg_left (by linarith) z0.le) H2
    nlinarith
  have e4 : |m * D1 - m * D| ≤ m * (ζ * D0) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg m0, abs_sub_comm]; exact mul_le_mul_of_nonneg_left hD m0
  have b5 := abs_le.1 e4
  have e5 : η / 2 * D0 ≤ η * D := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith [b3.1, b3.2, b4.1, b4.2, b5.1, b5.2]

end

/-- If two families satisfy these numerical conditions, the conclusions hold (independently of
the construction). -/
structure FamNum (K b : ℕ) (α η ζ S t g z z₂ s D0 D1 C0 C1 : ℝ) : Prop where
  hz : z = zq (α / 2)
  hs : s = √(1 + mu K b)
  zp : 0 < z
  s1 : 1 ≤ s
  hS : s ≤ S
  mS : mu K b + 1 ≤ S ^ 2
  m0 : 0 < mu K b
  z0 : 0 < ζ
  h4 : ζ ≤ 1 / 4
  H1 : ζ * (3 * S + 2 * η + 2) ≤ η / 2
  H2 : ζ * (S ^ 2 + 3) ≤ η / 2
  hη : 0 < η
  D00 : 0 < D0
  Dnear : |D1 - D0| ≤ ζ * D0
  Ce : |C0| ≤ ζ * D0
  Ch : |C1 - mu K b * D1| ≤ ζ * D1
  n0 : (0 : ℝ) < K * b
  g0 : 0 < g
  hg : g = √(D0 / (K * b))
  hz2 : z₂ ≤ (1 + ζ) * z
  tη : t ≤ η / 2 * (z * g)

section fam
variable {K b : ℕ} {α η ζ S t g z z₂ s D0 D1 C0 C1 : ℝ} (N : FamNum K b α η ζ S t g z z₂ s D0 D1 C0 C1)
include N

lemma FamNum.z4 : 4 * ζ ≤ η / 2 := by
  have h1 : 1 ≤ S ^ 2 := one_le_pow₀ (N.s1.trans N.hS)
  exact le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) N.z0.le) N.H2

lemma FamNum.half {D : ℝ} (h : (1 - 2 * ζ) * D0 ≤ D) : D0 / 2 ≤ D := by
  have := N.D00; have := N.h4; nlinarith

lemma FamNum.wide {r D : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ S) (h1 : (1 - 2 * ζ) * D0 ≤ D) (h2 : D ≤ (1 + 2 * ζ) * D0) :
    (r + ζ) * (z₂ * g) + t ≤ (r + η) * (z * √(D / (K * b))) := by
  have zg : 0 < z * g := mul_pos N.zp N.g0
  have a := num_ok (η := η) N.z0 N.h4 hr N.H1
  have sq := (num_sqrt N.z0 N.h4 N.D00 N.n0 N.hg h1 h2).1
  have a3 : (r + ζ) * (z₂ * g) ≤ (r + ζ) * ((1 + ζ) * z * g) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right N.hz2 N.g0.le) (by linarith [N.z0])
  have a4 : (r + η) * (z * ((1 - 2 * ζ) * g)) ≤ (r + η) * (z * √(D / (K * b))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sq N.zp.le) (by linarith [N.hη])
  have a5 := mul_le_mul_of_nonneg_right a zg.le
  calc (r + ζ) * (z₂ * g) + t ≤ (r + ζ) * ((1 + ζ) * z * g) + η / 2 * (z * g) := add_le_add a3 N.tη
    _ = ((r + ζ) * (1 + ζ) + η / 2) * (z * g) := by ring
    _ ≤ (r + η) * (1 - 2 * ζ) * (z * g) := a5
    _ = (r + η) * (z * ((1 - 2 * ζ) * g)) := by ring
    _ ≤ _ := a4

lemma FamNum.target {D : ℝ} (h1 : (1 - 2 * ζ) * D0 ≤ D) (h2 : D ≤ (1 + 2 * ζ) * D0) :
    (s - η) * (2 * z * √(D / (K * b))) ≤ max 0 (2 * (s - η) * (1 + ζ)) * (z * g) := by
  have zg : 0 < z * g := mul_pos N.zp N.g0
  have sb := (num_sqrt N.z0 N.h4 N.D00 N.n0 N.hg h1 h2).2
  have zp := N.zp
  rcases le_total (s - η) 0 with hn | hp
  · exact (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)).trans (mul_nonneg (le_max_left _ _) zg.le)
  · calc (s - η) * (2 * z * √(D / (K * b))) ≤ (s - η) * (2 * z * ((1 + ζ) * g)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sb (by linarith)) hp
      _ = 2 * (s - η) * (1 + ζ) * (z * g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) zg.le

theorem fam_price {X : Type} [MeasurableSpace X] {E Hd : Set (BProb X)} (ne1 : E.Nonempty) (ne2 : Hd.Nonempty)
    (pr : ∀ q ∈ E ∪ Hd, IsProbabilityMeasure q.law)
    (fe : ∀ q ∈ E, |q.D K b - D0| ≤ ζ * D0 ∧ |q.C K b - C0| ≤ ζ * D0 ∧ 1 - α ≤ q.cov K b ((1 + ζ) * (z₂ * g) + t))
    (fh : ∀ q ∈ Hd, |q.D K b - D1| ≤ ζ * D0 ∧ |q.C K b - C1| ≤ ζ * D0 ∧ 1 - α ≤ q.cov K b ((s + ζ) * (z₂ * g) + t))
    (low : ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (lo hi : ObsSpace K b X Bool Bool × 𝒰 → ℝ), Measurable lo → Measurable hi →
      (∀ q ∈ Hd, ENNReal.ofReal (1 - α) ≤ bbCover q.rule ev01 q.law ν (Reg lo hi)) →
      ∃ q ∈ E, ENNReal.ofReal (max 0 (2 * (s - η) * (1 + ζ)) * (z * g)) ≤ bbWidth q.rule q.law ν (Reg lo hi)) :
    BlackBoxPrice K b α η X E Hd := by
  have hη := N.hη
  have D00 := N.D00
  have z4 := N.z4
  have dn := abs_le.1 N.Dnear
  have zD : 0 < ζ * D0 := mul_pos N.z0 D00
  have rng : ∀ q ∈ E ∪ Hd, (1 - 2 * ζ) * D0 ≤ q.D K b ∧ q.D K b ≤ (1 + 2 * ζ) * D0 := by
    rintro q (hq | hq)
    · have := abs_le.1 (fe q hq).1
      constructor <;> linarith [this.1, this.2]
    · have := abs_le.1 (fh q hq).1
      constructor <;> linarith [this.1, this.2, dn.1, dn.2]
  have mono : ∀ q ∈ E ∪ Hd, ∀ {w w' : ℝ}, w ≤ w' → q.cov K b w ≤ q.cov K b w' := fun q hq w w' h => by
    have := pr q hq
    exact measureReal_mono (μ := sampleLaw K b q.law) (fun _ hd => le_trans (show |_| ≤ w from hd) h) (measure_ne_top _ _)
  exact
    { easy_ne := ne1, hard_ne := ne2, prob := pr
      D_pos := fun q hq => lt_of_lt_of_le (by positivity) (N.half (rng q hq).1)
      D_near := fun q hq q' hq' => by
        have r := rng q hq
        have r' := rng q' hq'
        have hh := N.half r'.1
        have x1 : 4 * ζ * D0 ≤ η / 2 * D0 := mul_le_mul_of_nonneg_right z4 D00.le
        have x2 : η * (D0 / 2) ≤ η * q'.D K b := mul_le_mul_of_nonneg_left hh hη.le
        rw [abs_le]; constructor <;> linarith [r.1, r.2, r'.1, r'.2]
      C_easy := fun q hq => by
        have a := abs_le.1 (fe q hq).2.1
        have a' := abs_le.1 N.Ce
        have hh := N.half (rng q (Or.inl hq)).1
        have x1 : 4 * ζ * D0 ≤ η / 2 * D0 := mul_le_mul_of_nonneg_right z4 D00.le
        have x2 : η * (D0 / 2) ≤ η * q.D K b := mul_le_mul_of_nonneg_left hh hη.le
        rw [abs_le]; constructor <;> linarith [a.1, a.2, a'.1, a'.2]
      C_hard := fun q hq => num_dc D00 N.z0 N.h4 hη N.m0.le N.mS N.H2 N.Dnear (fh q hq).1 (fh q hq).2.1 N.Ch
      lower := fun 𝒰 _ ν _ lo hi hl hh hcov => by
        obtain ⟨q, hq, hw⟩ := low 𝒰 ν lo hi hl hh hcov
        refine ⟨q, hq, le_trans (ENNReal.ofReal_le_ofReal ?_) hw⟩
        rw [← N.hs, ← N.hz]
        exact N.target (rng q (Or.inl hq)).1 (rng q (Or.inl hq)).2
      easy_ok := fun q hq => by
        rw [← N.hz]
        have r := rng q (Or.inl hq)
        exact (fe q hq).2.2.trans (mono q (Or.inl hq) (N.wide zero_le_one (N.s1.trans N.hS) r.1 r.2))
      hard_ok := fun q hq => by
        rw [← N.hz, ← N.hs]
        have r := rng q (Or.inr hq)
        exact (fh q hq).2.2.trans (mono q (Or.inr hq) (N.wide (by linarith [N.s1]) N.hS r.1 r.2)) }

end fam

lemma pick {n D0 ζ α α₁ α₂ η z g : ℝ} (n0 : 0 < n) (zD : 0 < ζ * D0) (a1 : α < α₁) (a2 : α₂ < α) (hη : 0 < η) (zg : 0 < z * g) :
    ∃ t > 0, ∃ κ > 0, ∃ ρ > 0, 8 * t = min η 1 * (z * g) ∧ t ≤ η / 2 * (z * g) ∧ (2 * n + 1) * κ ≤ ζ * D0 ∧
      (2 + 1 / t) * κ ≤ α - α₂ ∧ ρ ≤ (α₁ - α) / 4 ∧ ρ ≤ t := by
  have c0 : 0 < min η 1 := lt_min hη one_pos
  obtain ⟨t, ht⟩ : ∃ t, t = min η 1 * (z * g) / 8 := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have tη : t ≤ η / 2 * (z * g) := by
    have : min η 1 ≤ η := min_le_left _ _
    rw [ht]; nlinarith
  have p1 : 0 < 2 * n + 1 := by linarith
  have p2 : 0 < 2 + 1 / t := by positivity
  have p3 : 0 < α - α₂ := by linarith
  refine ⟨t, t0, min (ζ * D0 / (2 * n + 1)) ((α - α₂) / (2 + 1 / t)), by positivity, min ((α₁ - α) / 4) t,
    lt_min (by linarith) t0, by rw [ht]; ring, tη, ?_, ?_, min_le_left _ _, min_le_right _ _⟩
  · rw [mul_comm]; exact (le_div_iff₀ p1).1 (min_le_left _ _)
  · rw [mul_comm]; exact (le_div_iff₀ p2).1 (min_le_right _ _)

lemma num_W {s S η ζ z z₁ g t : ℝ} (z0 : 0 < ζ) (h4 : ζ ≤ 1 / 4) (s1 : 1 ≤ s) (hS : s ≤ S) (hη : 0 < η)
    (H1 : ζ * (3 * S + 2 * η + 2) ≤ η / 2) (g0 : 0 < g) (zp : 0 < z) (hz1 : (1 - ζ) * z ≤ z₁)
    (ht : 8 * t = min η 1 * (z * g)) :
    max 0 (2 * (s - η) * (1 + ζ)) * (z * g) + 8 * t ≤ (s - ζ) * (2 * z₁ * g) := by
  have zg : 0 < z * g := mul_pos zp g0
  have x1 : (s - ζ) * (2 * ((1 - ζ) * z) * g) ≤ (s - ζ) * (2 * z₁ * g) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) g0.le) (by linarith)
  have x2 := mul_le_mul_of_nonneg_right (num_low z0 h4 s1 hS hη H1) zg.le
  rw [ht]
  calc max 0 (2 * (s - η) * (1 + ζ)) * (z * g) + min η 1 * (z * g)
      = (max 0 (2 * (s - η) * (1 + ζ)) + min η 1) * (z * g) := by ring
    _ ≤ 2 * ((s - ζ) * (1 - ζ)) * (z * g) := x2
    _ = (s - ζ) * (2 * ((1 - ζ) * z) * g) := by ring
    _ ≤ _ := x1

theorem lift_core {K b M H : ℕ} [NeZero M] [NeZero H] {𝒵 : Type} [MeasurableSpace 𝒵] {β : Multiset 𝒵 → 𝒵 → Bool}
    (P₀ P₁ : Measure 𝒵) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hb : 0 < b) (hK : 0 < K) (hβ : MeasB K b β)
    (mr₀ : Measurable (foldRisk (ellB β) P₀ : (Pt K b → 𝒵) → Fin K → ℝ))
    (mr₁ : Measurable (foldRisk (ellB β) P₁ : (Pt K b → 𝒵) → Fin K → ℝ))
    {α α₁ α₂ η ζ S t κ g z z₂ s D0 D1 C0 C1 W w₀ w₁ : ℝ} (N : FamNum K b α η ζ S t g z z₂ s D0 D1 C0 C1)
    (hD0 : D0 = Dn K b (ellB β) P₀) (hD1 : D1 = Dn K b (ellB β) P₁) (hC0 : C0 = Cn K b (ellB β) P₀)
    (hC1 : C1 = Cn K b (ellB β) P₁) (t0 : 0 < t) (k0 : 0 < κ) (hα : 0 ≤ α) (k1 : (2 * (K * b) + 1) * κ ≤ ζ * D0)
    (k2 : (2 + 1 / t) * κ ≤ α - α₂) (bn : 0 ≤ badB K b M κ) (b1 : badB K b M κ < 1)
    (hw₀ : w₀ = (1 + ζ) * (z₂ * g)) (hw₁ : w₁ = (s + ζ) * (z₂ * g))
    (e2 : 1 - α₂ ≤ (sampleLaw K b P₀).real (Ecov β P₀ w₀)) (h2 : 1 - α₂ ≤ (sampleLaw K b P₁).real (Ecov β P₁ w₁))
    (hlow : ∀ (𝒱 : Type) [MeasurableSpace 𝒱] (ν' : Measure 𝒱) [IsProbabilityMeasure ν'] (A B : (Pt K b → ℝ) × 𝒱 → ℝ),
      Measurable A → Measurable B → 1 - α₁ ≤ coverage K b (ellB β) P₁ ν' (Reg A B) →
      ENNReal.ofReal W ≤ meanWidth K b (ellB β) P₀ ν' (Reg A B))
    (c1 : α + badB K b M κ + (4 * K ^ 3 * b / M / t ^ 2 + epsH K M H + ((K * b : ℕ) : ℝ) ^ 2 / M) ≤ α₁)
    (c2 : max 0 (2 * (s - η) * (1 + ζ)) * (z * g) + badB K b M κ + (epsH K M H + ((K * b : ℕ) : ℝ) ^ 2 / M) + 2 * t < W) :
    ∃ E Hd : Set (BProb (Xin M H)), BlackBoxPrice K b α η (Xin M H) E Hd := by
  refine ⟨{q | ∃ ω : Om M H 𝒵, ω.1 ∉ Bad K b β P₀ w₀ κ ∧ q = prob β ω},
    {q | ∃ ω : Om M H 𝒵, ω.1 ∉ Bad K b β P₁ w₁ κ ∧ q = prob β ω}, fam_price N ?_ ?_ ?_ ?_ ?_ ?_⟩
  · obtain ⟨ω, hω⟩ := exists_good (M := M) (H := H) P₀ hb hK hβ mr₀ w₀ k0 b1
    exact ⟨_, ω, hω, rfl⟩
  · obtain ⟨ω, hω⟩ := exists_good (M := M) (H := H) P₁ hb hK hβ mr₁ w₁ k0 b1
    exact ⟨_, ω, hω, rfl⟩
  · rintro q (⟨ω, -, rfl⟩ | ⟨ω, -, rfl⟩) <;> exact (inferInstance : IsProbabilityMeasure (popB ω))
  · rintro q ⟨ω, hω, rfl⟩
    have := member_facts P₀ hb hK hβ mr₀ t0 k1 k2 e2 hω
    rwa [← hD0, ← hC0, hw₀] at this
  · rintro q ⟨ω, hω, rfl⟩
    have := member_facts P₁ hb hK hβ mr₁ t0 k1 k2 h2 hω
    rwa [← hD1, ← hC1, hw₁] at this
  · intro 𝒰 _ ν _ lo hi hl hh hcov
    have hc : ∀ ω : Om M H 𝒵, ω.1 ∉ Bad K b β P₁ w₁ κ →
        ENNReal.ofReal (1 - α) ≤ bbCover (bbR β ω) ev01 (popB ω) ν (Reg lo hi) := fun ω hω => hcov (prob β ω) ⟨ω, hω, rfl⟩
    have W0 : 0 ≤ max 0 (2 * (s - η) * (1 + ζ)) * (z * g) := mul_nonneg (le_max_left _ _) (mul_pos N.zp N.g0).le
    obtain ⟨ω, hω, hw⟩ := lift_lower (M := M) (H := H) ν P₀ P₁ hb hK hβ mr₀ mr₁ (α := α) (α₁ := α₁) (w₀ := w₀) (w₁ := w₁)
      t0 k0 hα W0 bn hlow c1 c2 hl hh hc
    exact ⟨prob β ω, ⟨ω, hω, rfl⟩, hw⟩

lemma sum_c1 {α α₁ B d e n ρ : ℝ} (q1 : B ≤ ρ) (q2 : d ≤ ρ) (q3 : n ≤ ρ) (q4 : e ≤ ρ) (r1 : ρ ≤ (α₁ - α) / 4) :
    α + B + (d + e + n) ≤ α₁ := by linarith

lemma sum_c2 {W' B e n t W ρ : ℝ} (W2 : W' + 8 * t ≤ W) (t0 : 0 < t) (r2 : ρ ≤ t) (q1 : B ≤ ρ) (q3 : n ≤ ρ) (q4 : e ≤ ρ) :
    W' + B + (e + n) + 2 * t < W := by linarith

lemma sum_b1 {α α₁ B ρ : ℝ} (hα : 0 < α) (a : α₁ < 1) (q1 : B ≤ ρ) (r1 : ρ ≤ (α₁ - α) / 4) : B < 1 := by linarith

theorem lift {X : Type} [MeasurableSpace X] {K b : ℕ} (hK : 2 ≤ K) (hb : 0 < b) {α α₁ α₂ η ζ S : ℝ} (f : Clf X)
    (P₀ P₁ : Measure (X × Bool)) (hβ : MeasB K b (betaF f)) (T1 : TablePrice K b α₁ ζ f P₀ P₁)
    (T2 : TablePrice K b α₂ ζ f P₀ P₁) (hα : 0 < α) (a1 : α < α₁) (a1' : α₁ < 1) (a2 : α₂ < α) (hη : 0 < η)
    (zp : 0 < zq (α / 2)) (hz1 : (1 - ζ) * zq (α / 2) ≤ zq (α₁ / 2)) (hz2 : zq (α₂ / 2) ≤ (1 + ζ) * zq (α / 2))
    (hS : √(1 + mu K b) ≤ S) (z0 : 0 < ζ) (h4 : ζ ≤ 1 / 4) (H1 : ζ * (3 * S + 2 * η + 2) ≤ η / 2)
    (H2 : ζ * (S ^ 2 + 3) ≤ η / 2) :
    ∃ (M H : ℕ) (_ : NeZero M) (_ : NeZero H) (E Hd : Set (BProb (Xin M H))), BlackBoxPrice K b α η (Xin M H) E Hd := by
  have hK0 : 0 < K := by omega
  have := T1.prob₀
  have := T1.prob₁
  have hℓ := ellB_betaF f
  obtain ⟨β, eβ⟩ : ∃ β, β = betaF f := ⟨_, rfl⟩
  rw [← eβ] at hβ hℓ
  have mr₀ := T1.risk₀
  have mr₁ := T1.risk₁
  have D00 := T1.D_pos₀
  have Dnear := T1.D_near
  have Ce := T1.C_easy
  have Ch := T1.C_hard
  have low := T1.lower
  have e2 := T2.easy_ok
  have h2 := T2.hard_ok
  rw [← hℓ] at mr₀ mr₁ D00 Dnear Ce Ch e2 h2 low
  have n0 : (0 : ℝ) < K * b := by positivity
  have g0 : 0 < √(Dn K b (ellB β) P₀ / (K * b)) := Real.sqrt_pos.2 (by positivity)
  have m0 : 0 < mu K b := mu_pos hK hb
  have ss : √(1 + mu K b) ^ 2 = 1 + mu K b := Real.sq_sqrt (by linarith)
  have s1 : 1 ≤ √(1 + mu K b) := Real.one_le_sqrt.2 (by linarith)
  have mS : mu K b + 1 ≤ S ^ 2 := by rw [add_comm, ← ss]; exact pow_le_pow_left₀ (by linarith) hS 2
  obtain ⟨t, t0, κ, k0, ρ, r0, ht, tη, k1, k2, r1, r2⟩ := pick n0 (mul_pos z0 D00) a1 a2 hη (mul_pos zp g0)
  obtain ⟨M, H, iM, iH, q1, q2, q3, q4⟩ := exists_MH K b (t := t) (κ := κ) r0
  have bn : 0 ≤ badB K b M κ := by unfold badB; positivity
  have N : FamNum K b α η ζ S t (√(Dn K b (ellB β) P₀ / (K * b))) (zq (α / 2)) (zq (α₂ / 2)) (√(1 + mu K b))
      (Dn K b (ellB β) P₀) (Dn K b (ellB β) P₁) (Cn K b (ellB β) P₀) (Cn K b (ellB β) P₁) :=
    { hz := rfl, hs := rfl, zp := zp, s1 := s1, hS := hS, mS := mS, m0 := m0, z0 := z0, h4 := h4, H1 := H1, H2 := H2, hη := hη
      D00 := D00, Dnear := Dnear, Ce := Ce, Ch := Ch, n0 := n0, g0 := g0, hg := rfl, hz2 := hz2, tη := tη }
  have W2 := num_W z0 h4 s1 hS hη H1 g0 zp hz1 ht
  exact ⟨M, H, iM, iH, lift_core P₀ P₁ hb hK0 hβ mr₀ mr₁ N rfl rfl rfl rfl t0 k0 hα.le k1 k2 bn (sum_b1 hα a1' q1 r1) rfl rfl
    e2 h2 low (sum_c1 q1 q2 q3 q4 r1) (sum_c2 W2 t0 r2 q1 q3 q4)⟩

end PriceOfTable.BW
