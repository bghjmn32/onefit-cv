import BlindFit.ATwo
import BlindFit.AEcho
/-! # The theorem from the three separate blocks -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable

namespace BlindFit

namespace BlkA
variable {N K b M : ℕ} [NeZero N] {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- If the guess is far from `cBar / dBar` with probability `2 / 5` over tables, data and coins, then there is a good table for
which it is far from the ratio of the two parts of the variance with probability `39 / 100` over data and coins. -/
theorem one_side {Q : Measure ((CVNet.Pt K b → Fin N) × 𝒰)} [IsProbabilityMeasure Q] (hK : 2 ≤ K) (hb : 1 ≤ b)
    {ℓ ρ δ σ θ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) (hδ : δ ≤ 1 / 40) (hσ : θ + 8 * δ ≤ σ)
    (hbad : (tabLaw N ρ).real (goodTab K b N ℓ ρ δ)ᶜ ≤ 1 / 200)
    {plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Fin N → ℝ} (hp : Measurable plan)
    {est : ((CVNet.Pt K b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) → ℝ} (he : Measurable est)
    (h : 2 / 5 ≤ ((tabLaw N ρ).prod Q).real {p | σ ≤ |est (seen p.1 plan p.2) - cBar K b ρ / dBar K|}) :
    ∃ G ∈ goodTab K b N ℓ ρ δ, 39 / 100 ≤ Q.real
      {q | θ ≤ |est (seen G plan q) - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|} := by
  have mE : MeasurableSet {p : Tab N × ((CVNet.Pt K b → Fin N) × 𝒰) | σ ≤ |est (seen p.1 plan p.2) - cBar K b ρ / dBar K|} :=
    measurableSet_le measurable_const ((he.comp (measurable_seen hp)).sub_const _).abs
  obtain ⟨G, hG, h2⟩ := exists_good (Γ := tabLaw N ρ) (Q := Q) mE (a := 39 / 100) (by norm_num) hbad
    (by refine lt_of_lt_of_le ?_ h; norm_num)
  refine ⟨G, hG, h2.trans (measureReal_mono fun q hq => ?_)⟩
  have h3 := (good_facts hK hb h0 h1 hδ hG).2.2.2
  have h4 : σ ≤ |est (seen G plan q) - cBar K b ρ / dBar K| := hq
  have h5 := abs_sub_le (est (seen G plan q)) ((look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)) (cBar K b ρ / dBar K)
  show θ ≤ |est (seen G plan q) - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|
  linarith

/-- **The lower bound.** For every rule and every estimator there is a good table with a large error. The tolerance `δ` of the
good tables may be any number up to `1 / (800 (K + M))`. -/
theorem blind_lower (hB : BlockSeen) (hK : 2 ≤ K) (hb : 1 ≤ b) {ℓ δ : ℝ} (hδ : δ ≤ 1 / (800 * ((K : ℝ) + M)))
    (h1 : (tabLaw N (1 / (2 * ((K : ℝ) + M)))).real (goodTab K b N ℓ (1 / (2 * ((K : ℝ) + M))) δ)ᶜ ≤ 1 / 200)
    (h0 : (tabLaw N 0).real (goodTab K b N ℓ 0 δ)ᶜ ≤ 1 / 200) (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Fin N → ℝ} (hp : Measurable plan)
    {est : ((CVNet.Pt K b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) → ℝ} (he : Measurable est) :
    ∃ G ∈ goodTab K b N ℓ (1 / (2 * ((K : ℝ) + M))) δ ∪ goodTab K b N ℓ 0 δ,
      39 / 100 ≤ ((CVNet.sampleLaw K b (unifPt N)).prod ν).real
        {q | 1 / (5 * ((K : ℝ) + M)) ≤ |est (seen G plan q)
          - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|} := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  set r : ℝ := (K : ℝ) + M with hr
  have hr2 : 2 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hinv : r⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hr0 (by norm_num)]; norm_num; linarith
  have hi0 : 0 < r⁻¹ := inv_pos.mpr hr0
  have eρ : 1 / (2 * r) = r⁻¹ / 2 := by field_simp
  have eδ : 1 / (800 * r) = r⁻¹ / 800 := by field_simp
  have eθ : 1 / (5 * r) = r⁻¹ / 5 := by field_simp
  have hρ0 : 0 ≤ 1 / (2 * r) := by positivity
  have hρ1 : 1 / (2 * r) ≤ 1 / 2 := by rw [eρ]; linarith
  rw [eδ] at hδ
  have hδ1 : δ ≤ 1 / 40 := by linarith
  have hd := dBar_ge hK
  have hq : 17 / 20 * (1 / (2 * r)) ≤ cBar K b (1 / (2 * r)) / dBar K := by
    rw [le_div_iff₀ (by linarith)]; exact (cBar_bounds hK hb hρ0 hρ1).1
  set d : ℝ := cBar K b (1 / (2 * r)) / dBar K with hdd
  have hd0 : 0 ≤ d := le_trans (by positivity) hq
  have hσ : 1 / (5 * r) + 8 * δ ≤ d / 2 := by
    rw [eρ] at hq; rw [eθ]; linarith
  have h4 := two_points_avg (Γ₁ := tabLaw N (1 / (2 * r))) (Γ₀ := tabLaw N 0) (Q := (CVNet.sampleLaw K b (unifPt N)).prod ν)
    (ε := 1 / 5) (δ := d / 2) (d₁ := d) (d₀ := cBar K b 0 / dBar K) (see := fun G q => seen G plan q) (measurable_seen hp)
    (seen_tv hB hρ0 (by rw [← hr]; field_simp; exact le_rfl) plan)
    (by rw [cBar_zero, zero_div, sub_zero, abs_of_nonneg hd0]; linarith) he
  rcases le_total (2 / 5) (((tabLaw N (1 / (2 * r))).prod ((CVNet.sampleLaw K b (unifPt N)).prod ν)).real
    {p | d / 2 ≤ |est (seen p.1 plan p.2) - d|}) with h5 | h5
  · obtain ⟨G, hG, h6⟩ := one_side hK hb hρ0 hρ1 hδ1 hσ h1 hp he h5
    exact ⟨G, Or.inl hG, h6⟩
  · have h7 : 2 / 5 ≤ ((tabLaw N 0).prod ((CVNet.sampleLaw K b (unifPt N)).prod ν)).real
        {p | d / 2 ≤ |est (seen p.1 plan p.2) - cBar K b 0 / dBar K|} := by linarith
    obtain ⟨G, hG, h6⟩ := one_side hK hb le_rfl (by norm_num) hδ1 hσ h0 hp he h7
    exact ⟨G, Or.inr hG, h6⟩

end BlkA

open BlkA

/-- **The theorem with one class of learners for all numbers of refits up to a bound.** It contains the statement of the
interface: there the class may depend on the number `M` of refits, here one class serves every `M ≤ M₀`. It also records that
the denominator of the ratio is at least `1 / 4`. -/
def HeadlineUpTo : Prop := ∀ K : ℕ, 2 ≤ K → ∃ (C : ℝ) (b₀ : ℕ), ∀ b : ℕ, b₀ ≤ b → ∀ M₀ : ℕ,
  ∃ (N : ℕ) (_ : NeZero N) (𝓛 : Set (Tab N)),
    (∀ G ∈ 𝓛, 1 / 4 ≤ (look K b G).Dn (unifPt N)) ∧
    (∀ G ∈ 𝓛, Nonempty (EchoFit.DeletionTablesUpTo (look K b G) (unifPt N) 1 (1 / 4) 1
        (C * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) b) ∧ EchoFit.EqualPairs (look K b G) (unifPt N)) ∧
    (∀ G ∈ 𝓛, ∀ k q : Fin K, k ≠ q → ∀ t : ℝ, 0 < t →
      ((CVNet.sampleLaw K b (unifPt N)).prod (EchoFit.diceLaw b)).real
          {s | t < |EchoFit.Chat (look K b G) (Nat.sqrt b) k q s.1 s.2 / (look K b G).Dhat s.1
            - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|}
        ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ) * (1 + 1 / t)) ∧
    ∀ M : ℕ, M ≤ M₀ → ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Fin N → ℝ), Measurable plan →
      ∀ est : ((CVNet.Pt K b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) → ℝ, Measurable est →
      ∃ G ∈ 𝓛, 39 / 100 ≤ ((CVNet.sampleLaw K b (unifPt N)).prod ν).real
        {q | 1 / (5 * ((K : ℝ) + M)) ≤ |est (seen G plan q)
          - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|}

theorem HeadlineUpTo.headline (h : HeadlineUpTo) : Headline := by
  intro K hK
  obtain ⟨C, b₀, hC⟩ := h K hK
  refine ⟨C, b₀, fun b hb M => ?_⟩
  obtain ⟨N, hN, 𝓛, -, h1, h2, h3⟩ := hC b hb M
  exact ⟨N, hN, 𝓛, h1, h2, h3 M le_rfl⟩

/-- **Assembly.** The class consists of all tables that are good for some correlation `ρ` between `0` and `1 / 2`. -/
theorem headlineUpTo_of (hB : BlockSeen) (hC : BlockMean) (hD : BlockTidy) : HeadlineUpTo := by
  intro K hK
  obtain ⟨CM, hCM0, hM⟩ := hC K hK
  obtain ⟨CT, b₁, hCT1, hT⟩ := hD K hK
  obtain ⟨CR, b₂, hCR0, hR⟩ := ratio_rate.{0} hK hCT1
  refine ⟨max CT CR, max b₁ (max b₂ 400), ?_⟩
  intro b hb M₀
  have hb1 : b₁ ≤ b := (le_max_left _ _).trans hb
  have hb2 : b₂ ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hb3 : 400 ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hb0 : 1 ≤ b := by omega
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (400 : ℝ) ≤ b := by exact_mod_cast hb3
  have hn : 400 ≤ (K : ℝ) * b := by nlinarith
  have hM0 : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg M₀
  set Λ : ℝ := Real.log (Real.exp 1 * ((K : ℝ) * b)) with hΛ
  have hΛ1 : 1 ≤ Λ := EchoFit.BlkD.one_le_logE (by omega) hb0
  set δ : ℝ := 1 / (800 * ((K : ℝ) + M₀)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 40 := by
    rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (800 * (CM * ((K : ℝ) * b) ^ 6) / δ ^ 2)
  set N : ℕ := max ((K * b) ^ 20) (max N₀ 1) with hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hN20 : (K * b) ^ 20 ≤ N := le_max_left _ _
  have hNN : (N₀ : ℝ) ≤ N := by exact_mod_cast (le_max_left N₀ 1).trans (le_max_right _ _)
  have : NeZero N := ⟨by omega⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  set ℓ : ℝ := CT * √Λ with hℓ
  have bad : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 / 2 → (tabLaw N ρ).real (goodTab K b N ℓ ρ δ)ᶜ ≤ 1 / 200 := by
    intro ρ h0 h1
    obtain ⟨m1, m2⟩ := hM b N ρ hb0 hN1 h0 h1
    refine (prob_goodTab (by linarith) hδ0 (hT b N ρ hb1 hN20 h0 h1) m1 m2).trans ?_
    have e1 : 1 / ((K : ℝ) * b) ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num) hn
    have e2 : 2 * (CM * ((K : ℝ) * b) ^ 6 / N) / δ ^ 2 ≤ 1 / 400 := by
      have h3 := hN₀.trans hNN
      have h4 : 800 * (CM * ((K : ℝ) * b) ^ 6) ≤ N * δ ^ 2 := (div_le_iff₀ (by positivity)).mp h3
      have h5 : 2 * (CM * ((K : ℝ) * b) ^ 6 / N) / δ ^ 2 = 2 * (CM * ((K : ℝ) * b) ^ 6) / (N * δ ^ 2) := by field_simp
      rw [h5, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  set 𝓛 : Set (Tab N) := {G | ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 / 2 ∧ G ∈ goodTab K b N ℓ ρ δ} with h𝓛
  refine ⟨N, inferInstance, 𝓛, ?_⟩
  have facts : ∀ G ∈ 𝓛, (CVNet.sampleLaw K b (unifPt N)).real {x | ¬ Tidy G ℓ x} ≤ 1 / ((K : ℝ) * b) ^ 8 ∧
        1 / 4 ≤ (look K b G).Dn (unifPt N) ∧ 1 / 4 ≤ (look K b G).s2 (unifPt N) ∧
        |(look K b G).Cn (unifPt N)| ≤ (look K b G).Dn (unifPt N) := by
    rintro G ⟨ρ, h0, h1, hG⟩
    obtain ⟨f1, f2, f3, -⟩ := good_facts hK hb0 h0 h1 hδ1 hG
    exact ⟨hG.1, f1, f2, f3⟩
  have hs1 : 1 ≤ √Λ := Real.one_le_sqrt.mpr hΛ1
  have tables : ∀ C : ℝ, CT ≤ C → ∀ G ∈ 𝓛,
      Nonempty (EchoFit.DeletionTablesUpTo (look K b G) (unifPt N) 1 (1 / 4) 1 (C * √Λ) b) := by
    intro C hC G hG
    obtain ⟨f0, f1, f2, f3⟩ := facts G hG
    have hC1 : 1 ≤ C := hCT1.trans hC
    have hsub : {x : CVNet.Pt K b → Fin N | ¬ Tidy G (C * √Λ) x} ⊆ {x | ¬ Tidy G ℓ x} := by
      intro x hx hx'
      exact hx (tidy_mono (by positivity) (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)) hx')
    refine ⟨tablesOf b ?_ ?_ (le_trans (measureReal_mono hsub) f0) f2⟩
    · nlinarith
    · rw [mul_pow, Real.sq_sqrt (by linarith)]
      exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hC1)
  refine ⟨fun G hG => (facts G hG).2.1, fun G hG => ⟨tables _ (le_max_left _ _) G hG, equalPairs_look G⟩, ?_, ?_⟩
  · intro G hG k q hkq t ht
    obtain ⟨f0, f1, f2, f3⟩ := facts G hG
    refine (hR (Fin N) (unifPt N) b (look K b G) hb2 (tables CT le_rfl G hG) (equalPairs_look G) f1 f3 k q hkq t ht).trans ?_
    have h1 : (0 : ℝ) ≤ 1 + 1 / t := by positivity
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)) h1
  · intro M hMM 𝒰 _ ν _ plan hp est he
    have hM1 : (M : ℝ) ≤ M₀ := by exact_mod_cast hMM
    have hM2 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hρ0 : 0 ≤ 1 / (2 * ((K : ℝ) + M)) := by positivity
    have hρ1 : 1 / (2 * ((K : ℝ) + M)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hδM : δ ≤ 1 / (800 * ((K : ℝ) + M)) := one_div_le_one_div_of_le (by positivity) (by linarith)
    obtain ⟨G, hG, h4⟩ := blind_lower hB hK hb0 hδM (bad _ hρ0 hρ1) (bad 0 le_rfl (by norm_num)) ν hp he
    rcases hG with hG | hG
    · exact ⟨G, ⟨_, hρ0, hρ1, hG⟩, h4⟩
    · exact ⟨G, ⟨0, le_rfl, by norm_num, hG⟩, h4⟩

/-- **The statement of the interface from the three separate blocks.** -/
theorem headline_of (hB : BlockSeen) (hC : BlockMean) (hD : BlockTidy) : Headline := (headlineUpTo_of hB hC hD).headline

end BlindFit
