import CVNet.TwoFolds.TwoPasses
/-! # Two folds suffice: choosing the pair after seeing the data -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

theorem sel_L1 {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (Q : Finset ι) {V : ι → X → ℝ} (hV : ∀ q ∈ Q, Integrable (V q) μ) {p : X → ι} (hp : Measurable p) (hQ : ∀ x, p x ∈ Q)
    [IsProbabilityMeasure μ] (s : ℝ) :
    Integrable (fun x => V (p x) x) μ ∧ ∫ x, |V (p x) x - s| ∂μ ≤ ∑ q ∈ Q, ∫ x, |V q x - s| ∂μ := by
  have e : (fun x => V (p x) x) = fun x => ∑ q ∈ Q, (p ⁻¹' {q}).indicator (V q) x := by
    funext x
    have h0 : ∀ q ∈ Q, q ≠ p x → (p ⁻¹' {q}).indicator (V q) x = 0 := by
      intro q _ hq
      refine Set.indicator_of_notMem ?_ _
      intro h
      exact hq (Set.mem_singleton_iff.1 h).symm
    rw [sum_eq_single (p x) h0 fun h => absurd (hQ x) h]
    have h1 : x ∈ p ⁻¹' {p x} := Set.mem_singleton (p x)
    exact (Set.indicator_of_mem h1 (V (p x))).symm
  have i1 : Integrable (fun x => V (p x) x) μ := by
    rw [e]
    exact integrable_finsetSum _ fun q hq => (hV q hq).indicator (hp (measurableSet_singleton q))
  refine ⟨i1, ?_⟩
  have i2 : ∀ q ∈ Q, Integrable (fun x => |V q x - s|) μ := fun q hq => ((hV q hq).sub (integrable_const s)).abs
  rw [← integral_finsetSum _ i2]
  refine integral_mono (i1.sub (integrable_const s)).abs (integrable_finsetSum _ i2) fun x => ?_
  exact single_le_sum (f := fun q => |V q x - s|) (fun q _ => abs_nonneg _) (hQ x)

theorem cover_width_of_L1 (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P → ∀ h : ℕ, h ≤ I.b →
      ∀ V : (Fin κ.K → Finset (Fin I.b)) → (Pt κ.K I.b → Bool) → I.Ω → ℝ, (∀ a ∈ srcs κ.K I.b h, ∀ ξ, Integrable (V a ξ) I.law) →
        srcMean h (fun a => signMean fun ξ => ∫ x, |V a ξ x - I.cv.s2 I.P| ∂I.law) ≤ δ →
          |srcMean h (fun a => signMean fun ξ => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
              (I.cv.Rhat x - z * √(max (V a ξ x) 0 / I.n)) (I.cv.Rhat x + z * √(max (V a ξ x) 0 / I.n))}) - (1 - α)| ≤ η ∧
          srcMean h (fun a => signMean fun ξ => ∫ x, |√(max (V a ξ x) 0) / √(I.cv.s2 I.P) - 1| ∂I.law) ≤ η := by
  obtain ⟨δ₁, hδ₁, N, H⟩ := cover_family.{u} κ hσ hz hη
  have hσ2 : 0 < σ ^ 2 := by positivity
  refine ⟨min δ₁ (η * σ ^ 2), lt_min hδ₁ (by positivity), N, fun I hNb hs h hb V iV key => ?_⟩
  have hs0 : 0 < I.cv.s2 I.P := hσ2.trans_le hs
  constructor
  · simp only [← abs_le_iff_mem_Icc I.n_pos]
    have hne : (srcs κ.K I.b h ×ˢ (univ : Finset (Pt κ.K I.b → Bool))).Nonempty :=
      (srcs_nonempty hb).product ⟨fun _ => true, mem_univ _⟩
    have h3 := H I hNb hs (srcs κ.K I.b h ×ˢ (univ : Finset (Pt κ.K I.b → Bool)))
      (fun q x => V q.1 q.2 x) hne (fun q hq => iV q.1 (mem_product.1 hq).1 q.2) (by
        rw [avg_product (srcs κ.K I.b h) univ
          (fun a (ξ : Pt κ.K I.b → Bool) => ∫ x, |V a ξ x - I.cv.s2 I.P| ∂I.law)]
        simp only [← signMean_eq]
        rw [← srcMean_eq]
        exact key.trans (min_le_left _ _))
    rw [avg_product (srcs κ.K I.b h) univ (fun a (ξ : Pt κ.K I.b → Bool) => I.law.real
      {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(V a ξ x)})] at h3
    simp only [← signMean_eq] at h3
    rw [← srcMean_eq] at h3
    exact h3
  · have w : ∀ a ∈ srcs κ.K I.b h, ∀ ξ, ∫ x, |√(max (V a ξ x) 0) / √(I.cv.s2 I.P) - 1| ∂I.law
        ≤ (∫ x, |V a ξ x - I.cv.s2 I.P| ∂I.law) / σ ^ 2 := fun a ha ξ =>
      (wid_width_of_L1_max (iV a ha ξ) hs0).trans
        (div_le_div_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _) hσ2 hs)
    refine (dsg_srcMean_mono fun a ha => dsg_signMean_mono fun ξ => w a ha ξ).trans ?_
    simp only [dsg_signMean_div_const]
    rw [dsg_srcMean_div_const, div_le_iff₀ hσ2]
    exact key.trans (min_le_right _ _)

theorem avg_L1 {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {Q : Finset ι} (hQ : Q.Nonempty)
    {D : X → ℝ} (hD : Integrable D μ) {F : ι → X → ℝ} (hF : ∀ q ∈ Q, Integrable (F q) μ) (s : ℝ) :
    Integrable (fun x => D x + (∑ q ∈ Q, F q x) / Q.card) μ ∧
      ∫ x, |D x + (∑ q ∈ Q, F q x) / Q.card - s| ∂μ ≤ (∑ q ∈ Q, ∫ x, |D x + F q x - s| ∂μ) / Q.card := by
  have hc : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have i1 : Integrable (fun x => D x + (∑ q ∈ Q, F q x) / Q.card) μ := hD.add ((integrable_finsetSum _ hF).div_const _)
  have i2 : ∀ q ∈ Q, Integrable (fun x => |D x + F q x - s|) μ := fun q hq => ((hD.add (hF q hq)).sub (integrable_const s)).abs
  refine ⟨i1, ?_⟩
  rw [← integral_finsetSum _ i2, ← integral_div]
  refine integral_mono (i1.sub (integrable_const s)).abs ((integrable_finsetSum _ i2).div_const _) fun x => ?_
  have e : D x + (∑ q ∈ Q, F q x) / Q.card - s = (∑ q ∈ Q, (D x + F q x - s)) / Q.card := by
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
    field_simp
  show |D x + (∑ q ∈ Q, F q x) / Q.card - s| ≤ (∑ q ∈ Q, |D x + F q x - s|) / Q.card
  rw [e, abs_div, abs_of_pos hc]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hc.le

end Reading

open Reading ScoreAux Pooled

theorem two_folds_any_choice (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, I.FoldSym →
      ∀ p : (Fin κ.K → Finset (Fin I.b)) → (Pt κ.K I.b → Bool) → I.Ω → Fin κ.K × Fin κ.K,
        (∀ a ξ, Measurable (p a ξ)) → (∀ a ξ x, (p a ξ x).1 ≠ (p a ξ x).2) →
        ∀ h : ℕ, N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
          |srcMean h (fun a => signMean fun ξ => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
              (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h (p a ξ x).1 (p a ξ x).2 x a ξ) 0 / I.n))
              (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h (p a ξ x).1 (p a ξ x).2 x a ξ) 0 / I.n))}) - (1 - α)| ≤ η ∧
          srcMean h (fun a => signMean fun ξ => ∫ x,
            |√(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h (p a ξ x).1 (p a ξ x).2 x a ξ) 0) / √(I.cv.s2 I.P) - 1| ∂I.law) ≤ η := by
  obtain ⟨δ, hδ, N₁, H⟩ := cover_width_of_L1.{u} κ hσ hz hη
  have hK0 : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  obtain ⟨N₂, hN₂⟩ := two_folds_small.{u} κ (δ := δ / ((κ.K : ℝ) * κ.K)) hτ (by positivity)
  refine ⟨max N₁ N₂, fun I hI p hpm hp h hNb h1 h2 hs => ?_⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin κ.K × Fin κ.K), Q = univ.filter fun q => q.1 ≠ q.2 := ⟨_, rfl⟩
  have mQ : ∀ q, q ∈ Q ↔ q.1 ≠ q.2 := fun q => by rw [hQ]; simp
  have hQc : (Q.card : ℝ) ≤ (κ.K : ℝ) * κ.K := by
    have h3 : Q.card ≤ κ.K * κ.K := by
      rw [hQ]; exact (card_filter_le _ _).trans (by simp)
    exact_mod_cast h3
  obtain ⟨k₀, l₀, hkl₀⟩ : ∃ k₀ l₀ : Fin κ.K, k₀ ≠ l₀ :=
    ⟨⟨0, by have := κ.two_le_K; omega⟩, ⟨1, by have := κ.two_le_K; omega⟩, by simp [Fin.ext_iff]⟩
  obtain ⟨hh, hb, -, -⟩ := hN₂ I hI k₀ l₀ hkl₀ h ((le_max_right _ _).trans hNb) h1 h2
  have sel : ∀ a ∈ srcs κ.K I.b h, ∀ ξ,
      Integrable (fun x => I.cv.Dhat x + I.S.ChatPairRad κ.T h (p a ξ x).1 (p a ξ x).2 x a ξ) I.law ∧
      ∫ x, |I.cv.Dhat x + I.S.ChatPairRad κ.T h (p a ξ x).1 (p a ξ x).2 x a ξ - I.cv.s2 I.P| ∂I.law
        ≤ ∑ q ∈ Q, ∫ x, |I.cv.Dhat x + I.S.ChatPairRad κ.T h q.1 q.2 x a ξ - I.cv.s2 I.P| ∂I.law := fun a ha ξ =>
    sel_L1 Q (V := fun q x => I.cv.Dhat x + I.S.ChatPairRad κ.T h q.1 q.2 x a ξ)
      (fun q _ => ((am_Dhat I).add (am_ChatPairRad (⟨h, a, hh, hb, mem_srcs.1 ha⟩ : FIx I) q.1 q.2 ξ)).integrable)
      (hpm a ξ) (fun x => (mQ _).2 (hp a ξ x)) _
  refine H I ((le_max_left _ _).trans hNb) hs h hb
    (fun a ξ x => I.cv.Dhat x + I.S.ChatPairRad κ.T h (p a ξ x).1 (p a ξ x).2 x a ξ) (fun a ha ξ => (sel a ha ξ).1) ?_
  refine (dsg_srcMean_mono fun a ha => dsg_signMean_mono fun ξ => (sel a ha ξ).2).trans ?_
  simp only [dsg_signMean_sum]
  rw [dsg_srcMean_sum]
  refine (sum_le_sum fun q hq => (hN₂ I hI q.1 q.2 ((mQ q).1 hq) h ((le_max_right _ _).trans hNb) h1 h2).2.2.2).trans ?_
  rw [sum_const, nsmul_eq_mul]
  calc (Q.card : ℝ) * (δ / ((κ.K : ℝ) * κ.K)) ≤ ((κ.K : ℝ) * κ.K) * (δ / ((κ.K : ℝ) * κ.K)) :=
        mul_le_mul_of_nonneg_right hQc (by positivity)
    _ = δ := by field_simp

theorem some_pairs (κ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Inst.{u} κ, I.FoldSym →
      ∀ Q : Finset (Fin κ.K × Fin κ.K), Q.Nonempty → (∀ q ∈ Q, q.1 ≠ q.2) → ∀ h : ℕ, 1 ≤ h → h ≤ I.b →
        srcMean h (fun a => signMean fun ξ => ∫ x,
            |I.cv.Dhat x + (∑ q ∈ Q, I.S.ChatPairRad κ.T h q.1 q.2 x a ξ) / Q.card - I.cv.s2 I.P| ∂I.law)
          ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ I : Inst.{u} κ, I.FoldSym →
      ∀ Q : Finset (Fin κ.K × Fin κ.K), Q.Nonempty → (∀ q ∈ Q, q.1 ≠ q.2) →
        ∀ h : ℕ, N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
          |srcMean h (fun a => signMean fun ξ => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
              (I.cv.Rhat x - z * √(max (I.cv.Dhat x + (∑ q ∈ Q, I.S.ChatPairRad κ.T h q.1 q.2 x a ξ) / Q.card) 0 / I.n))
              (I.cv.Rhat x + z * √(max (I.cv.Dhat x + (∑ q ∈ Q, I.S.ChatPairRad κ.T h q.1 q.2 x a ξ) / Q.card) 0 / I.n))})
            - (1 - α)| ≤ η ∧
          srcMean h (fun a => signMean fun ξ => ∫ x,
            |√(max (I.cv.Dhat x + (∑ q ∈ Q, I.S.ChatPairRad κ.T h q.1 q.2 x a ξ) / Q.card) 0) / √(I.cv.s2 I.P) - 1| ∂I.law) ≤ η) := by
  have base : ∀ (I : Inst.{u} κ) (Q : Finset (Fin κ.K × Fin κ.K)), Q.Nonempty → ∀ h : ℕ, 1 ≤ h → h ≤ I.b → ∀ r : ℝ,
      (∀ q ∈ Q, srcMean h (fun a => signMean fun ξ => ∫ x, |I.cv.Dhat x + I.S.ChatPairRad κ.T h q.1 q.2 x a ξ - I.cv.s2 I.P| ∂I.law) ≤ r) →
      (∀ a ∈ srcs κ.K I.b h, ∀ ξ,
        Integrable (fun x => I.cv.Dhat x + (∑ q ∈ Q, I.S.ChatPairRad κ.T h q.1 q.2 x a ξ) / Q.card) I.law) ∧
      srcMean h (fun a => signMean fun ξ => ∫ x,
        |I.cv.Dhat x + (∑ q ∈ Q, I.S.ChatPairRad κ.T h q.1 q.2 x a ξ) / Q.card - I.cv.s2 I.P| ∂I.law) ≤ r := by
    intro I Q hQ h hh hb r hr
    have hc : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
    have av := fun a (ha : a ∈ srcs κ.K I.b h) (ξ : Pt κ.K I.b → Bool) =>
      avg_L1 hQ (am_Dhat I).integrable (F := fun q x => I.S.ChatPairRad κ.T h q.1 q.2 x a ξ)
        (fun q _ => (am_ChatPairRad (⟨h, a, hh, hb, mem_srcs.1 ha⟩ : FIx I) q.1 q.2 ξ).integrable) (I.cv.s2 I.P)
    refine ⟨fun a ha ξ => (av a ha ξ).1, ?_⟩
    refine (dsg_srcMean_mono fun a ha => dsg_signMean_mono fun ξ => (av a ha ξ).2).trans ?_
    simp only [dsg_signMean_div_const, dsg_signMean_sum]
    rw [dsg_srcMean_div_const, dsg_srcMean_sum, div_le_iff₀ hc]
    refine (sum_le_sum hr).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
  constructor
  · intro ε hε
    obtain ⟨C, hC0, hC⟩ := two_folds_L1.{u} κ hε
    exact ⟨C, hC0, fun I hI Q hQ hne h hh hb => (base I Q hQ h hh hb _ fun q hq => (hC I hI q.1 q.2 (hne q hq) h hh hb).2.2.2).2⟩
  · intro σ hσ z α hz τ hτ η hη
    obtain ⟨δ, hδ, N₁, H⟩ := cover_width_of_L1.{u} κ hσ hz hη
    obtain ⟨N₂, hN₂⟩ := two_folds_small.{u} κ hτ hδ
    refine ⟨max N₁ N₂, fun I hI Q hQ hne h hNb h1 h2 hs => ?_⟩
    have hN := fun q hq => hN₂ I hI q.1 q.2 (hne q hq) h ((le_max_right _ _).trans hNb) h1 h2
    obtain ⟨q₀, hq₀⟩ := hQ
    obtain ⟨hh, hb, -, -⟩ := hN q₀ hq₀
    obtain ⟨iV, key⟩ := base I Q ⟨q₀, hq₀⟩ h hh hb δ fun q hq => (hN q hq).2.2.2
    exact H I ((le_max_left _ _).trans hNb) hs h hb _ iV key

end CVNet
