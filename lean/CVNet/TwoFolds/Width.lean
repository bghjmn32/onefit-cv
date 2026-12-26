import CVNet.TwoFolds.Main
/-! # Two folds suffice: widths -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

theorem integrable_sqrt_max {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {V : X → ℝ}
    (hV : Integrable V μ) (c : ℝ) : Integrable (fun x => √(max (V x) 0) / c) μ := by
  have h0 : Integrable (fun x => 1 + |V x|) μ := (integrable_const (1 : ℝ)).add hV.abs
  have hc : Continuous fun v : ℝ => √(max v 0) := (continuous_id.max continuous_const).sqrt
  have hm : AEStronglyMeasurable (fun x => √(max (V x) 0)) μ := hc.comp_aestronglyMeasurable hV.aestronglyMeasurable
  have h1 : Integrable (fun x => √(max (V x) 0)) μ := by
    refine h0.mono' hm (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : max (V x) 0 ≤ |V x| := max_le (le_abs_self _) (abs_nonneg _)
    refine (Real.sqrt_le_sqrt h1).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    nlinarith [abs_nonneg (V x)]
  exact h1.div_const c

theorem mean_width_ratio {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {V : X → ℝ}
    (hV : Integrable V μ) {z n s2 : ℝ} (hz : 0 < z) (hn : 0 < n) (hs : 0 < s2) :
    |(∫ x, 2 * z * √(max (V x) 0 / n) ∂μ) / (2 * z * √(s2 / n)) - 1| ≤ ∫ x, |√(max (V x) 0) / √s2 - 1| ∂μ := by
  have hn' : 0 < √n := Real.sqrt_pos.2 hn
  have hs' : 0 < √s2 := Real.sqrt_pos.2 hs
  have e1 : ∀ x, 2 * z * √(max (V x) 0 / n) / (2 * z * √(s2 / n)) = √(max (V x) 0) / √s2 := fun x => by
    rw [Real.sqrt_div (le_max_right _ _), Real.sqrt_div hs.le]
    field_simp
  have i1 := integrable_sqrt_max hV √s2
  have e2 : (∫ x, 2 * z * √(max (V x) 0 / n) ∂μ) / (2 * z * √(s2 / n)) - 1 = ∫ x, (√(max (V x) 0) / √s2 - 1) ∂μ := by
    rw [integral_sub i1 (integrable_const _), integral_const, probReal_univ, one_smul, ← integral_div]
    simp only [e1]
  rw [e2]
  exact abs_integral_le_integral_abs

end Reading

open Reading ScoreAux Pooled

theorem two_folds_width (κ : Const) {σ : ℝ} (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, I.FoldSym → ∀ k l : Fin κ.K, k ≠ l →
      ∀ h : ℕ, N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
        (∀ z : ℝ, 0 < z →
          |srcMean h (fun a => ∫ x, 2 * z * √(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0 / I.n) ∂I.law)
            / (2 * z * √(I.cv.s2 I.P / I.n)) - 1| ≤ η ∧
          |srcMean h (fun a => signMean fun ξ =>
              ∫ x, 2 * z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n) ∂I.law)
            / (2 * z * √(I.cv.s2 I.P / I.n)) - 1| ≤ η) ∧
        srcMean h (fun a => ∫ x, |√(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0) / √(I.cv.s2 I.P) - 1| ∂I.law) ≤ η ∧
        srcMean h (fun a => signMean fun ξ =>
          ∫ x, |√(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0) / √(I.cv.s2 I.P) - 1| ∂I.law) ≤ η := by
  obtain ⟨N, hN⟩ := two_folds_small.{u} κ (δ := η * σ ^ 2) hτ (by positivity)
  refine ⟨N, fun I hI k l hkl h hNb h1 h2 hs => ?_⟩
  obtain ⟨hh, hb, c1, c2⟩ := hN I hI k l hkl h hNb h1 h2
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hs0 : 0 < I.cv.s2 I.P := hσ2.trans_le hs
  have hn : 0 < I.n := I.n_pos
  have i1 : ∀ a ∈ srcs κ.K I.b h, Integrable (fun x => I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) I.law := fun a ha =>
    ((am_Dhat I).add (am_ChatPair (⟨h, a, hh, hb, mem_srcs.1 ha⟩ : FIx I) k l)).integrable
  have i2 : ∀ a ∈ srcs κ.K I.b h, ∀ ξ : Pt κ.K I.b → Bool,
      Integrable (fun x => I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) I.law := fun a ha ξ =>
    ((am_Dhat I).add (am_ChatPairRad (⟨h, a, hh, hb, mem_srcs.1 ha⟩ : FIx I) k l ξ)).integrable
  have key : ∀ {V : I.Ω → ℝ}, Integrable V I.law →
      ∫ x, |√(max (V x) 0) / √(I.cv.s2 I.P) - 1| ∂I.law ≤ (∫ x, |V x - I.cv.s2 I.P| ∂I.law) / σ ^ 2 := fun hV =>
    (wid_width_of_L1_max hV hs0).trans (div_le_div_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _) hσ2 hs)
  have w1 : srcMean h (fun a => ∫ x, |√(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0) / √(I.cv.s2 I.P) - 1| ∂I.law) ≤ η := by
    refine (dsg_srcMean_mono fun a ha => key (i1 a ha)).trans ?_
    rw [dsg_srcMean_div_const, div_le_iff₀ hσ2]
    exact c1
  have w2 : srcMean h (fun a => signMean fun ξ =>
      ∫ x, |√(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0) / √(I.cv.s2 I.P) - 1| ∂I.law) ≤ η := by
    refine (dsg_srcMean_mono fun a ha => dsg_signMean_mono fun ξ => key (i2 a ha ξ)).trans ?_
    simp only [dsg_signMean_div_const]
    rw [dsg_srcMean_div_const, div_le_iff₀ hσ2]
    exact c2
  refine ⟨fun z hz => ⟨?_, ?_⟩, w1, w2⟩
  · refine le_trans ?_ w1
    have e := dsg_srcMean_const (K := κ.K) hb (1 : ℝ)
    calc |srcMean h (fun a => ∫ x, 2 * z * √(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0 / I.n) ∂I.law)
            / (2 * z * √(I.cv.s2 I.P / I.n)) - 1|
        = |srcMean h (fun a => (∫ x, 2 * z * √(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0 / I.n) ∂I.law)
            / (2 * z * √(I.cv.s2 I.P / I.n)) - 1)| := by rw [dsg_srcMean_sub, dsg_srcMean_div_const, e]
      _ ≤ srcMean h (fun a => |(∫ x, 2 * z * √(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0 / I.n) ∂I.law)
            / (2 * z * √(I.cv.s2 I.P / I.n)) - 1|) := dsg_abs_srcMean_le _ _
      _ ≤ _ := dsg_srcMean_mono fun a ha => mean_width_ratio (i1 a ha) hz hn hs0
  · refine le_trans ?_ w2
    have e := dsg_srcMean_const (K := κ.K) hb (1 : ℝ)
    calc |srcMean h (fun a => signMean fun ξ =>
              ∫ x, 2 * z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n) ∂I.law)
            / (2 * z * √(I.cv.s2 I.P / I.n)) - 1|
        = |srcMean h (fun a => signMean fun ξ =>
            (∫ x, 2 * z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n) ∂I.law)
              / (2 * z * √(I.cv.s2 I.P / I.n)) - 1)| := by
          simp only [dsg_signMean_sub, dsg_signMean_div_const, dsg_signMean_const]
          rw [dsg_srcMean_sub, dsg_srcMean_div_const, e]
      _ ≤ srcMean h (fun a => |signMean fun ξ =>
            (∫ x, 2 * z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n) ∂I.law)
              / (2 * z * √(I.cv.s2 I.P / I.n)) - 1|) := dsg_abs_srcMean_le _ _
      _ ≤ _ := dsg_srcMean_mono fun a ha => (dsg_abs_signMean_le _).trans
            (dsg_signMean_mono fun ξ => mean_width_ratio (i2 a ha ξ) hz hn hs0)

theorem two_folds_wellposed (I : Inst.{u} κ) (k l : Fin κ.K) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b)
    {a : Fin κ.K → Finset (Fin I.b)} (ha : ∀ k, (a k).card = h) (ξ : Pt κ.K I.b → Bool) :
    (Measurable (fun x : I.Ω => I.S.ChatPair κ.T h k l x a) ∧
      ∀ q : ℕ, Integrable (fun x => |I.S.ChatPair κ.T h k l x a| ^ q) I.law) ∧
    (Measurable (fun x : I.Ω => I.S.ChatPairRad κ.T h k l x a ξ) ∧
      ∀ q : ℕ, Integrable (fun x => |I.S.ChatPairRad κ.T h k l x a ξ| ^ q) I.law) ∧
    (Measurable (fun x : I.Ω => I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) ∧
      ∀ q : ℕ, Integrable (fun x => |I.cv.Dhat x + I.S.ChatPair κ.T h k l x a| ^ q) I.law) ∧
    (Measurable (fun x : I.Ω => I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) ∧
      ∀ q : ℕ, Integrable (fun x => |I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ| ^ q) I.law) ∧
    (∀ z : ℝ, MeasurableSet {x : I.Ω | I.cv.Rbar I.P x ∈ Set.Icc
        (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0 / I.n))
        (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0 / I.n))} ∧
      MeasurableSet {x : I.Ω | I.cv.Rbar I.P x ∈ Set.Icc
        (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n))
        (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n))}) ∧
    Integrable (fun x : I.Ω => 2 / ((κ.K : ℝ) * I.b) * ∑ i : Fin I.b, ∑ j : Fin I.b,
      I.cv.dJ I.P x (k, i) (l, j) ∅ * I.cv.dJ I.P x (l, j) (k, i) ∅) I.law ∧
    a ∈ srcs κ.K I.b h ∧
    srcMean h (fun _ : Fin κ.K → Finset (Fin I.b) => (1 : ℝ)) = 1 ∧ signMean (fun _ : Pt κ.K I.b → Bool => (1 : ℝ)) = 1 := by
  let q : FIx I := ⟨h, a, hh, hb, ha⟩
  have h1 := am_ChatPair q k l
  have h2 := am_ChatPairRad q k l ξ
  have h3 := (am_Dhat I).add h1
  have h4 := (am_Dhat I).add h2
  refine ⟨h1, h2, h3, h4, fun z => ?_, ?_, mem_srcs.2 ha, dsg_srcMean_const hb 1, dsg_signMean_const 1⟩
  · simp only [← abs_le_iff_mem_Icc I.n_pos]
    exact ⟨measurableSet_cover I h3.1 z, measurableSet_cover I h4.1 z⟩
  · exact I.cv.integrable_pair I.P (cond_bdd κ I) k l

namespace GDSpec
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ} (S : GDSpec Z Θ E K b)

theorem ChatPair_congr (T h : ℕ) (k l : Fin K) (x : Pt K b → Z) {a a' : Fin K → Finset (Fin b)} (hk : a k = a' k) (hl : a l = a' l)
    {ξ ξ' : Pt K b → Bool} (hξ : ∀ j ∈ a l, ξ (l, j) = ξ' (l, j)) :
    S.ChatPair T h k l x a = S.ChatPair T h k l x a' ∧ S.ChatPairRad T h k l x a ξ = S.ChatPairRad T h k l x a' ξ' := by
  have e1 : ∀ i j : Fin b, S.dcen T x a (k, i) (l, j) = S.dcen T x a' (k, i) (l, j) := fun i j => S.dcen_congr T x (k, i) (l, j) hl
  have e2 : ∀ i j : Fin b, S.dcen T x a (l, j) (k, i) = S.dcen T x a' (l, j) (k, i) := fun i j => S.dcen_congr T x (l, j) (k, i) hk
  constructor
  · unfold ChatPair
    simp only [e1, e2, hk, hl]
  · unfold ChatPairRad
    simp only [e1, e2, hk]
    refine congrArg (fun u : ℝ => (K : ℝ) * ((K : ℝ) - 1) / 2 * (2 * ((b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b))) * u)) ?_
    refine sum_congr rfl fun i _ => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · refine (sum_congr rfl fun j hj => ?_).trans (by rw [hl])
      rw [hξ j hj]
    · refine (sum_congr rfl fun j hj => ?_).trans (by rw [hl])
      rw [hξ j hj]

theorem signMean_ChatPairRad (T h : ℕ) (k l : Fin K) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) :
    signMean (fun ξ => S.ChatPairRad T h k l x a ξ) = S.ChatPair T h k l x a := by
  unfold ChatPairRad ChatPair
  rw [dsg_signMean_const_mul, dsg_signMean_const_mul]
  congr 2
  exact Reading.pair_sign_mean l (a k) (a l) (fun i j => S.dcen T x a (k, i) (l, j)) fun j i => S.dcen T x a (l, j) (k, i)

end GDSpec

end CVNet
