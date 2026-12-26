import CVNet.TwoFolds.AnyChoice
import CVNet.TwoFolds.Width
import CVNet.SourceWindow
/-! # Two retained folds: integrability and measurability inside the conclusion

`trace_reading_two_folds`, `two_folds_width` and `two_folds_any_choice` state bounds for real-valued integrals and probabilities. Here (`trace_reading_two_folds_integrable`,
`two_folds_width_integrable`, `two_folds_any_choice_integrable`) the same bounds are stated together with the facts that these integrals are integrals of integrable functions and that the
events are measurable: for every design `a` of `h` sources per fold and every assignment `ξ` of signs,

* the correction alone, `Ĉ^{pair}` and `Ĉ^{pair,ξ}`, is integrable;
* the variance estimate `D̂ + Ĉ^{pair}`, `D̂ + Ĉ^{pair,ξ}` is integrable;
* the coverage events are measurable and the widths are integrable.

For `0 < τ < 1/2` the window of source counts is nonempty for large `b`; this is part of the coverage statement. -/

open MeasureTheory Finset

namespace CVNet
universe u

variable {κ : Const}

/-- The four quantities read from two retained folds, for one design of sources and one assignment of signs: all integrable. -/
structure PairIntegrable (I : Inst.{u} κ) (h : ℕ) (k l : Fin κ.K) (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool) : Prop where
  corr : Integrable (fun x => I.S.ChatPair κ.T h k l x a) I.law
  corrSign : Integrable (fun x => I.S.ChatPairRad κ.T h k l x a ξ) I.law
  var : Integrable (fun x => I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) I.law
  varSign : Integrable (fun x => I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) I.law

/-- The two coverage events for the pair of folds `k, l`, one design of sources and one assignment of signs: both measurable. -/
structure PairMeasurable (I : Inst.{u} κ) (h : ℕ) (k l : Fin κ.K) (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool) (z : ℝ) : Prop where
  cover : MeasurableSet {x : I.Ω | I.cv.Rbar I.P x ∈ Set.Icc
      (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0 / I.n))
      (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0 / I.n))}
  coverSign : MeasurableSet {x : I.Ω | I.cv.Rbar I.P x ∈ Set.Icc
      (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n))
      (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n))}

theorem pairIntegrable (I : Inst.{u} κ) (k l : Fin κ.K) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b)
    {a : Fin κ.K → Finset (Fin I.b)} (ha : a ∈ srcs κ.K I.b h) (ξ : Pt κ.K I.b → Bool) : PairIntegrable I h k l a ξ := by
  obtain ⟨⟨m1, h1⟩, ⟨m2, h2⟩, ⟨m3, h3⟩, ⟨m4, h4⟩, -⟩ := two_folds_wellposed I k l hh hb (Pooled.mem_srcs.1 ha) ξ
  have key : ∀ {f : I.Ω → ℝ}, Measurable f → Integrable (fun x => |f x| ^ 1) I.law → Integrable f I.law := fun {f} m i => by
    simp only [pow_one] at i
    exact (integrable_norm_iff m.aestronglyMeasurable).1 (by simpa only [Real.norm_eq_abs] using i)
  exact ⟨key m1 (h1 1), key m2 (h2 1), key m3 (h3 1), key m4 (h4 1)⟩

theorem pairMeasurable (I : Inst.{u} κ) (k l : Fin κ.K) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b)
    {a : Fin κ.K → Finset (Fin I.b)} (ha : a ∈ srcs κ.K I.b h) (ξ : Pt κ.K I.b → Bool) (z : ℝ) : PairMeasurable I h k l a ξ z := by
  obtain ⟨-, -, -, -, h5, -⟩ := two_folds_wellposed I k l hh hb (Pooled.mem_srcs.1 ha) ξ
  exact ⟨(h5 z).1, (h5 z).2⟩

/-- `b ^ τ ≤ h ≤ b ^ (1 - τ)` implies `1 ≤ h ≤ b`. -/
theorem window_range {b h : ℕ} (hb : 1 ≤ b) {τ : ℝ} (hτ : 0 < τ) (h1 : (b : ℝ) ^ τ ≤ h) (h2 : (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) : 1 ≤ h ∧ h ≤ b := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  constructor
  · have : (1 : ℝ) ≤ h := (Real.one_le_rpow hb1 hτ.le).trans h1
    exact_mod_cast this
  · have : (h : ℝ) ≤ b := h2.trans (by
      calc (b : ℝ) ^ (1 - τ) ≤ (b : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
        _ = b := Real.rpow_one _)
    exact_mod_cast this

/-- **Two retained training trajectories suffice; every expectation in the statement is that of an integrable function.** The statement of `trace_reading_two_folds` with
`PairIntegrable` in the error bounds, `PairMeasurable` in the coverage statement, and, for `0 < τ < 1/2`, a nonempty window of source counts. -/
theorem trace_reading_two_folds_integrable (κ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Inst.{u} κ, I.FoldSym → ∀ k l : Fin κ.K, k ≠ l → ∀ h : ℕ, 1 ≤ h → h ≤ I.b →
      (∀ a ∈ srcs κ.K I.b h, ∀ ξ : Pt κ.K I.b → Bool, PairIntegrable I h k l a ξ) ∧
      srcMean h (fun a => ∫ x, |I.S.ChatPair κ.T h k l x a - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => signMean fun ξ => ∫ x, |I.S.ChatPairRad κ.T h k l x a ξ - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => ∫ x, |I.cv.Dhat x + I.S.ChatPair κ.T h k l x a - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => signMean fun ξ => ∫ x, |I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → τ < 1 / 2 → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      (∀ b : ℕ, N ≤ b → ∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ I : Inst.{u} κ, I.FoldSym → ∀ k l : Fin κ.K, k ≠ l →
        ∀ h : ℕ, N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
          (∀ a ∈ srcs κ.K I.b h, ∀ ξ : Pt κ.K I.b → Bool, PairMeasurable I h k l a ξ z) ∧
          |srcMean h (fun a => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
              (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0 / I.n))
              (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0 / I.n))}) - (1 - α)| ≤ η ∧
          |srcMean h (fun a => signMean fun ξ => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
              (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n))
              (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n))}) - (1 - α)| ≤ η) := by
  constructor
  · intro ε hε
    obtain ⟨C, hC0, hC⟩ := (trace_reading_two_folds.{u} κ).1 ε hε
    exact ⟨C, hC0, fun I hI k l hkl h hh hb => ⟨fun a ha ξ => pairIntegrable I k l hh hb ha ξ, hC I hI k l hkl h hh hb⟩⟩
  · intro σ hσ z α hz τ hτ hτ2 η hη
    obtain ⟨N₁, h₁⟩ := (trace_reading_two_folds.{u} κ).2 σ hσ z α hz τ hτ η hη
    obtain ⟨N₂, h₂⟩ := source_window_nonempty hτ hτ2
    refine ⟨max N₁ N₂, fun b hb => h₂ b ((le_max_right _ _).trans hb), fun I hI k l hkl h hb h1 h2 hs => ⟨fun a ha ξ => ?_, ?_⟩⟩
    · obtain ⟨hh, hhb⟩ := window_range (le_trans one_le_two I.two_le_b) hτ h1 h2
      exact pairMeasurable I k l hh hhb ha ξ z
    · exact h₁ I hI k l hkl h ((le_max_left _ _).trans hb) h1 h2 hs

/-- `√(max V 0)` is integrable whenever `V` is, on a probability space. -/
theorem integrable_sqrt_posPart {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {V : X → ℝ} (hV : Integrable V μ) :
    Integrable (fun x => √(max (V x) 0)) μ := by
  refine ((integrable_const (1 : ℝ)).add hV.abs).mono' ((Real.continuous_sqrt.comp (continuous_id.max continuous_const)).comp_aestronglyMeasurable
    hV.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h4 := le_abs_self (V x)
  have h5 := abs_nonneg (V x)
  refine Real.sqrt_le_iff.2 ⟨by show (0 : ℝ) ≤ 1 + |V x|; linarith, ?_⟩
  show max (V x) 0 ≤ (1 + |V x|) ^ 2
  exact max_le (by nlinarith) (by positivity)

/-- **Widths for two retained folds, with integrable integrands.** The statement of `two_folds_width`; the widths `2 z √((D̂ + Ĉ)₊/n)` and the width ratios are integrable for every design and
every assignment of signs. -/
theorem two_folds_width_integrable (κ : Const) {σ : ℝ} (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, I.FoldSym → ∀ k l : Fin κ.K, k ≠ l →
      ∀ h : ℕ, N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
        (∀ a ∈ srcs κ.K I.b h, ∀ ξ : Pt κ.K I.b → Bool, ∀ z : ℝ,
          Integrable (fun x => 2 * z * √(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0 / I.n)) I.law ∧
          Integrable (fun x => 2 * z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n)) I.law ∧
          Integrable (fun x => |√(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0) / √(I.cv.s2 I.P) - 1|) I.law ∧
          Integrable (fun x => |√(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0) / √(I.cv.s2 I.P) - 1|) I.law) ∧
        (∀ z : ℝ, 0 < z →
          |srcMean h (fun a => ∫ x, 2 * z * √(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0 / I.n) ∂I.law)
            / (2 * z * √(I.cv.s2 I.P / I.n)) - 1| ≤ η ∧
          |srcMean h (fun a => signMean fun ξ =>
              ∫ x, 2 * z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n) ∂I.law)
            / (2 * z * √(I.cv.s2 I.P / I.n)) - 1| ≤ η) ∧
        srcMean h (fun a => ∫ x, |√(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0) / √(I.cv.s2 I.P) - 1| ∂I.law) ≤ η ∧
        srcMean h (fun a => signMean fun ξ =>
          ∫ x, |√(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0) / √(I.cv.s2 I.P) - 1| ∂I.law) ≤ η := by
  obtain ⟨N, hN⟩ := two_folds_width.{u} κ hσ hτ hη
  refine ⟨N, fun I hI k l hkl h hb h1 h2 hs => ⟨fun a ha ξ z => ?_, hN I hI k l hkl h hb h1 h2 hs⟩⟩
  obtain ⟨hh, hhb⟩ := window_range (le_trans one_le_two I.two_le_b) hτ h1 h2
  have hi := pairIntegrable I k l hh hhb ha ξ
  have e : ∀ V : ℝ, 2 * z * √(max V 0 / I.n) = 2 * z / √(I.n) * √(max V 0) := fun V => by
    rw [Real.sqrt_div' _ I.n_pos.le]; ring
  simp only [e]
  exact ⟨(integrable_sqrt_posPart hi.var).const_mul _, (integrable_sqrt_posPart hi.varSign).const_mul _,
    (((integrable_sqrt_posPart hi.var).div_const _).sub (integrable_const 1)).abs,
    (((integrable_sqrt_posPart hi.varSign).div_const _).sub (integrable_const 1)).abs⟩

/-- If finitely many functions are integrable and the index is chosen as a measurable function of the point, the chosen function is integrable. -/
theorem integrable_switch {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : X → ι} (hp : Measurable p)
    {f : ι → X → ℝ} (hf : ∀ i, Integrable (f i) μ) : Integrable (fun x => f (p x) x) μ := by
  have h : (fun x => f (p x) x) = fun x => ∑ i, (p ⁻¹' {i}).indicator (f i) x := by
    funext x
    rw [Finset.sum_eq_single (p x) (fun i _ hi => Set.indicator_of_notMem (fun h => hi (Eq.symm h)) _) (fun h => absurd (Finset.mem_univ _) h), Set.indicator_of_mem (show x ∈ p ⁻¹' {p x} from rfl)]
  rw [h]
  exact integrable_finsetSum _ fun i _ => (hf i).indicator (hp (measurableSet_singleton i))

/-- If finitely many events are measurable and the index is chosen as a measurable function of the point, the event with the chosen index is measurable. -/
theorem measurableSet_switch {X ι : Type*} [MeasurableSpace X] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : X → ι} (hp : Measurable p)
    {E : ι → Set X} (hE : ∀ i, MeasurableSet (E i)) : MeasurableSet {x | x ∈ E (p x)} := by
  have h : {x | x ∈ E (p x)} = ⋃ i, p ⁻¹' {i} ∩ E i := by
    ext x
    simp
  rw [h]
  exact MeasurableSet.iUnion fun i => (hp (measurableSet_singleton i)).inter (hE i)

/-- **The two folds may be chosen after everything has been seen; every expectation in the statement is that of an integrable function.** The statement of `two_folds_any_choice`: the pair of folds
`p a ξ x` may depend on the sample `x`, on the sources `a` and on the signs `ξ`; it only has to be a measurable function of `x` that names two different folds. In addition, for every design and every
assignment of signs the variance estimate read from the chosen pair is integrable, the coverage event is measurable and the width ratio is integrable; and for `0 < τ < 1/2` the window of source counts is
nonempty for large `b`. -/
theorem two_folds_any_choice_integrable (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, (∀ b : ℕ, N ≤ b → ∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ I : Inst.{u} κ, I.FoldSym →
        ∀ p : (Fin κ.K → Finset (Fin I.b)) → (Pt κ.K I.b → Bool) → I.Ω → Fin κ.K × Fin κ.K,
          (∀ a ξ, Measurable (p a ξ)) → (∀ a ξ x, (p a ξ x).1 ≠ (p a ξ x).2) →
          ∀ h : ℕ, N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
            (∀ a ∈ srcs κ.K I.b h, ∀ ξ : Pt κ.K I.b → Bool,
              Integrable (fun x => I.cv.Dhat x + I.S.ChatPairRad κ.T h (p a ξ x).1 (p a ξ x).2 x a ξ) I.law ∧
              MeasurableSet {x | I.cv.Rbar I.P x ∈ Set.Icc
                (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h (p a ξ x).1 (p a ξ x).2 x a ξ) 0 / I.n))
                (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h (p a ξ x).1 (p a ξ x).2 x a ξ) 0 / I.n))} ∧
              Integrable (fun x => |√(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h (p a ξ x).1 (p a ξ x).2 x a ξ) 0) / √(I.cv.s2 I.P) - 1|) I.law) ∧
            |srcMean h (fun a => signMean fun ξ => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
                (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h (p a ξ x).1 (p a ξ x).2 x a ξ) 0 / I.n))
                (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h (p a ξ x).1 (p a ξ x).2 x a ξ) 0 / I.n))}) - (1 - α)| ≤ η ∧
            srcMean h (fun a => signMean fun ξ => ∫ x,
              |√(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h (p a ξ x).1 (p a ξ x).2 x a ξ) 0) / √(I.cv.s2 I.P) - 1| ∂I.law) ≤ η := by
  obtain ⟨N₁, h₁⟩ := two_folds_any_choice.{u} κ hσ hz hτ hη
  obtain ⟨N₂, h₂⟩ := source_window_nonempty hτ hτ2
  refine ⟨max N₁ N₂, fun b hb => h₂ b ((le_max_right _ _).trans hb), fun I hI p hpm hp h hb h1 h2 hs =>
    ⟨fun a ha ξ => ?_, h₁ I hI p hpm hp h ((le_max_left _ _).trans hb) h1 h2 hs⟩⟩
  obtain ⟨hh, hhb⟩ := window_range (le_trans one_le_two I.two_le_b) hτ h1 h2
  have hi := integrable_switch (hpm a ξ) (f := fun q x => I.cv.Dhat x + I.S.ChatPairRad κ.T h q.1 q.2 x a ξ) fun q => (pairIntegrable I q.1 q.2 hh hhb ha ξ).varSign
  exact ⟨hi, measurableSet_switch (hpm a ξ) (E := fun q => {x | I.cv.Rbar I.P x ∈ Set.Icc
      (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h q.1 q.2 x a ξ) 0 / I.n))
      (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h q.1 q.2 x a ξ) 0 / I.n))}) fun q => (pairMeasurable I q.1 q.2 hh hhb ha ξ z).coverSign,
    (((integrable_sqrt_posPart hi).div_const _).sub (integrable_const 1)).abs⟩

end CVNet
