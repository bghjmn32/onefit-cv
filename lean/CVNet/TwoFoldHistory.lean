import CVNet.TwoFolds.History
import CVNet.TwoFoldIntegrable
/-! # Two retained folds for linear-history training and for tanh networks: integrability, and widths in mean

`trace_reading_two_folds_history` and `tanh_network_two_folds` bound the errors, the coverage and the ratio of the mean width to the ideal width, with a threshold that may depend on the critical
value `z`. Here

* the bounded quantities are shown to be integrals of integrable functions and probabilities of measurable events (`PairReadInt`, `PairCovMeas`);
* the mean of `|width / ideal width - 1|` is bounded as well (`PairWidthMean`), and one threshold serves every critical value `z > 0`;
* for `0 < τ < 1/2` the window `b^τ ≤ h ≤ b^(1-τ)` contains an integer for large `b`.

Main statements: `trace_reading_two_folds_history_integrable`, `two_folds_width_history`, `tanh_network_two_folds_integrable`. -/
open MeasureTheory Finset

namespace CVNet
universe u

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

/-- The four quantities read from the folds `k`, `l` in the table `D` are integrable, for every design of `h` sources per fold and every assignment of signs. -/
structure PairReadInt (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) (h : ℕ) (k l : Fin K) : Prop where
  corr : ∀ a ∈ srcs K b h, Integrable (fun x => pairOf h k l a (D x a)) (sampleLaw K b P)
  corrSign : ∀ a ∈ srcs K b h, ∀ ξ : Pt K b → Bool, Integrable (fun x => pairRadOf h k l a ξ (D x a)) (sampleLaw K b P)
  var : ∀ a ∈ srcs K b h, Integrable (fun x => A.Dhat x + pairOf h k l a (D x a)) (sampleLaw K b P)
  varSign : ∀ a ∈ srcs K b h, ∀ ξ : Pt K b → Bool, Integrable (fun x => A.Dhat x + pairRadOf h k l a ξ (D x a)) (sampleLaw K b P)

/-- The events counted in `PairCov` are measurable, for every design and every assignment of signs. -/
structure PairCovMeas (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) (h : ℕ) (k l : Fin K) (z : ℝ) : Prop where
  cover : ∀ a ∈ srcs K b h, MeasurableSet {x | A.Rbar P x ∈ Set.Icc
      (A.Rhat x - z * √(max (A.Dhat x + pairOf h k l a (D x a)) 0 / ((K : ℝ) * b)))
      (A.Rhat x + z * √(max (A.Dhat x + pairOf h k l a (D x a)) 0 / ((K : ℝ) * b)))}
  coverSign : ∀ a ∈ srcs K b h, ∀ ξ : Pt K b → Bool, MeasurableSet {x | A.Rbar P x ∈ Set.Icc
      (A.Rhat x - z * √(max (A.Dhat x + pairRadOf h k l a ξ (D x a)) 0 / ((K : ℝ) * b)))
      (A.Rhat x + z * √(max (A.Dhat x + pairRadOf h k l a ξ (D x a)) 0 / ((K : ℝ) * b)))}

/-- The width of the intervals `R̂ ± z √((D̂ + Ĉ^{pair})₊ / n)` relative to the ideal width `2 z √(s²/n)`; this ratio does not depend on `z`. For every design and every assignment of signs
`|width / ideal width - 1|` is integrable, and its mean over the data, the design and the signs is at most `η`. -/
structure PairWidthMean (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) (h : ℕ) (k l : Fin K) (η : ℝ) : Prop where
  int : ∀ a ∈ srcs K b h, Integrable (fun x => |√(max (A.Dhat x + pairOf h k l a (D x a)) 0) / √(A.s2 P) - 1|) (sampleLaw K b P)
  intSign : ∀ a ∈ srcs K b h, ∀ ξ : Pt K b → Bool, Integrable (fun x => |√(max (A.Dhat x + pairRadOf h k l a ξ (D x a)) 0) / √(A.s2 P) - 1|) (sampleLaw K b P)
  le : srcMean h (fun a => ∫ x, |√(max (A.Dhat x + pairOf h k l a (D x a)) 0) / √(A.s2 P) - 1| ∂sampleLaw K b P) ≤ η
  leSign : srcMean h (fun a => signMean fun ξ => ∫ x, |√(max (A.Dhat x + pairRadOf h k l a ξ (D x a)) 0) / √(A.s2 P) - 1| ∂sampleLaw K b P) ≤ η

end

/-! ## Gradient descent with momentum: the earlier statements in this notation -/

section
variable {κ : Const}

theorem pairReadInt_inst (I : Inst.{u} κ) (k l : Fin κ.K) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b) : PairReadInt I.cv I.P (I.S.dfold κ.T) h k l := by
  have key := fun a (ha : a ∈ srcs κ.K I.b h) ξ => pairIntegrable I k l hh hb ha ξ
  exact ⟨fun a ha => (key a ha fun _ => true).corr, fun a ha ξ => (key a ha ξ).corrSign, fun a ha => (key a ha fun _ => true).var, fun a ha ξ => (key a ha ξ).varSign⟩

theorem pairCovMeas_inst (I : Inst.{u} κ) (k l : Fin κ.K) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b) (z : ℝ) : PairCovMeas I.cv I.P (I.S.dfold κ.T) h k l z := by
  have key := fun a (ha : a ∈ srcs κ.K I.b h) ξ => pairMeasurable I k l hh hb ha ξ z
  exact ⟨fun a ha => (key a ha fun _ => true).cover, fun a ha ξ => (key a ha ξ).coverSign⟩

end

theorem pairWidth_inst (κ : Const) {σ : ℝ} (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, I.FoldSym → ∀ k l : Fin κ.K, k ≠ l →
      ∀ h : ℕ, N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
        (∀ z : ℝ, 0 < z → PairWid I.cv I.P (I.S.dfold κ.T) h k l z η) ∧ PairWidthMean I.cv I.P (I.S.dfold κ.T) h k l η := by
  obtain ⟨N, hN⟩ := two_folds_width_integrable.{u} κ hσ hτ hη
  refine ⟨N, fun I hI k l hkl h hb h1 h2 hs => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hN I hI k l hkl h hb h1 h2 hs
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨w1, w2⟩ := g2 z hz
    exact ⟨w1, w2⟩
  · have key := fun a (ha : a ∈ srcs κ.K I.b h) ξ => (g1 a ha ξ 1).2.2
    exact ⟨fun a ha => (key a ha fun _ => true).1, fun a ha ξ => (key a ha ξ).2, g3, g4⟩

/-! ## Linear-history training -/

section
variable {κ : Const}

theorem pairReadInt_linst (I : LInst.{u} κ) (k l : Fin κ.K) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b) : PairReadInt I.cv I.P (I.S.dfold κ.T) h k l := by
  have h1 := pairReadInt_inst I.toMInst.toInst k l hh hb
  rw [I.toInst_cv', I.toInst_dfold'] at h1
  exact h1

theorem pairCovMeas_linst (I : LInst.{u} κ) (k l : Fin κ.K) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b) (z : ℝ) : PairCovMeas I.cv I.P (I.S.dfold κ.T) h k l z := by
  have h1 := pairCovMeas_inst I.toMInst.toInst k l hh hb z
  rw [I.toInst_cv', I.toInst_dfold'] at h1
  exact h1

end

/-- **Two retained folds, linear-history training: the bounded quantities are integrals of integrable functions and probabilities of measurable events.** The statement of
`trace_reading_two_folds_history` on errors and coverage, with these facts and, for `0 < τ < 1/2`, a nonempty window of source counts. All folds start from the same point and the example weights
depend on the position inside a fold only. -/
theorem trace_reading_two_folds_history_integrable (κ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ I : LInst.{u} κ,
      (∀ k k', I.S.init k = I.S.init k') → AlignedWt I.S.wt → ∀ k l : Fin κ.K, k ≠ l → ∀ h : ℕ, 1 ≤ h → h ≤ I.b →
        PairReadInt I.cv I.P (I.S.dfold κ.T) h k l ∧
        PairErr I.cv I.P (I.S.dfold κ.T) h k l (C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → τ < 1 / 2 → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      (∀ b : ℕ, N ≤ b → ∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ I : LInst.{u} κ, (∀ k k', I.S.init k = I.S.init k') → AlignedWt I.S.wt → ∀ k l : Fin κ.K, k ≠ l →
        ∀ h : ℕ, N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
          PairCovMeas I.cv I.P (I.S.dfold κ.T) h k l z ∧ PairCov I.cv I.P (I.S.dfold κ.T) h k l z α η) := by
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ hτ2 η hη => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := (trace_reading_two_folds_history.{u} κ).1 ε hε
    exact ⟨C, hC0, fun I s1 s2 k l hkl h hh hb => ⟨pairReadInt_linst I k l hh hb, hC I s1 s2 k l hkl h hh hb⟩⟩
  · obtain ⟨N₁, h₁⟩ := (trace_reading_two_folds_history.{u} κ).2 σ hσ z α hz τ hτ η hη
    obtain ⟨N₂, h₂⟩ := source_window_nonempty hτ hτ2
    refine ⟨max N₁ N₂, fun b hb => h₂ b ((le_max_right _ _).trans hb), fun I s1 s2 k l hkl h hb h1 h2 hs => ⟨?_, ?_⟩⟩
    · obtain ⟨hh, hhb⟩ := window_range (le_trans one_le_two I.two_le_b) hτ h1 h2
      exact pairCovMeas_linst I k l hh hhb z
    · exact (h₁ I s1 s2 k l hkl h ((le_max_left _ _).trans hb) h1 h2 hs).1

/-- **Widths for two retained folds, linear-history training.** One threshold serves every critical value `z > 0`: the ratio of the mean width to the ideal width is within `η` of one, and
`|width / ideal width - 1|` is integrable with mean at most `η`. -/
theorem two_folds_width_history (κ : Const) {σ : ℝ} (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : LInst.{u} κ, (∀ k k', I.S.init k = I.S.init k') → AlignedWt I.S.wt → ∀ k l : Fin κ.K, k ≠ l →
      ∀ h : ℕ, N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
        (∀ z : ℝ, 0 < z → PairWid I.cv I.P (I.S.dfold κ.T) h k l z η) ∧ PairWidthMean I.cv I.P (I.S.dfold κ.T) h k l η := by
  obtain ⟨N, hN⟩ := pairWidth_inst.{u} κ.hist.multi hσ hτ hη
  refine ⟨N, fun I s1 s2 k l hkl h hb h1 h2 hs => ?_⟩
  have h3 := hN I.toMInst.toInst (I.toInst_foldSym s1 s2) k l hkl h hb h1 h2 (by rw [I.toInst_cv']; exact hs)
  rw [I.toInst_cv', I.toInst_dfold'] at h3
  exact h3

/-! ## tanh networks -/

/-- **Two retained folds, tanh networks.** `K` folds, `T` steps, width `m` and `H + 1` hidden layers are fixed; the features are sub-Gaussian in every direction, `d ≤ C₀ n`, the labels are
arbitrary; training on the logistic loss by a linear-history method with bounded weight tables, evaluation by the Brier score; all folds start from the same point and the example weights depend on
the position inside a fold only. The constants depend on `(K, T, m, H, A, C₀, C₁)` and on the displayed parameters only.
(1) The errors of the reading and of the variance estimate, with integrable integrands. (2) For `0 < τ < 1/2` and large `b` the window `b^τ ≤ h ≤ b^(1-τ)` contains an integer, and for every such
`h` both coverages are within `η` of `1 - α`, with measurable events. (3) One threshold serves every critical value `z > 0`: the ratio of the mean width to the ideal width is within `η` of one, and
`|width / ideal width - 1|` is integrable with mean at most `η`. -/
theorem tanh_network_two_folds_integrable (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ q : HistHP d m H K b, q.Bdd T A C₀ →
        (∀ k k', q.init k = q.init k') → AlignedWt q.wt → ∀ k l : Fin K, k ≠ l → ∀ h : ℕ, 1 ≤ h → h ≤ b →
          PairReadInt ((netHist q).toCV T) P ((netHist q).dfold T) h k l ∧
          PairErr ((netHist q).toCV T) P ((netHist q).dfold T) h k l
            (C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b)))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → τ < 1 / 2 → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      (∀ b : ℕ, N ≤ b → ∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ (b d : ℕ), N ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
        ∀ q : HistHP d m H K b, q.Bdd T A C₀ → (∀ k k', q.init k = q.init k') → AlignedWt q.wt →
          σ ^ 2 ≤ ((netHist q).toCV T).s2 P → ∀ k l : Fin K, k ≠ l →
            ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
              PairCovMeas ((netHist q).toCV T) P ((netHist q).dfold T) h k l z ∧
              PairCov ((netHist q).toCV T) P ((netHist q).dfold T) h k l z α η) ∧
    (∀ σ : ℝ, 0 < σ → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
        ∀ q : HistHP d m H K b, q.Bdd T A C₀ → (∀ k k', q.init k = q.init k') → AlignedWt q.wt →
          σ ^ 2 ≤ ((netHist q).toCV T).s2 P → ∀ k l : Fin K, k ≠ l →
            ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
              (∀ z : ℝ, 0 < z → PairWid ((netHist q).toCV T) P ((netHist q).dfold T) h k l z η) ∧
              PairWidthMean ((netHist q).toCV T) P ((netHist q).dfold T) h k l η) := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := net_hist_inst K T m H hK A C₀ C₁ hC₀ hC₁
  subst hKκ
  subst hTκ
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ hτ2 η hη => ?_, fun σ hσ τ hτ η hη => ?_⟩
  · obtain ⟨C, _, hC⟩ := (trace_reading_two_folds_history_integrable.{0} κ).1 ε hε
    exact ⟨C, fun b d hb hd P _ hP q hq s1 s2 k l hkl h hh1 hh2 =>
      hC (netHistInst κ hb P q (hyp b d hb hd P hP q hq)) s1 s2 k l hkl h hh1 hh2⟩
  · obtain ⟨N, hw, hN⟩ := (trace_reading_two_folds_history_integrable.{0} κ).2 σ hσ z α hz τ hτ hτ2 η hη
    refine ⟨max N 2, fun b hb => hw b ((le_max_left _ _).trans hb), fun b d hb hd P _ hP q hq s1 s2 hs k l hkl h hh1 hh2 => ?_⟩
    have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
    exact hN (netHistInst κ hb2 P q (hyp b d hb2 hd P hP q hq)) s1 s2 k l hkl h ((le_max_left _ _).trans hb) hh1 hh2 hs
  · obtain ⟨N, hN⟩ := two_folds_width_history.{0} κ hσ hτ hη
    refine ⟨max N 2, fun b d hb hd P _ hP q hq s1 s2 hs k l hkl h hh1 hh2 => ?_⟩
    have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
    exact hN (netHistInst κ hb2 P q (hyp b d hb2 hd P hP q hq)) s1 s2 k l hkl h ((le_max_left _ _).trans hb) hh1 hh2 hs

end CVNet
