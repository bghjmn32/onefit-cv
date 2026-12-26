import CVNet.TwoFolds.TwoPasses
import CVNet.Reading.TanhHistory
/-! # Two folds suffice: linear-history rules and `tanh` networks -/

open MeasureTheory Finset

namespace CVNet
universe u

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

/-- The two-fold estimate on a table of readings `D`, without signs: `K(K-1)/2 · 2b²/(h² n)
∑_{i∈A_k} ∑_{j∈A_l} (P_b D)_ij (P_b D)_ji`. -/
noncomputable def pairOf (h : ℕ) (k l : Fin K) (a : Fin K → Finset (Fin b)) (D : Pt K b → Pt K b → ℝ) : ℝ :=
  (K : ℝ) * ((K : ℝ) - 1) / 2 * (2 * ((b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b))) *
    ∑ i ∈ a k, ∑ j ∈ a l, center D (k, i) (l, j) * center D (l, j) (k, i))

/-- The two-fold estimate on a table of readings `D`, with one sign per source of fold `l`. -/
noncomputable def pairRadOf (h : ℕ) (k l : Fin K) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) (D : Pt K b → Pt K b → ℝ) : ℝ :=
  (K : ℝ) * ((K : ℝ) - 1) / 2 * (2 * ((b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b))) *
    ∑ i ∈ a k, (∑ j ∈ a l, sg (ξ (l, j)) * center D (k, i) (l, j)) * (∑ j ∈ a l, sg (ξ (l, j)) * center D (l, j) (k, i)))

/-- For a procedure `A`, a sample law `P`, a table of readings `D`, `h` sources per fold and a
fold pair `(k, l)`: four mean absolute errors are at most `r`. -/
structure PairErr (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) (h : ℕ) (k l : Fin K) (r : ℝ) : Prop where
  chat : srcMean h (fun a => ∫ x, |pairOf h k l a (D x a) - A.Cn P| ∂sampleLaw K b P) ≤ r
  chatRad : srcMean h (fun a => signMean fun ξ => ∫ x, |pairRadOf h k l a ξ (D x a) - A.Cn P| ∂sampleLaw K b P) ≤ r
  var : srcMean h (fun a => ∫ x, |A.Dhat x + pairOf h k l a (D x a) - A.s2 P| ∂sampleLaw K b P) ≤ r
  varRad : srcMean h (fun a => signMean fun ξ => ∫ x, |A.Dhat x + pairRadOf h k l a ξ (D x a) - A.s2 P| ∂sampleLaw K b P) ≤ r

/-- Both versions of the interval `R̂ ± z √(max(D̂ + Ĉ^{pair}, 0)/n)` cover `R̄` with probability
within `η` of `1 - α`. -/
structure PairCov (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) (h : ℕ) (k l : Fin K) (z α η : ℝ) : Prop where
  det : |srcMean h (fun a => (sampleLaw K b P).real {x | A.Rbar P x ∈ Set.Icc
      (A.Rhat x - z * √(max (A.Dhat x + pairOf h k l a (D x a)) 0 / ((K : ℝ) * b)))
      (A.Rhat x + z * √(max (A.Dhat x + pairOf h k l a (D x a)) 0 / ((K : ℝ) * b)))}) - (1 - α)| ≤ η
  rad : |srcMean h (fun a => signMean fun ξ => (sampleLaw K b P).real {x | A.Rbar P x ∈ Set.Icc
      (A.Rhat x - z * √(max (A.Dhat x + pairRadOf h k l a ξ (D x a)) 0 / ((K : ℝ) * b)))
      (A.Rhat x + z * √(max (A.Dhat x + pairRadOf h k l a ξ (D x a)) 0 / ((K : ℝ) * b)))}) - (1 - α)| ≤ η

/-- The expected width of both versions of the interval, divided by the true width `2 z √(s²/n)`,
differs from 1 by at most `η`. -/
structure PairWid (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) (h : ℕ) (k l : Fin K) (z η : ℝ) : Prop where
  det : |srcMean h (fun a => ∫ x, 2 * z * √(max (A.Dhat x + pairOf h k l a (D x a)) 0 / ((K : ℝ) * b)) ∂sampleLaw K b P)
      / (2 * z * √(A.s2 P / ((K : ℝ) * b))) - 1| ≤ η
  rad : |srcMean h (fun a => signMean fun ξ =>
        ∫ x, 2 * z * √(max (A.Dhat x + pairRadOf h k l a ξ (D x a)) 0 / ((K : ℝ) * b)) ∂sampleLaw K b P)
      / (2 * z * √(A.s2 P / ((K : ℝ) * b))) - 1| ≤ η

end

namespace Reading

theorem pairErr_inst (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Inst.{u} κ, I.FoldSym →
    ∀ k l : Fin κ.K, k ≠ l → ∀ h : ℕ, 1 ≤ h → h ≤ I.b →
      PairErr I.cv I.P (I.S.dfold κ.T) h k l (C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) := by
  obtain ⟨C, hC0, hC⟩ := (trace_reading_two_folds.{u} κ).1 ε hε
  refine ⟨C, hC0, fun I hI k l hkl h hh hb => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hC I hI k l hkl h hh hb
  exact ⟨h1, h2, h3, h4⟩

theorem pairCov_inst (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, I.FoldSym → ∀ k l : Fin κ.K, k ≠ l →
      ∀ h : ℕ, N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
        PairCov I.cv I.P (I.S.dfold κ.T) h k l z α η ∧ PairWid I.cv I.P (I.S.dfold κ.T) h k l z η := by
  obtain ⟨N₁, h1⟩ := (trace_reading_two_folds.{u} κ).2 σ hσ z α hz τ hτ η hη
  obtain ⟨N₂, h2⟩ := two_folds_width.{u} κ hσ hτ hη
  refine ⟨max N₁ N₂, fun I hI k l hkl h hNb g1 g2 hs => ?_⟩
  obtain ⟨c1, c2⟩ := h1 I hI k l hkl h ((le_max_left _ _).trans hNb) g1 g2 hs
  obtain ⟨w1, w2⟩ := (h2 I hI k l hkl h ((le_max_right _ _).trans hNb) g1 g2 hs).1 z hz.1
  exact ⟨⟨c1, c2⟩, ⟨w1, w2⟩⟩

end Reading

namespace LInst
variable {κ : Const} (I : LInst.{u} κ)

theorem toInst_foldSym (h1 : ∀ k k', I.S.init k = I.S.init k') (h2 : AlignedWt I.S.wt) : I.toMInst.toInst.FoldSym := by
  refine ⟨fun k k' => ?_, h2.imp fun v hv k t s hs => hv k t s hs⟩
  have e : (I.S.toM κ.T).base k = (I.S.toM κ.T).base k' := by
    funext j
    show (if j = κ.T then unA I.S.α κ.T else qA I.S.α I.S.γ j) • I.S.init k
      = (if j = κ.T then unA I.S.α κ.T else qA I.S.α I.S.γ j) • I.S.init k'
    rw [h1 k k']
  exact congrArg (fun f : ℕ → I.Θ => (Blk.mk (fun j : Fin (κ.T + 1) => f j) 1 : Blk (κ.T + 1) I.Θ)) e

theorem toInst_cv' : I.toMInst.toInst.cv = I.cv := I.toMInst.toInst_cv.trans I.toMInst_cv

theorem toInst_dfold' : I.toMInst.toInst.S.dfold κ.hist.multi.T = I.S.dfold κ.T := I.toMInst.toInst_dfold.trans I.toMInst_dfold

end LInst

namespace Reading

theorem pairErr_linst (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ I : LInst.{u} κ,
    (∀ k k', I.S.init k = I.S.init k') → AlignedWt I.S.wt → ∀ k l : Fin κ.K, k ≠ l → ∀ h : ℕ, 1 ≤ h → h ≤ I.b →
      PairErr I.cv I.P (I.S.dfold κ.T) h k l (C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) := by
  obtain ⟨C, hC0, hC⟩ := pairErr_inst.{u} κ.hist.multi hε
  refine ⟨C, hC0, fun I s1 s2 k l hkl h hh hb => ?_⟩
  have h1 := hC I.toMInst.toInst (I.toInst_foldSym s1 s2) k l hkl h hh hb
  rw [I.toInst_cv', I.toInst_dfold'] at h1
  exact h1

theorem pairCov_linst (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : LInst.{u} κ, (∀ k k', I.S.init k = I.S.init k') → AlignedWt I.S.wt → ∀ k l : Fin κ.K, k ≠ l →
      ∀ h : ℕ, N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
        PairCov I.cv I.P (I.S.dfold κ.T) h k l z α η ∧ PairWid I.cv I.P (I.S.dfold κ.T) h k l z η := by
  obtain ⟨N, hN⟩ := pairCov_inst.{u} κ.hist.multi hσ hz hτ hη
  refine ⟨N, fun I s1 s2 k l hkl h hb h1 h2 hs => ?_⟩
  have h3 := hN I.toMInst.toInst (I.toInst_foldSym s1 s2) k l hkl h hb h1 h2 (by rw [I.toInst_cv']; exact hs)
  rw [I.toInst_cv', I.toInst_dfold'] at h3
  exact h3

end Reading

theorem trace_reading_two_folds_history (κ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ I : LInst.{u} κ,
      (∀ k k', I.S.init k = I.S.init k') → AlignedWt I.S.wt → ∀ k l : Fin κ.K, k ≠ l → ∀ h : ℕ, 1 ≤ h → h ≤ I.b →
        PairErr I.cv I.P (I.S.dfold κ.T) h k l (C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ I : LInst.{u} κ,
      (∀ k k', I.S.init k = I.S.init k') → AlignedWt I.S.wt → ∀ k l : Fin κ.K, k ≠ l →
        ∀ h : ℕ, N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
          PairCov I.cv I.P (I.S.dfold κ.T) h k l z α η ∧ PairWid I.cv I.P (I.S.dfold κ.T) h k l z η) :=
  ⟨fun _ hε => Reading.pairErr_linst.{u} κ hε, fun _ hσ _ _ hz _ hτ _ hη => Reading.pairCov_linst.{u} κ hσ hz hτ hη⟩

theorem tanh_network_two_folds (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ q : HistHP d m H K b, q.Bdd T A C₀ →
        (∀ k k', q.init k = q.init k') → AlignedWt q.wt → ∀ k l : Fin K, k ≠ l → ∀ h : ℕ, 1 ≤ h → h ≤ b →
          PairErr ((netHist q).toCV T) P ((netHist q).dfold T) h k l
            (C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b)))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
        ∀ q : HistHP d m H K b, q.Bdd T A C₀ → (∀ k k', q.init k = q.init k') → AlignedWt q.wt →
          σ ^ 2 ≤ ((netHist q).toCV T).s2 P → ∀ k l : Fin K, k ≠ l →
            ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
              PairCov ((netHist q).toCV T) P ((netHist q).dfold T) h k l z α η ∧
              PairWid ((netHist q).toCV T) P ((netHist q).dfold T) h k l z η) := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := net_hist_inst K T m H hK A C₀ C₁ hC₀ hC₁
  subst hKκ
  subst hTκ
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C, _, hC⟩ := Reading.pairErr_linst.{0} κ hε
    exact ⟨C, fun b d hb hd P _ hP q hq s1 s2 k l hkl h hh1 hh2 =>
      hC (netHistInst κ hb P q (hyp b d hb hd P hP q hq)) s1 s2 k l hkl h hh1 hh2⟩
  · obtain ⟨N, hN⟩ := Reading.pairCov_linst.{0} κ hσ hz hτ hη
    refine ⟨max N 2, fun b d hb hd P _ hP q hq s1 s2 hs k l hkl h hh1 hh2 => ?_⟩
    have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
    exact hN (netHistInst κ hb2 P q (hyp b d hb2 hd P hP q hq)) s1 s2 k l hkl h ((le_max_left _ _).trans hb) hh1 hh2 hs

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

theorem LSpec.pairRadOf_two_pass (S : LSpec Z Θ E K b) (T h : ℕ) {k l : Fin K} (hkl : k ≠ l) (x : Pt K b → Z)
    (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) :
    pairRadOf h k l a ξ (S.dfold T x a)
      = (K : ℝ) * ((K : ℝ) - 1) / 2 * (2 * ((b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b))) *
        ∑ i ∈ a k, looCenter (fun u => inner ℝ (S.readGrad T x (k, u)) (S.foldFwd T x a ξ k l)) i
          * - ∑ r ∈ range T, S.wt l r (k, i) *
              inner ℝ (S.adjQ x l (LSpec.exc a k) T (S.foldSeed T x a ξ l) r) (S.pgrad r (x (k, i)) (S.query x l ∅ r))) := by
  unfold pairRadOf
  refine congrArg (fun u : ℝ => (K : ℝ) * ((K : ℝ) - 1) / 2 * (2 * ((b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b))) * u)) ?_
  exact sum_congr rfl fun i _ => by rw [S.fold_fwd T x a ξ hkl i, S.fold_bwd T x a ξ hkl i]

end

end CVNet
