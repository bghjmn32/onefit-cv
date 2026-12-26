import CVNet.TwoFolds.PairReading
/-! # Two folds suffice: main theorem -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

theorem two_folds_L1 (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Inst.{u} κ, I.FoldSym →
    ∀ k l : Fin κ.K, k ≠ l → ∀ h : ℕ, 1 ≤ h → h ≤ I.b →
      srcMean h (fun a => ∫ x, |I.S.ChatPair κ.T h k l x a - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => signMean fun ξ => ∫ x, |I.S.ChatPairRad κ.T h k l x a ξ - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => ∫ x, |I.cv.Dhat x + I.S.ChatPair κ.T h k l x a - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => signMean fun ξ => ∫ x, |I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := pair_reading.{u} κ hε
  obtain ⟨C₂, hC₂0, hC₂⟩ := Dhat_L1.{u} κ hε
  have hK2 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (κ.K : ℝ) * ((κ.K : ℝ) - 1) / 2 := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  refine ⟨m * C₁ + C₂, by positivity, fun I hI k l hkl h hh hb => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hN : 0 ≤ I.n ^ ε := Real.rpow_nonneg hn.le _
  have p1 : 0 ≤ (h : ℝ) / I.n := by positivity
  have p2 : 0 ≤ 1 / √(h : ℝ) := by positivity
  have p3 : 0 ≤ 1 / √(I.n) := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  obtain ⟨a1, a2⟩ := hC₁ I k l hkl h hh hb
  have hC : I.cv.Cn I.P = m * I.cv.Cpair I.P k l := by rw [hm]; exact (pair_exchange I hI).2 k l hkl
  have hs : I.cv.s2 I.P = I.cv.Dn I.P + I.cv.Cn I.P := s2_eq I
  have hD : ∫ x, |I.cv.Dhat x - I.cv.Dn I.P| ∂I.law ≤ C₂ * I.n ^ ε * ρ := by
    refine (hC₂ I).2.trans ?_
    rw [npow_half, ← mul_assoc, hρ]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [← hρ] at a1 a2 ⊢
  have b1 : ∀ a : Fin κ.K → Finset (Fin I.b), ∫ x, |I.S.ChatPair κ.T h k l x a - I.cv.Cn I.P| ∂I.law
      = m * ∫ x, |pairRead I h k l a x - I.cv.Cpair I.P k l| ∂I.law := fun a => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show |I.S.ChatPair κ.T h k l x a - I.cv.Cn I.P| = m * |pairRead I h k l a x - I.cv.Cpair I.P k l|
    rw [ChatPair_eq, ← hm, hC, ← mul_sub, abs_mul, abs_of_nonneg hm0]
  have b2 : ∀ (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool),
      ∫ x, |I.S.ChatPairRad κ.T h k l x a ξ - I.cv.Cn I.P| ∂I.law
        = m * ∫ x, |pairReadRad I h k l a ξ x - I.cv.Cpair I.P k l| ∂I.law := fun a ξ => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show |I.S.ChatPairRad κ.T h k l x a ξ - I.cv.Cn I.P| = m * |pairReadRad I h k l a ξ x - I.cv.Cpair I.P k l|
    rw [ChatPairRad_eq, ← hm, hC, ← mul_sub, abs_mul, abs_of_nonneg hm0]
  have c1 : srcMean h (fun a => ∫ x, |I.S.ChatPair κ.T h k l x a - I.cv.Cn I.P| ∂I.law) ≤ m * (C₁ * I.n ^ ε * ρ) := by
    simp only [b1]
    rw [dsg_srcMean_const_mul]
    exact mul_le_mul_of_nonneg_left a1 hm0
  have c2 : srcMean h (fun a => signMean fun ξ => ∫ x, |I.S.ChatPairRad κ.T h k l x a ξ - I.cv.Cn I.P| ∂I.law)
      ≤ m * (C₁ * I.n ^ ε * ρ) := by
    simp only [b2, dsg_signMean_const_mul]
    rw [dsg_srcMean_const_mul]
    exact mul_le_mul_of_nonneg_left a2 hm0
  have bD := am_sub (am_Dhat I) (AM.const (P := I.law) (I.cv.Dn I.P))
  have d1 : ∀ a ∈ srcs κ.K I.b h, ∫ x, |I.cv.Dhat x + I.S.ChatPair κ.T h k l x a - I.cv.s2 I.P| ∂I.law
      ≤ ∫ x, |I.S.ChatPair κ.T h k l x a - I.cv.Cn I.P| ∂I.law + C₂ * I.n ^ ε * ρ := fun a ha => by
    have g1 := am_sub (am_ChatPair (⟨h, a, hh, hb, mem_srcs.1 ha⟩ : FIx I) k l) (AM.const (P := I.law) (I.cv.Cn I.P))
    have g2 := int_abs_add_le g1 bD
    have e : ∀ x, I.cv.Dhat x + I.S.ChatPair κ.T h k l x a - I.cv.s2 I.P
        = (I.S.ChatPair κ.T h k l x a - I.cv.Cn I.P) + (I.cv.Dhat x - I.cv.Dn I.P) := fun x => by rw [hs]; ring
    simp only [e]
    exact g2.trans (add_le_add le_rfl hD)
  have d2 : ∀ a ∈ srcs κ.K I.b h, ∀ ξ : Pt κ.K I.b → Bool,
      ∫ x, |I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ - I.cv.s2 I.P| ∂I.law
        ≤ ∫ x, |I.S.ChatPairRad κ.T h k l x a ξ - I.cv.Cn I.P| ∂I.law + C₂ * I.n ^ ε * ρ := fun a ha ξ => by
    have g1 := am_sub (am_ChatPairRad (⟨h, a, hh, hb, mem_srcs.1 ha⟩ : FIx I) k l ξ) (AM.const (P := I.law) (I.cv.Cn I.P))
    have g2 := int_abs_add_le g1 bD
    have e : ∀ x, I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ - I.cv.s2 I.P
        = (I.S.ChatPairRad κ.T h k l x a ξ - I.cv.Cn I.P) + (I.cv.Dhat x - I.cv.Dn I.P) := fun x => by rw [hs]; ring
    simp only [e]
    exact g2.trans (add_le_add le_rfl hD)
  have q1 : 0 ≤ C₂ * I.n ^ ε * ρ := by positivity
  have e : (m * C₁ + C₂) * I.n ^ ε * ρ = m * (C₁ * I.n ^ ε * ρ) + C₂ * I.n ^ ε * ρ := by ring
  rw [e]
  refine ⟨c1.trans (by linarith), c2.trans (by linarith), ?_, ?_⟩
  · refine (dsg_srcMean_mono d1).trans ?_
    rw [dsg_srcMean_add, dsg_srcMean_const hb]
    exact add_le_add c1 le_rfl
  · refine (dsg_srcMean_mono fun a ha => dsg_signMean_mono (d2 a ha)).trans ?_
    simp only [dsg_signMean_add, dsg_signMean_const]
    rw [dsg_srcMean_add, dsg_srcMean_const hb]
    exact add_le_add c2 le_rfl

theorem two_folds_small (κ : Const) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) : ∃ N : ℕ, ∀ I : Inst.{u} κ, I.FoldSym →
    ∀ k l : Fin κ.K, k ≠ l → ∀ h : ℕ, N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      1 ≤ h ∧ h ≤ I.b ∧
      srcMean h (fun a => ∫ x, |I.cv.Dhat x + I.S.ChatPair κ.T h k l x a - I.cv.s2 I.P| ∂I.law) ≤ δ ∧
      srcMean h (fun a => signMean fun ξ => ∫ x, |I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ - I.cv.s2 I.P| ∂I.law) ≤ δ := by
  obtain ⟨C, hC0, hC⟩ := two_folds_L1.{u} κ (ε := τ / 4) (by positivity)
  obtain ⟨N, hN⟩ := rate_small.{u} κ (C := 2 * C) (by positivity) hτ hδ
  refine ⟨N, fun I hI k l hkl h hNb h1 h2 => ?_⟩
  obtain ⟨hh, hb, hr⟩ := hN I h hNb h1 h2
  have hn : 0 < I.n := I.n_pos
  have hrate : C * I.n ^ (τ / 4) * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ≤ δ := by
    refine le_trans ?_ hr
    calc _ ≤ C * I.n ^ (τ / 4) * (2 * (√((h : ℝ) / I.b) + 1 / √(h : ℝ))) :=
          mul_le_mul_of_nonneg_left (rate_le_base I hh hb) (by positivity)
      _ = _ := by ring
  obtain ⟨-, -, c3, c4⟩ := hC I hI k l hkl h hh hb
  exact ⟨hh, hb, c3.trans hrate, c4.trans hrate⟩

end Reading

open Reading ScoreAux Pooled

/-- Two folds suffice. For symmetric training (one initial value for all folds, sample weights
that depend only on the position inside the fold; full batch is a special case) and two folds `k
≠ l` fixed in advance, `h` sources are drawn per fold uniformly without replacement (`srcMean`),
and every source of fold `l` carries an independent sign (`signMean`). (1) For `1 ≤ h ≤ b`,
`E|Ĉ^{pair}_{kl} - C_n|` and `E|D̂ + Ĉ^{pair}_{kl} - s²|` are at most `C n^ε (h/n + h^{-1/2} +
n^{-1/2})`, with and without signs. (2) For `b ≥ N`, `b^τ ≤ h ≤ b^{1-τ}` and `s² ≥ σ²`, `|P(R̄ ∈
R̂ ± z √(max(D̂ + Ĉ^{pair}_{kl}, 0)/n)) - (1 - α)| ≤ η`, with and without signs. `C` depends only
on the table of constants and `ε`, and `N` only on the table of constants and `σ, z, α, τ, η`;
neither depends on the instance, the pair of folds or `h`. -/
theorem trace_reading_two_folds (κ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Inst.{u} κ, I.FoldSym → ∀ k l : Fin κ.K, k ≠ l → ∀ h : ℕ, 1 ≤ h → h ≤ I.b →
      srcMean h (fun a => ∫ x, |I.S.ChatPair κ.T h k l x a - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => signMean fun ξ => ∫ x, |I.S.ChatPairRad κ.T h k l x a ξ - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => ∫ x, |I.cv.Dhat x + I.S.ChatPair κ.T h k l x a - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => signMean fun ξ => ∫ x, |I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ I : Inst.{u} κ, I.FoldSym → ∀ k l : Fin κ.K, k ≠ l →
        ∀ h : ℕ, N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
          |srcMean h (fun a => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
              (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0 / I.n))
              (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) 0 / I.n))}) - (1 - α)| ≤ η ∧
          |srcMean h (fun a => signMean fun ξ => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
              (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n))
              (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n))}) - (1 - α)| ≤ η) := by
  refine ⟨fun ε hε => two_folds_L1.{u} κ hε, fun σ hσ z α hz τ hτ η hη => ?_⟩
  obtain ⟨δ, hδ, N₁, H⟩ := cover_family.{u} κ hσ hz hη
  obtain ⟨N₂, hN₂⟩ := two_folds_small.{u} κ hτ hδ
  refine ⟨max N₁ N₂, fun I hI k l hkl h hNb h1 h2 hs2 => ?_⟩
  obtain ⟨hh, hb, c1, c2⟩ := hN₂ I hI k l hkl h ((le_max_right _ _).trans hNb) h1 h2
  have hN1 := (le_max_left _ _).trans hNb
  have hne : (srcs κ.K I.b h).Nonempty := srcs_nonempty hb
  have hne2 : (srcs κ.K I.b h ×ˢ (univ : Finset (Pt κ.K I.b → Bool))).Nonempty := hne.product ⟨fun _ => true, mem_univ _⟩
  simp only [← abs_le_iff_mem_Icc I.n_pos]
  constructor
  · have h3 := H I hN1 hs2 (srcs κ.K I.b h) (fun a x => I.cv.Dhat x + I.S.ChatPair κ.T h k l x a) hne
      (fun a ha => ((am_Dhat I).add (am_ChatPair (⟨h, a, hh, hb, mem_srcs.1 ha⟩ : FIx I) k l)).integrable) (by
        rw [← srcMean_eq]; exact c1)
    rw [← srcMean_eq] at h3
    exact h3
  · have h3 := H I hN1 hs2 (srcs κ.K I.b h ×ˢ (univ : Finset (Pt κ.K I.b → Bool)))
      (fun p x => I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x p.1 p.2) hne2
      (fun p hp => ((am_Dhat I).add (am_ChatPairRad (⟨h, p.1, hh, hb, mem_srcs.1 (mem_product.1 hp).1⟩ : FIx I) k l p.2)).integrable)
      (by
        rw [avg_product (srcs κ.K I.b h) univ
          (fun a (ξ : Pt κ.K I.b → Bool) => ∫ x, |I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ - I.cv.s2 I.P| ∂I.law)]
        simp only [← signMean_eq]
        rw [← srcMean_eq]
        exact c2)
    rw [avg_product (srcs κ.K I.b h) univ (fun a (ξ : Pt κ.K I.b → Bool) => I.law.real
      {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ)})] at h3
    simp only [← signMean_eq] at h3
    rw [← srcMean_eq] at h3
    exact h3

end CVNet
