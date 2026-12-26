import CVNet.AnyLearner.Tails
/-! # The gap between two sets of fold models

`D.f x k ζ` stands for the difference, at the test point `ζ`, between the losses of two models of fold `k`. If the
difference is at most `ϱ` at the held-out points on an event of high probability, then the two centred averages of the
held-out losses differ by `O(ϱ √log n)` with high probability, and by `O(ϱ)` in mean square. -/

open MeasureTheory ProbabilityTheory Finset CVNet

namespace Freeze
universe u

/-- The fitted models of the `K` folds: `f x k ζ` is the loss at `ζ` of the model of fold `k`, which reads the points
outside fold `k` only. -/
structure Fitted (Z : Type u) [MeasurableSpace Z] (K b : ℕ) where
  f : (Pt K b → Z) → Fin K → Z → ℝ
  reads : ∀ (k : Fin K) (x x' : Pt K b → Z), (∀ p : Pt K b, p.1 ≠ k → x p = x' p) → f x k = f x' k
  meas : ∀ k : Fin K, Measurable fun q : (Pt K b → Z) × Z => f q.1 k q.2

namespace Fitted
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (D : Fitted Z K b)

/-- As a `K`-fold procedure; deletions are not used, the value is set to `0` there. -/
noncomputable def toCV : CVArray Z K b where
  φ x k B ζ := open Classical in if ∀ p ∈ B, p.1 = k then D.f x k ζ else 0
  reads k B B' x x' h h' := by
    classical
    have e : (∀ p ∈ B, p.1 = k) ↔ ∀ p ∈ B', p.1 = k := by
      constructor
      · intro h1 p hp
        by_contra h2
        exact h2 (h1 p ((h p h2).mpr hp))
      · intro h1 p hp
        by_contra h2
        exact h2 (h1 p ((h p h2).mp hp))
    funext ζ
    by_cases h1 : ∀ p ∈ B, p.1 = k
    · rw [ite_eq_left h1, ite_eq_left (e.mp h1), D.reads k x x' fun p hp => h' p hp fun hB => hp (h1 p hB)]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (e.mpr h2)]
  meas k B := by
    classical
    by_cases h1 : ∀ p ∈ B, p.1 = k
    · simpa only [ite_eq_left h1] using D.meas k
    · simpa only [ite_eq_right h1] using measurable_const

theorem toCV_phi (x : Pt K b → Z) (k : Fin K) (ζ : Z) : D.toCV.φ x k ∅ ζ = D.f x k ζ := by
  classical
  show (if ∀ p ∈ (∅ : Finset (Pt K b)), p.1 = k then D.f x k ζ else 0) = _
  rw [ite_eq_left (by simp)]

theorem abs_toCV_phi_le {M : ℝ} (hM : 0 ≤ M) (h : ∀ x k ζ, |D.f x k ζ| ≤ M) (x : Pt K b → Z) (k : Fin K)
    (B : Finset (Pt K b)) (ζ : Z) : |D.toCV.φ x k B ζ| ≤ M := by
  classical
  show |if ∀ p ∈ B, p.1 = k then D.f x k ζ else 0| ≤ M
  split_ifs
  · exact h x k ζ
  · simpa using hM

theorem refill_eq (k : Fin K) (x y : Pt K b → Z) : D.f (refill k x y) k = D.f x k :=
  D.reads k _ _ fun _ hp => refill_other x y hp

/-- Centred average of the held-out values, times `√n`. -/
noncomputable def stat (P : Measure Z) (x : Pt K b → Z) : ℝ :=
  √((K : ℝ) * b) * ((∑ p : Pt K b, D.f x p.1 (x p)) / ((K : ℝ) * b) - (∑ k : Fin K, ∫ ζ, D.f x k ζ ∂P) / K)

theorem stat_eq_sum (P : Measure Z) (hn : 0 < (K : ℝ) * b) (x : Pt K b → Z) :
    D.stat P x = (∑ k : Fin K, (∑ i : Fin b, D.f x k (x (k, i)) - b * ∫ ζ, D.f x k ζ ∂P)) / √((K : ℝ) * b) := by
  have hs := Real.sqrt_pos.mpr hn
  have hs2 := Real.mul_self_sqrt hn.le
  have hK : (K : ℝ) ≠ 0 := fun h => by simp [h] at hn
  have hb : (b : ℝ) ≠ 0 := fun h => by simp [h] at hn
  unfold stat
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Fintype.sum_prod_type (γ := ℝ)]
  rw [eq_div_iff hs.ne', mul_right_comm, hs2]
  field_simp

theorem abs_stat_le (P : Measure Z) (hn : 0 < (K : ℝ) * b) (x : Pt K b → Z) {t : ℝ}
    (h : ∀ k : Fin K, |∑ i : Fin b, D.f x k (x (k, i)) - b * ∫ ζ, D.f x k ζ ∂P| ≤ t) :
    |D.stat P x| ≤ K * t / √((K : ℝ) * b) := by
  have hs := Real.sqrt_pos.mpr hn
  rw [D.stat_eq_sum P hn, abs_div, abs_of_pos hs]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hs.le
  refine (Finset.sum_le_card_nsmul _ _ t fun k _ => h k).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable (P : Measure Z) [IsProbabilityMeasure P]

/-- **Mean square of the gap.** `N k` is the event that the model of fold `k` is inside its window; it depends on the
training data of fold `k` only. -/
theorem integral_stat_sq_le (hK : 2 ≤ K) (hb : 2 ≤ b) {M ϱ δ₀ ε₁ : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x k ζ, |D.f x k ζ| ≤ M) {G : Set (Pt K b → Z)} (hG : MeasurableSet G) {N : Fin K → Set (Pt K b → Z)}
    (hN : ∀ k, MeasurableSet (N k)) (hPG : (sampleLaw K b P).real Gᶜ ≤ δ₀) (hPN : ∀ k, (sampleLaw K b P).real (N k)ᶜ ≤ ε₁)
    (hsmall : ∀ x ∈ G, ∀ k, x ∈ N k → ∀ i : Fin b, |D.f x k (x (k, i))| ≤ ϱ) :
    ∫ x, D.stat P x ^ 2 ∂sampleLaw K b P ≤ K * (ϱ ^ 2 + M ^ 2 * (δ₀ + ε₁)) := by
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hb0 : (0 : ℝ) < b := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hK0 : (0 : ℝ) < K := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hφ := D.abs_toCV_phi_le hM hbd
  have e1 : ∫ x, D.stat P x ^ 2 ∂sampleLaw K b P = D.toCV.s2 P := by
    unfold CVArray.s2
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h1 : D.toCV.Rhat x = (∑ p : Pt K b, D.f x p.1 (x p)) / ((K : ℝ) * b) := by
      unfold CVArray.Rhat CVArray.loss
      simp only [toCV_phi]
    have h2 : D.toCV.Rbar P x = (∑ k : Fin K, ∫ ζ, D.f x k ζ ∂P) / K := by
      unfold CVArray.Rbar CVArray.risk
      simp only [toCV_phi]
    show D.stat P x ^ 2 = (K : ℝ) * b * (D.toCV.Rhat x - D.toCV.Rbar P x) ^ 2
    rw [h1, h2, stat, mul_pow, Real.sq_sqrt hn.le]
  rw [e1]
  refine (s2_decomp hK (by omega) P D.toCV hφ).2.trans (mul_le_mul_of_nonneg_left ?_ hK0.le)
  unfold CVArray.Dn
  rw [div_le_iff₀ hK0]
  have h3 : ∀ k : Fin K, ∫ x, D.toCV.condVar P x k ∅ ∂sampleLaw K b P ≤ ϱ ^ 2 + M ^ 2 * (δ₀ + ε₁) := by
    intro k
    set E := G ∩ N k with hE
    have hEm : MeasurableSet E := hG.inter (hN k)
    have hPE : (sampleLaw K b P).real Eᶜ ≤ δ₀ + ε₁ := by
      rw [hE, Set.compl_inter]
      exact (measureReal_union_le _ _).trans (add_le_add hPG (hPN k))
    have bG : BM fun q : (Pt K b → Z) × Z => D.f q.1 k q.2 ^ 2 := by
      have : BM fun q : (Pt K b → Z) × Z => D.f q.1 k q.2 := ⟨D.meas k, M, fun q => hbd q.1 k q.2⟩
      exact this.pow 2
    have hsq : ∀ x ζ, D.f x k ζ ^ 2 ≤ M ^ 2 := fun x ζ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd x k ζ) 2
    have h4 := new_point_le P k (G := fun x ζ => D.f x k ζ ^ 2) bG (fun x y => by simp only [D.refill_eq]) hEm
      (T := b * ϱ ^ 2) (T' := b * M ^ 2) (by positivity)
      (fun x hx => by
        refine (Finset.sum_le_card_nsmul _ _ (ϱ ^ 2) fun i _ => ?_).trans (le_of_eq ?_)
        · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsmall x hx.1 k hx.2 i) 2
        · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      (fun x => by
        refine (Finset.sum_le_card_nsmul _ _ (M ^ 2) fun i _ => hsq x _).trans ?_
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith [mul_nonneg hb0.le (sq_nonneg ϱ)])
    have h5 : ∀ x, D.toCV.condVar P x k ∅ ≤ ϱ ^ 2 + M ^ 2 * foldProb P Eᶜ k x := by
      intro x
      have h6 : D.toCV.condVar P x k ∅ ≤ ∫ ζ, D.f x k ζ ^ 2 ∂P := by
        unfold CVArray.condVar CVArray.risk
        refine (integral_sq_sub_mean_le P (D.toCV.bm_phi hφ x k ∅) 0).trans (le_of_eq ?_)
        simp only [toCV_phi, sub_zero]
      refine h6.trans ?_
      have h7 : (b : ℝ) * ∫ ζ, D.f x k ζ ^ 2 ∂P ≤ b * (ϱ ^ 2 + M ^ 2 * foldProb P Eᶜ k x) :=
        (h4 x).trans (le_of_eq (by ring))
      exact le_of_mul_le_mul_left h7 hb0
    have b1 := bm_foldProb P hEm.compl k
    refine (integral_mono (D.toCV.bm_condVar P hφ k ∅).integrable
      ((BM.const (ϱ ^ 2)).add (b1.const_mul (M ^ 2))).integrable h5).trans ?_
    rw [integral_add (BM.const _).integrable (b1.const_mul _).integrable, integral_const_mul,
      integral_foldProb P hEm.compl k]
    simp only [integral_const, probReal_univ, one_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hPE (sq_nonneg _))
  refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => h3 k).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end Fitted

end Freeze
