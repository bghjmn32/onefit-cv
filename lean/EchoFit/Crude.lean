import EchoFit.DiceInt
import EchoFit.Keep
/-! # Bounds that hold for every data set

On a data set with unusually large deletion tables, only the bound on the losses is available. The number `Ĉ` is then at most
of order `1 + b / h`. Such data sets are rare, so this is enough for bounds in mean over all data. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit
universe u
variable [Tuning]

section Reading
variable {b h : ℕ}

/-- The reciprocal of the scale factor, for weights that may be zero. -/
theorem inv_cap_le_of_nonneg {w : Fin b → ℝ} (hw : ∀ r, 0 ≤ w r) :
    1 / cap h w ≤ (∑ r, w r) / h + (⨆ r, w r) / theta := by
  have h1 : 0 ≤ (∑ r, w r) / (h : ℝ) := div_nonneg (Finset.sum_nonneg fun r _ => hw r) (Nat.cast_nonneg _)
  have h2 := iSup_nonneg' hw
  unfold cap
  rcases min_cases ((h : ℝ) / ∑ r, w r) (theta / ⨆ r, w r) with ⟨h4, _⟩ | ⟨h4, _⟩
  · rw [h4, one_div_div]; exact le_add_of_nonneg_right (div_nonneg h2 theta_pos.le)
  · rw [h4, one_div_div]; exact le_add_of_nonneg_left h1

omit [Tuning] in
/-- The average of a bounded function over a set of points. -/
theorem abs_average_le {F : Fin b → ℝ} {M : ℝ} (hM : 0 ≤ M) (hF : ∀ j, |F j| ≤ M) (G : Finset (Fin b)) :
    |(∑ j ∈ G, F j) / (G.card : ℝ)| ≤ M := by
  rcases G.eq_empty_or_nonempty with h2 | h2
  · subst h2; simpa using hM
  · have h3 : (0 : ℝ) < G.card := by exact_mod_cast Finset.card_pos.mpr h2
    rw [abs_div, abs_of_pos h3, div_le_iff₀ h3]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hF j).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The reading for bounded losses, without any condition on the deletion tables. -/
theorem abs_reading_crude {K : ℕ} (hK : 1 ≤ K) (hb : 2 ≤ b) (hh : 0 < h) {A₀ M τ ω : ℝ}
    {φ χ : Finset (Fin b) → Fin b → ℝ} (hφ : ∀ B i, |φ B i| ≤ A₀) (hχ : ∀ B i, |χ B i| ≤ A₀)
    (hω : ω = 1 ∨ ω = -1) (hτ : 0 ≤ τ) (hM : 4 * A₀ + τ ≤ M) (G H : Finset (Fin b)) :
    |reading K h φ χ τ ω G H| ≤ 32 * ((K : ℝ) - 1) * A₀ * (M / theta) * (1 + b / h) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hK' : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hA : 0 ≤ A₀ := (abs_nonneg _).trans (hφ ∅ ⟨0, by omega⟩)
  have hM0 : 0 ≤ M := by linarith
  have hbh : 0 ≤ (b : ℝ) / h := by positivity
  have hN : M ≤ M / theta := (le_div_iff₀ theta_pos).mpr (mul_le_of_le_one_right hM0 theta_lt_one.le)
  have hN0 : 0 ≤ M / theta := hM0.trans hN
  have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  have hφ2 : ∀ s, |φ ∅ s - φ G s| ≤ 2 * A₀ := fun s => (abs_sub _ _).trans (by linarith [hφ ∅ s, hφ G s])
  have hχ2 : ∀ s, |χ ∅ s - χ H s| ≤ 2 * A₀ := fun s => (abs_sub _ _).trans (by linarith [hχ ∅ s, hχ H s])
  have hu : ∀ r, |resp φ G r| ≤ 4 * A₀ := fun r => by
    have h1 := abs_average_le (by linarith : 0 ≤ 2 * A₀) hφ2 univ
    rw [Finset.card_univ, Fintype.card_fin] at h1
    unfold resp
    exact (abs_sub _ _).trans (by linarith [hφ2 r])
  set w := wgt τ ω (resp φ G) with hw
  have hw0 : ∀ r, 0 ≤ w r := fun r => wgt_nonneg hω r
  have hwM : ∀ r, w r ≤ M := fun r => by
    have h1 := wgt_le (u := resp φ G) hω hτ r
    rw [hw]; linarith [hu r]
  have hcap : 1 / cap h w ≤ 2 * (M / theta) * (1 + b / h) := by
    have h1 : (∑ r, w r) / (h : ℝ) ≤ M * (b / h) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ((Finset.sum_le_sum fun r _ => hwM r).trans (le_of_eq ?_)) hh'.le
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have h2 : (⨆ r, w r) / theta ≤ M / theta := div_le_div_of_nonneg_right (ciSup_le hwM) theta_pos.le
    refine (inv_cap_le_of_nonneg hw0).trans ?_
    have h3 : 0 ≤ M / theta * (b / h) := mul_nonneg hN0 hbh
    have h4 : M * (b / h) ≤ M / theta * (b / h) := mul_le_mul_of_nonneg_right hN hbh
    linarith
  generalize M / theta = N at hN hN0 hcap ⊢
  have hr : 0 ≤ 32 * ((K : ℝ) - 1) * A₀ * N * (1 + b / h) := by positivity
  unfold reading
  by_cases hG : G = ∅ ∨ G = univ
  · simp only [hG, ite_true, abs_zero]; exact hr
  · simp only [hG, ite_false]
    have h4 : |(b : ℝ) / ((b : ℝ) - 1)| ≤ 2 := by
      rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_iff₀ (by linarith)]; linarith
    have h5 : |(∑ j ∈ G, (χ ∅ j - χ H j)) / (G.card : ℝ) - (∑ j ∈ Gᶜ, (χ ∅ j - χ H j)) / (Gᶜ.card : ℝ)| ≤ 4 * A₀ :=
      (abs_sub _ _).trans (by linarith [abs_average_le (by linarith) hχ2 G, abs_average_le (by linarith) hχ2 Gᶜ])
    have h6 : |2 * ((K : ℝ) - 1) / cap h w| ≤ 2 * ((K : ℝ) - 1) * (2 * N * (1 + b / h)) := by
      rw [abs_of_nonneg (div_nonneg (by linarith) (cap_nonneg hw0)), div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hcap (by linarith)
    rw [abs_mul, abs_mul, abs_sign_mul hω]
    have h7 := mul_le_mul (mul_le_mul h6 h4 (abs_nonneg _) (by positivity)) h5 (abs_nonneg _) (by positivity)
    exact h7.trans (le_of_eq (by ring))

end Reading

section Learner
variable {Z : Type u} [MeasurableSpace Z] {K b h : ℕ}

/-- **`Ĉ` for every data set and every outcome of the random numbers.** -/
theorem abs_Chat_crude (A : CVNet.CVArray Z K b) (hK : 2 ≤ K) (hb : 2 ≤ b) (hh : 0 < h) {A₀ r₀ : ℝ}
    (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀) (hr : (h : ℝ) / b ≤ r₀) (k q : Fin K) (x : CVNet.Pt K b → Z) (s : Dice b) :
    |Chat A h k q x s| ≤ 32 * ((K : ℝ) - 1) * A₀ * ((4 * A₀ + lam * √(r₀ * (2 * A₀ ^ 2))) / theta) * (1 + b / h) := by
  have hd : A.Dhat x ≤ 2 * A₀ ^ 2 := by
    rw [A.Dhat_eq_withinForm]
    exact (le_abs_self _).trans (CVNet.abs_withinForm_le hK hb _ fun p => hM x p.1 ∅ (x p))
  have h1 : tau A h x ≤ lam * √(r₀ * (2 * A₀ ^ 2)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    ((mul_le_mul_of_nonneg_left hd (by positivity)).trans (mul_le_mul_of_nonneg_right hr (by positivity)))) lam_pos.le
  have h2 : 0 ≤ tau A h x := mul_nonneg lam_pos.le (Real.sqrt_nonneg _)
  have e1 : ∀ B i, |cross A x k q B i| ≤ A₀ := fun B i => hM x k _ (x (k, i))
  have e2 : ∀ B i, |cross A x q k B i| ≤ A₀ := fun B i => hM x q _ (x (q, i))
  have h3 : 4 * A₀ + tau A h x ≤ 4 * A₀ + lam * √(r₀ * (2 * A₀ ^ 2)) := by linarith
  exact abs_reading_crude (by omega : 1 ≤ K) hb hh e1 e2 (sgn_cases s.2.1) h2 h3 _ _

omit [Tuning] in
/-- The missing term for bounded losses. -/
theorem abs_Cn_le_sq (hK : 2 ≤ K) (hb : 1 ≤ b) (A : CVNet.CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ}
    (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) : |A.Cn P| ≤ K * M ^ 2 := by
  obtain ⟨h1, h2⟩ := CVNet.s2_decomp hK hb P A hM
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h3 : 0 ≤ A.s2 P := mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  have h4 : A.Dn P ≤ M ^ 2 := by
    unfold CVNet.CVArray.Dn
    rw [div_le_iff₀ (by linarith)]
    have h5 : ∀ k : Fin K, ∫ x, A.condVar P x k ∅ ∂CVNet.sampleLaw K b P ≤ M ^ 2 := fun k =>
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => (A.condVar_le P hM x k ∅).1)
        (integrable_const (M ^ 2)) (Filter.Eventually.of_forall fun x => (A.condVar_le P hM x k ∅).2)).trans (by simp)
    refine (Finset.sum_le_sum fun k _ => h5 k).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have h5 : 0 ≤ A.Dn P := by
    by_contra h6
    nlinarith [not_le.mp h6]
  have h6 : (K : ℝ) * A.Dn P ≤ K * M ^ 2 := mul_le_mul_of_nonneg_left h4 (by linarith)
  have h7 : M ^ 2 ≤ K * M ^ 2 := le_mul_of_one_le_left (sq_nonneg M) (by linarith)
  rw [abs_le]
  constructor <;> linarith

/-- Contribution of the pair `{k, q}` to the missing term, times the number `K (K - 1) / 2` of pairs. -/
noncomputable def pairTarget (A : CVNet.CVArray Z K b) (P : Measure Z) (k q : Fin K) : ℝ :=
  ((K : ℝ) - 1) / b * foldCov A P k q

omit [Tuning] in
/-- The contribution of a pair is the missing term of the procedure that keeps only these two folds. -/
theorem pairTarget_eq (hK : 2 ≤ K) (hb : 0 < b) (A : CVNet.CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) {k q : Fin K} (hkq : k ≠ q) :
    pairTarget A P k q = (K : ℝ) * ((K : ℝ) - 1) / 2 * (keep A k q).Cn P := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [keep_Cn P hM0 hM hkq]; unfold pairTarget; field_simp

omit [Tuning] in
theorem abs_pairTarget_le (hK : 2 ≤ K) (hb : 1 ≤ b) (A : CVNet.CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) {k q : Fin K} (hkq : k ≠ q) :
    |pairTarget A P k q| ≤ (K : ℝ) * ((K : ℝ) - 1) / 2 * (K * M ^ 2) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : 0 ≤ (K : ℝ) * ((K : ℝ) - 1) / 2 := by
    have : 0 ≤ (K : ℝ) - 1 := by linarith
    positivity
  rw [pairTarget_eq hK hb A P hM0 hM hkq, abs_mul, abs_of_nonneg h1]
  refine mul_le_mul_of_nonneg_left (abs_Cn_le_sq hK hb _ P fun x m B ζ => ?_) h1
  show |if m = k ∨ m = q then A.φ x m B ζ else 0| ≤ M
  split_ifs
  · exact hM x m B ζ
  · simpa using hM0

end Learner

end EchoFit
