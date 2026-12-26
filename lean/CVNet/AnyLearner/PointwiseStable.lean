import CVNet.AnyLearner.Main
import CVNet.AnyLearner.OfPointwise
import CVNet.Unbounded.TruncationError
/-! # Learners whose deletion differences are of order `1 / n`

For such a learner the covariance between folds contributes only `O(1 / n)` to the true variance. The lower bound on the
true variance can therefore be replaced by a lower bound on `Dn`, the variance over a new point of the loss of the fitted
model, averaged over the folds and over the training data. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b)

/-- A bound for the held-out losses that is valid for every sample is a bound for the loss function of the model. -/
theorem abs_phi_sub_le (hb : 0 < b) {a : ℝ}
    (h1 : ∀ (x : Pt K b → Z) (p j : Pt K b), p.1 ≠ j.1 → |A.loss x p ∅ - A.loss x p {j}| ≤ a)
    (x : Pt K b → Z) (k : Fin K) (j : Pt K b) (hj : k ≠ j.1) (ζ : Z) : |A.φ x k ∅ ζ - A.φ x k {j} ζ| ≤ a := by
  set p : Pt K b := (k, ⟨0, hb⟩) with hp
  have h := h1 (Function.update x p ζ) p j hj
  have e : ∀ B, A.loss (Function.update x p ζ) p B = A.φ x k B ζ := fun B => by
    have e1 : A.φ (Function.update x p ζ) k B = A.φ x k B :=
      A.reads k B B _ _ (fun _ _ => Iff.rfl) fun q hq _ => Function.update_of_ne (fun e => hq (by rw [e])) _ _
    unfold CVArray.loss
    rw [Function.update_self]
    exact congrFun e1 ζ
  rwa [e, e] at h

variable (P : Measure Z) [IsProbabilityMeasure P]

/-- The covariance part of the true variance is small when the deletion differences are uniformly small. -/
theorem abs_Cn_le (hb : 0 < b) (hn : 0 < (K : ℝ) * b) {A₀ a : ℝ} (ha : 0 ≤ a) (hbd : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀)
    (h1 : ∀ (x : Pt K b → Z) (p j : Pt K b), p.1 ≠ j.1 → |A.loss x p ∅ - A.loss x p {j}| ≤ a) :
    |A.Cn P| ≤ (2 * a) ^ 2 * ((K : ℝ) * b) := by
  have hJ : ∀ (x : Pt K b → Z) (p q : Pt K b), |A.Delta P x p q| ≤ 2 * a := by
    intro x p q
    unfold CVArray.Delta
    by_cases h : p.1 = q.1
    · rw [ite_eq_left h, abs_zero]; positivity
    · rw [ite_eq_right h]
      have h0 := integral_sub (μ := P) (A.bm_phi hbd x p.1 ∅).integrable (A.bm_phi hbd x p.1 {q}).integrable
      have e : A.dJ P x p q ∅ = (A.loss x p ∅ - A.loss x p {q}) - ∫ ζ, (A.φ x p.1 ∅ ζ - A.φ x p.1 {q} ζ) ∂P := by
        rw [h0]
        show (A.loss x p ∅ - A.risk P x p.1 ∅) - (A.loss x p {q} - A.risk P x p.1 {q}) = _
        unfold CVArray.risk; ring
      have h2 : |∫ ζ, (A.φ x p.1 ∅ ζ - A.φ x p.1 {q} ζ) ∂P| ≤ a := by
        have h3 := norm_integral_le_of_norm_le_const (μ := P) (C := a)
          (ae_of_all _ fun ζ => by rw [Real.norm_eq_abs]; exact A.abs_phi_sub_le hb h1 x p.1 q h ζ)
        simpa using h3
      have h4 := h1 x p q h
      rw [abs_le] at h2 h4 ⊢
      rw [e]
      constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]
  have h := norm_integral_le_of_norm_le_const (μ := sampleLaw K b P) (C := (2 * a) ^ 2 * ((K : ℝ) * b))
    (f := fun x => Qform (A.Delta P x))
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_Qform_le hn (by positivity) (hJ x))
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

end CVArray

/-- **Coverage for every learner whose deletion differences are of order `1 / n` and `1 / n²`.** The only
non-degeneracy condition is a lower bound on `Dn`, the variance over a new point of the loss of the fitted model,
averaged over the folds and over the training data. -/
theorem pointwise_stable_coverage (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ c : ℝ) (hc₀ : 0 < c₀) (hc : 1 ≤ c) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (A : CVArray Z K b), 2 ≤ b →
      (∀ x k B ζ, |A.φ x k B ζ| ≤ A₀) →
      (∀ (x : Pt K b → Z) (p j : Pt K b) (B : Finset (Pt K b)), p.1 ≠ j.1 → B.card ≤ 1 →
        |A.loss x p B - A.loss x p (insert j B)| ≤ c / ((K : ℝ) * b)) →
      (∀ (x : Pt K b → Z) (p q r : Pt K b), q.1 ≠ p.1 → r.1 ≠ p.1 → r ≠ q →
        |A.del2 x p q r| ≤ c / ((K : ℝ) * b) ^ 2) →
      c₀ ≤ A.Dn P → ∀ z α : ℝ, IsTwoSided z α →
        |(sampleLaw K b P).real {x | A.Rbar P x ∈ A.ci z x} - (1 - α)|
          ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 2 / √((K : ℝ) * b) := by
  obtain ⟨C, hC0, hC⟩ := any_learner_ci.{u} K hK A₀ (c₀ / 2) 0 (by positivity)
  refine ⟨C * c ^ 4 + 8 * c ^ 2 / c₀, by positivity, ?_⟩
  intro Z _ P _ b A hb hbd h1 h2 hD z α hz
  have hn4 := four_le_size hK hb
  have hlog := one_le_log_exp_mul_size hK hb
  have hb0 : 0 < b := by omega
  set n : ℝ := (K : ℝ) * b with hnd
  have hn : 0 < n := by linarith
  have hs := Real.sqrt_pos.mpr hn
  set lg := Real.log (Real.exp 1 * n) with hlg
  have hlg2 : 1 ≤ lg ^ 2 := one_le_pow₀ hlog
  have h8 : 0 ≤ 8 * c ^ 2 / c₀ := by positivity
  rcases le_total (8 * c ^ 2 / c₀) n with hbig | hsmall
  · -- large samples: the covariance part cannot cancel `Dn`
    have h3 := A.abs_Cn_le P hb0 hn (a := c / n) (by positivity) hbd
      (fun x p j hpj => by simpa using h1 x p j ∅ hpj (by simp))
    have h4 : (2 * (c / n)) ^ 2 * n = 4 * c ^ 2 / n := by field_simp; ring
    have h5 : 4 * c ^ 2 / n ≤ c₀ / 2 := by
      rw [div_le_iff₀ hc₀] at hbig
      rw [div_le_iff₀ hn]; linarith
    have hs2 : c₀ / 2 ≤ A.s2 P := by
      rw [(s2_decomp hK hb0 P A hbd).1]
      rw [← hnd, h4] at h3
      linarith [(abs_le.mp h3).1]
    have h6 := hC Z P b A _ hb (CVArray.DeletionTables.ofPointwise hK hb hc hbd h1 h2 hs2) z α hz
    have e : √lg ^ 4 = lg ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by linarith)]
    rw [← hnd, ← hlg, mul_pow, e] at h6
    refine h6.trans (div_le_div_of_nonneg_right ?_ hs.le)
    have h7 : 0 ≤ 8 * c ^ 2 / c₀ * lg ^ 2 := by positivity
    linarith
  · -- small samples: the bound exceeds one
    have p1 : 0 ≤ 1 - α ∧ 1 - α ≤ 1 := by rw [← hz.2]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
    have p2 : 0 ≤ (sampleLaw K b P).real {x | A.Rbar P x ∈ A.ci z x} := measureReal_nonneg
    have p3 : (sampleLaw K b P).real {x | A.Rbar P x ∈ A.ci z x} ≤ 1 := measureReal_le_one
    have h3 : |(sampleLaw K b P).real {x | A.Rbar P x ∈ A.ci z x} - (1 - α)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [p1.1, p1.2]
    refine h3.trans ?_
    rw [le_div_iff₀ hs, one_mul]
    have h4 : √n ≤ n := by rw [Real.sqrt_le_left hn.le]; nlinarith
    have h5 : 0 ≤ C * c ^ 4 * lg ^ 2 := by positivity
    have h6 : 8 * c ^ 2 / c₀ ≤ 8 * c ^ 2 / c₀ * lg ^ 2 := le_mul_of_one_le_right h8 hlg2
    linarith

end CVNet
