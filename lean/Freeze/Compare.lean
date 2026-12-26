import Freeze.FittedTail
import Freeze.Perturb
/-! # Comparing a learner with a reference learner

`A` is a reference learner that satisfies the deletion-table interface. `F` is the learner in use. If, on an event of
high probability, the held-out losses of the two differ by at most `ϱ` and the table `D` used for `F` differs from the
deletion table of `A` by at most `ϱ ℓ / √n` in each entry, then the interval for `F` built with `D` has the nominal
coverage up to `C (ℓ⁴ / √n + ℓ² ϱ + ε₁)`. Nothing is assumed about how `F` reacts to deletions. -/

open MeasureTheory ProbabilityTheory Finset CVNet

namespace Freeze
universe u

/-- Two sets of scores that differ by at most `ϱ` have sample variances that differ by at most `16 M ϱ`. -/
theorem abs_sampleVar_sub_le {b : ℕ} (hb : 2 ≤ b) {u v : Fin b → ℝ} {M ϱ : ℝ} (hM : 0 ≤ M) (hϱ : 0 ≤ ϱ)
    (hu : ∀ i, |u i| ≤ M) (hv : ∀ i, |v i| ≤ M) (h : ∀ i, |u i - v i| ≤ ϱ) :
    |(∑ i, (u i - (∑ w, u w) / b) ^ 2) / ((b : ℝ) - 1) - (∑ i, (v i - (∑ w, v w) / b) ^ 2) / ((b : ℝ) - 1)|
      ≤ 16 * M * ϱ := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have avg : ∀ (w : Fin b → ℝ) (m : ℝ), (∀ i, |w i| ≤ m) → |(∑ i, w i) / b| ≤ m := by
    intro w m hw
    rw [abs_div, abs_of_pos hb0, div_le_iff₀ hb0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ m fun i _ => hw i).trans (le_of_eq ?_))
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have a1 := avg u M hu
  have a2 := avg v M hv
  have a3 : |(∑ i, u i) / b - (∑ i, v i) / b| ≤ ϱ := by
    have := avg (fun i => u i - v i) ϱ h
    rwa [Finset.sum_sub_distrib, sub_div] at this
  set p := (∑ w, u w) / b
  set q := (∑ w, v w) / b
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hb1, div_le_iff₀ hb1]
  have h1 : ∀ i, |(u i - p) ^ 2 - (v i - q) ^ 2| ≤ 8 * M * ϱ := by
    intro i
    have e : (u i - p) ^ 2 - (v i - q) ^ 2 = ((u i - v i) - (p - q)) * ((u i + v i) - (p + q)) := by ring
    rw [e, abs_mul]
    have b1 : |(u i - v i) - (p - q)| ≤ 2 * ϱ := (abs_sub _ _).trans (by linarith [h i])
    have b2 : |(u i + v i) - (p + q)| ≤ 4 * M :=
      (abs_sub _ _).trans (by linarith [abs_add_le (u i) (v i), abs_add_le p q, hu i, hv i])
    calc _ ≤ 2 * ϱ * (4 * M) := mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h1 i).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_nonneg hM hϱ]

namespace Fitted
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- Average of the within-fold sample variances of the held-out losses. -/
noncomputable def Dhat (F : Fitted Z K b) (x : Pt K b → Z) : ℝ :=
  (∑ k : Fin K, (∑ i : Fin b, (F.f x k (x (k, i)) - (∑ u : Fin b, F.f x k (x (k, u))) / b) ^ 2) / ((b : ℝ) - 1)) / K

/-- Difference to a reference learner. -/
def gap (F : Fitted Z K b) (A : CVArray Z K b) : Fitted Z K b where
  f x k ζ := F.f x k ζ - A.φ x k ∅ ζ
  reads k x x' h := by
    funext ζ
    rw [F.reads k x x' h, A.reads k ∅ ∅ x x' (fun _ _ => Iff.rfl) fun p hp _ => h p hp]
  meas k := (F.meas k).sub (A.meas k ∅)

theorem stat_gap (F : Fitted Z K b) (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ}
    (hF : ∀ x k ζ, |F.f x k ζ| ≤ M) (hA : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (x : Pt K b → Z) :
    (F.gap A).stat P x = F.stat P x - √((K : ℝ) * b) * (A.Rhat x - A.Rbar P x) := by
  have h1 : ∀ k : Fin K, ∫ ζ, (F.gap A).f x k ζ ∂P = ∫ ζ, F.f x k ζ ∂P - A.risk P x k ∅ := by
    intro k
    have bF : BM (F.f x k) := ⟨(F.meas k).comp (measurable_const.prodMk measurable_id), M, hF x k⟩
    exact integral_sub bF.integrable (A.bm_phi hA x k ∅).integrable
  have h2 : ∑ p : Pt K b, (F.gap A).f x p.1 (x p) = ∑ p : Pt K b, F.f x p.1 (x p) - ∑ p : Pt K b, A.loss x p ∅ := by
    rw [← Finset.sum_sub_distrib]; rfl
  unfold stat CVArray.Rhat CVArray.Rbar
  rw [h2]
  simp only [h1]
  rw [Finset.sum_sub_distrib]
  ring

theorem bm_stat (F : Fitted Z K b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ}
    (hF : ∀ x k ζ, |F.f x k ζ| ≤ M) : BM fun x => F.stat P x := by
  have bF : ∀ k, BM fun q : (Pt K b → Z) × Z => F.f q.1 k q.2 := fun k => ⟨F.meas k, M, fun q => hF q.1 k q.2⟩
  have b1 : BM fun x => ∑ p : Pt K b, F.f x p.1 (x p) :=
    BM.sum _ fun p _ => (bF p.1).comp (measurable_id.prodMk (measurable_pi_apply p))
  have b2 : BM fun x => ∑ k : Fin K, ∫ ζ, F.f x k ζ ∂P := BM.sum _ fun k _ => BM.integral_right (bF k) P
  have b3 := ((b1.const_mul (((K : ℝ) * b)⁻¹)).sub (b2.const_mul ((K : ℝ)⁻¹))).const_mul (√((K : ℝ) * b))
  have e : (fun x => F.stat P x) = fun x => √((K : ℝ) * b) * (((K : ℝ) * b)⁻¹ * ∑ p : Pt K b, F.f x p.1 (x p)
      - (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ζ, F.f x k ζ ∂P) := by
    funext x; unfold stat; rw [div_eq_inv_mul, div_eq_inv_mul]
  rw [e]; exact b3

end Fitted

end Freeze
