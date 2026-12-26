import Freeze.Contractive
/-! # Fixed batch and step size: `C_n = O(1 / n)`, with every definition written out

No definition of this library appears in the statement of `constant_step`. The sample is indexed by pairs
(fold, position in the fold), `n = K b`. -/

open MeasureTheory ProbabilityTheory Finset CVNet

namespace Freeze
universe u v

/-- **Contractive training at a fixed batch and step size, written out.** For every number of steps `T`, every batch
size and every sample size, `|C_n| ≤ (4 K / n) (Λ η G₀ / (1 - ϱ))²`, and the same bound holds for `Q(d)` and for
`Q(P_b d)` for every sample.

* `batch`, `θ₀`: batches and starting values are fixed before the data are seen; fold `k` is trained on points
  outside fold `k` only (`houtside`).
* `step k t S x θ`: the parameters after step `t` of fold `k` from `θ`, when the gradient terms of the examples in
  `S` are kept. Masking the examples of `M` means running with `batch k t \ M`; the number of steps and the
  denominators stay the same. A step reads the kept examples only (`hreads`).
* `hinit`, `hmaps`, `hcontr`: the set `Θ₀` contains the starting values, and every step, also with one example
  masked, maps `Θ₀` into itself and contracts distances by the factor `ϱ < 1`, for all data.
* `hmask`: masking one example of a batch moves that step by at most `η G₀ / |batch|` on `Θ₀`.
* `hψb`, `hψl`: on `Θ₀` the score is bounded by `A₀` and Lipschitz in the parameters with constant `Λ`.
* `θ x k M t`: parameters of fold `k` after `t` steps with the examples of `M` masked.
* `J x p`: score at the held-out point `p` minus the risk of the same model at a new point.
* `d`, `dc`: changes of the held-out scores when one training point is masked, and the same table centred inside
  the folds (`P_b`). -/
theorem constant_step (K b : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) {Z : Type u} {Θ : Type v} [MeasurableSpace Z]
    [MeasurableSpace Θ] [PseudoMetricSpace Θ] (P : Measure Z) [IsProbabilityMeasure P]
    (T : ℕ) (θ₀ : Fin K → Θ) (batch : Fin K → ℕ → Finset (Fin K × Fin b))
    (houtside : ∀ k t, ∀ p ∈ batch k t, p.1 ≠ k)
    (step : Fin K → ℕ → Finset (Fin K × Fin b) → (Fin K × Fin b → Z) → Θ → Θ)
    (hreads : ∀ k t S x x', (∀ p ∈ S, x p = x' p) → step k t S x = step k t S x')
    (hmeas : ∀ k t S, Measurable fun q : (Fin K × Fin b → Z) × Θ => step k t S q.1 q.2)
    (ψ : Θ → Z → ℝ) (hψm : Measurable fun q : Θ × Z => ψ q.1 q.2)
    (Θ₀ : Set Θ) (ϱ η G₀ Λ A₀ : ℝ) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ < 1) (hη : 0 ≤ η) (hG : 0 ≤ G₀) (hΛ : 0 ≤ Λ) (hA : 0 ≤ A₀)
    (hinit : ∀ k, θ₀ k ∈ Θ₀)
    (hmaps : ∀ k, ∀ t < T, ∀ x M, M.card ≤ 1 → ∀ θ ∈ Θ₀, step k t (batch k t \ M) x θ ∈ Θ₀)
    (hcontr : ∀ k, ∀ t < T, ∀ x M, M.card ≤ 1 → ∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₀,
      dist (step k t (batch k t \ M) x θ) (step k t (batch k t \ M) x θ') ≤ ϱ * dist θ θ')
    (hmask : ∀ k, ∀ t < T, ∀ x, ∀ j ∈ batch k t, ∀ θ ∈ Θ₀,
      dist (step k t (batch k t) x θ) (step k t (batch k t \ {j}) x θ) ≤ η * G₀ / (batch k t).card)
    (hψb : ∀ θ ∈ Θ₀, ∀ ζ, |ψ θ ζ| ≤ A₀)
    (hψl : ∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₀, ∀ ζ, |ψ θ ζ - ψ θ' ζ| ≤ Λ * dist θ θ')
    -- the trained parameters
    (θ : (Fin K × Fin b → Z) → Fin K → Finset (Fin K × Fin b) → ℕ → Θ)
    (hθ0 : ∀ x k M, θ x k M 0 = θ₀ k)
    (hθ1 : ∀ x k M t, θ x k M (t + 1) = step k t (batch k t \ M) x (θ x k M t))
    -- centred held-out scores, deletion table, centred deletion table
    (J : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ)
    (hJ : ∀ x p, J x p = ψ (θ x p.1 ∅ T) (x p) - ∫ ζ, ψ (θ x p.1 ∅ T) ζ ∂P)
    (d dc : (Fin K × Fin b → Z) → Fin K × Fin b → Fin K × Fin b → ℝ)
    (hd : ∀ x p q, d x p q = if p.1 = q.1 then 0 else ψ (θ x p.1 ∅ T) (x p) - ψ (θ x p.1 {q} T) (x p))
    (hdc : ∀ x p q, dc x p q
      = d x p q - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), d x (p.1, u) q) / ((b : ℝ) - 1)) :
    |(∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else
        ∫ x, J x p * J x q ∂(Measure.pi fun _ : Fin K × Fin b => P)) / ((K : ℝ) * b)|
        ≤ 4 * K / ((K : ℝ) * b) * (Λ * η * G₀ / (1 - ϱ)) ^ 2
    ∧ ∀ x : Fin K × Fin b → Z,
        |(∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else d x p q * d x q p) / ((K : ℝ) * b)|
          ≤ 4 * K / ((K : ℝ) * b) * (Λ * η * G₀ / (1 - ϱ)) ^ 2
        ∧ |(∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else dc x p q * dc x q p) / ((K : ℝ) * b)|
          ≤ 4 * K / ((K : ℝ) * b) * (Λ * η * G₀ / (1 - ϱ)) ^ 2 := by
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  let R : StepRule Z Θ K b := ⟨θ₀, batch, houtside, step, hreads, hmeas, ψ, hψm⟩
  have H : Contractive R T Θ₀ ϱ (η * G₀) Λ A₀ :=
    ⟨hϱ0, hϱ1, mul_nonneg hη hG, hinit, hmaps, hcontr, hmask, hψb, hΛ, hψl⟩
  have eθ : ∀ x k M t, θ x k M t = R.path x k M t := by
    intro x k M t
    induction t with
    | zero => exact hθ0 x k M
    | succ t ih => rw [hθ1, ih]; rfl
  have hφ : ∀ x k (M : Finset (Pt K b)), M.card ≤ 1 → ∀ ζ, (R.toCV T).φ x k M ζ = ψ (θ x k M T) ζ := by
    intro x k M hM ζ
    rw [R.toCV_phi T x k hM, eθ]
  have hbd := H.abs_phi_le hA
  have eJ : ∀ x p, J x p = (R.toCV T).J P x p ∅ := by
    intro x p
    rw [hJ]
    unfold CVArray.J CVArray.loss CVArray.risk
    simp only [hφ x p.1 ∅ (by simp)]
  have ed : ∀ x, d x = (R.toCV T).delTable x := by
    intro x; funext p q
    rw [hd]
    unfold CVArray.delTable CVArray.loss
    rw [hφ x p.1 ∅ (by simp), hφ x p.1 {q} (by simp)]
  have edc : ∀ x, dc x = center ((R.toCV T).delTable x) := by
    intro x; funext p q
    rw [hdc, ed]; rfl
  have eC : (∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else
      ∫ x, J x p * J x q ∂(Measure.pi fun _ : Fin K × Fin b => P)) / ((K : ℝ) * b) = (R.toCV T).Cn P := by
    rw [(R.toCV T).Cn_eq P hbd]
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p.1 = q.1
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ← (R.toCV T).integral_J_mul_diff P hbd h]
      simp only [eJ]
      rfl
  have eb : 4 * K / ((K : ℝ) * b) * (Λ * η * G₀ / (1 - ϱ)) ^ 2 = 4 * K * (Λ * (η * G₀) / (1 - ϱ)) ^ 2 / ((K : ℝ) * b) := by
    rw [← mul_assoc Λ η G₀]; ring
  refine ⟨?_, fun x => ⟨?_, ?_⟩⟩
  · rw [eC, eb]; exact H.abs_Cn_le P hn hA
  · have h := H.abs_Qform_delTable_le hn x
    rw [ed x, eb]
    refine (show |Qform ((R.toCV T).delTable x)| ≤ _ from h).trans ?_
    refine div_le_div_of_nonneg_right ?_ hn.le
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    linarith
  · rw [edc x, eb]
    exact H.abs_Qform_center_le hn hb x

end Freeze
