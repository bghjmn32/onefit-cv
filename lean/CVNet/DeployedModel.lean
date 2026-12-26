import CVNet.Dom
/-! # The deployed model: the same training rule, run once on all `K b` points

`GDSpec.wrun w θ₀ x t` is the training recursion of `GDSpec.run`, started from `θ₀`, in which sample `s` enters the
gradient of step `t` with weight `w t s`.
* `foldWt k` are the weights fold `k` uses, and `run_eq_wrun` says that the library's fold run is `wrun (foldWt k)`;
* `allWt` is the average of the `K` fold weights; for full-batch training it is `1 / (K b)` on every point (`allWt_fullBatch`),
  so `wrun allWt` is full-batch gradient descent on the whole sample;
* `Inst.riskAll` is the risk, on a fresh point, of the model trained on all `K b` points: the quantity called `R(f_n)`.

`Inst.Balanced` asks that the folds share the initial value and the total batch weight of each step.
`RowHyp` asks that the readout of one sample has moments of every order, bounded by constants that do not depend on the sample size. For a
fixed population and a fixed readout map this follows from the standing assumptions (`rowHyp_fixed` in `CVNet.DeployedFixed`). -/

open MeasureTheory Finset

namespace CVNet
universe u

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- The gradient term of one sample at the parameter `θ`: `(read z)† (grad z (read z θ))`. -/
noncomputable def psi (z : Z) (θ : Θ) : Θ :=
  (ContinuousLinearMap.adjoint (S.read z)) (S.grad z (S.read z θ))

/-- One update of the state `u = (parameter, momentum)` with gradient `g`: `m ← mom·m + g`, `θ ← keep·θ - lr·m - ext·g`. -/
noncomputable def stp (t : ℕ) (u : Θ × Θ) (g : Θ) : Θ × Θ :=
  (S.keep t • u.1 - S.lr t • (S.mom t • u.2 + g) - S.ext t • g, S.mom t • u.2 + g)

/-- The training run from `θ₀` in which sample `s` enters the gradient of step `t` with weight `w t s`. -/
noncomputable def wrun (w : ℕ → Pt K b → ℝ) (θ₀ : Θ) (x : Pt K b → Z) : ℕ → Θ × Θ
  | 0 => (θ₀, 0)
  | t + 1 => S.stp t (wrun w θ₀ x t) (∑ s, w t s • S.psi (x s) (wrun w θ₀ x t).1)

/-- The weight of sample `s` in the step-`t` gradient of fold `k`: `wt k t s / ((K-1) b)` outside fold `k`, zero inside. -/
noncomputable def foldWt (k : Fin K) (t : ℕ) (s : Pt K b) : ℝ :=
  if s.1 ≠ k then (((K : ℝ) - 1) * b)⁻¹ * S.wt k t s else 0

/-- The weight of sample `s` in the step-`t` gradient of the deployed model: the average of its `K` fold weights. -/
noncomputable def allWt (t : ℕ) (s : Pt K b) : ℝ := (∑ k, S.foldWt k t s) / K

/-- The library's fold run is the weighted run with the fold weights. -/
theorem run_eq_wrun (x : Pt K b → Z) (k : Fin K) (t : ℕ) :
    S.run x k ∅ t = S.wrun (S.foldWt k) (S.init k) x t := by
  have hg : ∀ (t : ℕ) (θ : Θ), S.gsum x k ∅ t θ = ∑ s, S.foldWt k t s • S.psi (x s) θ := by
    intro t θ
    unfold gsum trainPts
    rw [Finset.smul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold foldWt psi
    by_cases h : s.1 = k
    · simp [h]
    · simp [h, smul_smul]
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run, wrun, stp, ih, hg]

/-- **For full-batch training the deployed model uses weight `1/n` on every one of the `n = K b` points.** -/
theorem allWt_fullBatch (hK : 2 ≤ K) (h : ∀ k t s, S.wt k t s = 1) (t : ℕ) (s : Pt K b) :
    S.allWt t s = ((K : ℝ) * b)⁻¹ := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have e : ∑ k, S.foldWt k t s = ((K : ℝ) - 1) * (((K : ℝ) - 1) * b)⁻¹ := by
    unfold foldWt
    simp only [h, mul_one]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have h1 : (univ.filter fun k : Fin K => s.1 ≠ k) = univ.erase s.1 := by
      ext k; simp [eq_comm]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega),
      Nat.cast_one]
  unfold allWt
  rw [e, mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
  field_simp

end GDSpec

/-- **Single-sample readout moments**: `E ‖read z‖^q ≤ Rp q` for every `q`, with the operator norm of the readout of one sample.
For a network whose first layer reads `x` this says that `‖x‖` has moments bounded independently of the sample size: the effective dimension of
the features stays bounded while the sample grows. It is not assumed on the hard pair of `PolyPrice.DeployedHeadline`. -/
structure RowHyp (S : GDSpec Z Θ E K b) (P : Measure Z) (Rp : ℕ → ℝ) : Prop where
  row_int : ∀ q : ℕ, Integrable (fun z => ‖S.read z‖ ^ q) P
  row_mom : ∀ q : ℕ, ∫ z, ‖S.read z‖ ^ q ∂P ≤ Rp q

end

namespace Inst
variable {κ : Const} (I : Inst.{u} κ)

/-- The first fold. -/
def k0 (_ : Inst.{u} κ) : Fin κ.K := ⟨0, by have := κ.two_le_K; omega⟩

/-- **The deployed parameter**: the same rule (initial value, step sizes, momentum, decay), `κ.T` steps, on all `K b` points. -/
noncomputable def parAll (x : I.Ω) : I.Θ := (I.S.wrun I.S.allWt (I.S.init I.k0) x κ.T).1

/-- The loss of the deployed model at the point `ζ`. -/
noncomputable def lossAll (x : I.Ω) (ζ : I.Z) : ℝ := I.S.score ζ (I.S.read ζ (I.parAll x))

/-- **The deployed risk** `R(f_n)`: the expected loss, on a fresh point, of the model trained on the whole sample. -/
noncomputable def riskAll (x : I.Ω) : ℝ := ∫ ζ, I.lossAll x ζ ∂I.P

/-- The folds share the initial value, and at every step the batch of each fold has the same total weight. -/
structure Balanced : Prop where
  init_eq : ∀ k, I.S.init k = I.S.init I.k0
  mass_eq : ∀ t < κ.T, ∀ k, ∑ s, I.S.foldWt k t s = ∑ s, I.S.foldWt I.k0 t s

/-- Full-batch training from one initial value is balanced. -/
theorem balanced_fullBatch (h0 : ∀ k k', I.S.init k = I.S.init k') (h1 : ∀ k t s, I.S.wt k t s = 1) : I.Balanced := by
  refine ⟨fun k => h0 _ _, fun t _ k => ?_⟩
  have e : ∀ k : Fin κ.K, ∑ s : Pt κ.K I.b, I.S.foldWt k t s = ((κ.K : ℝ) - 1) * I.b * (((κ.K : ℝ) - 1) * I.b)⁻¹ := by
    intro k
    unfold GDSpec.foldWt
    simp only [h1, mul_one]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have h2 : (univ.filter fun s : Pt κ.K I.b => s.1 ≠ k) = (univ.erase k) ×ˢ (univ : Finset (Fin I.b)) := by
      ext p; simp
    rw [h2, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub (by have := κ.two_le_K; omega), Nat.cast_one]
  rw [e, e]

end Inst
end CVNet
