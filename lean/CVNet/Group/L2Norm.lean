import Mathlib
/-! # `ℓ²` norms of finite families and duality for adjoints -/

open Finset

namespace CVNet
section l2N
variable {ι : Type*} [Fintype ι]

/-- `ℓ²` norm of a finite real family. -/
noncomputable def l2N (u : ι → ℝ) : ℝ := √(∑ i, u i ^ 2)

theorem l2N_nonneg (u : ι → ℝ) : 0 ≤ l2N u := Real.sqrt_nonneg _

theorem l2N_sq (u : ι → ℝ) : l2N u ^ 2 = ∑ i, u i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg (u i))

theorem l2N_eq_norm (u : ι → ℝ) : l2N u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ := by
  rw [EuclideanSpace.norm_eq, l2N]
  simp

theorem l2N_add_le (u v : ι → ℝ) : l2N (fun i => u i + v i) ≤ l2N u + l2N v := by
  rw [l2N_eq_norm, l2N_eq_norm, l2N_eq_norm]
  exact norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℝ ι) (WithLp.toLp 2 v)

theorem l2N_mono {u v : ι → ℝ} (h0 : ∀ i, 0 ≤ u i) (h : ∀ i, u i ≤ v i) : l2N u ≤ l2N v :=
  Real.sqrt_le_sqrt (sum_le_sum fun i _ => pow_le_pow_left₀ (h0 i) (h i) 2)

theorem l2N_mul_left {a : ℝ} (ha : 0 ≤ a) (u : ι → ℝ) : l2N (fun i => a * u i) = a * l2N u := by
  unfold l2N
  rw [show (∑ i, (a * u i) ^ 2) = a ^ 2 * ∑ i, u i ^ 2 by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem l2N_abs (u : ι → ℝ) : l2N (fun i => |u i|) = l2N u := by
  unfold l2N; simp only [sq_abs]

theorem l2N_const {a : ℝ} (ha : 0 ≤ a) : l2N (fun _ : ι => a) = √(Fintype.card ι) * a := by
  unfold l2N
  rw [sum_const, card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ha]

theorem l2N_le_of_sq_le {u : ι → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∑ i, u i ^ 2 ≤ b ^ 2) : l2N u ≤ b :=
  Real.sqrt_le_iff.2 ⟨hb, h⟩

theorem grp_sum_mul_le (u v : ι → ℝ) : ∑ i, u i * v i ≤ l2N u * l2N v :=
  Real.sum_mul_le_sqrt_mul_sqrt univ u v

theorem grp_abs_le (u : ι → ℝ) (i : ι) : |u i| ≤ l2N u := by
  rw [l2N, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i))

theorem grp_sum_abs_le (u : ι → ℝ) : ∑ i, |u i| ≤ √(Fintype.card ι) * l2N u := by
  have := grp_sum_mul_le (fun i => |u i|) (fun _ => (1 : ℝ))
  rw [l2N_abs, l2N_const zero_le_one] at this
  simpa [mul_comm] using this

theorem l2N_sum_le {m : Type*} (s : Finset m) (u : m → ι → ℝ) :
    l2N (fun i => ∑ k ∈ s, u k i) ≤ ∑ k ∈ s, l2N (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2N]
  | insert a s ha ih =>
    rw [sum_insert ha]
    refine le_trans ?_ (add_le_add le_rfl ih)
    refine le_trans (le_of_eq ?_) (l2N_add_le (u a) (fun i => ∑ k ∈ s, u k i))
    congr 1; funext i; rw [sum_insert ha]
end l2N

section Prod
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem l2N_prod (u : ι → κ → ℝ) :
    l2N (fun x : ι × κ => u x.1 x.2) = l2N (fun i => l2N (u i)) := by
  unfold l2N
  congr 1
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => (Real.sq_sqrt (sum_nonneg fun k _ => sq_nonneg _)).symm

theorem l2N_swap (u : ι → κ → ℝ) :
    l2N (fun x : ι × κ => u x.1 x.2) = l2N (fun k => l2N (fun i => u i k)) := by
  rw [← l2N_prod (fun k i => u i k)]
  unfold l2N
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]

theorem l2N_diag [DecidableEq ι] (u : ι → ℝ) :
    l2N (fun x : ι × ι => if x.2 = x.1 then u x.1 else 0) = l2N u := by
  rw [l2N_prod (fun i k => if k = i then u i else 0)]
  unfold l2N
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Real.sq_sqrt (sum_nonneg fun k _ => sq_nonneg _)]
  simp [ite_pow]

theorem l2N_snd {a : ℝ} (ha : 0 ≤ a) (u : κ → ℝ) :
    l2N (fun x : ι × κ => a * u x.2) = √(Fintype.card ι) * a * l2N u := by
  rw [l2N_prod (fun _ k => a * u k), l2N_const (l2N_nonneg _), l2N_mul_left ha]; ring

theorem l2N_fst {a : ℝ} (ha : 0 ≤ a) (u : ι → ℝ) :
    l2N (fun x : ι × κ => a * u x.1) = √(Fintype.card κ) * a * l2N u := by
  rw [l2N_swap (fun i _ => a * u i), l2N_const (l2N_nonneg _), l2N_mul_left ha]; ring
end Prod

section Adj
variable {α Θ E : Type*} [Fintype α]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem grp_adj (R : α → Θ →L[ℝ] E) {X : ℝ} (hX : 0 ≤ X)
    (op : ∀ ϑ, √(∑ s, ‖R s ϑ‖ ^ 2) ≤ X * ‖ϑ‖) (β : α → E) :
    ‖∑ s, (ContinuousLinearMap.adjoint (R s)) (β s)‖ ≤ X * l2N (fun s => ‖β s‖) := by
  obtain ⟨v, hv⟩ : ∃ v, v = ∑ s, (ContinuousLinearMap.adjoint (R s)) (β s) := ⟨_, rfl⟩
  rw [← hv]
  have h1 : ‖v‖ * ‖v‖ ≤ X * l2N (fun s => ‖β s‖) * ‖v‖ := by
    calc ‖v‖ * ‖v‖ = inner ℝ v v := (real_inner_self_eq_norm_mul_norm v).symm
      _ = ∑ s, inner ℝ ((ContinuousLinearMap.adjoint (R s)) (β s)) v := by
          conv_lhs => rw [hv, sum_inner, ← hv]
      _ = ∑ s, inner ℝ (β s) (R s v) :=
          sum_congr rfl fun s _ => ContinuousLinearMap.adjoint_inner_left (R s) v (β s)
      _ ≤ ∑ s, ‖β s‖ * ‖R s v‖ := sum_le_sum fun s _ => real_inner_le_norm _ _
      _ ≤ l2N (fun s => ‖β s‖) * l2N (fun s => ‖R s v‖) := grp_sum_mul_le _ _
      _ ≤ l2N (fun s => ‖β s‖) * (X * ‖v‖) :=
          mul_le_mul_of_nonneg_left (op v) (l2N_nonneg _)
      _ = X * l2N (fun s => ‖β s‖) * ‖v‖ := by ring
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg hX (l2N_nonneg _)
  · exact le_of_mul_le_mul_right h1 h0
end Adj
end CVNet
