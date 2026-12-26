import NoSignal.OlsLim

/-! Least squares solutions exist and can be chosen without the labels of the own fold. -/

namespace NoSignal
open Finset NetPrice

lemma exists_normal {ι : Type*} [Fintype ι] {p : ℕ} (S : Finset ι) (X : ι → Fin p → ℝ)
    (v : ι → ℝ) : ∃ θ : Fin p → ℝ, ∀ l, ∑ j ∈ S, (v j - dot (X j) θ) * X j l = 0 := by
  classical
  let A : (Fin p → ℝ) →ₗ[ℝ] EuclideanSpace ℝ S :=
    { toFun := fun θ => WithLp.toLp 2 fun j : S => dot (X j) θ
      map_add' := fun θ θ' => by
        ext j; simp [dot, mul_add, sum_add_distrib]
      map_smul' := fun c θ => by
        ext j; simp only [dot, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply, RingHom.id_apply]
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring }
  let w : EuclideanSpace ℝ S := WithLp.toLp 2 fun j : S => v j
  let U : Submodule ℝ (EuclideanSpace ℝ S) := LinearMap.range A
  obtain ⟨u, hu, hmin⟩ := U.exists_norm_eq_iInf_of_complete_subspace
    (Submodule.isComplete_of_finiteDimensional U) w
  obtain ⟨θ, rfl⟩ := hu
  have h := (U.norm_eq_iInf_iff_real_inner_eq_zero ⟨θ, rfl⟩).1 hmin
  refine ⟨θ, fun l => ?_⟩
  have h1 := h (A fun m => if m = l then 1 else 0) ⟨_, rfl⟩
  rw [PiLp.inner_apply] at h1
  rw [← sum_coe_sort S fun j => (v j - dot (X j) θ) * X j l, ← h1]
  refine sum_congr rfl fun j _ => ?_
  have e : dot (X j) (fun m => if m = l then (1:ℝ) else 0) = X j l := by simp [dot]
  show _ = inner ℝ (v j - dot (X j) θ) (dot (X j) fun m => if m = l then (1:ℝ) else 0)
  rw [e]
  simp [mul_comm]

/-- the hypotheses of `least_squares` can be met for every feature matrix -/
theorem exists_ols {K b p : ℕ} (X : Fin K × Fin b → Fin p → ℝ) :
    ∃ θ : Fin K × Fin b → (Fin K × Fin b → ℝ) → Fin p → ℝ, IsOls X θ ∧
      OwnBlind Prod.fst fun i v => dot (X i) (θ i v) := by
  classical
  choose θ hθ using fun (i : Fin K × Fin b) (v : Fin K × Fin b → ℝ) => exists_normal (off i) X v
  refine ⟨fun i v => θ i fun j => if j ∈ off i then v j else 0, ?_, ?_⟩
  · intro i v l
    refine Eq.trans (sum_congr rfl fun j hj => ?_) (hθ i (fun j => if j ∈ off i then v j else 0) l)
    show (v j - dot (X j) (θ i fun j => if j ∈ off i then v j else 0)) * X j l =
      ((if j ∈ off i then v j else 0) - dot (X j) (θ i fun j => if j ∈ off i then v j else 0)) * X j l
    rw [ite_eq_left hj]
  · intro i j hij v x
    have hj : j ∉ off i := by simp [off, hij]
    have e : (fun k => if k ∈ off i then Function.update v j x k else 0) =
        fun k => if k ∈ off i then v k else 0 := by
      funext k
      by_cases hk : k ∈ off i
      · have hne : k ≠ j := by rintro rfl; exact hj hk
        rw [ite_eq_left hk, ite_eq_left hk, Function.update_of_ne hne]
      · rw [ite_eq_right hk, ite_eq_right hk]
    show dot (X i) (θ i _) = dot (X i) (θ i _)
    rw [e]

end NoSignal
