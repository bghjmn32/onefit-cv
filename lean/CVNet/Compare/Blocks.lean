import CVNet.Checkpoints
/-! # The space of several copies of the parameters -/

open MeasureTheory Finset

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace CVNet

/-- `J` copies of `V` and one scalar, as a Euclidean direct sum. -/
abbrev Blk (J : ℕ) (V : Type*) := WithLp 2 (PiLp 2 (fun _ : Fin J => V) × ℝ)

namespace Blk
variable {J : ℕ} {V W : Type*}

/-- Builds an element from its blocks and its scalar. -/
def mk (f : Fin J → V) (c : ℝ) : Blk J V := WithLp.toLp 2 (WithLp.toLp 2 f, c)

@[simp] theorem mk_fst (f : Fin J → V) (c : ℝ) (j : Fin J) : (mk f c).fst j = f j := rfl
@[simp] theorem mk_snd (f : Fin J → V) (c : ℝ) : (mk f c).snd = c := rfl

theorem ext' {a b : Blk J V} (h : ∀ j, a.fst j = b.fst j) (h' : a.snd = b.snd) : a = b := by
  have h1 : a.fst = b.fst := PiLp.ext h
  exact WithLp.ofLp_injective 2 (Prod.ext h1 h')

section
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem inner_eq (a b : Blk J V) : inner ℝ a b = (∑ j, inner ℝ (a.fst j) (b.fst j)) + a.snd * b.snd := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply]
  congr 1
  exact mul_comm _ _

theorem norm_sq (a : Blk J V) : ‖a‖ ^ 2 = (∑ j, ‖a.fst j‖ ^ 2) + a.snd ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

theorem norm_fst_le (a : Blk J V) (j : Fin J) : ‖a.fst j‖ ≤ ‖a‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [norm_sq]
  have h1 := single_le_sum (f := fun j => ‖a.fst j‖ ^ 2) (fun _ _ => by positivity) (mem_univ j)
  simp only at h1
  nlinarith [sq_nonneg a.snd]

theorem abs_snd_le (a : Blk J V) : |a.snd| ≤ ‖a‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq]
  have h1 : 0 ≤ ∑ j, ‖a.fst j‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  linarith

theorem norm_le_sum (a : Blk J V) : ‖a‖ ≤ (∑ j, ‖a.fst j‖) + |a.snd| := by
  have h0 : 0 ≤ ∑ j, ‖a.fst j‖ := sum_nonneg fun _ _ => norm_nonneg _
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_sq]
  have h1 : ∑ j, ‖a.fst j‖ ^ 2 ≤ (∑ j, ‖a.fst j‖) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  have h2 := sq_abs a.snd
  nlinarith [abs_nonneg a.snd, mul_nonneg h0 (abs_nonneg a.snd)]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- Applies one linear map to every block and leaves the scalar unchanged. -/
noncomputable def lift (J : ℕ) (L : V →L[ℝ] W) : Blk J V →L[ℝ] Blk J W :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => mk (fun j => L (a.fst j)) a.snd
      map_add' := fun a b => ext' (fun j => map_add L _ _) rfl
      map_smul' := fun c a => ext' (fun j => map_smul L _ _) rfl }

@[simp] theorem lift_fst (L : V →L[ℝ] W) (a : Blk J V) (j : Fin J) : (lift J L a).fst j = L (a.fst j) := rfl
@[simp] theorem lift_snd (L : V →L[ℝ] W) (a : Blk J V) : (lift J L a).snd = a.snd := rfl

theorem adjoint_lift (L : V →L[ℝ] W) :
    ContinuousLinearMap.adjoint (lift J L) = lift J (ContinuousLinearMap.adjoint L) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  simp only [inner_eq, lift_fst, lift_snd, ContinuousLinearMap.adjoint_inner_left]

/-- Takes the `j`-th block and multiplies it by a constant. -/
noncomputable def proj (c : ℝ) (j : Fin J) : Blk J V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => c • a.fst j
      map_add' := fun a b => smul_add c _ _
      map_smul' := fun d a => smul_comm c d _ }
@[simp] theorem proj_apply (c : ℝ) (j : Fin J) (a : Blk J V) : proj c j a = c • a.fst j := rfl

/-- Takes the scalar. -/
noncomputable def clk (J : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Blk J V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := fun a => a.snd, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
@[simp] theorem clk_apply (a : Blk J V) : clk J V a = a.snd := rfl

/-- Puts a vector into every block with coefficients `c j`; the scalar is zero. -/
noncomputable def spread (c : Fin J → ℝ) : V →L[ℝ] Blk J V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => mk (fun j => c j • v) 0
      map_add' := fun v w => ext' (fun j => smul_add _ _ _) (by simp [mk])
      map_smul' := fun d v => ext' (fun j => smul_comm _ _ _) (by simp [mk]) }
@[simp] theorem spread_fst (c : Fin J → ℝ) (v : V) (j : Fin J) : (spread c v).fst j = c j • v := rfl
@[simp] theorem spread_snd (c : Fin J → ℝ) (v : V) : (spread c v).snd = 0 := rfl

theorem norm_proj_le (c : ℝ) (j : Fin J) : ‖(proj c j : Blk J V →L[ℝ] V)‖ ≤ |c| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun a => by
    rw [proj_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_fst_le a j) (abs_nonneg c)

theorem norm_clk_le : ‖clk J V‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    rw [clk_apply, one_mul, Real.norm_eq_abs]
    exact abs_snd_le a

theorem norm_spread_le (c : Fin J → ℝ) {A : ℝ} (hA : ∀ j, |c j| ≤ A) :
    ‖(spread c : V →L[ℝ] Blk J V)‖ ≤ J * A := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · refine ContinuousLinearMap.opNorm_le_bound _ (by simp) fun v => ?_
    refine (norm_le_sum _).trans ?_
    simp
  · have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA ⟨0, hJ⟩)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine (norm_le_sum _).trans ?_
    simp only [spread_fst, spread_snd, abs_zero, add_zero, norm_smul, Real.norm_eq_abs]
    calc ∑ j, |c j| * ‖v‖ ≤ ∑ _j : Fin J, A * ‖v‖ :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA j) (norm_nonneg v)
      _ = J * A * ‖v‖ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end
end Blk

end CVNet
