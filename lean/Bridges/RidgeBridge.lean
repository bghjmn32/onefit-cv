module

public import Bridges.TraceBridge
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp

/-! # Deleting one point from a ridge regression: the exact formula -/

open Matrix Finset
@[expose] public section
noncomputable section
namespace Bridges
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Kept (j : ι) := {i : ι // i ≠ j}
def restrictVec (j : ι) (x : ι → ℝ) : Kept j → ℝ := fun i => x i.val
def principal (A : Mat ι) (j : ι) : Mat (Kept j) :=
  A.submatrix Subtype.val Subtype.val

def fit (A : Mat ι) (y : ι → ℝ) := A⁻¹ *ᵥ y
def refit (A : Mat ι) (y : ι → ℝ) (j : ι) :=
  fit (principal A j) (restrictVec j y)
def stepSize (A : Mat ι) (y : ι → ℝ) (j : ι) :=
  fit A y j / A⁻¹ j j
def update (A : Mat ι) (y : ι → ℝ) (j : ι) :=
  fit A y - stepSize A y j • (A⁻¹).col j

theorem fit_solves (A : Mat ι) (h : A.PosDef) (y : ι → ℝ) : A *ᵥ fit A y = y := by
  rw [fit, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp h.isUnit), one_mulVec]

theorem refit_unique (A : Mat ι) (h : A.PosDef) (y : ι → ℝ) (j : ι) (x : Kept j → ℝ) :
    principal A j *ᵥ x = restrictVec j y ↔ x = refit A y j := by
  have hp : (principal A j).PosDef := h.submatrix Subtype.val_injective
  exact ⟨fun hx => (mulVec_injective_iff_isUnit.mpr hp.isUnit) (hx.trans (fit_solves _ hp _).symm),
    fun hx => hx.symm ▸ fit_solves _ hp _⟩

theorem update_zero (A : Mat ι) (h : A.PosDef) (y : ι → ℝ) (j : ι) :
    update A y j j = 0 := by
  have hd : 0 < A⁻¹ j j := h.inv.diag_pos
  change fit A y j - fit A y j / A⁻¹ j j * A⁻¹ j j = 0
  rw [div_mul_cancel₀ _ hd.ne', sub_self]

theorem delete_dot (j : ι) (k x : ι → ℝ) (hz : x j = 0) :
    restrictVec j k ⬝ᵥ restrictVec j x = k ⬝ᵥ x := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun i => i ≠ j) (fun i => k i * x i)
  have hc : (∑ i : {i // ¬ i ≠ j}, k i.val * x i.val) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [not_not.mp i.property, hz, mul_zero]
  rw [hc, add_zero] at he
  exact he

theorem sherman_morrison (A : Mat ι) (h : A.PosDef) (y : ι → ℝ) (j : ι) :
    restrictVec j (update A y j) = refit A y j := by
  apply (refit_unique A h y j _).mp
  have he : A *ᵥ update A y j = y - stepSize A y j • Pi.single j (1 : ℝ) := by
    rw [update, mulVec_sub, fit_solves A h, mulVec_smul, ← mulVec_single_one,
      mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp h.isUnit), one_mulVec]
  funext i
  change restrictVec j (A i.val) ⬝ᵥ restrictVec j (update A y j) = y i.val
  rw [delete_dot _ _ _ (update_zero A h y j)]
  change (A *ᵥ update A y j) i.val = _
  rw [he]
  simp [Pi.single_eq_of_ne i.property]

def residual (A : Mat ι) (y k : ι → ℝ) (z : ℝ) := z - k ⬝ᵥ fit A y
def shift (A : Mat ι) (y k : ι → ℝ) (j : ι) := stepSize A y j * (k ⬝ᵥ (A⁻¹).col j)
def exactDelta (A : Mat ι) (y k : ι → ℝ) (z : ℝ) (j : ι) :=
  residual A y k z ^ 2 - (z - restrictVec j k ⬝ᵥ refit A y j) ^ 2
def fastDelta (A : Mat ι) (y k : ι → ℝ) (z : ℝ) (j : ι) :=
  -shift A y k j * (2 * residual A y k z + shift A y k j)

theorem loss_exact (A : Mat ι) (h : A.PosDef) (y k : ι → ℝ) (z : ℝ) (j : ι) :
    fastDelta A y k z j = exactDelta A y k z j := by
  rw [fastDelta, exactDelta, ← sherman_morrison A h, delete_dot _ _ _ (update_zero A h y j),
    update, dotProduct_sub, dotProduct_smul, smul_eq_mul, residual, shift]
  ring

def table (f : Mat ι → (ι → ℝ) → (ι → ℝ) → ℝ → ι → ℝ)
    (A : Mat ι) (y : ι → ℝ) (K : Mat ι) (z : ι → ℝ) : Mat ι :=
  Matrix.of fun i j => f A y (K i) (z i) j

theorem ridge_conditionI (A : Mat ι) (h : A.PosDef) (y : ι → ℝ)
    (K P : Mat ι) (z : ι → ℝ) (ht : Pᵀ = P) (hi : P * P = P) :
    let H := table fastDelta A y K z
    let D := table exactDelta A y K z
    H - D = 0 ∧ |((P * H)^2).trace - ((P * D)^2).trace| = 0 := by
  intro H D
  have he : H = D := by
    ext i j
    exact loss_exact A h y (K i) (z i) j
  have herr := sub_eq_zero.mpr he
  have hb := conditionI P D H ht hi
  rw [herr, show fro (0 : Mat ι) = 0 by simp [fro], zero_mul] at hb
  exact ⟨herr, le_antisymm hb (abs_nonneg _)⟩
end Bridges

namespace Bridges
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

/-- Row-dependent training sets, with none marking excluded (same-fold) columns. -/
def cvTable (d : Mat τ → (τ → ℝ) → (τ → ℝ) → ℝ → τ → ℝ)
    (A : ι → Mat τ) (y k : ι → τ → ℝ) (z : ι → ℝ) (idx : ι → ι → Option τ) : Mat ι :=
  Matrix.of fun i j => match idx i j with
    | none => 0
    | some t => d (A i) (y i) (k i) (z i) t

theorem cv_exact (A : ι → Mat τ) (h : ∀ i, (A i).PosDef) (y k : ι → τ → ℝ)
    (z : ι → ℝ) (idx : ι → ι → Option τ) (P : Mat ι) :
    let H := cvTable fastDelta A y k z idx
    let D := cvTable exactDelta A y k z idx
    H - D = 0 ∧ ((P * H)^2).trace = ((P * D)^2).trace := by
  intro H D
  have he : H = D := by
    ext i j
    simp only [H, D, cvTable, of_apply]
    cases idx i j with
    | none => rfl
    | some t => exact loss_exact _ (h i) _ _ _ _
  rw [he, sub_self]
  exact ⟨rfl, rfl⟩
end Bridges
