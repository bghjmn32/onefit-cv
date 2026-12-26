import Secret.Rep
import NetPrice.Gram
/-! # The vectors of the construction in terms of the block averages `g_m` -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret

section Dot
variable {ι : Type*} [Fintype ι]

/-- Cauchy–Schwarz for `dot`. -/
theorem abs_dot_le (u v : ι → ℝ) : |dot u v| ≤ √(dot u u) * √(dot v v) := by
  rw [← Real.sqrt_mul (dot_self_nonneg u)]
  refine Real.abs_le_sqrt ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ u v
  simpa only [dot, sq] using h

theorem abs_dot_le' {u v : ι → ℝ} {p q : ℝ} (hu : √(dot u u) ≤ p) (hv : √(dot v v) ≤ q) : |dot u v| ≤ p * q :=
  (abs_dot_le u v).trans (mul_le_mul hu hv (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hu))

end Dot

variable {K b d : ℕ}

/-- Posterior mean of the unknown mean. -/
noncomputable def uc (x : Pt K b → Raw d) : Fin d → ℝ := meanOf (postv x 0)

/-- Sum of the block averages. -/
noncomputable def gs1 (x : Pt K b → Raw d) : Fin d → ℝ := fun j => ∑ m, gv x m j

theorem total_eq (hb : 1 ≤ b) (hd : 1 ≤ d) (x : Pt K b → Raw d) (j : Fin d) : total x j = √((b : ℝ) * d) * gs1 x j := by
  have h1 : √((b : ℝ) * d) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  unfold total gs1 gv
  rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ h1, one_mul, Fintype.sum_prod_type]

theorem uc_eq' (hd : 1 ≤ d) (x : Pt K b → Raw d) (j : Fin d) : uc x j = th K b d * total x j := by
  have h1 : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
  unfold uc meanOf postv sc
  simp only [Pi.zero_apply, mul_zero, add_zero]
  field_simp

theorem uc_eq (hb : 1 ≤ b) (hd : 1 ≤ d) (x : Pt K b → Raw d) : uc x = fun j => th K b d * √((b : ℝ) * d) * gs1 x j := by
  funext j; rw [uc_eq' hd, total_eq hb hd]; ring

theorem avec_eq (hK : 2 ≤ K) (x : Pt K b → Raw d) (k : Fin K) : avec x k = fun j => (√((K : ℝ) - 1))⁻¹ * ∑ m ∈ univ.erase k, gv x m j := by
  have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  funext j
  unfold avec gv
  rw [sum_train k fun s => (x s).1 j, mul_assoc ((K : ℝ) - 1), Real.sqrt_mul (by linarith), mul_inv, mul_assoc]
  simp only [Finset.mul_sum]

theorem fv_eq (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 1 ≤ d) (x : Pt K b → Raw d) (l : Fin K) :
    fv x l = fun j => √(d : ℝ) / √(K : ℝ) * (gv x l j - b * th K b d * gs1 x j) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  funext j
  unfold fv
  rw [total_eq hb hd]
  have h1 : ∑ i : Fin b, (x (l, i)).1 j = √((b : ℝ) * d) * gv x l j := by
    unfold gv
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne', one_mul]
  rw [h1, Real.sqrt_mul hK'.le, Real.sqrt_mul hb'.le]
  have a1 : √(K : ℝ) ≠ 0 := (Real.sqrt_pos.2 hK').ne'
  have a2 : √(b : ℝ) ≠ 0 := (Real.sqrt_pos.2 hb').ne'
  have a3 : √(K : ℝ) ^ 2 = K := Real.sq_sqrt hK'.le
  have a4 : √(b : ℝ) ^ 2 = b := Real.sq_sqrt hb'.le
  have e1 : (√(K : ℝ) * √(b : ℝ))⁻¹ * (√(b : ℝ) * √(d : ℝ) * gv x l j) = √(d : ℝ) / √(K : ℝ) * gv x l j := by field_simp
  have e2 : √(K : ℝ) * √(b : ℝ) / K * (th K b d * (√(b : ℝ) * √(d : ℝ) * gs1 x j)) = √(d : ℝ) / √(K : ℝ) * (b * th K b d * gs1 x j) := by
    have : √(K : ℝ) / K = 1 / √(K : ℝ) := by rw [div_eq_div_iff hK'.ne' a1, ← sq, a3, one_mul]
    calc _ = (√(K : ℝ) / K) * (√(b : ℝ) ^ 2 * (√(d : ℝ) * (th K b d * gs1 x j))) := by ring
      _ = _ := by rw [this, a4]; ring
  rw [e1, e2]; ring

/-- `⟨c, M_kᵀ q⟩ = ⟨M_k c, q⟩`. -/
theorem dot_mkT (x : Pt K b → Raw d) (k : Fin K) (c q : Fin d → ℝ) : dot c (mkT x k q) = dot (mk x k c) q := by
  unfold mkT mk
  rw [NetPrice.dot_smul_right, NetPrice.dot_smul_left]
  congr 1
  rw [NetPrice.dot_sum_right, NetPrice.dot_sum_left]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [NetPrice.dot_smul_right, NetPrice.dot_smul_left, dot_comm c, mul_comm]

/-- The fold vectors are well spread: `∑_{k,l} Q_{kl} z_k z_l ≥ (1/(2(K-1))) ∑ z_k²`. -/
theorem quad_Q (hK : 2 ≤ K) (x : Pt K b → Raw d) {δ : ℝ} (hG : ∀ m p : Fin K, |dot (gv x m) (gv x p) - if m = p then 1 else 0| ≤ δ)
    (hδ : K * δ ≤ 1 / 2) (z : Fin K → ℝ) :
    (2 * ((K : ℝ) - 1))⁻¹ * ∑ k, z k ^ 2 ≤ ∑ k, ∑ l, dot (avec x k) (avec x l) * (z k * z l) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  set V := ∑ k, z k with hV
  set y : Fin K → ℝ := fun m => V - z m with hy
  have h1 : ∑ k, ∑ l, dot (avec x k) (avec x l) * (z k * z l) = dot (fun j => ∑ k, z k * avec x k j) (fun j => ∑ k, z k * avec x k j) := by
    rw [NetPrice.dot_comb]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h2 : (fun j => ∑ k, z k * avec x k j) = fun j => (√((K : ℝ) - 1))⁻¹ * ∑ m, y m * gv x m j := by
    funext j
    simp only [avec_eq hK]
    have h3 : ∀ k : Fin K, ∑ m ∈ univ.erase k, gv x m j = ∑ m, gv x m j - gv x k j := fun k => by
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ k)]; ring
    simp only [h3, hy, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h4 : ∀ k : Fin K, z k * ((√((K : ℝ) - 1))⁻¹ * (∑ m, gv x m j - gv x k j))
        = (√((K : ℝ) - 1))⁻¹ * (z k * ∑ m, gv x m j - z k * gv x k j) := fun k => by ring
    simp only [h4, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hV]
  have h5 : dot (fun j => ∑ m, y m * gv x m j) (fun j => ∑ m, y m * gv x m j) = ∑ m, ∑ p, y m * y p * dot (gv x m) (gv x p) := by
    rw [NetPrice.dot_comb]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h6 : ∑ m, y m ^ 2 / 2 ≤ ∑ m, ∑ p, y m * y p * dot (gv x m) (gv x p) := by
    have e1 : ∑ m, ∑ p, y m * y p * dot (gv x m) (gv x p)
        = ∑ m, y m ^ 2 + ∑ m, ∑ p, y m * y p * (dot (gv x m) (gv x p) - if m = p then 1 else 0) := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp only [sq]; ring
    have e2 : |∑ m, ∑ p, y m * y p * (dot (gv x m) (gv x p) - if m = p then 1 else 0)| ≤ ∑ m : Fin K, ∑ p : Fin K, δ * ((y m ^ 2 + y p ^ 2) / 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_))
      rw [abs_mul, mul_comm]
      have e3 : |y m * y p| ≤ (y m ^ 2 + y p ^ 2) / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y m + y p), sq_nonneg (y m - y p)]
      exact mul_le_mul (hG m p) e3 (abs_nonneg _) ((abs_nonneg _).trans (hG m p))
    have e4 : ∑ m : Fin K, ∑ p : Fin K, δ * ((y m ^ 2 + y p ^ 2) / 2) = K * δ * ∑ m, y m ^ 2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have e5 : 0 ≤ ∑ m, y m ^ 2 := Finset.sum_nonneg fun m _ => sq_nonneg _
    rw [e4] at e2
    rw [e1, ← Finset.sum_div]
    have := (abs_le.1 e2).1
    nlinarith
  have h7 : ∑ k, z k ^ 2 ≤ ∑ m, y m ^ 2 := by
    have : ∑ m, y m ^ 2 = (K - 2) * V ^ 2 + ∑ k, z k ^ 2 := by
      have e1 : ∀ m : Fin K, y m ^ 2 = V ^ 2 - 2 * V * z m + z m ^ 2 := fun m => by simp only [hy]; ring
      simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      rw [← hV]; ring
    rw [this]
    nlinarith [sq_nonneg V]
  rw [h1, h2, NetPrice.dot_smul_left, NetPrice.dot_smul_right, h5]
  have h8 : (√((K : ℝ) - 1))⁻¹ * ((√((K : ℝ) - 1))⁻¹ * ∑ m, ∑ p, y m * y p * dot (gv x m) (gv x p))
      = ((K : ℝ) - 1)⁻¹ * ∑ m, ∑ p, y m * y p * dot (gv x m) (gv x p) := by
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by linarith)]
  rw [h8, mul_inv, mul_comm (2 : ℝ)⁻¹, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by linarith))
  rw [← Finset.sum_div] at h6
  linarith

/-- The same for vectors. -/
theorem quad_Q_vec (hK : 2 ≤ K) (x : Pt K b → Raw d) {δ : ℝ} (hG : ∀ m p : Fin K, |dot (gv x m) (gv x p) - if m = p then 1 else 0| ≤ δ)
    (hδ : K * δ ≤ 1 / 2) {ι : Type*} [Fintype ι] (z : Fin K → ι → ℝ) (k : Fin K) :
    (2 * ((K : ℝ) - 1))⁻¹ * dot (z k) (z k) ≤ ∑ k, ∑ l, dot (avec x k) (avec x l) * dot (z k) (z l) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : ∑ k, ∑ l, dot (avec x k) (avec x l) * dot (z k) (z l) = ∑ i, ∑ k, ∑ l, dot (avec x k) (avec x l) * (z k i * z l i) := by
    have : ∀ k l, dot (avec x k) (avec x l) * dot (z k) (z l) = ∑ i, dot (avec x k) (avec x l) * (z k i * z l i) := fun k l => by
      rw [← Finset.mul_sum]; rfl
    simp only [this]
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
  rw [h1]
  have h2 : dot (z k) (z k) = ∑ i, z k i ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => le_trans ?_ (quad_Q hK x hG hδ fun k => z k i)
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by linarith))
  exact Finset.single_le_sum (f := fun k => z k i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)

end Secret
