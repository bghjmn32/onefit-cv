import Secret.Low
/-! # Inner products of the vectors of the construction as functions of the Gram numbers -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret

/-- `⟨A_k, A_l⟩` from the Gram matrix. -/
noncomputable def QG (K : ℕ) (G : Fin K → Fin K → ℝ) (k l : Fin K) : ℝ := ((K : ℝ) - 1)⁻¹ * ∑ m ∈ univ.erase k, ∑ p ∈ univ.erase l, G m p

/-- `⟨f_k, f_l⟩ / d` from the Gram matrix and `β = b θ`. -/
noncomputable def FG (K : ℕ) (G : Fin K → Fin K → ℝ) (β : ℝ) (k l : Fin K) : ℝ :=
  (K : ℝ)⁻¹ * (G k l - β * ∑ p, G k p - β * ∑ m, G m l + β ^ 2 * ∑ m, ∑ p, G m p)

/-- `⟨A_k, f_l⟩ / √d` from the Gram matrix and `β`. -/
noncomputable def AG (K : ℕ) (G : Fin K → Fin K → ℝ) (β : ℝ) (k l : Fin K) : ℝ :=
  (√((K : ℝ) - 1))⁻¹ * (√(K : ℝ))⁻¹ * ∑ m ∈ univ.erase k, (G m l - β * ∑ p, G m p)

/-- `(⟨f_l, u⟩ - (√n / K) θ d) / (θ d √b / √K)` from the Gram matrix and `β`. -/
noncomputable def EG (K : ℕ) (G : Fin K → Fin K → ℝ) (β : ℝ) (l : Fin K) : ℝ := ∑ p, G l p - β * ∑ m, ∑ p, G m p - 1

variable {K b d : ℕ}

/-- Gram matrix of the block averages. -/
noncomputable def Gm (x : Pt K b → Raw d) (m p : Fin K) : ℝ := dot (gv x m) (gv x p)

theorem dot_gs1_left (x : Pt K b → Raw d) (c : Fin d → ℝ) : dot (gs1 x) c = ∑ m, dot (gv x m) c := NetPrice.dot_sum_left univ (fun m j => gv x m j) c
theorem dot_gs1_right (x : Pt K b → Raw d) (c : Fin d → ℝ) : dot c (gs1 x) = ∑ m, dot c (gv x m) := NetPrice.dot_sum_right univ c fun m j => gv x m j

theorem dot_avec_right (hK : 2 ≤ K) (x : Pt K b → Raw d) (c : Fin d → ℝ) (l : Fin K) :
    dot c (avec x l) = (√((K : ℝ) - 1))⁻¹ * ∑ m ∈ univ.erase l, dot c (gv x m) := by
  rw [avec_eq hK, NetPrice.dot_smul_right, NetPrice.dot_sum_right (univ.erase l) c fun m j => gv x m j]

theorem dot_avec_avec (hK : 2 ≤ K) (x : Pt K b → Raw d) (k l : Fin K) : dot (avec x k) (avec x l) = QG K (Gm x) k l := by
  have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  rw [dot_avec_right hK]
  have h : ∀ m, dot (avec x k) (gv x m) = (√((K : ℝ) - 1))⁻¹ * ∑ p ∈ univ.erase k, Gm x p m := fun m => by
    rw [dot_comm, dot_avec_right hK]
    unfold Gm
    simp only [dot_comm (gv x m)]
  simp only [h, ← Finset.mul_sum]
  unfold QG
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by linarith), Finset.sum_comm]

theorem dot_fv_right (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 1 ≤ d) (x : Pt K b → Raw d) (c : Fin d → ℝ) (l : Fin K) :
    dot c (fv x l) = √(d : ℝ) / √(K : ℝ) * (dot c (gv x l) - b * th K b d * ∑ m, dot c (gv x m)) := by
  rw [fv_eq hK hb hd, NetPrice.dot_smul_right]
  congr 1
  have h1 : (fun j => gv x l j - b * th K b d * gs1 x j) = fun j => gv x l j + (-(b * th K b d)) * gs1 x j := by funext j; ring
  rw [h1, NetPrice.dot_add_right, NetPrice.dot_smul_right, dot_gs1_right]
  ring

theorem dot_avec_fv (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 1 ≤ d) (x : Pt K b → Raw d) (k l : Fin K) :
    dot (avec x k) (fv x l) = √(d : ℝ) * AG K (Gm x) (b * th K b d) k l := by
  rw [dot_fv_right hK hb hd]
  have h : ∀ m, dot (avec x k) (gv x m) = (√((K : ℝ) - 1))⁻¹ * ∑ p ∈ univ.erase k, Gm x p m := fun m => by
    rw [dot_comm, dot_avec_right hK]
    unfold Gm
    simp only [dot_comm (gv x m)]
  simp only [h, ← Finset.mul_sum]
  unfold AG
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm (s := univ)]
  ring

theorem dot_fv_fv (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 1 ≤ d) (x : Pt K b → Raw d) (k l : Fin K) :
    dot (fv x k) (fv x l) = d * FG K (Gm x) (b * th K b d) k l := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  rw [dot_fv_right hK hb hd]
  have h : ∀ m, dot (fv x k) (gv x m) = √(d : ℝ) / √(K : ℝ) * (Gm x k m - b * th K b d * ∑ p, Gm x p m) := fun m => by
    rw [dot_comm, dot_fv_right hK hb hd]
    unfold Gm
    simp only [dot_comm (gv x m)]
  simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib]
  unfold FG
  rw [Finset.sum_comm (s := univ) (t := univ) (f := fun p m => Gm x m p)]
  have a3 : √(d : ℝ) / √(K : ℝ) * (√(d : ℝ) / √(K : ℝ)) = d * (K : ℝ)⁻¹ := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg d), Real.mul_self_sqrt hK'.le, div_eq_mul_inv]
  set β := (b : ℝ) * th K b d
  calc _ = (√(d : ℝ) / √(K : ℝ) * (√(d : ℝ) / √(K : ℝ))) * (Gm x k l - β * ∑ p, Gm x p l - β * (∑ m, Gm x k m - β * ∑ m, ∑ p, Gm x m p)) := by ring
    _ = _ := by rw [a3]; ring

/-- `⟨f_l, u⟩ - (√n / K) θ d`. -/
theorem dot_fv_uc (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 1 ≤ d) (x : Pt K b → Raw d) (l : Fin K) :
    dot (fv x l) (uc x) - √((K : ℝ) * b) / K * (th K b d * d) = th K b d * d * (√(b : ℝ) / √(K : ℝ)) * EG K (Gm x) (b * th K b d) l := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [uc_eq hb hd, NetPrice.dot_smul_right, dot_gs1_right]
  have h : ∀ m, dot (fv x l) (gv x m) = √(d : ℝ) / √(K : ℝ) * (Gm x l m - b * th K b d * ∑ p, Gm x p m) := fun m => by
    rw [dot_comm, dot_fv_right hK hb hd]
    unfold Gm
    simp only [dot_comm (gv x m)]
  simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib]
  unfold EG
  rw [Finset.sum_comm (s := univ) (t := univ) (f := fun p m => Gm x m p), Real.sqrt_mul hK'.le, Real.sqrt_mul hb'.le]
  have a1 : √(K : ℝ) ≠ 0 := (Real.sqrt_pos.2 hK').ne'
  have a3 : √(K : ℝ) / K = 1 / √(K : ℝ) := by rw [div_eq_div_iff hK'.ne' a1, ← sq, Real.sq_sqrt hK'.le, one_mul]
  have a4 : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt hd'.le
  set β := (b : ℝ) * th K b d
  set s1 := ∑ m, Gm x l m
  set s2 := ∑ m, ∑ p, Gm x m p
  calc _ = th K b d * √(b : ℝ) * (√(d : ℝ) * √(d : ℝ)) / √(K : ℝ) * (s1 - β * s2) - √(K : ℝ) / K * √(b : ℝ) * (th K b d * d) := by ring
    _ = _ := by rw [a3, a4]; ring

end Secret
