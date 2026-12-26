import EchoFit.Facts
/-! # Almost orthogonal sums over a random subset

For any vector-valued function `Λ` of the random subset `G`, the sum `Σ_i a_i Λ_i(G)` against the centred indicators
`a_i = 1{i ∈ G} - t` is controlled by the size of `Λ` and by its changes when one point is added. The terms
`a_i Λ_i(G ∖ i)` are uncorrelated up to second-order changes, and the rest only sees the coordinate that was added. -/

open Finset

namespace EchoFit.BlkE

section Orth
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℝ}

/-- A centred indicator is uncorrelated with everything that does not look at its coordinate. -/
theorem Ex_dev_mul_erase (t : ℝ) (v : ι) (X : Finset ι → ℝ) :
    Ex (fun _ : ι => t) (fun G => dev t G v * X (G.erase v)) = 0 := by
  have e : ∀ G : Finset ι, dev t G v * X (G.erase v) = (if v ∈ G then 1 - t else -t) * X (G.erase v) := fun G => by
    by_cases h : v ∈ G <;> simp [dev, h]
  rw [Ex_congr e, Ex_ite_mem]; ring

/-- Second moment of a centred indicator times a function that does not look at its coordinate. -/
theorem Ex_dev_sq_mul_erase (h0 : 0 ≤ t) (h1 : t ≤ 1) (i : ι) (X : Finset ι → ℝ) (hX : ∀ G, 0 ≤ X G) :
    Ex (fun _ : ι => t) (fun G => dev t G i ^ 2 * X (G.erase i)) ≤ t * Ex (fun _ : ι => t) X := by
  have e : ∀ G : Finset ι, dev t G i ^ 2 * X (G.erase i) = (if i ∈ G then (1 - t) ^ 2 else t ^ 2) * X (G.erase i) :=
    fun G => by by_cases h : i ∈ G <;> simp [dev, h]
  rw [Ex_congr e, Ex_ite_mem, show t * (1 - t) ^ 2 + (1 - t) * t ^ 2 = t * (1 - t) by ring, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h0
  rw [Ex_erase (fun _ : ι => t) i X]
  exact Ex_mono (fun _ => h0) (fun _ => h1) fun G => by by_cases h : i ∈ G <;> simp [h, hX G]

/-- The mean of a function on the event that a point is selected. -/
theorem Ex_ite_const (t : ℝ) (v : ι) (M : ℝ) : Ex (fun _ : ι => t) (fun G => if v ∈ G then M else 0) = t * M := by
  have h := Ex_ite_mem (fun _ : ι => t) v M 0 (fun _ => 1)
  simp only [mul_one, Ex_const, mul_zero, add_zero] at h
  exact h

/-- For two different points only the second-order changes contribute to the covariance. -/
theorem Ex_pair_eq (t : ℝ) (Λ : Finset ι → ι → ℝ) {i v : ι} (h : i ≠ v) :
    Ex (fun _ : ι => t) (fun G => (dev t G i * Λ (G.erase i) i) * (dev t G v * Λ (G.erase v) v))
      = Ex (fun _ : ι => t) (fun G => (dev t G i * (Λ (G.erase i) i - Λ ((G.erase i).erase v) i))
          * (dev t G v * (Λ (G.erase v) v - Λ ((G.erase v).erase i) v))) := by
  have e : ∀ G : Finset ι, (dev t G i * (Λ (G.erase i) i - Λ ((G.erase i).erase v) i))
          * (dev t G v * (Λ (G.erase v) v - Λ ((G.erase v).erase i) v))
      = (dev t G i * Λ (G.erase i) i) * (dev t G v * Λ (G.erase v) v)
        - dev t G v * (fun B => dev t B i * Λ (B.erase i) i * Λ B v) (G.erase v)
        - dev t G i * (fun B => dev t B v * Λ (B.erase v) v * Λ B i) (G.erase i)
        + dev t G v * (fun B => dev t B i * Λ (B.erase i) i * Λ (B.erase i) v) (G.erase v) := fun G => by
    simp only [dev_erase_ne t G h, dev_erase_ne t G h.symm]
    rw [Finset.erase_right_comm (a := v) (b := i)]
    ring
  rw [Ex_congr e, Ex_add, Ex_sub, Ex_sub, Ex_dev_mul_erase t v fun B => dev t B i * Λ (B.erase i) i * Λ B v,
    Ex_dev_mul_erase t i fun B => dev t B v * Λ (B.erase v) v * Λ B i,
    Ex_dev_mul_erase t v fun B => dev t B i * Λ (B.erase i) i * Λ (B.erase i) v]
  ring

/-- Second moment of `Σ_i a_i Λ_i(G ∖ i)`. -/
theorem Ex_sq_sum_erase_le {M₀ M₁ : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (Λ : Finset ι → ι → ℝ)
    (H0 : ∀ G, ∑ i, Λ G i ^ 2 ≤ M₀) (H1 : ∀ G v, ∑ i, (Λ (insert v G) i - Λ G i) ^ 2 ≤ M₁) :
    Ex (fun _ : ι => t) (fun G => (∑ i, dev t G i * Λ (G.erase i) i) ^ 2)
      ≤ t * M₀ + t ^ 2 * (Fintype.card ι * M₁) := by
  set D : ι → ι → ℝ := fun i v => Ex (fun _ : ι => t)
    (fun G => (dev t G i * (Λ (G.erase i) i - Λ ((G.erase i).erase v) i)) ^ 2) with hD
  have hp0 : ∀ _ : ι, 0 ≤ t := fun _ => h0
  have hp1 : ∀ _ : ι, t ≤ 1 := fun _ => h1
  have hD0 : ∀ i v, 0 ≤ D i v := fun i v => Ex_nonneg hp0 hp1 fun G => sq_nonneg _
  have e1 : Ex (fun _ : ι => t) (fun G => (∑ i, dev t G i * Λ (G.erase i) i) ^ 2)
      = ∑ i, ∑ v, Ex (fun _ : ι => t) (fun G => (dev t G i * Λ (G.erase i) i) * (dev t G v * Λ (G.erase v) v)) := by
    simp only [sq, Finset.sum_mul_sum]
    rw [Ex_sum]
    exact Finset.sum_congr rfl fun i _ => Ex_sum _ _ _
  have e2 : ∀ i v, Ex (fun _ : ι => t) (fun G => (dev t G i * Λ (G.erase i) i) * (dev t G v * Λ (G.erase v) v))
      ≤ (if i = v then Ex (fun _ : ι => t) (fun G => dev t G i ^ 2 * Λ (G.erase i) i ^ 2) else 0)
        + (D i v + D v i) / 2 := fun i v => by
    by_cases h : i = v
    · subst h
      simp only [ite_true]
      have h2 : Ex (fun _ : ι => t) (fun G => (dev t G i * Λ (G.erase i) i) * (dev t G i * Λ (G.erase i) i))
          = Ex (fun _ : ι => t) (fun G => dev t G i ^ 2 * Λ (G.erase i) i ^ 2) := Ex_congr fun G => by ring
      rw [h2]
      linarith [hD0 i i]
    · simp only [h, ite_false, zero_add]
      rw [Ex_pair_eq t Λ h, hD]
      simp only
      rw [← Ex_add, ← Ex_div_const]
      refine Ex_mono hp0 hp1 fun G => ?_
      nlinarith [sq_nonneg (dev t G i * (Λ (G.erase i) i - Λ ((G.erase i).erase v) i)
        - dev t G v * (Λ (G.erase v) v - Λ ((G.erase v).erase i) v))]
  have e3 : ∑ i, Ex (fun _ : ι => t) (fun G => dev t G i ^ 2 * Λ (G.erase i) i ^ 2) ≤ t * M₀ := by
    refine (Finset.sum_le_sum fun i _ => Ex_dev_sq_mul_erase h0 h1 i (fun G => Λ G i ^ 2) fun G => sq_nonneg _).trans ?_
    rw [← Finset.mul_sum, ← Ex_sum]
    refine mul_le_mul_of_nonneg_left ((Ex_mono hp0 hp1 H0).trans (le_of_eq (Ex_const _ _))) h0
  have e4 : ∀ v, ∑ i, D i v ≤ t * (t * M₁) := fun v => by
    have h2 : ∀ i, D i v ≤ t * Ex (fun _ : ι => t) (fun G => (Λ G i - Λ (G.erase v) i) ^ 2) := fun i => by
      refine le_trans (le_of_eq ?_) (Ex_dev_sq_mul_erase h0 h1 i (fun G => (Λ G i - Λ (G.erase v) i) ^ 2)
        fun G => sq_nonneg _)
      exact Ex_congr fun G => by ring
    refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
    rw [← Finset.mul_sum, ← Ex_sum]
    refine mul_le_mul_of_nonneg_left (le_trans (Ex_mono hp0 hp1 fun G => ?_) (le_of_eq (Ex_ite_const t v M₁))) h0
    by_cases hv : v ∈ G
    · simp only [hv, ite_true]
      have h3 := H1 (G.erase v) v
      rwa [Finset.insert_erase hv] at h3
    · simp [hv]
  rw [e1]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ => e2 i v).trans ?_
  have e5 : ∑ i, ∑ v, ((if i = v then Ex (fun _ : ι => t) (fun G => dev t G i ^ 2 * Λ (G.erase i) i ^ 2) else 0)
        + (D i v + D v i) / 2)
      = ∑ i, Ex (fun _ : ι => t) (fun G => dev t G i ^ 2 * Λ (G.erase i) i ^ 2) + ∑ v, ∑ i, D i v := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm (f := fun i v => D i v)]
    ring
  rw [e5]
  refine (add_le_add e3 (Finset.sum_le_sum fun v _ => e4 v)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- First moment of the part that only sees the added coordinate. -/
theorem Ex_abs_sum_rest_le {M₂ : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) (Λ : Finset ι → ι → ℝ)
    (H2 : ∀ G, ∑ v, (Λ (insert v G) v - Λ G v) ^ 2 ≤ M₂) :
    Ex (fun _ : ι => t) (fun G => |∑ i, dev t G i * (Λ G i - Λ (G.erase i) i)|)
      ≤ 2 * t * √(Fintype.card ι * M₂) := by
  have hp0 : ∀ _ : ι, 0 ≤ t := fun _ => h0
  have hp1 : ∀ _ : ι, t ≤ 1 := fun _ => h1.trans (by norm_num)
  set f : ι → Finset ι → ℝ := fun i G => |Λ (insert i G) i - Λ G i| with hf
  have hf0 : ∀ i G, 0 ≤ f i G := fun i G => abs_nonneg _
  have e1 : ∀ G : Finset ι, |∑ i, dev t G i * (Λ G i - Λ (G.erase i) i)|
      ≤ ∑ i, (if i ∈ G then 1 else 0) * f i (G.erase i) := fun G => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases h : i ∈ G
    · simp only [h, ite_true, one_mul, hf, Finset.insert_erase h, abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      simp only [dev, h, ite_true]
      rw [abs_of_nonneg (by linarith)]; linarith
    · simp [h]
  have e2 : ∀ i, Ex (fun _ : ι => t) (fun G => (if i ∈ G then 1 else 0) * f i (G.erase i))
      ≤ 2 * t * Ex (fun _ : ι => t) (f i) := fun i => by
    rw [Ex_ite_mem, mul_one, mul_zero, add_zero]
    have h2 := Ex_erase (fun _ : ι => t) i (f i)
    have h3 : Ex (fun _ : ι => t) (fun G => if i ∈ G then 0 else f i G) ≤ Ex (fun _ : ι => t) (f i) :=
      Ex_mono hp0 hp1 fun G => by by_cases h : i ∈ G <;> simp [h, hf0 i G]
    have h4 : 0 ≤ Ex (fun _ : ι => t) (fun G => f i (G.erase i)) := Ex_nonneg hp0 hp1 fun G => hf0 i _
    have h5 : Ex (fun _ : ι => t) (fun G => f i (G.erase i)) ≤ 2 * Ex (fun _ : ι => t) (f i) := by nlinarith
    calc _ ≤ t * (2 * Ex (fun _ : ι => t) (f i)) := mul_le_mul_of_nonneg_left h5 h0
      _ = _ := by ring
  refine (Ex_mono hp0 hp1 e1).trans ?_
  rw [Ex_sum]
  refine (Finset.sum_le_sum fun i _ => e2 i).trans ?_
  rw [← Finset.mul_sum, ← Ex_sum]
  refine mul_le_mul_of_nonneg_left (le_trans (Ex_mono hp0 hp1 fun G => ?_) (le_of_eq (Ex_const _ _))) (by positivity)
  refine Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq).trans ?_)
  rw [Finset.card_univ]
  refine mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (H2 G)) (Nat.cast_nonneg _)
  exact Finset.sum_congr rfl fun i _ => sq_abs _

/-- **Almost orthogonal sums.** If `Λ` has squared size at most `M₀`, changes by at most `M₁` in squared norm when a point
is added, and the changes of the coordinates that are added have squares summing to at most `M₂`, then
`E |Σ_i a_i Λ_i(G)| ≤ √(t M₀ + t² |ι| M₁) + 2 t √(|ι| M₂)`. -/
theorem almost_orthogonal {M₀ M₁ M₂ : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) (Λ : Finset ι → ι → ℝ)
    (H0 : ∀ G, ∑ i, Λ G i ^ 2 ≤ M₀) (H1 : ∀ G v, ∑ i, (Λ (insert v G) i - Λ G i) ^ 2 ≤ M₁)
    (H2 : ∀ G, ∑ v, (Λ (insert v G) v - Λ G v) ^ 2 ≤ M₂) :
    Ex (fun _ : ι => t) (fun G => |∑ i, dev t G i * Λ G i|)
      ≤ √(t * M₀ + t ^ 2 * (Fintype.card ι * M₁)) + 2 * t * √(Fintype.card ι * M₂) := by
  have hp0 : ∀ _ : ι, 0 ≤ t := fun _ => h0
  have hp1 : ∀ _ : ι, t ≤ 1 := fun _ => h1.trans (by norm_num)
  have e : ∀ G : Finset ι, |∑ i, dev t G i * Λ G i|
      ≤ |∑ i, dev t G i * Λ (G.erase i) i| + |∑ i, dev t G i * (Λ G i - Λ (G.erase i) i)| := fun G => by
    have h2 : ∑ i, dev t G i * Λ G i
        = ∑ i, dev t G i * Λ (G.erase i) i + ∑ i, dev t G i * (Λ G i - Λ (G.erase i) i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2]; exact abs_add_le _ _
  refine (Ex_mono hp0 hp1 e).trans ?_
  rw [Ex_add]
  refine add_le_add ((Ex_abs_le_sqrt hp0 hp1 _).trans (Real.sqrt_le_sqrt ?_)) (Ex_abs_sum_rest_le h0 h1 Λ H2)
  exact Ex_sq_sum_erase_le h0 (h1.trans (by norm_num)) Λ H0 H1

end Orth

end EchoFit.BlkE
