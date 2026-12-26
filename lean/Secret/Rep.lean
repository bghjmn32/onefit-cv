import Secret.Coef
/-! # Output weights and error as linear functions of the hidden normals -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret

variable {K b d : ℕ}

section Linear

theorem ten_slot_lin {J : Type*} (S : Finset J) (c : J → ℝ) (P : J → Fin d → ℝ) (a : Fin d → ℝ) (s : Fin K) (I : Fin K → Fin d) :
    ∑ j ∈ S, c j * ten (slot a (P j) s) I = ten (slot a (fun t => ∑ j ∈ S, c j * P j t) s) I := by
  simp only [ten_slot, Finset.sum_mul, mul_assoc]

theorem mk_lin {J : Type*} (S : Finset J) (c : J → ℝ) (P : J → Fin d → ℝ) (x : Pt K b → Raw d) (k : Fin K) (i : Fin d) :
    ∑ j ∈ S, c j * mk x k (P j) i = mk x k (fun t => ∑ j ∈ S, c j * P j t) i := by
  unfold mk
  have h1 : ∀ s : Pt K b, dot (x s).1 (fun t => ∑ j ∈ S, c j * P j t) = ∑ j ∈ S, c j * dot (x s).1 (P j) := fun s => by
    rw [NetPrice.dot_sum_right S (x s).1 fun j t => c j * P j t]
    exact Finset.sum_congr rfl fun j _ => NetPrice.dot_smul_right _ _ _
  simp only [h1, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring

/-- The coefficient vector is linear in the pair `(p, η)`. -/
theorem cV_lin {J : Type*} (S : Finset J) (c : J → ℝ) (P : J → Fin d → ℝ) (η : J → ℝ) (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d)
    (k : Fin K) (i : Hid K d) :
    ∑ j ∈ S, c j * cV hard e0 κ x k (P j) (η j) i = cV hard e0 κ x k (fun t => ∑ j ∈ S, c j * P j t) (∑ j ∈ S, c j * η j) i := by
  unfold cV
  rcases i with ⟨l, I⟩ | ⟨i, i'⟩ | ⟨i, i'⟩ | i
  · simp only [Sum.elim_inl, cT]
    have h1 : ∀ s : Fin K, (if tagOf hard s = l then ten (slot (avec x k) (fun t => ∑ j ∈ S, c j * P j t) s) I else 0)
        = ∑ j ∈ S, c j * (if tagOf hard s = l then ten (slot (avec x k) (P j) s) I else 0) := fun s => by
      split_ifs
      · exact (ten_slot_lin _ _ _ _ _ _).symm
      · simp
    simp only [h1]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; ring
  · simp only [Sum.elim_inl, Sum.elim_inr, cR, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp only [Sum.elim_inl, Sum.elim_inr, cR, ← mk_lin, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp only [Sum.elim_inr, cR, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem single_lin (p : Fin d → ℝ) : (fun t => ∑ j, p j * (Pi.single j 1 : Fin d → ℝ) t) = p := by
  funext t
  simp [Pi.single_apply]

/-- Coordinates of the output weights combine to `⟨p, w_k⟩`. -/
theorem cV_coord (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (k : Fin K) (p u : Fin d → ℝ) (i : Hid K d) :
    ∑ j, p j * cV hard e0 κ x k (Pi.single j 1) (u j) i = cV hard e0 κ x k p (dot p u) i := by
  rw [cV_lin univ p (fun j => Pi.single j 1) u, single_lin]
  rfl

end Linear

section Repr

theorem dot_cV_apply (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (k : Fin K) (p : Fin d → ℝ) (η : ℝ) (y : Hid K d → ℝ) :
    dot (cV hard e0 κ x k p η) y = √(1 - e0) * ((√(K : ℝ))⁻¹ * ∑ s, tform y (tagOf hard s) (slot (avec x k) p s)) + √e0 * form0 y p (avec x k)
      + (κ : ℝ) ^ (-(3 / 4) : ℝ) * form1 y (mk x k p) (avec x k) + (κ : ℝ) ^ (3 / 4 : ℝ) * (dot (sig y) (avec x k) * η) := by
  have h1 : ∑ s, tform y (tagOf hard s) (slot (avec x k) p s) = sc d * ∑ q : Fin K × (Fin K → Fin d), cT hard (avec x k) p q * y (Sum.inl q) := by
    unfold tform cT
    rw [← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_mul]
    symm
    rw [Finset.sum_congr rfl fun l _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (tagOf hard s)]
    · exact Finset.sum_congr rfl fun J _ => by rw [ite_eq_left rfl]; ring
    · intro l _ hl
      exact Finset.sum_eq_zero fun J _ => by rw [ite_eq_right (Ne.symm hl)]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  unfold cV cR form0 form1
  have h2 : dot (sig y) (avec x k) = sc d * ∑ i, y (Sum.inr (Sum.inr (Sum.inr i))) * avec x k i := by
    unfold dot sig
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2]
  rw [NetPrice.dot_smul_left]
  have h3 : dot (fun i => Sum.elim (fun q => √(1 - e0) * (√(K : ℝ))⁻¹ * cT hard (avec x k) p q)
        (Sum.elim (fun q : Fin d × Fin d => √e0 * (p q.1 * avec x k q.2))
          (Sum.elim (fun q : Fin d × Fin d => (κ : ℝ) ^ (-(3 / 4) : ℝ) * (mk x k p q.1 * avec x k q.2)) fun i => (κ : ℝ) ^ (3 / 4 : ℝ) * (η * avec x k i))) i) y
      = √(1 - e0) * (√(K : ℝ))⁻¹ * ∑ q : Fin K × (Fin K → Fin d), cT hard (avec x k) p q * y (Sum.inl q)
        + (√e0 * ∑ i, ∑ j, y (Sum.inr (Sum.inl (i, j))) * (p i * avec x k j)
          + ((κ : ℝ) ^ (-(3 / 4) : ℝ) * ∑ i, ∑ j, y (Sum.inr (Sum.inr (Sum.inl (i, j)))) * (mk x k p i * avec x k j)
            + (κ : ℝ) ^ (3 / 4 : ℝ) * (η * ∑ i, y (Sum.inr (Sum.inr (Sum.inr i))) * avec x k i))) := by
    unfold dot
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q _ => by ring
    congr 1
    · exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q _ => by ring
    congr 1
    · exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q _ => by ring
    · exact Finset.sum_congr rfl fun q _ => by ring
  rw [h3]
  ring

theorem card_ne_zero' (hK : 2 ≤ K) (hb : 1 ≤ b) : ((K : ℝ) - 1) * b ≠ 0 := by
  have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have : 0 < ((K : ℝ) - 1) * b := by nlinarith
  exact this.ne'

theorem trainPts_eq (k : Fin K) : (GDSpec.trainPts k ∅ : Finset (Pt K b)) = univ.filter fun a : Pt K b => a.1 ≠ k := by
  ext p; simp [GDSpec.trainPts]

/-- A sum over the training points of fold `k` is a sum over the other blocks. -/
theorem sum_train (k : Fin K) (F : Pt K b → ℝ) : ∑ s ∈ GDSpec.trainPts k ∅, F s = ∑ m ∈ univ.erase k, ∑ i : Fin b, F (m, i) := by
  rw [trainPts_eq, Finset.sum_filter, Fintype.sum_prod_type, ← Finset.add_sum_erase univ _ (Finset.mem_univ k)]
  simp only [ne_eq, not_true_eq_false, ite_false, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun i _ => ite_eq_left (Finset.ne_of_mem_erase hm)

theorem card_train (k : Fin K) : ((GDSpec.trainPts k (∅ : Finset (Pt K b))).card : ℝ) = ((K : ℝ) - 1) * b := by
  have h := sum_train (b := b) k fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ k)] at h
  rw [h, Nat.cast_sub (by have := k.pos; omega), Nat.cast_one]

/-- `L⁻¹ ∑_{i ∈ S_k} form1 y x'_i a ⟨x_i, p⟩ = form1 y (M_k p) a`. -/
theorem form1_mk (y : Hid K d → ℝ) (x : Pt K b → Raw d) (k : Fin K) (p a : Fin d → ℝ) :
    form1 y (mk x k p) a = (((K : ℝ) - 1) * b)⁻¹ * ∑ s ∈ GDSpec.trainPts k ∅, form1 y (x s).2 a * dot (x s).1 p := by
  unfold form1 mk
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `⟨p, w_k⟩` is the linear function with coefficient vector `cV … k p ⟨u, p⟩`. -/
theorem wvec_eq (hK : 2 ≤ K) (hb : 1 ≤ b) (hard : Bool) (e0 : ℝ) (κ : ℕ) (y : Hid K d → ℝ) (v : Fin d → ℝ) (x : Pt K b → Raw d) (k : Fin K) (j : Fin d) :
    wvec hard e0 κ (y, v) x k j = dot (cV hard e0 κ x k (Pi.single j 1) (meanOf v j)) y := by
  have hL := card_ne_zero' hK hb
  rw [dot_cV_apply, form1_mk]
  unfold wvec sec
  have hc : ((GDSpec.trainPts k (∅ : Finset (Pt K b))).card : ℝ) = ((K : ℝ) - 1) * b := card_train k
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hc, ← Finset.mul_sum]
  have h1 : dot (meanOf v) (Pi.single j 1) = meanOf v j := by simp [dot, Pi.single_apply]
  rw [h1]
  set L := ((K : ℝ) - 1) * b with hLd
  field_simp

end Repr

end Secret
