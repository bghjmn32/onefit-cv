import PolyPrice.CvCoef
/-! # The mirrored table: covariance block -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable NetPrice CVNet PolyPrice

section
variable {K b d r : ℕ}

/-- Mirrored covariance block of one group. -/
noncomputable def gZm (ω : GU K b d r) (p q : Pt K b) : ℝ :=
  ((r : ℝ) + 1)⁻¹ * (-dif p q * (gP ω p * gQ ω p q.1 + gP ω q * gQ ω q p.1)
    + (b : ℝ)⁻¹ * ∑ a, dif a p * dif a q * (gQ ω a p.1 * gQ ω a q.1))

/-- Expectation of `gZm` for `r = 1`. -/
noncomputable def z0m (p q : Pt K b) : ℝ := 1 / 2 * (1 - dif p q) - ((K : ℝ) - 1)⁻¹ * dif p q

lemma mo_gZm (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (p q : Pt K b) : Mo (gpU K b d r) (fun ω => gZm ω p q) := by
  unfold gZm
  exact ((((mo_gP hK hb hd p).mul (mo_gQ hK hb hd p q.1)).add ((mo_gP hK hb hd q).mul (mo_gQ hK hb hd q p.1))).cmul _
    |>.add ((Mo.sum _ fun a => ((mo_gQ hK hb hd a p.1).mul (mo_gQ hK hb hd a q.1)).cmul _).cmul _)).cmul _

lemma cr_one (K : ℕ) : cr K 1 = 1 := by unfold cr; simp

lemma E_gZm (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (p q : Pt K b) : ∫ ω, gZm ω p q ∂gpU K b d 1 = z0m p q := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  have hP := fun a => mo_gP (r := 1) hK hb hd a
  have hQ := fun a k => mo_gQ (r := 1) hK hb hd a k
  unfold gZm
  rw [integral_const_mul, integral_add ((((hP p).mul (hQ p q.1)).add ((hP q).mul (hQ q p.1))).cmul _).int
    ((Mo.sum _ fun a => ((hQ a p.1).mul (hQ a q.1)).cmul _).cmul _).int, integral_const_mul, integral_const_mul,
    integral_add ((hP p).mul (hQ p q.1)).int ((hP q).mul (hQ q p.1)).int,
    integral_finsetSum _ fun a _ => (((hQ a p.1).mul (hQ a q.1)).cmul _).int]
  simp only [integral_const_mul]
  by_cases h : p.1 = q.1
  · have hd0 : dif p q = 0 := by simp [dif, h]
    have h1 : ∀ a : Pt K b, ∫ ω, gQ ω a p.1 * gQ ω a q.1 ∂gpU K b d 1 = ((1 : ℕ) : ℝ) * ((K : ℝ) - 1)⁻¹ := by
      intro a; rw [h]; exact E_QQ hK hb hd a q.1
    simp only [h1]
    rw [← Finset.sum_mul, show ∑ a, dif a p * dif a q = Lr K b from cnt_same hK h, hd0, z0m, hd0, Lr]
    push_cast
    field_simp; norm_num; ring
  · have hd1 : dif p q = 1 := by simp [dif, h]
    have h1 : ∀ a : Pt K b, ∫ ω, gQ ω a p.1 * gQ ω a q.1 ∂gpU K b d 1 = 0 := fun a => by
      rw [E_QQ' hK hb hd a h]; simp
    simp only [h1]
    rw [hd1, z0m, hd1, E_PQ hK hb hd p (Ne.symm h), E_PQ hK hb hd q h, cr_one]
    push_cast
    simp only [mul_zero, Finset.sum_const_zero]
    ring

lemma E_gZm2 (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (p q : Pt K b) : ∫ ω, gZm ω p q ^ 2 ∂gpU K b d r ≤ cZ K r := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hc := c1_nonneg K r
  have hP := fun a => mo_gP (r := r) hK hb hd a
  have hQ := fun a k => mo_gQ (r := r) hK hb hd a k
  have hdif : ∀ a c : Pt K b, 0 ≤ dif a c ∧ dif a c ≤ 1 := by
    intro a c; unfold dif; by_cases h : a.1 = c.1 <;> simp [h]
  have hpt : ∀ ω : GU K b d r, gZm ω p q ^ 2 ≤ 3 * (gP ω p ^ 4 + gQ ω p q.1 ^ 4 + (gP ω q ^ 4 + gQ ω q p.1 ^ 4)
      + (b : ℝ)⁻¹ ^ 2 * ((K : ℝ) * b * ∑ a, (gQ ω a p.1 ^ 4 + gQ ω a q.1 ^ 4))) := by
    intro ω
    unfold gZm
    set x := gP ω p * gQ ω p q.1
    set y := gP ω q * gQ ω q p.1
    set w := (b : ℝ)⁻¹ * ∑ a, dif a p * dif a q * (gQ ω a p.1 * gQ ω a q.1) with hw
    have hab : ∀ s t : ℝ, (s * t) ^ 2 ≤ s ^ 4 + t ^ 4 := fun s t => by nlinarith [sq_nonneg (s ^ 2 - t ^ 2), sq_nonneg (s ^ 2), sq_nonneg (t ^ 2)]
    have hx : x ^ 2 ≤ gP ω p ^ 4 + gQ ω p q.1 ^ 4 := hab _ _
    have hy : y ^ 2 ≤ gP ω q ^ 4 + gQ ω q p.1 ^ 4 := hab _ _
    have hw2 : w ^ 2 ≤ (b : ℝ)⁻¹ ^ 2 * ((K : ℝ) * b * ∑ a, (gQ ω a p.1 ^ 4 + gQ ω a q.1 ^ 4)) := by
      rw [hw, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Pt K b))) (f := fun a => dif a p * dif a q * (gQ ω a p.1 * gQ ω a q.1))
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity))
      rw [mul_pow]
      have h2 : (dif a p * dif a q) ^ 2 ≤ 1 := by
        have h3 := hdif a p; have h4 := hdif a q
        have h5 : 0 ≤ dif a p * dif a q := mul_nonneg h3.1 h4.1
        have h6 : dif a p * dif a q ≤ 1 := by nlinarith
        nlinarith
      calc _ ≤ 1 * (gQ ω a p.1 * gQ ω a q.1) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hab _ _
    have hi : (((r : ℝ) + 1)⁻¹) ^ 2 ≤ 1 := by
      have h1 : ((r : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
                                                                 linarith)
      have h0 : 0 ≤ ((r : ℝ) + 1)⁻¹ := by positivity
      nlinarith
    have hdd := hdif p q
    have h3 : (-dif p q * (x + y) + w) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + w ^ 2) := by
      have h4 : (-dif p q * (x + y) + w) ^ 2 ≤ 3 * ((dif p q * x) ^ 2 + (dif p q * y) ^ 2 + w ^ 2) := by
        nlinarith [sq_nonneg (dif p q * x - dif p q * y), sq_nonneg (dif p q * x + w), sq_nonneg (dif p q * y + w)]
      have h5 : dif p q ^ 2 ≤ 1 := by nlinarith
      have h6 : (dif p q * x) ^ 2 ≤ x ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg x]
      have h7 : (dif p q * y) ^ 2 ≤ y ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg y]
      linarith
    calc _ = (((r : ℝ) + 1)⁻¹) ^ 2 * (-dif p q * (x + y) + w) ^ 2 := by rw [mul_pow]
      _ ≤ 1 * (-dif p q * (x + y) + w) ^ 2 := mul_le_mul_of_nonneg_right hi (sq_nonneg _)
      _ ≤ _ := by rw [one_mul]; linarith
  have m1 : ∀ a k, Mo (gpU K b d r) (fun ω => gQ ω a k ^ 4) := fun a k => (hQ a k).pow 4
  have m2 : ∀ a, Mo (gpU K b d r) (fun ω => gP ω a ^ 4) := fun a => (hP a).pow 4
  have m3 : Mo (gpU K b d r) (fun ω => (b : ℝ)⁻¹ ^ 2 * ((K : ℝ) * b * ∑ a, (gQ ω a p.1 ^ 4 + gQ ω a q.1 ^ 4))) :=
    ((Mo.sum _ fun a => (m1 a p.1).add (m1 a q.1)).cmul _).cmul _
  have m4' := ((m2 p).add (m1 p q.1)).add ((m2 q).add (m1 q p.1))
  refine (integral_mono ((mo_gZm hK hb hd p q).pow 2).int ((m4'.add m3).cmul 3).int hpt).trans ?_
  rw [integral_const_mul, integral_add m4'.int m3.int, integral_add ((m2 p).add (m1 p q.1)).int ((m2 q).add (m1 q p.1)).int,
    integral_add (m2 p).int (m1 p q.1).int, integral_add (m2 q).int (m1 q p.1).int, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun a _ => ((m1 a p.1).add (m1 a q.1)).int]
  have h1 : ∑ a : Pt K b, ∫ ω, (gQ ω a p.1 ^ 4 + gQ ω a q.1 ^ 4) ∂gpU K b d r ≤ (K : ℝ) * b * (2 * ((r : ℝ) ^ 4 * c1 K r)) := by
    calc _ ≤ ∑ _a : Pt K b, 2 * ((r : ℝ) ^ 4 * c1 K r) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [integral_add (m1 a p.1).int (m1 a q.1).int]
          linarith [E_Q4 (r := r) hK hb hd a p.1, E_Q4 (r := r) hK hb hd a q.1]
      _ = _ := by simp [Pt]
  have h2 : (b : ℝ)⁻¹ ^ 2 * ((K : ℝ) * b * ∑ a : Pt K b, ∫ ω, (gQ ω a p.1 ^ 4 + gQ ω a q.1 ^ 4) ∂gpU K b d r)
      ≤ 2 * (K : ℝ) ^ 2 * (r : ℝ) ^ 4 * c1 K r := by
    calc _ ≤ (b : ℝ)⁻¹ ^ 2 * ((K : ℝ) * b * ((K : ℝ) * b * (2 * ((r : ℝ) ^ 4 * c1 K r)))) := by gcongr
      _ = _ := by field_simp
  have h3 := E_P4 (r := r) hK hb hd p
  have h4 := E_P4 (r := r) hK hb hd q
  have h5 := E_Q4 (r := r) hK hb hd p q.1
  have h6 := E_Q4 (r := r) hK hb hd q p.1
  unfold cZ
  linarith

lemma E_gZmc (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (p q : Pt K b) :
    (∫ ω, (gZm ω p q - z0m p q) ∂gpU K b d 1 = 0) ∧ ∫ ω, (gZm ω p q - z0m p q) ^ 2 ∂gpU K b d 1 ≤ cZ K 1 := by
  have hZ := mo_gZm (r := 1) hK hb hd p q
  have h1 := E_gZm hK hb hd p q
  constructor
  · rw [integral_sub hZ.int (integrable_const _), h1]; simp
  · have e : ∀ ω : GU K b d 1, (gZm ω p q - z0m p q) ^ 2 = gZm ω p q ^ 2 - (2 * z0m p q * gZm ω p q - z0m p q ^ 2) :=
      fun ω => by ring
    simp only [e]
    rw [integral_sub (hZ.pow 2).int ((hZ.cmul _).sub (Mo.const _)).int, integral_sub (hZ.cmul _).int (integrable_const _),
      integral_const_mul, h1]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    nlinarith [E_gZm2 (r := 1) hK hb hd p q, sq_nonneg (z0m p q)]

end

section
variable {K b m r d : ℕ}

/-- Average of the mirrored covariance blocks over the `m` groups. -/
noncomputable def tZm (x : UU K b m r d) (p q : Pt K b) : ℝ := (m : ℝ)⁻¹ * ∑ h, gZm (gr2 x h) p q

lemma mo_tZm (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (p q : Pt K b) : Mo (uuM K b m r d) (fun x => tZm x p q) :=
  (Mo.sum _ fun h => (mo_gZm (r := r) hK hb hd p q).comp (mp_gr2 _ _ h)).cmul _

lemma tZm_fluc (hK : 2 ≤ K) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : 0 < d) (p q : Pt K b) :
    ∫ x, (tZm x p q - z0m p q) ^ 2 ∂uuM K b m 1 d ≤ cZ K 1 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨h1, h2⟩ := E_gZmc hK hb hd p q
  have hR : Mo (gpU K b d 1) (fun ω => gZm ω p q - z0m p q) := (mo_gZm hK hb hd p q).sub (Mo.const _)
  obtain ⟨-, h4⟩ := avg_sq_gr2 _ _ hm hR h1 h2
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_))) h4
  simp only
  congr 1
  unfold tZm
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end
end PubRecord
