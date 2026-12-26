import PolyPrice.AsymGram
import PolyPrice.AsymLeaf
/-! # The star-shaped pair: comparison of covariances -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Asym
open PriceOfTable NetPrice CVNet PolyPrice

section
variable {m r d b : ℕ}

lemma Lr_succ (r b : ℕ) : Lr (r + 1) b = r * b := by unfold Lr; push_cast; ring

/-- Error of the row sums. -/
noncomputable def eW (x : Xf b m r d) (p : Pt (r + 1) b) : ℝ := eV x p + ∑ q, eD x p q

lemma rowS (hr : 1 ≤ r) (hb : 1 ≤ b) {s β : ℝ} (h : s * β = -(1 + s ^ 2 + r)) (x : Xf b m r d) (p : Pt (r + 1) b) :
    ∑ q, dot (cH x p) (cH x q) + s ^ 2 + s * β = eW x p := by
  have hK : 2 ≤ r + 1 := by omega
  have hb0 : (b : ℝ) ≠ 0 := by have : (0 : ℝ) < b := by exact_mod_cast hb
                               exact this.ne'
  simp only [ip_cH hb]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, cv_sum_ide, ← Finset.mul_sum,
    cv_sum_dif hK, Lr_succ, h]
  unfold eW
  field_simp; ring

/-- Hard side: the table together with `√n` times (table average minus target). -/
noncomputable def sU (s β g : ℝ) (x : Xf b m r d) : Pt (r + 1) b ⊕ Unit → CvNx (r + 1) b m → ℝ :=
  Sum.elim (fun p => cU (fun _ => (1 : ℝ)) (cH x) s β g p)
    (fun _ i => (-√(((r + 1 : ℕ) : ℝ) * b)) * cW 1 (cH x) s β g i)

/-- Reference: the reference table together with an independent `N(0, v)`. -/
noncomputable def sR (s β g v : ℝ) (x : Xf b m r d) : Pt (r + 1) b ⊕ Unit → CvNx (r + 1) b m ⊕ Unit → ℝ :=
  Sum.elim (fun p => Sum.elim (cU (fun _ => (1 : ℝ)) (cR x) s β g p) (fun _ => 0))
    (fun _ => Sum.elim (fun _ => 0) (fun _ => √v))

lemma measurable_sU (s β g : ℝ) (a : Pt (r + 1) b ⊕ Unit) : Measurable fun x : Xf b m r d => sU s β g x a := by
  rcases a with p | u
  · exact cv_meas_cU (fun p => measurable_cH p) s β g p
  · refine Measurable.of_eval fun i => ?_
    exact ((measurable_pi_apply i).comp (cv_meas_cW (fun p => measurable_cH p) s β g)).const_mul _

lemma measurable_sR (s β g v : ℝ) (a : Pt (r + 1) b ⊕ Unit) : Measurable fun x : Xf b m r d => sR s β g v x a := by
  rcases a with p | u
  · refine Measurable.of_eval fun i => ?_
    rcases i with i | i
    · exact (measurable_pi_apply i).comp (cv_meas_cU (fun p => measurable_cR p) s β g p)
    · exact measurable_const
  · exact measurable_const

theorem gramS (hr : 1 ≤ r) (hb : 1 ≤ b) {s β₁ g₁ β₀ g₀ v : ℝ} (h : s * β₁ = -v) (hv : v = 1 + s ^ 2 + r)
    (h1 : (r : ℝ) + 2 * (s * β₁) = 2 * (s * β₀)) (h2 : β₁ ^ 2 + g₁ ^ 2 = β₀ ^ 2 + g₀ ^ 2) (hv0 : 0 ≤ v)
    (x : Xf b m r d) :
    gramD (sU s β₁ g₁ x) (sR s β₀ g₀ v x)
      ≤ 7 * ∑ p, ∑ q, eD x p q ^ 2 + 6 * ((((r + 1 : ℕ) : ℝ) * b)⁻¹ * ∑ p, eV x p ^ 2) := by
  have hK : 2 ≤ r + 1 := by omega
  have hn := nr_pos hK hb
  have hb0 : (b : ℝ) ≠ 0 := by have : (0 : ℝ) < b := by exact_mod_cast hb
                               exact this.ne'
  have hr0 : (r : ℝ) ≠ 0 := by have : (0 : ℝ) < r := by exact_mod_cast hr
                               exact this.ne'
  have hsn : 0 < √(((r + 1 : ℕ) : ℝ) * b) := Real.sqrt_pos.2 hn
  have h' : s * β₁ = -(1 + s ^ 2 + r) := by rw [h, hv]
  have hrow := rowS hr hb h' x
  have hbL : (b : ℝ)⁻¹ = r * (Lr (r + 1) b)⁻¹ := by rw [Lr_succ]; field_simp
  have a1 : ∀ p q : Pt (r + 1) b, dot (sU s β₁ g₁ x (Sum.inl p)) (sU s β₁ g₁ x (Sum.inl q))
      - dot (sR s β₀ g₀ v x (Sum.inl p)) (sR s β₀ g₀ v x (Sum.inl q)) = eD x p q := by
    intro p q
    simp only [sU, sR, Sum.elim_inl]
    rw [cv_dot_inl, dot_cU, dot_cU, ip_cH hb, ip_cR, h2]
    linear_combination ((Lr (r + 1) b)⁻¹ * dif p q) * h1 + dif p q * hbL
  have a2 : ∀ (p : Pt (r + 1) b) (u : Unit), dot (sU s β₁ g₁ x (Sum.inl p)) (sU s β₁ g₁ x (Sum.inr u))
      - dot (sR s β₀ g₀ v x (Sum.inl p)) (sR s β₀ g₀ v x (Sum.inr u)) = (√(((r + 1 : ℕ) : ℝ) * b))⁻¹ * eW x p := by
    intro p u
    have e0 : dot (sR s β₀ g₀ v x (Sum.inl p)) (sR s β₀ g₀ v x (Sum.inr u)) = 0 := by
      simp only [sR, Sum.elim_inl, Sum.elim_inr]
      rw [dot_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      simp [NetPrice.dot]
    rw [e0, sub_zero]
    simp only [sU, Sum.elim_inl, Sum.elim_inr]
    rw [dot_smul_right, cv_cU_cW hK hb, hrow]
    have e1 : (((r + 1 : ℕ) : ℝ) * b)⁻¹ = (√(((r + 1 : ℕ) : ℝ) * b))⁻¹ * (√(((r + 1 : ℕ) : ℝ) * b))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hn.le]
    rw [e1]; field_simp
  have a3 : ∀ u u' : Unit, dot (sU s β₁ g₁ x (Sum.inr u)) (sU s β₁ g₁ x (Sum.inr u'))
      - dot (sR s β₀ g₀ v x (Sum.inr u)) (sR s β₀ g₀ v x (Sum.inr u')) = (((r + 1 : ℕ) : ℝ) * b)⁻¹ * ∑ p, eW x p := by
    intro u u'
    have e0 : dot (sR s β₀ g₀ v x (Sum.inr u)) (sR s β₀ g₀ v x (Sum.inr u')) = v := by
      simp only [sR, Sum.elim_inr]
      rw [dot_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      simp [NetPrice.dot, Real.mul_self_sqrt hv0]
    rw [e0]
    simp only [sU, Sum.elim_inr]
    rw [dot_smul_left, dot_smul_right, cv_cW_cW hK hb]
    simp only [hrow]
    rw [h, neg_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, Real.mul_self_sqrt hn.le]
    have := hn.ne'
    field_simp; ring
  unfold gramD
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  have a4 : ∀ (p : Pt (r + 1) b) (u : Unit), dot (sU s β₁ g₁ x (Sum.inr u)) (sU s β₁ g₁ x (Sum.inl p))
      - dot (sR s β₀ g₀ v x (Sum.inr u)) (sR s β₀ g₀ v x (Sum.inl p)) = (√(((r + 1 : ℕ) : ℝ) * b))⁻¹ * eW x p := by
    intro p u
    rw [dot_comm, dot_comm (sR s β₀ g₀ v x (Sum.inr u)), a2]
  simp only [a1, a2, a3, a4]
  have hc : (Fintype.card (Pt (r + 1) b) : ℝ) = ((r + 1 : ℕ) : ℝ) * b := by simp [Pt]
  have := cv_alg hn hc (fun p q => eD x p q) (fun p => eV x p)
  have e : ∀ p, eV x p + ∑ q, eD x p q = eW x p := fun p => rfl
  simp only [e] at this
  rw [Finset.sum_add_distrib]
  linarith

theorem lowS {s lam kap v : ℝ} (hk0 : 0 ≤ kap) (hk : kap ≤ 1 / 2) (hs1 : s ^ 2 ≤ 1) (hv : 1 ≤ v)
    (x : Xf b m r d) (c : Pt (r + 1) b ⊕ Unit → ℝ) :
    (s ^ 2 / 2) * ∑ a, c a ^ 2
      ≤ dot (fun i => ∑ a, c a * sR s (lam * kap) (lam * √(1 - kap ^ 2)) v x a i)
        (fun i => ∑ a, c a * sR s (lam * kap) (lam * √(1 - kap ^ 2)) v x a i) := by
  have hk2 : kap ^ 2 ≤ 1 / 4 := by nlinarith
  have hq : √(1 - kap ^ 2) ^ 2 = 1 - kap ^ 2 := Real.sq_sqrt (by linarith)
  set T : Pt (r + 1) b → ℝ := fun a => (Lr (r + 1) b)⁻¹ * ∑ p, c (Sum.inl p) * dif a p with hT
  set F : CvNx (r + 1) b m ⊕ Unit → ℝ := fun i => ∑ a, c a * sR s (lam * kap) (lam * √(1 - kap ^ 2)) v x a i with hF
  have e1 : ∀ a : Pt (r + 1) b, F (Sum.inl (Sum.inr (Sum.inl a))) = s * c (Sum.inl a) + lam * kap * T a := by
    intro a
    show (∑ a', c a' * sR s (lam * kap) (lam * √(1 - kap ^ 2)) v x a' (Sum.inl (Sum.inr (Sum.inl a)))) = _
    rw [Fintype.sum_sum_type]
    simp only [sR, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, cU]
    have : ∀ p : Pt (r + 1) b, c (Sum.inl p) * (s * ide a p + lam * kap * ((Lr (r + 1) b)⁻¹ * dif a p))
        = ide p a * (s * c (Sum.inl p)) + lam * kap * ((Lr (r + 1) b)⁻¹ * (c (Sum.inl p) * dif a p)) := fun p => by
      rw [ide_comm]; ring
    simp only [this]
    rw [Finset.sum_add_distrib, sum_ide_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have e2 : ∀ a : Pt (r + 1) b, F (Sum.inl (Sum.inr (Sum.inr a))) = lam * √(1 - kap ^ 2) * T a := by
    intro a
    show (∑ a', c a' * sR s (lam * kap) (lam * √(1 - kap ^ 2)) v x a' (Sum.inl (Sum.inr (Sum.inr a)))) = _
    rw [Fintype.sum_sum_type]
    simp only [sR, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, cU]
    have : ∀ p : Pt (r + 1) b, c (Sum.inl p) * (lam * √(1 - kap ^ 2) * ((Lr (r + 1) b)⁻¹ * dif a p))
        = lam * √(1 - kap ^ 2) * ((Lr (r + 1) b)⁻¹ * (c (Sum.inl p) * dif a p)) := fun p => by ring
    simp only [this]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  have e3 : F (Sum.inr ()) = √v * c (Sum.inr ()) := by
    show (∑ a', c a' * sR s (lam * kap) (lam * √(1 - kap ^ 2)) v x a' (Sum.inr ())) = _
    rw [Fintype.sum_sum_type]
    simp only [sR, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add, Finset.univ_unique,
      Finset.sum_singleton]
    exact mul_comm _ _
  have h0 : dot F F = ∑ i, F i * F i := rfl
  have hge : ∀ i, 0 ≤ F i * F i := fun i => mul_self_nonneg _
  have hsp : ∑ i, F i * F i = (∑ i, F (Sum.inl (Sum.inl i)) * F (Sum.inl (Sum.inl i))
      + (∑ a : Pt (r + 1) b, F (Sum.inl (Sum.inr (Sum.inl a))) * F (Sum.inl (Sum.inr (Sum.inl a)))
        + ∑ a : Pt (r + 1) b, F (Sum.inl (Sum.inr (Sum.inr a))) * F (Sum.inl (Sum.inr (Sum.inr a)))))
      + ∑ u : Unit, F (Sum.inr u) * F (Sum.inr u) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type (f := fun a₁ => F (Sum.inl a₁) * F (Sum.inl a₁)),
      Fintype.sum_sum_type (f := fun a₁ => F (Sum.inl (Sum.inr a₁)) * F (Sum.inl (Sum.inr a₁)))]
  rw [h0, hsp]
  have p1 : 0 ≤ ∑ i, F (Sum.inl (Sum.inl i)) * F (Sum.inl (Sum.inl i)) := Finset.sum_nonneg fun i _ => hge _
  have p2 : (s ^ 2 / 2) * ∑ a : Pt (r + 1) b, c (Sum.inl a) ^ 2
      ≤ ∑ a : Pt (r + 1) b, F (Sum.inl (Sum.inr (Sum.inl a))) * F (Sum.inl (Sum.inr (Sum.inl a)))
        + ∑ a : Pt (r + 1) b, F (Sum.inl (Sum.inr (Sum.inr a))) * F (Sum.inl (Sum.inr (Sum.inr a))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [e1, e2]
    have h3 : (s * c (Sum.inl a) + lam * kap * T a) * (s * c (Sum.inl a) + lam * kap * T a)
        + lam * √(1 - kap ^ 2) * T a * (lam * √(1 - kap ^ 2) * T a)
        = (lam * T a + s * kap * c (Sum.inl a)) ^ 2 + (1 - kap ^ 2) * (s * c (Sum.inl a)) ^ 2 := by
      linear_combination (lam * T a) ^ 2 * hq
    rw [h3]
    have h4 : 0 ≤ (s * c (Sum.inl a)) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (lam * T a + s * kap * c (Sum.inl a))]
  have p4 : ∑ u : Unit, F (Sum.inr u) * F (Sum.inr u) = v * c (Sum.inr ()) ^ 2 := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    show F (Sum.inr ()) * F (Sum.inr ()) = _
    rw [e3]
    have := Real.mul_self_sqrt (zero_le_one.trans hv)
    linear_combination (c (Sum.inr ()) ^ 2) * this
  rw [p4, Fintype.sum_sum_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have q2 : 0 ≤ c (Sum.inr ()) ^ 2 := sq_nonneg _
  have q4 : (s ^ 2 / 2) * c (Sum.inr ()) ^ 2 ≤ v * c (Sum.inr ()) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) q2
  have q5 : c (Sum.inr default) = c (Sum.inr ()) := rfl
  rw [q5, mul_add]
  linarith

/-- Total error `b⁻¹ ∑_u (V_u - 1)²`. -/
noncomputable def eS (x : Xf b m r d) : ℝ := (b : ℝ)⁻¹ * ∑ u, (VV x u - 1) ^ 2

lemma eS_nonneg (x : Xf b m r d) : 0 ≤ eS x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => sq_nonneg _)

lemma Vb_sq (hb : 1 ≤ b) (x : Xf b m r d) : Vb x ^ 2 ≤ eS x := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin b))) (f := fun u => VV x u - 1)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  unfold Vb eS
  calc ((b : ℝ)⁻¹ * ∑ u, (VV x u - 1)) ^ 2 = (b : ℝ)⁻¹ ^ 2 * (∑ u, (VV x u - 1)) ^ 2 := by ring
    _ ≤ (b : ℝ)⁻¹ ^ 2 * (b * ∑ u, (VV x u - 1) ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by field_simp

lemma sum_eD (hb : 1 ≤ b) (x : Xf b m r d) :
    ∑ p, ∑ q, eD x p q ^ 2 ≤ (2 * r + (r : ℝ) ^ 2) * eS x := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have c1 : ∀ u : Fin b, ∑ q, eD x (0, u) q ^ 2 = r * (b : ℝ)⁻¹ * (VV x u - 1) ^ 2 := by
    intro u
    rw [sum_split]
    unfold eD
    simp only [ite_true, Fin.succ_ne_zero, ite_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have c2 : ∀ (s : Fin r) (i : Fin b), ∑ q, eD x (s.succ, i) q ^ 2
      = (b : ℝ)⁻¹ ^ 2 * ∑ u, (VV x u - 1) ^ 2 + r * (b : ℝ)⁻¹ * Vb x ^ 2 := by
    intro s i
    rw [sum_split]
    unfold eD
    simp only [ite_true, Fin.succ_ne_zero, ite_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_pow]
    rw [← Finset.mul_sum]
    field_simp
  have h1 : ∑ p, ∑ q, eD x p q ^ 2 = 2 * r * eS x + (r : ℝ) ^ 2 * Vb x ^ 2 := by
    rw [sum_split]
    simp only [c1, c2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    unfold eS
    field_simp
    ring
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left (Vb_sq hb x) (sq_nonneg (r : ℝ))]

lemma sum_eV (hb : 1 ≤ b) (x : Xf b m r d) : (((r + 1 : ℕ) : ℝ) * b)⁻¹ * ∑ p, eV x p ^ 2 ≤ eS x := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1 : ∑ p, eV x p ^ 2 = ∑ u, (VV x u - 1) ^ 2 := by
    rw [sum_split]
    unfold eV
    simp only [ite_true, Fin.succ_ne_zero, ite_false, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero]
  rw [h1]
  unfold eS
  refine mul_le_mul_of_nonneg_right (inv_anti₀ hb0 ?_) (Finset.sum_nonneg fun u _ => sq_nonneg _)
  push_cast
  nlinarith

lemma eS_int (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : 0 < d) :
    Mo (vrF (r + 1) b m r d) (fun x => eS x) ∧ ∫ x, eS x ∂vrF (r + 1) b m r d ≤ (m4 * (1 + c4)) ^ r / m := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have m1 : ∀ u : Fin b, Mo (vrF (r + 1) b m r d) (fun x => (VV x u - 1) ^ 2) := fun u =>
    ((mo_of_fst (ν := vrN (r + 1) b m) (measurable_VV u) (VV_mom hr hm hb hd u).1).sub (Mo.const 1)).pow 2
  have i1 : ∀ u : Fin b, ∫ x, (VV x u - 1) ^ 2 ∂vrF (r + 1) b m r d ≤ (m4 * (1 + c4)) ^ r / m := fun u => by
    rw [← mp_int (measurePreserving_fst (μ := vrF (r + 1) b m r d) (ν := vrN (r + 1) b m)) (m1 u).aes]
    exact (VV_mom hr hm hb hd u).2.2
  refine ⟨(Mo.sum _ m1).cmul _, ?_⟩
  unfold eS
  rw [integral_const_mul, integral_finsetSum _ fun u _ => (m1 u).int]
  calc (b : ℝ)⁻¹ * ∑ u : Fin b, ∫ x, (VV x u - 1) ^ 2 ∂vrF (r + 1) b m r d
      ≤ (b : ℝ)⁻¹ * ∑ _u : Fin b, (m4 * (1 + c4)) ^ r / m :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => i1 u) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hb0.ne', one_mul]

end
end PolyPrice.Asym
