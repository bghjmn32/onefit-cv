import PolyPrice.CvCoef
/-! # Comparison of covariances: distance of the Gram matrices -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

section
variable {K b m r d : ℕ}

lemma cv_dif_sq_one (a p : Pt K b) : 1 - dif a p = if a.1 = p.1 then 1 else 0 := by
  unfold dif; by_cases h : a.1 = p.1 <;> simp [h]

lemma cv_center (hb : 1 ≤ b) (p q : Pt K b) :
    dot (fun a : Pt K b => ide a p + (-(b : ℝ)⁻¹) * (1 - dif a p)) (fun a => ide a q + (-(b : ℝ)⁻¹) * (1 - dif a q))
      = ide p q - (b : ℝ)⁻¹ * (1 - dif p q) := by
  have hb0 : (b : ℝ) ≠ 0 := by have : (0 : ℝ) < b := by exact_mod_cast hb
                               exact this.ne'
  rw [dot_add_left, dot_add_right, dot_add_right, dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right]
  have a1 : dot (fun r => ide r p) (fun r => ide r q) = ide p q := by unfold NetPrice.dot; rw [sum_ide_mul]
  have a2 : dot (fun r => ide r p) (fun r => 1 - dif r q) = 1 - dif p q := by unfold NetPrice.dot; rw [sum_ide_mul]
  have a3 : dot (fun r => 1 - dif r p) (fun r => ide r q) = 1 - dif p q := by
    rw [dot_comm]; unfold NetPrice.dot; rw [sum_ide_mul, dif_comm]
  have a4 : dot (fun r : Pt K b => 1 - dif r p) (fun r => 1 - dif r q) = b * (1 - dif p q) := by
    unfold NetPrice.dot
    simp only [cv_dif_sq_one]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
    · by_cases h : p.1 = q.1 <;> simp [h]
    · intro k _ hk; simp [hk]
    · simp
  rw [a1, a2, a3, a4]; field_simp; ring

lemma cv_group (x : UU K b m r d) (h : Fin m) (p q : Pt K b) :
    ∑ a : Pt K b, (ide a p * gP (gr2 x h) a + (b : ℝ)⁻¹ * (dif a p * gQ (gr2 x h) a p.1))
        * (ide a q * gP (gr2 x h) a + (b : ℝ)⁻¹ * (dif a q * gQ (gr2 x h) a q.1))
      = ide p q * gP (gr2 x h) p ^ 2 + (b : ℝ)⁻¹ * (((r : ℝ) + 1) * gZ (gr2 x h) p q) := by
  have hr : (r : ℝ) + 1 ≠ 0 := by positivity
  have e : ∀ a : Pt K b, (ide a p * gP (gr2 x h) a + (b : ℝ)⁻¹ * (dif a p * gQ (gr2 x h) a p.1))
        * (ide a q * gP (gr2 x h) a + (b : ℝ)⁻¹ * (dif a q * gQ (gr2 x h) a q.1))
      = ide a p * (gP (gr2 x h) a * (ide a q * gP (gr2 x h) a + (b : ℝ)⁻¹ * (dif a q * gQ (gr2 x h) a q.1)))
        + ide a q * (gP (gr2 x h) a * ((b : ℝ)⁻¹ * (dif a p * gQ (gr2 x h) a p.1)))
        + (b : ℝ)⁻¹ * ((b : ℝ)⁻¹ * (dif a p * dif a q * (gQ (gr2 x h) a p.1 * gQ (gr2 x h) a q.1))) := fun a => by ring
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ide_mul, sum_ide_mul, ← Finset.mul_sum, ← Finset.mul_sum, dif_comm q p]
  unfold gZ
  rw [← mul_assoc ((r : ℝ) + 1), mul_inv_cancel₀ hr, one_mul]
  ring

lemma cv_ipH (hb : 1 ≤ b) (hm : 1 ≤ m) (x : UU K b m r d) (p q : Pt K b) :
    dot (cvH x p) (cvH x q) = ide p q * tV x p + (b : ℝ)⁻¹ * tZ x p q
      + (r : ℝ) / ((r : ℝ) + 1) * (ide p q - (b : ℝ)⁻¹ * (1 - dif p q)) := by
  have hr : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [dot_sum_type]
  simp only [cvH, Sum.elim_inl, Sum.elim_inr]
  rw [dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right, cv_center hb, ← mul_assoc, ← mul_assoc, cvA_sq, cv_rr_sq]
  congr 1
  have e : dot (fun i : Fin m × Pt K b => ide i.2 p * gP (gr2 x i.1) i.2 + (b : ℝ)⁻¹ * (dif i.2 p * gQ (gr2 x i.1) i.2 p.1))
      (fun i => ide i.2 q * gP (gr2 x i.1) i.2 + (b : ℝ)⁻¹ * (dif i.2 q * gQ (gr2 x i.1) i.2 q.1))
      = ide p q * ∑ h, gP (gr2 x h) p ^ 2 + (b : ℝ)⁻¹ * (((r : ℝ) + 1) * ∑ h, gZ (gr2 x h) p q) := by
    unfold NetPrice.dot
    rw [Fintype.sum_prod_type]
    simp only [cv_group]
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [e]
  unfold tV tZ
  field_simp

lemma cv_ipE (x : UU K b m r d) (p q : Pt K b) :
    dot (cvE x p) (cvE x q) = ide p q * (tV x p + (r : ℝ) / ((r : ℝ) + 1)) := by
  rw [dot_sum_type]
  simp only [cvE, Sum.elim_inl, Sum.elim_inr]
  rw [dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right, ← mul_assoc, ← mul_assoc, cvA_sq, cv_rr_sq]
  have e : dot (fun i : Fin m × Pt K b => ide i.2 p * gP (gr2 x i.1) i.2) (fun i => ide i.2 q * gP (gr2 x i.1) i.2)
      = ide p q * ∑ h, gP (gr2 x h) p ^ 2 := by
    unfold NetPrice.dot
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [mul_assoc]
    rw [sum_ide_mul p fun a => gP (gr2 x h) a * (ide a q * gP (gr2 x h) a)]
    ring
  have a1 : dot (fun r : Pt K b => ide r p) (fun r => ide r q) = ide p q := by unfold NetPrice.dot; rw [sum_ide_mul]
  rw [e, a1]
  unfold tV
  ring

lemma cv_ipH' (hb : 1 ≤ b) (hm : 1 ≤ m) (x : UU K b m r d) (p q : Pt K b) :
    dot (cvH x p) (cvH x q) = ide p q * (tV x p + (r : ℝ) / ((r : ℝ) + 1)) + cvD x p q
      + cr K r * ((Lr K b)⁻¹ * dif p q) := by
  rw [cv_ipH hb hm]
  unfold cvD z0 Lr
  rw [mul_inv]
  ring

lemma cv_sum_ide (p : Pt K b) : ∑ q : Pt K b, ide p q = 1 := by
  have := sum_ide_mul p fun _ => (1 : ℝ)
  simp only [mul_one] at this
  rw [← this]; exact Finset.sum_congr rfl fun q _ => ide_comm _ _

lemma cv_sum_dif (hK : 2 ≤ K) (p : Pt K b) : ∑ q : Pt K b, dif p q = Lr K b := by
  rw [← sum_dif hK p]; exact Finset.sum_congr rfl fun q _ => dif_comm _ _

lemma cv_cU_cW (hK : 2 ≤ K) (hb : 1 ≤ b) {ι : Type*} [Fintype ι] (cT : Pt K b → ι → ℝ) (s β g : ℝ) (p : Pt K b) :
    dot (cU (fun _ => (1 : ℝ)) cT s β g p) (cW 1 cT s β g)
      = -((K : ℝ) * b)⁻¹ * (∑ q, dot (cT p) (cT q) + s ^ 2 + s * β) := by
  have hL := (Lr_pos hK hb).ne'
  have hn := (nr_pos hK hb).ne'
  rw [dot_comm, dot_cW_left, dot_comm, dot_cU_cE hK hb]
  simp only [dot_comm _ (cU (fun _ => (1 : ℝ)) cT s β g p)]
  simp only [dot_cU]
  have h3 : ∑ q : Pt K b, (1 * 1 * dot (cT p) (cT q)
      + (s ^ 2 * ide p q + 2 * (s * β) * ((Lr K b)⁻¹ * dif p q) + (β ^ 2 + g ^ 2) * ((Lr K b)⁻¹ ^ 2 * cnt p q)))
      = ∑ q, dot (cT p) (cT q) + (s ^ 2 + 2 * (s * β) + (β ^ 2 + g ^ 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum, cv_sum_ide, cv_sum_dif hK, sum_cnt hK]
    field_simp
  rw [h3]; ring

lemma cv_cW_cW (hK : 2 ≤ K) (hb : 1 ≤ b) {ι : Type*} [Fintype ι] (cT : Pt K b → ι → ℝ) (s β g : ℝ) :
    dot (cW 1 cT s β g) (cW 1 cT s β g)
      = ((K : ℝ) * b)⁻¹ * (-(s * β) + ((K : ℝ) * b)⁻¹ * ∑ p, (∑ q, dot (cT p) (cT q) + s ^ 2 + s * β)) := by
  have hn := (nr_pos hK hb).ne'
  rw [dot_cW_left]
  simp only [cv_cU_cW hK hb]
  rw [dot_comm, dot_cW_left, dot_cE_cE hK hb]
  simp only [dot_cU_cE hK hb, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  rw [← Finset.mul_sum]
  field_simp; ring

lemma cv_row (hK : 2 ≤ K) (hb : 1 ≤ b) (hm : 1 ≤ m) {s β : ℝ} (h : s * β = -(1 + s ^ 2 + cr K r)) (x : UU K b m r d)
    (p : Pt K b) : ∑ q, dot (cvH x p) (cvH x q) + s ^ 2 + s * β = cvW x p := by
  have hL := (Lr_pos hK hb).ne'
  have hr : (r : ℝ) + 1 ≠ 0 := by positivity
  simp only [cv_ipH' hb hm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, cv_sum_ide, ← Finset.mul_sum, ← Finset.mul_sum,
    cv_sum_dif hK, inv_mul_cancel₀ hL, h]
  unfold cvW cvV
  have e : (r : ℝ) / ((r : ℝ) + 1) = 1 - ((r : ℝ) + 1)⁻¹ := by field_simp; ring
  rw [e]; ring

/-- Hard side: the table together with `√n` times (table average minus target). -/
noncomputable def cvU (s β g : ℝ) (x : UU K b m r d) : Pt K b ⊕ Unit → CvNx K b m → ℝ :=
  Sum.elim (fun p => cU (fun _ => (1 : ℝ)) (cvH x) s β g p)
    (fun _ i => (-√((K : ℝ) * b)) * cW 1 (cvH x) s β g i)

/-- Reference: the reference table together with an independent `N(0, v)`. -/
noncomputable def cvR (s β g v : ℝ) (x : UU K b m r d) : Pt K b ⊕ Unit → CvNx K b m ⊕ Unit → ℝ :=
  Sum.elim (fun p => Sum.elim (cU (fun _ => (1 : ℝ)) (cvE x) s β g p) (fun _ => 0))
    (fun _ => Sum.elim (fun _ => 0) (fun _ => √v))

lemma measurable_cvU (s β g : ℝ) (a : Pt K b ⊕ Unit) : Measurable fun x : UU K b m r d => cvU s β g x a := by
  rcases a with p | u
  · exact cv_meas_cU (fun p => measurable_cvH p) s β g p
  · refine Measurable.of_eval fun i => ?_
    exact ((measurable_pi_apply i).comp (cv_meas_cW (fun p => measurable_cvH p) s β g)).const_mul _

lemma measurable_cvR (s β g v : ℝ) (a : Pt K b ⊕ Unit) : Measurable fun x : UU K b m r d => cvR s β g v x a := by
  rcases a with p | u
  · refine Measurable.of_eval fun i => ?_
    rcases i with i | i
    · exact (measurable_pi_apply i).comp (cv_meas_cU (fun p => measurable_cvE p) s β g p)
    · exact measurable_const
  · exact measurable_const

lemma cv_alg {S : Type*} [Fintype S] {n : ℝ} (hn : 0 < n) (hc : (Fintype.card S : ℝ) = n) (D : S → S → ℝ) (v : S → ℝ) :
    ∑ p, ∑ q, D p q ^ 2 + (∑ p, ((√n)⁻¹ * (v p + ∑ q, D p q)) ^ 2 + ∑ p, ((√n)⁻¹ * (v p + ∑ q, D p q)) ^ 2)
        + (n⁻¹ * ∑ p, (v p + ∑ q, D p q)) ^ 2
      ≤ 7 * ∑ p, ∑ q, D p q ^ 2 + 6 * (n⁻¹ * ∑ p, v p ^ 2) := by
  set w : S → ℝ := fun p => v p + ∑ q, D p q with hw
  have h1 : ∀ p, w p ^ 2 ≤ 2 * v p ^ 2 + 2 * (n * ∑ q, D p q ^ 2) := by
    intro p
    have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset S)) (f := fun q => D p q)
    rw [Finset.card_univ, hc] at h2
    have h3 : w p = v p + ∑ q, D p q := rfl
    rw [h3]
    nlinarith [sq_nonneg (v p - ∑ q, D p q)]
  have h4 : n⁻¹ * ∑ p, w p ^ 2 ≤ 2 * (n⁻¹ * ∑ p, v p ^ 2) + 2 * ∑ p, ∑ q, D p q ^ 2 := by
    calc n⁻¹ * ∑ p, w p ^ 2 ≤ n⁻¹ * ∑ p, (2 * v p ^ 2 + 2 * (n * ∑ q, D p q ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => h1 p) (inv_nonneg.2 hn.le)
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          field_simp
  have h5 : ∑ p, ((√n)⁻¹ * w p) ^ 2 = n⁻¹ * ∑ p, w p ^ 2 := by
    simp only [mul_pow]
    rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt hn.le]
  have h6 : (n⁻¹ * ∑ p, w p) ^ 2 ≤ n⁻¹ * ∑ p, w p ^ 2 := by
    have h7 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset S)) (f := w)
    rw [Finset.card_univ, hc] at h7
    calc (n⁻¹ * ∑ p, w p) ^ 2 = n⁻¹ ^ 2 * (∑ p, w p) ^ 2 := by ring
      _ ≤ n⁻¹ ^ 2 * (n * ∑ p, w p ^ 2) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = _ := by field_simp
  have h8 : ∀ p, v p + ∑ q, D p q = w p := fun p => rfl
  simp only [h8]
  rw [h5]
  linarith

lemma cv_dot_inl {ι κ : Type*} [Fintype ι] [Fintype κ] (u v : ι → ℝ) :
    dot (Sum.elim u (fun _ : κ => (0 : ℝ))) (Sum.elim v fun _ => 0) = dot u v := by
  rw [dot_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have : dot (fun _ : κ => (0 : ℝ)) (fun _ => 0) = 0 := by simp [NetPrice.dot]
  rw [this, add_zero]

theorem cv_gramD (hK : 2 ≤ K) (hb : 1 ≤ b) (hm : 1 ≤ m) {s β₁ g₁ β₀ g₀ v : ℝ} (h : s * β₁ = -v) (hv : v = 1 + s ^ 2 + cr K r)
    (h1 : cr K r + 2 * (s * β₁) = 2 * (s * β₀)) (h2 : β₁ ^ 2 + g₁ ^ 2 = β₀ ^ 2 + g₀ ^ 2) (hv0 : 0 ≤ v)
    (x : UU K b m r d) :
    gramD (cvU s β₁ g₁ x) (cvR s β₀ g₀ v x)
      ≤ 7 * ∑ p, ∑ q, cvD x p q ^ 2 + 6 * (((K : ℝ) * b)⁻¹ * ∑ p, cvV x p ^ 2) := by
  have hn := nr_pos hK hb
  have hsn : 0 < √((K : ℝ) * b) := Real.sqrt_pos.2 hn
  have h' : s * β₁ = -(1 + s ^ 2 + cr K r) := by rw [h, hv]
  have hrow := cv_row hK hb hm h' x
  have a1 : ∀ p q : Pt K b, dot (cvU s β₁ g₁ x (Sum.inl p)) (cvU s β₁ g₁ x (Sum.inl q))
      - dot (cvR s β₀ g₀ v x (Sum.inl p)) (cvR s β₀ g₀ v x (Sum.inl q)) = cvD x p q := by
    intro p q
    simp only [cvU, cvR, Sum.elim_inl]
    rw [cv_dot_inl, dot_cU, dot_cU, cv_ipH' hb hm, cv_ipE, h2]
    linear_combination ((Lr K b)⁻¹ * dif p q) * h1
  have a2 : ∀ (p : Pt K b) (u : Unit), dot (cvU s β₁ g₁ x (Sum.inl p)) (cvU s β₁ g₁ x (Sum.inr u))
      - dot (cvR s β₀ g₀ v x (Sum.inl p)) (cvR s β₀ g₀ v x (Sum.inr u)) = (√((K : ℝ) * b))⁻¹ * cvW x p := by
    intro p u
    have e0 : dot (cvR s β₀ g₀ v x (Sum.inl p)) (cvR s β₀ g₀ v x (Sum.inr u)) = 0 := by
      simp only [cvR, Sum.elim_inl, Sum.elim_inr]
      rw [dot_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      simp [NetPrice.dot]
    rw [e0, sub_zero]
    simp only [cvU, Sum.elim_inl, Sum.elim_inr]
    rw [dot_smul_right, cv_cU_cW hK hb, hrow]
    have e1 : ((K : ℝ) * b)⁻¹ = (√((K : ℝ) * b))⁻¹ * (√((K : ℝ) * b))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hn.le]
    rw [e1]; field_simp
  have a3 : ∀ u u' : Unit, dot (cvU s β₁ g₁ x (Sum.inr u)) (cvU s β₁ g₁ x (Sum.inr u'))
      - dot (cvR s β₀ g₀ v x (Sum.inr u)) (cvR s β₀ g₀ v x (Sum.inr u')) = ((K : ℝ) * b)⁻¹ * ∑ p, cvW x p := by
    intro u u'
    have e0 : dot (cvR s β₀ g₀ v x (Sum.inr u)) (cvR s β₀ g₀ v x (Sum.inr u')) = v := by
      simp only [cvR, Sum.elim_inr]
      rw [dot_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      simp [NetPrice.dot, Real.mul_self_sqrt hv0]
    rw [e0]
    simp only [cvU, Sum.elim_inr]
    rw [dot_smul_left, dot_smul_right, cv_cW_cW hK hb]
    simp only [hrow]
    rw [h, neg_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, Real.mul_self_sqrt hn.le]
    have := hn.ne'
    field_simp; ring
  unfold gramD
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  have a4 : ∀ (p : Pt K b) (u : Unit), dot (cvU s β₁ g₁ x (Sum.inr u)) (cvU s β₁ g₁ x (Sum.inl p))
      - dot (cvR s β₀ g₀ v x (Sum.inr u)) (cvR s β₀ g₀ v x (Sum.inl p)) = (√((K : ℝ) * b))⁻¹ * cvW x p := by
    intro p u
    rw [dot_comm, dot_comm (cvR s β₀ g₀ v x (Sum.inr u)), a2]
  simp only [a1, a2, a3, a4]
  have hc : (Fintype.card (Pt K b) : ℝ) = (K : ℝ) * b := by simp [Pt]
  have := cv_alg hn hc (fun p q => cvD x p q) (fun p => cvV x p)
  have e : ∀ p, cvV x p + ∑ q, cvD x p q = cvW x p := fun p => rfl
  simp only [e] at this
  rw [Finset.sum_add_distrib]
  linarith

theorem cv_lower (hr : 1 ≤ r) {s β g v : ℝ} (hv : 1 ≤ v) (x : UU K b m r d) (c : Pt K b ⊕ Unit → ℝ) :
    (1 / 2 : ℝ) * ∑ a, c a ^ 2
      ≤ dot (fun i => ∑ a, c a * cvR s β g v x a i) (fun i => ∑ a, c a * cvR s β g v x a i) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hro : (1 / 2 : ℝ) ≤ rr r * rr r := by
    rw [cv_rr_sq, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have e1 : ∀ a : Pt K b, (∑ a', c a' * cvR s β g v x a' (Sum.inl (Sum.inl (Sum.inr a)))) = rr r * c (Sum.inl a) := by
    intro a
    rw [Fintype.sum_sum_type]
    simp only [cvR, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, cU, cvE, one_mul]
    have : ∀ p : Pt K b, c (Sum.inl p) * (rr r * ide a p) = ide p a * (rr r * c (Sum.inl p)) := fun p => by
      rw [ide_comm]; ring
    simp only [this]
    rw [sum_ide_mul]
  have e2 : (∑ a', c a' * cvR s β g v x a' (Sum.inr ())) = √v * c (Sum.inr ()) := by
    rw [Fintype.sum_sum_type]
    simp only [cvR, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add, Finset.univ_unique,
      Finset.sum_singleton]
    exact mul_comm _ _
  set F : CvNx K b m ⊕ Unit → ℝ := fun i => ∑ a, c a * cvR s β g v x a i with hF
  have h0 : dot F F = ∑ i, F i * F i := rfl
  have hge : ∀ i, 0 ≤ F i * F i := fun i => mul_self_nonneg _
  have hsp : ∑ i, F i * F i = (∑ i, F (Sum.inl (Sum.inl (Sum.inl i))) * F (Sum.inl (Sum.inl (Sum.inl i)))
      + ∑ a : Pt K b, F (Sum.inl (Sum.inl (Sum.inr a))) * F (Sum.inl (Sum.inl (Sum.inr a)))
      + ∑ i, F (Sum.inl (Sum.inr i)) * F (Sum.inl (Sum.inr i))) + ∑ u : Unit, F (Sum.inr u) * F (Sum.inr u) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type (f := fun a₁ => F (Sum.inl a₁) * F (Sum.inl a₁)),
      Fintype.sum_sum_type (f := fun a₁ => F (Sum.inl (Sum.inl a₁)) * F (Sum.inl (Sum.inl a₁)))]
  rw [h0, hsp]
  have p1 : 0 ≤ ∑ i, F (Sum.inl (Sum.inl (Sum.inl i))) * F (Sum.inl (Sum.inl (Sum.inl i))) :=
    Finset.sum_nonneg fun i _ => hge _
  have p2 : 0 ≤ ∑ i, F (Sum.inl (Sum.inr i)) * F (Sum.inl (Sum.inr i)) := Finset.sum_nonneg fun i _ => hge _
  have p3 : ∑ a : Pt K b, F (Sum.inl (Sum.inl (Sum.inr a))) * F (Sum.inl (Sum.inl (Sum.inr a)))
      = (rr r * rr r) * ∑ a : Pt K b, c (Sum.inl a) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hF]; simp only [e1]; ring
  have p4 : ∑ u : Unit, F (Sum.inr u) * F (Sum.inr u) = v * c (Sum.inr ()) ^ 2 := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    show F (Sum.inr ()) * F (Sum.inr ()) = _
    rw [hF]; simp only [e2]
    have := Real.mul_self_sqrt (zero_le_one.trans hv)
    linear_combination (c (Sum.inr ()) ^ 2) * this
  rw [p3, p4, Fintype.sum_sum_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have q1 : 0 ≤ ∑ a : Pt K b, c (Sum.inl a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have q2 : 0 ≤ c (Sum.inr ()) ^ 2 := sq_nonneg _
  have q3 := mul_le_mul_of_nonneg_right hro q1
  have q4 : (1 / 2 : ℝ) * c (Sum.inr ()) ^ 2 ≤ v * c (Sum.inr ()) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) q2
  have q5 : c (Sum.inr default) = c (Sum.inr ()) := rfl
  rw [q5]
  linarith

end
end PolyPrice
