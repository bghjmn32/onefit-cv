import PubRecord.MirFluc
import PubRecord.MirTab
import PolyPrice.CvCov
import PolyPrice.LeafE
/-! # Total variation between the mirrored and the flat table -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable NetPrice CVNet PolyPrice

section
variable {K b m r d : ℕ}

lemma cv_groupM (x : UU K b m r d) (h : Fin m) (p q : Pt K b) :
    ∑ a : Pt K b, (ide a p * gP (gr2 x h) a + (-(b : ℝ)⁻¹) * (dif a p * gQ (gr2 x h) a p.1))
        * (ide a q * gP (gr2 x h) a + (-(b : ℝ)⁻¹) * (dif a q * gQ (gr2 x h) a q.1))
      = ide p q * gP (gr2 x h) p ^ 2 + (b : ℝ)⁻¹ * (((r : ℝ) + 1) * gZm (gr2 x h) p q) := by
  have hr : (r : ℝ) + 1 ≠ 0 := by positivity
  have e : ∀ a : Pt K b, (ide a p * gP (gr2 x h) a + (-(b : ℝ)⁻¹) * (dif a p * gQ (gr2 x h) a p.1))
        * (ide a q * gP (gr2 x h) a + (-(b : ℝ)⁻¹) * (dif a q * gQ (gr2 x h) a q.1))
      = ide a p * (gP (gr2 x h) a * (ide a q * gP (gr2 x h) a + (-(b : ℝ)⁻¹) * (dif a q * gQ (gr2 x h) a q.1)))
        + ide a q * (gP (gr2 x h) a * ((-(b : ℝ)⁻¹) * (dif a p * gQ (gr2 x h) a p.1)))
        + (b : ℝ)⁻¹ * ((b : ℝ)⁻¹ * (dif a p * dif a q * (gQ (gr2 x h) a p.1 * gQ (gr2 x h) a q.1))) := fun a => by ring
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ide_mul, sum_ide_mul, ← Finset.mul_sum, ← Finset.mul_sum, dif_comm q p]
  unfold gZm
  rw [← mul_assoc ((r : ℝ) + 1), mul_inv_cancel₀ hr, one_mul]
  ring

lemma cv_ipM (hb : 1 ≤ b) (hm : 1 ≤ m) (x : UU K b m r d) (p q : Pt K b) :
    dot (cvM x p) (cvM x q) = ide p q * tV x p + (b : ℝ)⁻¹ * tZm x p q
      + (r : ℝ) / ((r : ℝ) + 1) * (ide p q - (b : ℝ)⁻¹ * (1 - dif p q)) := by
  have hr : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [dot_sum_type]
  simp only [cvM, Sum.elim_inl, Sum.elim_inr]
  rw [dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right, cv_center hb, ← mul_assoc, ← mul_assoc, neg_mul_neg,
    cvA_sq, cv_rr_sq]
  congr 1
  have e : dot (fun i : Fin m × Pt K b => ide i.2 p * gP (gr2 x i.1) i.2 + (-(b : ℝ)⁻¹) * (dif i.2 p * gQ (gr2 x i.1) i.2 p.1))
      (fun i => ide i.2 q * gP (gr2 x i.1) i.2 + (-(b : ℝ)⁻¹) * (dif i.2 q * gQ (gr2 x i.1) i.2 q.1))
      = ide p q * ∑ h, gP (gr2 x h) p ^ 2 + (b : ℝ)⁻¹ * (((r : ℝ) + 1) * ∑ h, gZm (gr2 x h) p q) := by
    unfold NetPrice.dot
    rw [Fintype.sum_prod_type]
    simp only [cv_groupM]
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [e]
  unfold tV tZm
  field_simp

/-- Covariance error between the mirrored and the flat table. -/
noncomputable def cvDm (x : UU K b m r d) (p q : Pt K b) : ℝ := (b : ℝ)⁻¹ * (tZm x p q - z0m p q)

theorem cv_gramM (hb : 1 ≤ b) (hm : 1 ≤ m) {s β₁ g₁ β₀ g₀ : ℝ}
    (h1 : 2 * (s * β₁) = 2 * (s * β₀) + 1) (h2 : β₁ ^ 2 + g₁ ^ 2 = β₀ ^ 2 + g₀ ^ 2) (x : UU K b m 1 d) :
    gramD (fun p => cU (fun _ => (1 : ℝ)) (cvM x) s β₁ g₁ p) (fun p => cU (fun _ => (1 : ℝ)) (cvE x) s β₀ g₀ p)
      = ∑ p, ∑ q, cvDm x p q ^ 2 := by
  unfold gramD
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  congr 1
  rw [dot_cU, dot_cU, cv_ipM hb hm, cv_ipE, h2]
  unfold cvDm z0m Lr
  rw [mul_inv]
  push_cast
  linear_combination (((K : ℝ) - 1)⁻¹ * (b : ℝ)⁻¹ * dif p q) * h1

theorem cv_lowerE (hr : 1 ≤ r) {s β g : ℝ} (x : UU K b m r d) (c : Pt K b → ℝ) :
    (1 / 2 : ℝ) * ∑ a, c a ^ 2
      ≤ dot (fun i => ∑ a, c a * cU (fun _ => (1 : ℝ)) (cvE x) s β g a i)
          (fun i => ∑ a, c a * cU (fun _ => (1 : ℝ)) (cvE x) s β g a i) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hro : (1 / 2 : ℝ) ≤ rr r * rr r := by
    rw [cv_rr_sq, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have e1 : ∀ a : Pt K b, (∑ a', c a' * cU (fun _ => (1 : ℝ)) (cvE x) s β g a' (Sum.inl (Sum.inr a))) = rr r * c a := by
    intro a
    simp only [cU, cvE, Sum.elim_inl, Sum.elim_inr, one_mul]
    have : ∀ p : Pt K b, c p * (rr r * ide a p) = ide p a * (rr r * c p) := fun p => by
      rw [ide_comm]; ring
    simp only [this]
    rw [sum_ide_mul]
  set F : CvNx K b m → ℝ := fun i => ∑ a, c a * cU (fun _ => (1 : ℝ)) (cvE x) s β g a i with hF
  have h0 : dot F F = ∑ i, F i * F i := rfl
  have hge : ∀ i, 0 ≤ F i * F i := fun i => mul_self_nonneg _
  rw [h0, Fintype.sum_sum_type, Fintype.sum_sum_type (f := fun a₁ => F (Sum.inl a₁) * F (Sum.inl a₁))]
  have p1 : 0 ≤ ∑ i, F (Sum.inl (Sum.inl i)) * F (Sum.inl (Sum.inl i)) := Finset.sum_nonneg fun i _ => hge _
  have p2 : 0 ≤ ∑ i, F (Sum.inr i) * F (Sum.inr i) := Finset.sum_nonneg fun i _ => hge _
  have p3 : ∑ a : Pt K b, F (Sum.inl (Sum.inr a)) * F (Sum.inl (Sum.inr a)) = (rr r * rr r) * ∑ a : Pt K b, c a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hF]; simp only [e1]; ring
  have q1 : 0 ≤ ∑ a : Pt K b, c a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have q3 := mul_le_mul_of_nonneg_right hro q1
  linarith

lemma mo_cvDm (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (p q : Pt K b) : Mo (uuM K b m r d) (fun x => cvDm x p q) :=
  ((mo_tZm hK hb hd p q).sub (Mo.const _)).cmul _

/-- Squared pointwise error. -/
noncomputable def cvFm (x : UU K b m r d) : ℝ := 8 * ∑ p, ∑ q, cvDm x p q ^ 2

lemma cvFm_nonneg (x : UU K b m r d) : 0 ≤ cvFm x := by
  unfold cvFm
  have h1 : 0 ≤ ∑ p, ∑ q, cvDm x p q ^ 2 := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _
  positivity

lemma mo_cvFm (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) : Mo (uuM K b m r d) (fun x => cvFm x) :=
  (Mo.sum _ fun p => Mo.sum _ fun q => (mo_cvDm hK hb hd p q).pow 2).cmul 8

theorem cvFm_int (hK : 2 ≤ K) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : 0 < d) :
    ∫ x, cvFm x ∂uuM K b m 1 d ≤ 8 * ((K : ℝ) ^ 2 * cZ K 1) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hD := fun p q => (mo_cvDm (m := m) (r := 1) hK hb hd p q).pow 2
  have d1 : ∀ p q : Pt K b, ∫ x, cvDm x p q ^ 2 ∂uuM K b m 1 d ≤ (b : ℝ)⁻¹ ^ 2 * (cZ K 1 / m) := by
    intro p q
    unfold cvDm
    simp only [mul_pow]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (tZm_fluc hK hm hb hd p q) (by positivity)
  have s1 : ∫ x, ∑ p, ∑ q, cvDm x p q ^ 2 ∂uuM K b m 1 d
      = ∑ p : Pt K b, ∑ q : Pt K b, ∫ x, cvDm x p q ^ 2 ∂uuM K b m 1 d := by
    rw [integral_finsetSum _ fun p _ => (Mo.sum _ fun q => hD p q).int]
    exact Finset.sum_congr rfl fun p _ => integral_finsetSum _ fun q _ => (hD p q).int
  have hc : (Fintype.card (Pt K b) : ℝ) = (K : ℝ) * b := by simp [Pt]
  have t1 : ∫ x, ∑ p, ∑ q, cvDm x p q ^ 2 ∂uuM K b m 1 d ≤ (K : ℝ) ^ 2 * cZ K 1 / m := by
    rw [s1]
    calc _ ≤ ∑ _p : Pt K b, ∑ _q : Pt K b, (b : ℝ)⁻¹ ^ 2 * (cZ K 1 / m) :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => d1 p q
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
          field_simp
  unfold cvFm
  rw [integral_const_mul]
  calc _ ≤ 8 * ((K : ℝ) ^ 2 * cZ K 1 / m) := by linarith
    _ = _ := by ring

lemma cv_mcU {cT : UU K b m r d → Pt K b → CvNz K b m → ℝ} (h : ∀ p, Measurable fun x => cT x p) (s β g : ℝ) :
    Measurable fun (q : UU K b m r d × (CvNx K b m → ℝ)) (p : Pt K b) =>
      dot (cU (fun _ => (1 : ℝ)) (cT q.1) s β g p) q.2 :=
  Measurable.of_eval fun p => measurable_dot₂ ((cv_meas_cU h s β g p).comp measurable_fst) measurable_snd

end

theorem cov_mir {K : ℕ} (hK : 2 ≤ K) {tau : ℝ} (ht : 0 < tau) {m b d : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) (hd0 : 0 < d) :
    TVLe (((flM K b m 1 d).prod (gs (Pt K b))).map (tabMN tau (2 / tau) (1 / 2)))
      (((flM K b m 1 d).prod (gs (Pt K b))).map (tabE tau (2 / tau) (1 / 4)))
      (√(8 * ((K : ℝ) ^ 2 * cZ K 1)) / √m) := by
  have t1 : tau * (2 / tau * (1 / 2)) = 1 := by field_simp
  have t2 : tau * (2 / tau * (1 / 4)) = 1 / 2 := by field_simp; norm_num
  have h1 : 2 * (tau * (2 / tau * (1 / 2))) = 2 * (tau * (2 / tau * (1 / 4))) + 1 := by rw [t1, t2]; norm_num
  have h2 : (2 / tau * (1 / 2)) ^ 2 + (2 / tau * √(1 - (1 / 2) ^ 2)) ^ 2
      = (2 / tau * (1 / 4)) ^ 2 + (2 / tau * √(1 - (1 / 4) ^ 2)) ^ 2 := by
    rw [cv_rho_var _ (by norm_num) (by norm_num), cv_rho_var _ (by norm_num) (by norm_num)]
  have mM := cv_mcU (K := K) (b := b) (m := m) (r := 1) (d := d) (cT := fun x => cvM x) (fun p => measurable_cvM p)
    tau (2 / tau * (1 / 2)) (2 / tau * √(1 - (1 / 2) ^ 2))
  have mE := cv_mcU (K := K) (b := b) (m := m) (r := 1) (d := d) (cT := fun x => cvE x) (fun p => measurable_cvE p)
    tau (2 / tau * (1 / 4)) (2 / tau * √(1 - (1 / 4) ^ 2))
  rw [cv_transport hb (measurable_tabMN tau (2 / tau) (1 / 2)) mM fun q => funext fun p => cv_tabM hb tau _ _ q p,
    cv_transport hb (measurable_tabE tau (2 / tau) (1 / 4)) mE fun q => funext fun p => cv_tabE hb tau _ _ q p]
  have hx : ∀ x : UU K b m 1 d,
      TVLe ((gs (CvNx K b m)).map fun n (p : Pt K b) =>
          dot (cU (fun _ => (1 : ℝ)) (cvM x) tau (2 / tau * (1 / 2)) (2 / tau * √(1 - (1 / 2) ^ 2)) p) n)
        ((gs (CvNx K b m)).map fun n (p : Pt K b) =>
          dot (cU (fun _ => (1 : ℝ)) (cvE x) tau (2 / tau * (1 / 4)) (2 / tau * √(1 - (1 / 4) ^ 2)) p) n)
        (√(cvFm x)) := by
    intro x
    have h3 := tvLe_gramC (fun p => cU (fun _ => (1 : ℝ)) (cvM x) tau (2 / tau * (1 / 2)) (2 / tau * √(1 - (1 / 2) ^ 2)) p)
      (fun p => cU (fun _ => (1 : ℝ)) (cvE x) tau (2 / tau * (1 / 4)) (2 / tau * √(1 - (1 / 4) ^ 2)) p)
      (w := 1 / 2) (by norm_num) (cv_lowerE le_rfl x)
    refine h3.mono (Real.sqrt_le_sqrt (le_of_eq ?_))
    rw [cv_gramM hb hm h1 h2 x, cvFm]
    norm_num; ring
  obtain ⟨i1, i2⟩ := integral_sqrt_le (uuM K b m 1 d) (mo_cvFm (m := m) (r := 1) hK hb hd0).int cvFm_nonneg
  have h5 := tvLe_kernel (uuM K b m 1 d) (gs (CvNx K b m)) (gs (CvNx K b m)) mM mE i1 hx
  refine h5.mono (i2.trans ?_)
  rw [← Real.sqrt_div' _ (Nat.cast_nonneg m)]
  exact Real.sqrt_le_sqrt (cvFm_int hK hm hb hd0)

theorem mir_flat {K : ℕ} (hK : 2 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ tau : ℝ, 0 < tau → ∀ m b d : ℕ, 1 ≤ m → 1 ≤ b → (K - 1) * b ≤ d →
    TVLe ((flM K b m 1 d).map (tabM tau (2 / tau) (1 / 2))) ((flM K b m 1 d).map (tab false tau (2 / tau) (1 / 4))) (C / √m) := by
  obtain ⟨C1, hC1, H1⟩ := leaf_easy K 1 hK le_rfl
  refine ⟨√(8 * lenC 1) + √(8 * ((K : ℝ) ^ 2 * cZ K 1)) + C1, by positivity, fun tau ht m b d hm hb hd => ?_⟩
  have hd0 : 0 < d := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hd
  have a1 := leaf_mir hK le_rfl hm hb hd tau (2 / tau) (1 / 2)
  have a2 := cov_mir hK ht hm hb hd0
  have a3 := (H1 tau (2 / tau) (1 / 4) m b d hm hb hd).symm
  refine ((a1.trans a2).trans a3).mono (le_of_eq ?_)
  ring

end PubRecord
