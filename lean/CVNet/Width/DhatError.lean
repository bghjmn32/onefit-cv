import CVNet.Conds
import CVNet.StatV
/-! # First-order error of `D̂` and of the quadratic form of the deletion table -/

open MeasureTheory ProbabilityTheory Finset
open CVNet.ScoreAux

namespace CVNet
universe u

theorem wid_dhat_gen (K : ℕ) (hK : 2 ≤ K) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : ℕ) (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVArray Z K b) (Λ : ℝ), 2 ≤ b → A.Stab P M Λ →
        ∫ x, |A.Dhat x - A.Dn P| ∂sampleLaw K b P ≤ C * Λ / √((K : ℝ) * b) := by
  obtain ⟨C₁, hC₁, H₁⟩ := condVar_L2.{u} K hK M
  refine ⟨K * (16 * M ^ 4 + 1 + 4 * M ^ 2) + (C₁ + 1) / 2, by positivity, fun b Z _ P _ A Λ hb hS => ?_⟩
  have hM := hS.bdd
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hf1 := A.integral_Dfold_sub P hM hK hb
  have hc := H₁ b Z P A Λ hb hS
  set n : ℝ := (K : ℝ) * b with hn
  have hn0 : 0 < n := by positivity
  set s : ℝ := √n with hs
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn0.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr hn0
  have hΛ : 0 ≤ Λ := zero_le_one.trans hS.one_le
  have h1s : 1 / s ≤ Λ / s := div_le_div_of_nonneg_right hS.one_le hs0.le
  have bcV : ∀ k, BM fun x => A.condVar P x k ∅ := fun k => A.bm_condVar P hM k ∅
  have L : ∀ (f : (Pt K b → Z) → ℝ) (C : ℝ), BM f → ∫ x, f x ^ 2 ∂sampleLaw K b P ≤ C * Λ / n →
      ∫ x, |f x| ∂sampleLaw K b P ≤ (C + 1) / 2 * Λ / s := by
    intro f C hf h
    refine (integral_abs_le_of_sq hf hs0).trans ?_
    have e : s * (C * Λ / n) = C * (Λ / s) := by rw [← hs2]; field_simp
    have := mul_le_mul_of_nonneg_left h hs0.le
    have e' : (C + 1) / 2 * Λ / s = (C * (Λ / s) + Λ / s) / 2 := by ring
    rw [e']
    linarith
  have bt1 : ∀ k, BM fun x => A.Dfold x k - A.condVar P x k ∅ := fun k => (A.bm_Dfold hM k).sub (bcV k)
  have bt2 : ∀ k, BM fun x => A.condVar P x k ∅ - ∫ y, A.condVar P y k ∅ ∂sampleLaw K b P := fun k =>
    (bcV k).sub (BM.const _)
  have hx : ∀ x, A.Dhat x - A.Dn P = (∑ k, ((A.Dfold x k - A.condVar P x k ∅)
      + (A.condVar P x k ∅ - ∫ y, A.condVar P y k ∅ ∂sampleLaw K b P))) / K := by
    intro x
    rw [A.Dhat_eq]
    unfold CVArray.Dn
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [hx, abs_div, abs_of_pos hK0]
  rw [integral_div, div_le_iff₀ hK0]
  have hk : ∀ k, ∫ x, |(A.Dfold x k - A.condVar P x k ∅)
      + (A.condVar P x k ∅ - ∫ y, A.condVar P y k ∅ ∂sampleLaw K b P)| ∂sampleLaw K b P
      ≤ (K * (16 * M ^ 4 + 1 + 4 * M ^ 2) + (C₁ + 1) / 2) * Λ / s := by
    intro k
    have h1 := integral_mono (μ := sampleLaw K b P) ((bt1 k).add (bt2 k)).abs.integrable
      ((bt1 k).abs.add (bt2 k).abs).integrable fun x => abs_add_le _ _
    rw [integral_add (bt1 k).abs.integrable (bt2 k).abs.integrable] at h1
    have h2 := L _ C₁ (bt2 k) (hc k)
    have h3 : K * (16 * M ^ 4 + 1 + 4 * M ^ 2) / s ≤ K * (16 * M ^ 4 + 1 + 4 * M ^ 2) * Λ / s :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hS.one_le) hs0.le
    have e : (K * (16 * M ^ 4 + 1 + 4 * M ^ 2) + (C₁ + 1) / 2) * Λ / s
        = K * (16 * M ^ 4 + 1 + 4 * M ^ 2) * Λ / s + (C₁ + 1) / 2 * Λ / s := by ring
    rw [e]
    linarith [hf1 k]
  refine ((integral_abs_sum_le _ fun k _ => (bt1 k).add (bt2 k)).trans
    (Finset.sum_le_sum fun k _ => hk k)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)

/-- Deletion difference of the risk, `r_{kq} = R_k - R_k^{(-q)}`. -/
noncomputable def wid_rk (x : Pt K b → Z) (k : Fin K) (q : Pt K b) : ℝ := A.risk P x k ∅ - A.risk P x k {q}

theorem wid_del_eq (x : Pt K b → Z) {p q : Pt K b} (h : p.1 ≠ q.1) :
    A.delTable x p q = A.Delta P x p q + A.wid_rk P x p.1 q := by
  simp only [delTable, Delta, wid_rk, h, ite_false, dJ, J, insert_empty_eq]
  ring

variable [IsProbabilityMeasure P] {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
include hM

theorem wid_bm_rk (k : Fin K) (q : Pt K b) : BM fun x => A.wid_rk P x k q :=
  (A.bm_risk P hM k ∅).sub (A.bm_risk P hM k {q})

omit [IsProbabilityMeasure P] in
theorem wid_bm_Qd : BM fun x => Qform (A.delTable x) :=
  (BM.sum _ fun p _ => BM.sum _ fun q _ => BM.ite _
    (fun _ => (A.bm_delTable hM p q).mul (A.bm_delTable hM q p)) fun _ => BM.const 0).div_const _

omit hM in
theorem wid_Qd_sub (hK : 2 ≤ K) (hb : 2 ≤ b) {Λ Λ' : ℝ} (hS : A.Stab P M Λ)
    (hr : ∀ k : Fin K, ∑ q : Pt K b, ∫ x, A.wid_rk P x k q ^ 2 ∂sampleLaw K b P ≤ Λ' / ((K : ℝ) * b)) :
    ∫ x, |Qform (A.delTable x) - Qform (A.Delta P x)| ∂sampleLaw K b P
      ≤ (2 * Λ' + Λ) / √((K : ℝ) * b) := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hK0 : (0 : ℝ) < K := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  set n : ℝ := (K : ℝ) * b with hn
  have hn0 : 0 < n := by positivity
  set s : ℝ := √n with hs
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn0.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr hn0
  have hs1 : 1 ≤ s := by nlinarith
  have hΛ : 0 ≤ Λ := zero_le_one.trans hS.one_le
  have hcard : ((univ : Finset (Pt K b)).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  have br : ∀ k q, BM fun x => A.wid_rk P x k q := A.wid_bm_rk P hS.bdd
  have bΔ : ∀ p q, BM fun x => A.Delta P x p q := A.bm_Delta P hS.bdd
  set ρ : Fin K → Pt K b → ℝ := fun k q => ∫ x, A.wid_rk P x k q ^ 2 ∂sampleLaw K b P with hρ
  have hρ0 : ∀ k q, 0 ≤ ρ k q := fun k q => integral_nonneg fun x => sq_nonneg _
  set t : Pt K b → Pt K b → (Pt K b → Z) → ℝ := fun p q x => if p.1 = q.1 then 0 else
    A.wid_rk P x q.1 p * A.Delta P x p q + A.wid_rk P x p.1 q * A.Delta P x q p
      + A.wid_rk P x p.1 q * A.wid_rk P x q.1 p with ht
  have bt : ∀ p q, BM (t p q) := fun p q => BM.ite _ (fun _ => (((br q.1 p).mul (bΔ p q)).add
    ((br p.1 q).mul (bΔ q p))).add ((br p.1 q).mul (br q.1 p))) fun _ => BM.const 0
  have hx : ∀ x, Qform (A.delTable x) - Qform (A.Delta P x) = (∑ p, ∑ q, t p q x) / n := by
    intro x
    unfold Qform
    rw [← hn, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [ht]
    by_cases h : p.1 = q.1
    · simp [h]
    · simp only [h, ite_false]
      rw [A.wid_del_eq P x h, A.wid_del_eq P x (Ne.symm h)]
      ring
  have hone : ∀ p q, ∫ x, |t p q x| ∂sampleLaw K b P ≤ s * ρ p.1 q + s * ρ q.1 p + Λ / (n * s) := by
    intro p q
    have h1 := hρ0 p.1 q
    have h2 := hρ0 q.1 p
    by_cases h : p.1 = q.1
    · simp only [ht, h, ite_true, abs_zero, integral_zero]
      have := hρ0 q.1 q
      positivity
    · have d1 := A.integral_Delta_sq P hK hb hS h
      have d2 := A.integral_Delta_sq P hK hb hS (Ne.symm h)
      rw [← hn] at d1 d2
      have m1 := integral_abs_mul_le (μ := sampleLaw K b P) (br q.1 p) (bΔ p q) hs0
      have m2 := integral_abs_mul_le (μ := sampleLaw K b P) (br p.1 q) (bΔ q p) hs0
      have m3 := integral_abs_mul_le (μ := sampleLaw K b P) (br p.1 q) (br q.1 p) one_pos
      have e3 : Λ / n / s = Λ / (n * s) := by rw [div_div]
      have c1 := div_le_div_of_nonneg_right d1 hs0.le
      have c2 := div_le_div_of_nonneg_right d2 hs0.le
      rw [e3] at c1 c2
      rw [one_mul, div_one] at m3
      change _ ≤ (s * ρ q.1 p + _) / 2 at m1
      change _ ≤ (s * ρ p.1 q + _) / 2 at m2
      change _ ≤ (ρ p.1 q + ρ q.1 p) / 2 at m3
      have g1 : ρ p.1 q ≤ s * ρ p.1 q := le_mul_of_one_le_left h1 hs1
      have g2 : ρ q.1 p ≤ s * ρ q.1 p := le_mul_of_one_le_left h2 hs1
      have b1 := ((br q.1 p).mul (bΔ p q)).abs
      have b2 := ((br p.1 q).mul (bΔ q p)).abs
      have b3 := ((br p.1 q).mul (br q.1 p)).abs
      have hpt : ∀ x, |t p q x| ≤ |A.wid_rk P x q.1 p * A.Delta P x p q|
          + |A.wid_rk P x p.1 q * A.Delta P x q p| + |A.wid_rk P x p.1 q * A.wid_rk P x q.1 p| := by
        intro x
        simp only [ht, h, ite_false]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have h3 := integral_mono (μ := sampleLaw K b P) (bt p q).abs.integrable ((b1.add b2).add b3).integrable hpt
      rw [integral_add (b1.add b2).integrable b3.integrable, integral_add b1.integrable b2.integrable] at h3
      linarith
  have hS1 : ∑ p : Pt K b, ∑ q : Pt K b, ρ p.1 q ≤ Λ' := by
    have h1 : ∑ p : Pt K b, ∑ q : Pt K b, ρ p.1 q = b * ∑ k : Fin K, ∑ q : Pt K b, ρ k q := by
      rw [Fintype.sum_prod_type]
      simp [Finset.mul_sum]
    rw [h1]
    calc (b : ℝ) * ∑ k : Fin K, ∑ q : Pt K b, ρ k q ≤ b * ∑ _k : Fin K, Λ' / n :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hr k) hb0.le
      _ = Λ' := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn]
          field_simp
  have hS2 : ∑ p : Pt K b, ∑ q : Pt K b, ρ q.1 p ≤ Λ' := by
    rw [Finset.sum_comm]; exact hS1
  have h2 : ∫ x, |∑ p, ∑ q, t p q x| ∂sampleLaw K b P ≤ 2 * s * Λ' + n * (n * (Λ / (n * s))) := by
    refine (integral_abs_sum_le _ fun p _ => BM.sum _ fun q _ => bt p q).trans ?_
    refine (Finset.sum_le_sum fun p _ => (integral_abs_sum_le _ fun q _ => bt p q).trans
      (Finset.sum_le_sum fun q _ => hone p q)).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
    have := mul_le_mul_of_nonneg_left hS1 hs0.le
    have := mul_le_mul_of_nonneg_left hS2 hs0.le
    linarith
  simp only [hx, abs_div, abs_of_pos hn0]
  rw [integral_div, div_le_iff₀ hn0]
  refine h2.trans (le_of_eq ?_)
  rw [← hs2]
  field_simp

end CVArray

theorem wid_risk_sq (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (k : Fin κ.K),
    ∑ q : Pt κ.K I.b, ∫ x, I.cv.wid_rk I.P x k q ^ 2 ∂I.law ≤ C * I.n ^ ε / I.n := by
  obtain ⟨Kr, hKr, h⟩ := risk_grp1_dom.{u} (κ := κ)
  have hKr' := hKr.reindex (ι' := fun I : Inst.{u} κ => Fin κ.K) (fun I k => (k, ∅))
  have hd : Dom (ι := fun I : Inst.{u} κ => Fin κ.K)
      (fun I k x => √(∑ r : Pt κ.K I.b, del r (I.cv.risk I.P x k) ∅ ^ 2)) (-1 / 2) := by
    refine Dom.mono (ι := fun I : Inst.{u} κ => Fin κ.K) hKr' fun I k x => ?_
    have h1 := (h I k ∅ x).1
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg h1]
    exact sqrt_sum_sq_le_of_dual univ _ h1 ((h I k ∅ x).2 _)
  obtain ⟨C, hC, hle⟩ := moment_sum (ι := fun I : Inst.{u} κ => Fin κ.K)
    (F := fun I : Inst.{u} κ => Pt κ.K I.b)
    (fun I k r x => del r (I.cv.risk I.P x k) ∅)
    (fun I k r => by
      have h := (I.am_risk k ∅).add ((I.am_risk k (insert r ∅)).const_mul (-1))
      have e : (fun x => del r (I.cv.risk I.P x k) ∅)
          = fun x => I.cv.risk I.P x k ∅ + (-1) * I.cv.risk I.P x k (insert r ∅) := by
        funext x; simp only [del]; ring
      rw [e]; exact h) hd hε
  refine ⟨C, hC, fun I k => ?_⟩
  have h1 := hle I k
  have e2 : C * I.n ^ (ε + 2 * (-1 / 2)) = C * I.n ^ ε / I.n := by
    have : ε + 2 * (-1 / 2) = ε + ((-1 : ℤ) : ℝ) := by push_cast; ring
    rw [this, npow_split, zpow_neg_one, mul_div_assoc, div_eq_mul_inv]
  rw [e2] at h1
  exact h1

theorem wid_rate {κ : Const} (I : Inst.{u} κ) (c ε : ℝ) :
    c * I.n ^ ε / √((κ.K : ℝ) * I.b) = c * I.n ^ (-(1 / 2 : ℝ) + ε) := by
  have hn : 0 < I.n := I.n_pos
  change c * I.n ^ ε / √(I.n) = _
  rw [Real.sqrt_eq_rpow, Real.rpow_add hn, Real.rpow_neg hn.le]
  field_simp

end CVNet
