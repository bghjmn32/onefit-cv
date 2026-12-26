import CVNet.PooledReading.AllMoments
/-! # The linearisation error of the correction -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Pooled
open ScoreAux

/-- Index of a cross-fold pair of sources. -/
abbrev PairIx (I : Inst.{u} κ) := Σ q : SrcIx I, {p : Pt κ.K I.b × Pt κ.K I.b //
  p.1.1 ≠ p.2.1 ∧ p.1 ∈ srcPts q.a ∧ p.2 ∈ srcPts q.a}

/-- Swap the two sources of a pair. -/
def PairIx.swap {I : Inst.{u} κ} (q : PairIx I) : PairIx I :=
  ⟨q.1, ⟨(q.2.1.2, q.2.1.1), q.2.2.1.symm, q.2.2.2.2, q.2.2.2.1⟩⟩

theorem prod_sub_dom : Dom (ι := fun I : Inst.{u} κ => PairIx I)
    (fun I q x => (I.S.dtil κ.T q.1.w q.1.all x q.1.a q.2.1.1 q.2.1.2
        * I.S.dtil κ.T q.1.w q.1.all x q.1.a q.2.1.2 q.2.1.1
      - I.cv.delTable x q.2.1.1 q.2.1.2 * I.cv.delTable x q.2.1.2 q.2.1.1) / √((q.1.h : ℝ) / I.b)) (-1) := by
  have h1 := (dtil_sub_dom.{u} (κ := κ)).mul ((dtil_dom.{u} (κ := κ)).reindex fun _ q => PairIx.swap q)
  have h2 := ((delTable_dom.{u} (κ := κ)).reindex (ι' := fun I => PairIx I) fun _ q => q.2.1).mul
    ((dtil_sub_dom.{u} (κ := κ)).reindex fun _ q => PairIx.swap q)
  refine ((h1.add h2).mono_exp (a' := -1) (by norm_num)).mono fun I q x => le_of_eq ?_
  congr 1
  simp only [PairIx.swap]
  ring

theorem line_L1 (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (q : SrcIx I),
    ∫ x, |I.S.Chat κ.T q.h q.w q.all x q.a - QA I q.h q.a x| ∂I.law
      ≤ C * I.n ^ ε * √((q.h : ℝ) / I.b) := by
  obtain ⟨C, hC0, hC⟩ := (prod_sub_dom.{u} (κ := κ)).moment 1 hε
  refine ⟨C, hC0, fun I q => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hh : (0 : ℝ) < q.h := by exact_mod_cast q.one_le
  have hb : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have hK : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  set ρ : ℝ := √((q.h : ℝ) / I.b) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  set c : ℝ := C * I.n ^ (ε + (1 : ℕ) * (-1 : ℝ)) * ρ with hc
  have hc0 : 0 ≤ c := by positivity
  let G : Pt κ.K I.b → Pt κ.K I.b → I.Ω → ℝ := fun i j x =>
    I.S.dtil κ.T q.w q.all x q.a i j * I.S.dtil κ.T q.w q.all x q.a j i
      - if i.1 = j.1 then 0 else I.cv.delTable x i j * I.cv.delTable x j i
  have hGam : ∀ i ∈ srcPts q.a, ∀ j ∈ srcPts q.a, AM I.law (G i j) := by
    intro i hi j hj
    refine am_sub ((am_dtil I q hi hj).mul (am_dtil I q hj hi)) ?_
    by_cases h : i.1 = j.1
    · simp only [h, ite_true]; exact AM.const 0
    · simp only [h, ite_false]; exact (am_del I i j).mul (am_del I j i)
  have hG : ∀ i ∈ srcPts q.a, ∀ j ∈ srcPts q.a, ∫ x, |G i j x| ∂I.law ≤ c := by
    intro i hi j hj
    by_cases h : i.1 = j.1
    · have e : ∀ x, |G i j x| = 0 := fun x => by
        simp only [G, h, ite_true, dtil_same I q.w q.all x q.a h, zero_mul, sub_zero, abs_zero]
      simp only [e, integral_zero]; exact hc0
    · have h1 := hC I ⟨q, ⟨(i, j), h, hi, hj⟩⟩
      simp only [pow_one] at h1
      have e : ∀ x, |G i j x| = ρ * |(I.S.dtil κ.T q.w q.all x q.a i j * I.S.dtil κ.T q.w q.all x q.a j i
          - I.cv.delTable x i j * I.cv.delTable x j i) / ρ| := fun x => by
        simp only [G, h, ite_false]
        rw [abs_div, abs_of_pos hρ0, mul_div_cancel₀ _ hρ0.ne']
      simp only [e]
      rw [integral_const_mul, hc, mul_comm _ ρ]
      exact mul_le_mul_of_nonneg_left h1 hρ0.le
  have hx : ∀ x, I.S.Chat κ.T q.h q.w q.all x q.a - QA I q.h q.a x
      = ((I.b : ℝ) / q.h) ^ 2 / ((κ.K : ℝ) * I.b) * ∑ i ∈ srcPts q.a, ∑ j ∈ srcPts q.a, G i j x := by
    intro x
    simp only [G, Finset.sum_sub_distrib]
    unfold GDSpec.Chat QA
    ring
  have hcoef : 0 ≤ ((I.b : ℝ) / q.h) ^ 2 / ((κ.K : ℝ) * I.b) := by positivity
  simp only [hx, abs_mul, abs_of_nonneg hcoef]
  rw [integral_const_mul]
  have hs : ∫ x, |∑ i ∈ srcPts q.a, ∑ j ∈ srcPts q.a, G i j x| ∂I.law ≤ (κ.K * q.h) * ((κ.K * q.h) * c) := by
    refine (abs_sum_le _ fun i hi => AM.sum _ fun j hj => hGam i hi j hj).trans ?_
    calc ∑ i ∈ srcPts q.a, ∫ x, |∑ j ∈ srcPts q.a, G i j x| ∂I.law
        ≤ ∑ _i ∈ srcPts q.a, (κ.K * q.h) * c := by
          refine Finset.sum_le_sum fun i hi => (abs_sum_le _ fun j hj => hGam i hi j hj).trans ?_
          refine (Finset.sum_le_sum fun j hj => hG i hi j hj).trans (le_of_eq ?_)
          rw [Finset.sum_const, nsmul_eq_mul, card_srcPts q.card_a]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_srcPts q.card_a]
  refine (mul_le_mul_of_nonneg_left hs hcoef).trans (le_of_eq ?_)
  have hpow : I.n ^ (ε + (1 : ℕ) * (-1 : ℝ)) = I.n ^ ε / ((κ.K : ℝ) * I.b) := by
    rw [Nat.cast_one, one_mul, Real.rpow_add hn, Real.rpow_neg_one]; rfl
  rw [hc, hpow]
  field_simp

end Pooled
end CVNet
