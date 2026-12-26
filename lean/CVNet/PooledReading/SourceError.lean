import CVNet.PooledReading.AllMoments
import CVNet.Comb
/-! # The error from sampling the sources -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Pooled
open ScoreAux

theorem prod_del_dom : Dom (ι := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b)
    (fun I q x => I.cv.delTable x q.1 q.2 * I.cv.delTable x q.2 q.1) (-1) := by
  have h1 := delTable_dom.{u} (κ := κ)
  have h2 := h1.reindex (ι' := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b) fun _ q => (q.2, q.1)
  have h3 := h1.mul h2
  exact h3.mono_exp (by norm_num)

theorem design_sq (I : Inst.{u} κ) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b) (x : I.Ω) :
    srcMean h (fun a => (QA I h a x - Qform (I.cv.delTable x)) ^ 2)
      ≤ 4 / h * ∑ i : Pt κ.K I.b, ∑ j : Pt κ.K I.b,
          if i.1 = j.1 then 0 else (I.cv.delTable x i j * I.cv.delTable x j i) ^ 2 := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have hK : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  have h0 := src_var (K := κ.K) (b := I.b) hh hb (fun i j => I.cv.delTable x i j * I.cv.delTable x j i)
  have e : ∀ a : Fin κ.K → Finset (Fin I.b), (QA I h a x - Qform (I.cv.delTable x)) ^ 2
      = (((κ.K : ℝ) * I.b) ^ 2)⁻¹ * (((I.b : ℝ) / h) ^ 2 * (∑ i ∈ srcPts a, ∑ j ∈ srcPts a,
          if i.1 = j.1 then 0 else I.cv.delTable x i j * I.cv.delTable x j i)
        - ∑ i, ∑ j, if i.1 = j.1 then 0 else I.cv.delTable x i j * I.cv.delTable x j i) ^ 2 := by
    intro a
    unfold QA Qform
    rw [← sub_div, div_pow, div_eq_inv_mul]
  simp only [e]
  rw [srcMean_eq, avg_const_mul, ← srcMean_eq]
  refine (mul_le_mul_of_nonneg_left h0 (by positivity)).trans (le_of_eq ?_)
  field_simp

theorem design_L1 (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (h : ℕ),
    1 ≤ h → h ≤ I.b →
      srcMean h (fun a => ∫ x, |QA I h a x - Qform (I.cv.delTable x)| ∂I.law)
        ≤ C * I.n ^ ε * (1 / √(h : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := (prod_del_dom.{u} (κ := κ)).moment 2 hε
  refine ⟨4 * C + 1, by positivity, fun I h hh hb => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hn1 : 1 ≤ I.n ^ ε := Real.one_le_rpow I.one_le_n hε.le
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  set s : ℝ := √(h : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hh0
  have hs2 : s ^ 2 = h := Real.sq_sqrt hh0.le
  have hf : ∀ a, AM I.law fun x : I.Ω => QA I h a x - Qform (I.cv.delTable x) := fun a =>
    am_sub (am_QA I h a) (am_Qform I)
  have hP : ∀ i j : Pt κ.K I.b, AM I.law fun x : I.Ω =>
      if i.1 = j.1 then 0 else (I.cv.delTable x i j * I.cv.delTable x j i) ^ 2 := by
    intro i j
    by_cases h : i.1 = j.1
    · simp only [h, ite_true]; exact AM.const 0
    · simp only [h, ite_false]; exact ((am_del I i j).mul (am_del I j i)).pow 2
  have hpow : I.n ^ (ε + (2 : ℕ) * (-1 : ℝ)) = I.n ^ ε / I.n ^ 2 := by
    rw [Real.rpow_add hn, show ((2 : ℕ) : ℝ) * (-1 : ℝ) = -((2 : ℕ) : ℝ) by ring, Real.rpow_neg hn.le,
      Real.rpow_natCast, div_eq_mul_inv]
  have hSI : ∫ x, ∑ i : Pt κ.K I.b, ∑ j : Pt κ.K I.b,
      (if i.1 = j.1 then 0 else (I.cv.delTable x i j * I.cv.delTable x j i) ^ 2) ∂I.law ≤ C * I.n ^ ε := by
    rw [integral_finsetSum _ fun i _ => (AM.sum _ fun j _ => hP i j).integrable]
    calc ∑ i : Pt κ.K I.b, ∫ x, ∑ j : Pt κ.K I.b,
          (if i.1 = j.1 then 0 else (I.cv.delTable x i j * I.cv.delTable x j i) ^ 2) ∂I.law
        ≤ ∑ _i : Pt κ.K I.b, I.n * (C * (I.n ^ ε / I.n ^ 2)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => (hP i j).integrable]
          refine (Finset.sum_le_sum (g := fun _ => C * (I.n ^ ε / I.n ^ 2)) fun j _ => ?_).trans (le_of_eq ?_)
          · by_cases h : i.1 = j.1
            · simp only [h, ite_true, integral_zero]; positivity
            · simp only [h, ite_false]
              have h1 := hC I (i, j)
              simp only [sq_abs] at h1
              rwa [hpow] at h1
          · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, CondsAux.card_pt]
      _ = C * I.n ^ ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, CondsAux.card_pt]
          field_simp
  have hsq : srcMean h (fun a => ∫ x, (QA I h a x - Qform (I.cv.delTable x)) ^ 2 ∂I.law)
      ≤ 4 / h * (C * I.n ^ ε) := by
    rw [srcMean_eq, avg_integral _ _ fun a _ => ((hf a).pow 2).integrable]
    calc _ ≤ ∫ x, 4 / h * ∑ i : Pt κ.K I.b, ∑ j : Pt κ.K I.b,
          (if i.1 = j.1 then 0 else (I.cv.delTable x i j * I.cv.delTable x j i) ^ 2) ∂I.law := by
          refine integral_mono (avg_integrable _ _ fun a _ => ((hf a).pow 2).integrable)
            ((AM.sum _ fun i _ => AM.sum _ fun j _ => hP i j).const_mul _).integrable fun x => ?_
          exact design_sq I hh hb x
      _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hSI (by positivity)
  calc srcMean h (fun a => ∫ x, |QA I h a x - Qform (I.cv.delTable x)| ∂I.law)
      ≤ srcMean h (fun a => s / 2 * (∫ x, (QA I h a x - Qform (I.cv.delTable x)) ^ 2 ∂I.law) + 1 / s / 2) := by
        rw [srcMean_eq, srcMean_eq]
        refine avg_mono fun a _ => (abs_le_of_sq (hf a) hs0).trans (le_of_eq ?_)
        ring
    _ = s / 2 * srcMean h (fun a => ∫ x, (QA I h a x - Qform (I.cv.delTable x)) ^ 2 ∂I.law) + 1 / s / 2 := by
        simp only [srcMean_eq]
        rw [avg_add, avg_const_mul, avg_const (srcs_nonempty hb)]
    _ ≤ s / 2 * (4 / h * (C * I.n ^ ε)) + 1 / s / 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity)) le_rfl
    _ = (2 * (C * I.n ^ ε) + 1 / 2) * (1 / s) := by
        rw [← hs2]; field_simp
        ring
    _ ≤ (4 * C + 1) * I.n ^ ε * (1 / s) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ C * I.n ^ ε := by positivity
        nlinarith

end Pooled
end CVNet
