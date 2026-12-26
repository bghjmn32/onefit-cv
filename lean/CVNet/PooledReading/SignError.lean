import CVNet.PooledReading.AllMoments
import CVNet.Comb
/-! # The error from the signs -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Pooled
open ScoreAux

/-- Gram matrix entry on the readout side: test points `i`, `i'` of fold `k`, summed over the
sources of fold `l`. -/
noncomputable def gramE (I : Inst.{u} κ) (q : SrcIx I) (k l : Fin κ.K) (i i' : Fin I.b) (x : I.Ω) : ℝ :=
  ∑ j ∈ q.a l, I.S.dtil κ.T q.w q.all x q.a (k, i) (l, j) * I.S.dtil κ.T q.w q.all x q.a (k, i') (l, j)

theorem am_gramE (I : Inst.{u} κ) (q : SrcIx I) (k l : Fin κ.K) {i i' : Fin I.b} (hi : i ∈ q.a k)
    (hi' : i' ∈ q.a k) : AM I.law (gramE I q k l i i') := by
  unfold gramE
  exact AM.sum _ fun j hj => (am_dtil I q (mem_srcPts.2 hi) (mem_srcPts.2 hj)).mul
    (am_dtil I q (mem_srcPts.2 hi') (mem_srcPts.2 hj))

theorem rpow_neg_two (I : Inst.{u} κ) (ε : ℝ) {e : ℝ} (he : e = -2) :
    I.n ^ (ε + e) = I.n ^ ε / I.n ^ 2 := by
  rw [Real.rpow_add I.n_pos, he, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg I.n_pos.le,
    Real.rpow_natCast, div_eq_mul_inv]

theorem gramE_sq (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (q : SrcIx I)
    (k l : Fin κ.K) (i i' : Fin I.b), i ∈ q.a k → i' ∈ q.a k →
      ∫ x, gramE I q k l i i' x ^ 2 ∂I.law
        ≤ (if i = i' then C * (q.h : ℝ) ^ 2 * (I.n ^ ε / I.n ^ 2) else 0) + C * q.h * (I.n ^ ε / I.n ^ 2) := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := (gram_dom.{u} (κ := κ)).moment 2 hε
  obtain ⟨C₄, hC₄0, hC₄⟩ := (dtil_dom.{u} (κ := κ)).moment 4 hε
  refine ⟨C₂ + C₄, by positivity, fun I q k l i i' hi hi' => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hh : (0 : ℝ) < q.h := by exact_mod_cast q.one_le
  set r : ℝ := I.n ^ ε / I.n ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have h1 : 0 ≤ (if i = i' then (C₂ + C₄) * (q.h : ℝ) ^ 2 * r else 0) := by split_ifs <;> positivity
  by_cases hkl : k = l
  ·
    have e : ∀ x, gramE I q k l i i' x ^ 2 = 0 := fun x => by
      have : gramE I q k l i i' x = 0 := by
        unfold gramE
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [dtil_same I q.w q.all x q.a (i := (k, i)) (j := (l, j)) hkl, zero_mul]
      rw [this]; norm_num
    simp only [e, integral_zero]
    positivity
  by_cases hii : i = i'
  ·
    subst hii
    have hp : ∀ x, gramE I q k l i i x ^ 2
        ≤ q.h * ∑ j ∈ q.a l, |I.S.dtil κ.T q.w q.all x q.a (k, i) (l, j)| ^ 4 := by
      intro x
      have h2 := sq_sum_le_card_mul_sum_sq (s := q.a l)
        (f := fun j => I.S.dtil κ.T q.w q.all x q.a (k, i) (l, j) * I.S.dtil κ.T q.w q.all x q.a (k, i) (l, j))
      rw [q.card_a l] at h2
      refine h2.trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs]; ring
    have hI4 : ∀ j ∈ q.a l, AM I.law fun x : I.Ω => |I.S.dtil κ.T q.w q.all x q.a (k, i) (l, j)| ^ 4 :=
      fun j hj => (am_dtil I q (mem_srcPts.2 hi) (mem_srcPts.2 hj)).abs.pow 4
    have h4 : ∀ j ∈ q.a l, ∫ x, |I.S.dtil κ.T q.w q.all x q.a (k, i) (l, j)| ^ 4 ∂I.law ≤ C₄ * r := by
      intro j hj
      have h := hC₄ I ⟨q, ⟨((k, i), (l, j)), hkl, mem_srcPts.2 hi, mem_srcPts.2 hj⟩⟩
      rwa [rpow_neg_two I ε (by norm_num)] at h
    have h5 : ∫ x, gramE I q k l i i x ^ 2 ∂I.law ≤ q.h * (q.h * (C₄ * r)) := by
      calc _ ≤ ∫ x, q.h * ∑ j ∈ q.a l, |I.S.dtil κ.T q.w q.all x q.a (k, i) (l, j)| ^ 4 ∂I.law :=
            integral_mono ((am_gramE I q k l hi hi).pow 2).integrable
              ((AM.sum _ hI4).const_mul _).integrable hp
        _ ≤ _ := by
            rw [integral_const_mul, integral_finsetSum _ fun j hj => (hI4 j hj).integrable]
            refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum h4).trans (le_of_eq ?_)) hh.le
            rw [Finset.sum_const, nsmul_eq_mul, q.card_a l]
    simp only [ite_true]
    refine h5.trans ?_
    have h6 : q.h * (q.h * (C₄ * r)) ≤ (C₂ + C₄) * (q.h : ℝ) ^ 2 * r := by
      have : 0 ≤ C₂ * (q.h : ℝ) ^ 2 * r := by positivity
      nlinarith
    have h7 : 0 ≤ (C₂ + C₄) * q.h * r := by positivity
    linarith
  ·
    have h := hC₂ I (q, ⟨((k, l), (i, i')), hkl, hii⟩)
    rw [rpow_neg_two I ε (by norm_num)] at h
    have e : ∀ x, gramE I q k l i i' x ^ 2 = q.h * |gramE I q k l i i' x / √(q.h : ℝ)| ^ 2 := fun x => by
      rw [sq_abs, div_pow, Real.sq_sqrt hh.le, mul_div_cancel₀ _ hh.ne']
    simp only [e, hii, ite_false, zero_add]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h hh.le).trans ?_
    have : 0 ≤ C₄ * q.h * r := by positivity
    have e2 : (q.h : ℝ) * (C₂ * (I.n ^ ε / I.n ^ 2)) = C₂ * q.h * r := by rw [hr]; ring
    rw [e2]
    linarith [add_mul (C₂ * (q.h : ℝ)) (C₄ * q.h) r, add_mul C₂ C₄ (q.h : ℝ)]

theorem sign_sq (I : Inst.{u} κ) (q : SrcIx I) (x : I.Ω) :
    signMean (fun e => (I.S.ChatSign κ.T q.h q.w q.all x q.a e - I.S.Chat κ.T q.h q.w q.all x q.a) ^ 2)
      ≤ (((I.b : ℝ) / q.h) ^ 2 / ((κ.K : ℝ) * I.b)) ^ 2 * (2 * ((κ.K : ℝ) ^ 2 *
          ∑ k : Fin κ.K, ∑ l : Fin κ.K, ∑ i ∈ q.a k, ∑ i' ∈ q.a k, gramE I q k l i i' x ^ 2)) := by
  have h0 := sign_var (srcPts q.a) (fun i j => I.S.dtil κ.T q.w q.all x q.a i j)
  have h1 := frob_le q.a (fun i j => I.S.dtil κ.T q.w q.all x q.a i j)
    fun i j h => dtil_same I q.w q.all x q.a h
  have e : ∀ e : Pt κ.K I.b → Bool,
      (I.S.ChatSign κ.T q.h q.w q.all x q.a e - I.S.Chat κ.T q.h q.w q.all x q.a) ^ 2
      = (((I.b : ℝ) / q.h) ^ 2 / ((κ.K : ℝ) * I.b)) ^ 2 *
        ((∑ i ∈ srcPts q.a, (∑ j ∈ srcPts q.a, sg (e j) * I.S.dtil κ.T q.w q.all x q.a i j)
            * (∑ j ∈ srcPts q.a, sg (e j) * I.S.dtil κ.T q.w q.all x q.a j i))
          - ∑ i ∈ srcPts q.a, ∑ j ∈ srcPts q.a,
              I.S.dtil κ.T q.w q.all x q.a i j * I.S.dtil κ.T q.w q.all x q.a j i) ^ 2 := by
    intro e
    unfold GDSpec.ChatSign GDSpec.Chat
    ring
  simp only [e]
  rw [signMean_eq, avg_const_mul, ← signMean_eq]
  refine mul_le_mul_of_nonneg_left (h0.trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)

theorem sign_L1 (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (q : SrcIx I),
    signMean (fun e => ∫ x, |I.S.ChatSign κ.T q.h q.w q.all x q.a e
        - I.S.Chat κ.T q.h q.w q.all x q.a| ∂I.law) ≤ C * I.n ^ ε * (1 / √(q.h : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := gramE_sq.{u} κ hε
  refine ⟨2 * C + 1, by positivity, fun I q => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hn1 : 1 ≤ I.n ^ ε := Real.one_le_rpow I.one_le_n hε.le
  have hh0 : (0 : ℝ) < q.h := by exact_mod_cast q.one_le
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have hK : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  set s : ℝ := √(q.h : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hh0
  have hs2 : s ^ 2 = q.h := Real.sq_sqrt hh0.le
  set r : ℝ := I.n ^ ε / I.n ^ 2 with hr
  have hf : ∀ e, AM I.law fun x : I.Ω =>
      I.S.ChatSign κ.T q.h q.w q.all x q.a e - I.S.Chat κ.T q.h q.w q.all x q.a := fun e =>
    am_sub (am_ChatSign I q e) (am_Chat I q)
  have hg : ∀ k l : Fin κ.K, ∀ i ∈ q.a k, ∀ i' ∈ q.a k, AM I.law fun x => gramE I q k l i i' x ^ 2 :=
    fun k l i hi i' hi' => (am_gramE I q k l hi hi').pow 2
  have hg2 : ∀ k l : Fin κ.K, ∀ i ∈ q.a k, AM I.law fun x => ∑ i' ∈ q.a k, gramE I q k l i i' x ^ 2 :=
    fun k l i hi => AM.sum _ (hg k l i hi)
  have hg3 : ∀ k l : Fin κ.K, AM I.law fun x => ∑ i ∈ q.a k, ∑ i' ∈ q.a k, gramE I q k l i i' x ^ 2 :=
    fun k l => AM.sum _ (hg2 k l)
  have hkl : ∀ k l : Fin κ.K, ∫ x, ∑ i ∈ q.a k, ∑ i' ∈ q.a k, gramE I q k l i i' x ^ 2 ∂I.law
      ≤ 2 * C * (q.h : ℝ) ^ 3 * r := by
    intro k l
    rw [integral_finsetSum _ fun i hi => (hg2 k l i hi).integrable]
    calc ∑ i ∈ q.a k, ∫ x, ∑ i' ∈ q.a k, gramE I q k l i i' x ^ 2 ∂I.law
        ≤ ∑ _i ∈ q.a k, (C * (q.h : ℝ) ^ 2 * r + q.h * (C * q.h * r)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [integral_finsetSum _ fun i' hi' => (hg k l i hi i' hi').integrable]
          refine (Finset.sum_le_sum fun i' hi' => hC I q k l i i' hi hi').trans (le_of_eq ?_)
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hi, Finset.sum_const, nsmul_eq_mul,
            q.card_a k]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, q.card_a k]; ring
  have hall : ∫ x, ∑ k : Fin κ.K, ∑ l : Fin κ.K, ∑ i ∈ q.a k, ∑ i' ∈ q.a k, gramE I q k l i i' x ^ 2 ∂I.law
      ≤ κ.K * (κ.K * (2 * C * (q.h : ℝ) ^ 3 * r)) := by
    rw [integral_finsetSum _ fun k _ => (AM.sum _ fun l _ => hg3 k l).integrable]
    refine (Finset.sum_le_sum (g := fun _ => κ.K * (2 * C * (q.h : ℝ) ^ 3 * r)) fun k _ => ?_).trans
      (le_of_eq ?_)
    · rw [integral_finsetSum _ fun l _ => (hg3 k l).integrable]
      refine (Finset.sum_le_sum fun l _ => hkl k l).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hsq : signMean (fun e => ∫ x, (I.S.ChatSign κ.T q.h q.w q.all x q.a e
      - I.S.Chat κ.T q.h q.w q.all x q.a) ^ 2 ∂I.law) ≤ 4 * C * I.n ^ ε / q.h := by
    rw [signMean_eq, avg_integral _ _ fun e _ => ((hf e).pow 2).integrable]
    calc _ ≤ ∫ x, (((I.b : ℝ) / q.h) ^ 2 / ((κ.K : ℝ) * I.b)) ^ 2 * (2 * ((κ.K : ℝ) ^ 2 *
          ∑ k : Fin κ.K, ∑ l : Fin κ.K, ∑ i ∈ q.a k, ∑ i' ∈ q.a k, gramE I q k l i i' x ^ 2)) ∂I.law := by
          refine integral_mono (avg_integrable _ _ fun e _ => ((hf e).pow 2).integrable)
            ((((AM.sum _ fun k _ => AM.sum _ fun l _ => hg3 k l).const_mul _).const_mul _).const_mul _).integrable
            fun x => ?_
          have h := sign_sq I q x
          rwa [signMean_eq] at h
      _ ≤ (((I.b : ℝ) / q.h) ^ 2 / ((κ.K : ℝ) * I.b)) ^ 2 * (2 * ((κ.K : ℝ) ^ 2 *
          (κ.K * (κ.K * (2 * C * (q.h : ℝ) ^ 3 * r))))) := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hall ?_) ?_) ?_ <;> positivity
      _ = _ := by
          rw [hr, show I.n ^ 2 = ((κ.K : ℝ) * I.b) ^ 2 from rfl]
          field_simp
          ring
  calc signMean (fun e => ∫ x, |I.S.ChatSign κ.T q.h q.w q.all x q.a e
        - I.S.Chat κ.T q.h q.w q.all x q.a| ∂I.law)
      ≤ signMean (fun e => s / 2 * (∫ x, (I.S.ChatSign κ.T q.h q.w q.all x q.a e
        - I.S.Chat κ.T q.h q.w q.all x q.a) ^ 2 ∂I.law) + 1 / s / 2) := by
        rw [signMean_eq, signMean_eq]
        refine avg_mono fun e _ => (abs_le_of_sq (hf e) hs0).trans (le_of_eq ?_)
        ring
    _ = s / 2 * signMean (fun e => ∫ x, (I.S.ChatSign κ.T q.h q.w q.all x q.a e
        - I.S.Chat κ.T q.h q.w q.all x q.a) ^ 2 ∂I.law) + 1 / s / 2 := by
        simp only [signMean_eq]
        rw [avg_add, avg_const_mul, avg_const ⟨fun _ => true, Finset.mem_univ _⟩]
    _ ≤ s / 2 * (4 * C * I.n ^ ε / q.h) + 1 / s / 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity)) le_rfl
    _ = (2 * (C * I.n ^ ε) + 1 / 2) * (1 / s) := by
        rw [← hs2]; field_simp
        ring
    _ ≤ (2 * C + 1) * I.n ^ ε * (1 / s) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ C * I.n ^ ε := by positivity
        nlinarith

end Pooled
end CVNet
