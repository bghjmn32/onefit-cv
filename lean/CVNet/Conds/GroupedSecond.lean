import CVNet.Conds.HeldOutPoint
/-! # Grouped second-order bound for the centred loss at the test point -/

open MeasureTheory Finset

namespace CVNet
namespace CondsAux
universe u v w
variable {κ : Const}

theorem l2_four {α : Type*} [Fintype α] (t y z R : α → ℝ) {Q μ w ρ N : ℝ} (hQ : 0 ≤ Q) (hμ : 0 ≤ μ)
    (hw : 0 ≤ w) (hN : 0 ≤ N) (hcard : (Fintype.card α : ℝ) = N) (hR : √(∑ j, R j ^ 2) ≤ ρ)
    (h : ∀ j, |t j| ≤ Q * (y j + μ * z j + w) + |R j|) :
    √(∑ j, t j ^ 2) ≤ 2 * (Q * (√(∑ j, y j ^ 2) + μ * √(∑ j, z j ^ 2) + √N * w) + ρ) := by
  have hρ : 0 ≤ ρ := le_trans (Real.sqrt_nonneg _) hR
  have hU0 := Real.sqrt_nonneg (∑ j, y j ^ 2)
  have hV0 := Real.sqrt_nonneg (∑ j, z j ^ 2)
  have hN0 := Real.sqrt_nonneg N
  have hU : √(∑ j, y j ^ 2) ^ 2 = ∑ j, y j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hV : √(∑ j, z j ^ 2) ^ 2 = ∑ j, z j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hR2 : ∑ j, R j ^ 2 ≤ ρ ^ 2 := by
    have := Real.sq_sqrt (Finset.sum_nonneg fun j (_ : j ∈ (univ : Finset α)) => sq_nonneg (R j))
    rw [← this]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hR 2
  have hNs : √N ^ 2 = N := Real.sq_sqrt hN
  set U := √(∑ j, y j ^ 2)
  set V := √(∑ j, z j ^ 2)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : ∀ j, t j ^ 2 ≤
      4 * (Q ^ 2 * y j ^ 2 + (Q * μ) ^ 2 * z j ^ 2 + (Q * w) ^ 2 + R j ^ 2) := by
    intro j
    have h2 : t j ^ 2 ≤ (Q * (y j + μ * z j + w) + |R j|) ^ 2 := by
      rw [← sq_abs (t j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    have h3 : |R j| ^ 2 = R j ^ 2 := sq_abs _
    have h4 : (Q * (y j + μ * z j + w) + |R j|) ^ 2 ≤
        4 * ((Q * y j) ^ 2 + (Q * μ * z j) ^ 2 + (Q * w) ^ 2 + |R j| ^ 2) := by
      nlinarith [sq_nonneg (Q * y j - Q * μ * z j), sq_nonneg (Q * y j - Q * w),
        sq_nonneg (Q * y j - |R j|), sq_nonneg (Q * μ * z j - Q * w),
        sq_nonneg (Q * μ * z j - |R j|), sq_nonneg (Q * w - |R j|)]
    calc t j ^ 2 ≤ _ := h2
      _ ≤ _ := h4
      _ = _ := by rw [h3]; ring
  calc ∑ j, t j ^ 2
      ≤ ∑ j, 4 * (Q ^ 2 * y j ^ 2 + (Q * μ) ^ 2 * z j ^ 2 + (Q * w) ^ 2 + R j ^ 2) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = 4 * (Q ^ 2 * U ^ 2 + (Q * μ) ^ 2 * V ^ 2 + N * (Q * w) ^ 2 + ∑ j, R j ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, hcard, hU, hV]
    _ ≤ 4 * ((Q * U) ^ 2 + (Q * μ * V) ^ 2 + (Q * (√N * w)) ^ 2 + ρ ^ 2) := by
        have e : (Q * (√N * w)) ^ 2 = N * (Q * w) ^ 2 := by
          calc (Q * (√N * w)) ^ 2 = √N ^ 2 * (Q * w) ^ 2 := by ring
            _ = _ := by rw [hNs]
        rw [e, mul_pow, mul_pow (Q * μ) V]
        linarith
    _ ≤ (2 * (Q * (U + μ * V + √N * w) + ρ)) ^ 2 := by
        have a1 : 0 ≤ Q * U := by positivity
        have a2 : 0 ≤ Q * μ * V := by positivity
        have a3 : 0 ≤ Q * (√N * w) := by positivity
        have e : (2 * (Q * (U + μ * V + √N * w) + ρ)) ^ 2
            = 4 * (Q * U + Q * μ * V + Q * (√N * w) + ρ) ^ 2 := by ring
        rw [e]
        nlinarith [mul_nonneg a1 a2, mul_nonneg a1 a3, mul_nonneg a2 a3, mul_nonneg a1 hρ,
          mul_nonneg a2 hρ, mul_nonneg a3 hρ]

theorem grp2_J_dom {ι : Inst.{u} κ → Type v} (j : ∀ I : Inst.{u} κ, ι I → Pt κ.K I.b)
    (B : ∀ I : Inst.{u} κ, ι I → Finset (Pt κ.K I.b))
    (c : (I : Inst.{u} κ) → ι I → I.Ω → Pt κ.K I.b → ℝ)
    (hcm : ∀ I i r, Measurable fun x => c I i x r)
    (hcs : ∀ I i x z r, c I i (Function.update x (j I i) z) r = c I i x r)
    {m : (I : Inst.{u} κ) → ι I → I.Ω → ℝ} {a : ℝ} (hm : Dom m a)
    (hcle : ∀ I i x r, |c I i x r| ≤ m I i x) :
    Dom (fun I (i : ι I) x => √(∑ j', (∑ r ∈ univ.erase j',
      c I i x r * del r (del j' (I.cv.J I.P x (j I i))) (B I i)) ^ 2)) a := by
  obtain ⟨Dg, hDg, hDg'⟩ := grp1_dom (κ := κ) κ.T le_rfl
  obtain ⟨Mg, hMg, hMg'⟩ := grp2_dom (κ := κ) κ.T le_rfl
  obtain ⟨Kr, hKr, hKr'⟩ := risk_grp2_dom (κ := κ)
  obtain ⟨m1, hm1, hm10, hm1'⟩ := q1_max (κ := κ)
  obtain ⟨m2, hm2, hm20, hm2'⟩ := q2_max (κ := κ)
  have hm0 : ∀ I i x, 0 ≤ m I i x := fun I i x =>
    le_trans (abs_nonneg _) (hcle I i x (j I i))
  have hnorm : ∀ I i x, √(∑ r, c I i x r ^ 2) ≤ I.n ^ (1 / 2 : ℝ) * m I i x := fun I i x =>
    sqrt_sum_sq_le I _ (hm0 I i x) (hcle I i x)
  have hs : Dom (fun I (i : ι I) x => I.n ^ (1 / 2 : ℝ) * m I i x) (1 / 2 + a) :=
    (Dom.npow (1 / 2)).mul hm
  have hU1 : Dom (fun I (i : ι I) x => √(∑ j', ‖∑ r ∈ univ.erase j',
      c I i x r • del r (del j' (I.θ x (j I i).1 κ.T)) (B I i)‖ ^ 2)) a := by
    refine (((hMg.reindex fun I (i : ι I) => ((j I i).1, B I i)).mul hs).mono_exp
      (a' := a) (by linarith)).mono ?_
    intro I i x
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine le_trans ?_ (le_abs_self _)
    refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j' _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_θ2_le I x _ _ _ _ j' _) 2)) ?_
    refine le_trans ((hMg' I (j I i).1 (B I i) x).2 (c I i x)) ?_
    exact mul_le_mul_of_nonneg_left (hnorm I i x) (hMg' I _ _ x).1
  have hU : Dom (fun I (i : ι I) x => √(∑ j', ‖I.S.read (x (j I i)) (∑ r ∈ univ.erase j',
      c I i x r • del r (del j' (I.θ x (j I i).1 κ.T)) (B I i))‖ ^ 2)) a := by
    refine Dom.indep (F := fun I : Inst.{u} κ => Pt κ.K I.b) j
      (fun I i j' x => ∑ r ∈ univ.erase j',
        c I i x r • del r (del j' (I.θ x (j I i).1 κ.T)) (B I i)) ?_ ?_ hU1
    · intro I i j'
      exact Finset.measurable_fun_sum _ fun r _ => (hcm I i r).smul
        (((meas_θ I _ _ _).sub (meas_θ I _ _ _)).sub ((meas_θ I _ _ _).sub (meas_θ I _ _ _)))
    · intro I i j' x z
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hcs]
      simp only [del, θ_update I x (j I i).1 κ.T _ (j I i) (Or.inl rfl) z]
  have hV1 : Dom (fun I (i : ι I) x => √(∑ j', ‖∑ r ∈ univ.erase j',
      c I i x r • del r (I.θ x (j I i).1 κ.T) (B I i)‖ ^ 2)) (1 / 2 + a) := by
    refine (((Dom.npow (1 / 2)).mul
      ((hDg.reindex fun I (i : ι I) => ((j I i).1, B I i)).mul hs)).mono_exp
      (a' := 1 / 2 + a) (by linarith)).mono ?_
    intro I i x
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine le_trans ?_ (le_abs_self _)
    have hD0 := (hDg' I (j I i).1 (B I i) x).1
    refine sqrt_sum_sq_le I _ (mul_nonneg hD0
      (mul_nonneg (Real.rpow_nonneg (n_pos I).le _) (hm0 I i x))) fun j' => ?_
    rw [abs_of_nonneg (norm_nonneg _)]
    refine le_trans (norm_sum_θ_le I x _ _ _ _ _) ?_
    have e : ∑ r ∈ univ.erase j', c I i x r • del r (I.run x (j I i).1 κ.T) (B I i)
        = ∑ r, (if r = j' then 0 else c I i x r) • del r (I.run x (j I i).1 κ.T) (B I i) := by
      rw [← Finset.sum_erase_add _ _ (mem_univ j')]
      simp only [ite_true, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hr)]
    rw [e]
    refine le_trans ((hDg' I (j I i).1 (B I i) x).2 _) (mul_le_mul_of_nonneg_left ?_ hD0)
    refine sqrt_sum_sq_le I _ (hm0 I i x) fun r => ?_
    by_cases hr : r = j'
    · simp only [hr, ite_true, abs_zero]; exact hm0 I i x
    · simp only [hr, ite_false]; exact hcle I i x r
  have hV : Dom (fun I (i : ι I) x => √(∑ j', ‖I.S.read (x (j I i)) (∑ r ∈ univ.erase j',
      c I i x r • del r (I.θ x (j I i).1 κ.T) (B I i))‖ ^ 2)) (1 / 2 + a) := by
    refine Dom.indep (F := fun I : Inst.{u} κ => Pt κ.K I.b) j
      (fun I i j' x => ∑ r ∈ univ.erase j',
        c I i x r • del r (I.θ x (j I i).1 κ.T) (B I i)) ?_ ?_ hV1
    · intro I i j'
      exact Finset.measurable_fun_sum _ fun r _ => (hcm I i r).smul
        ((meas_θ I _ _ _).sub (meas_θ I _ _ _))
    · intro I i j' x z
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hcs]
      simp only [del, θ_update I x (j I i).1 κ.T _ (j I i) (Or.inl rfl) z]
  have h1' := hm1.reindex fun I (i : ι I) => (j I i, B I i)
  have h2' := hm2.reindex fun I (i : ι I) => (j I i, B I i)
  have hW : Dom (fun I (i : ι I) x => I.n ^ (1 : ℝ) * (m I i x *
      ((m1 I (j I i, B I i) x + m1 I (j I i, B I i) x + m2 I (j I i, B I i) x) *
        (m2 I (j I i, B I i) x + m1 I (j I i, B I i) x * m1 I (j I i, B I i) x))))
      (a - 1 / 2) := by
    refine ((Dom.npow 1).mul (hm.mul (((h1'.add h1').add
      (h2'.mono_exp (a' := -1 / 2) (by norm_num))).mul
        (h2'.add ((h1'.mul h1').mono_exp (a' := -1) (by norm_num)))))).mono_exp ?_
    linarith
  have hK : Dom (fun I (i : ι I) x =>
      Kr I ((j I i).1, B I i) x * (I.n ^ (1 / 2 : ℝ) * m I i x)) a :=
    ((hKr.reindex fun I (i : ι I) => ((j I i).1, B I i)).mul hs).mono_exp (by linarith)
  have hQ := (Qs_pt_dom (κ := κ)).reindex fun I (i : ι I) => (j I i, B I i)
  refine ((Dom.const 2).mul (((hQ.mul ((hU.add ((h1'.mul hV).mono_exp (a' := a) (by linarith))).add
    (((Dom.npow (1 / 2)).mul hW).mono_exp (a' := a) (by linarith)))).mono_exp
      (a' := a) (by linarith)).add hK) |>.mono_exp (a' := a) (by linarith)).mono ?_
  intro I i x
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine le_trans ?_ (le_abs_self _)
  have hw0 : 0 ≤ m I i x *
      ((m1 I (j I i, B I i) x + m1 I (j I i, B I i) x + m2 I (j I i, B I i) x) *
        (m2 I (j I i, B I i) x + m1 I (j I i, B I i) x * m1 I (j I i, B I i) x)) := by
    have b0 := hm0 I i x
    have b1 := hm10 I (j I i, B I i) x
    have b2 := hm20 I (j I i, B I i) x
    positivity
  rw [← sqrt_n I]
  refine l2_four _ _ _
    (fun j' => ∑ r ∈ univ.erase j', c I i x r * del r (del j' (I.cv.risk I.P x (j I i).1)) (B I i))
    (Qs_nonneg I _ _ _ _) (hm10 I _ x)
    (mul_nonneg (Real.rpow_nonneg (n_pos I).le _) hw0) (n_pos I).le (card_pt I) ?_ ?_
  · rw [sqrt_n I]
    exact le_trans ((hKr' I (j I i).1 (B I i) x).2 (c I i x))
      (mul_le_mul_of_nonneg_left (hnorm I i x) (hKr' I _ _ x).1)
  · intro j'
    have e1 : ∑ r ∈ univ.erase j', c I i x r * del r (del j' (I.cv.J I.P x (j I i))) (B I i)
        = ∑ r ∈ univ.erase j',
            c I i x r * del r (del j' (I.ls x (j I i).1 (x (j I i)))) (B I i)
          - ∑ r ∈ univ.erase j',
            c I i x r * del r (del j' (I.cv.risk I.P x (j I i).1)) (B I i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [del_del_J]; ring
    rw [e1]
    refine le_trans (abs_sub _ _) (add_le_add ?_ le_rfl)
    refine le_trans (I.ls_grp2 x (j I i).1 (B I i) (x (j I i)) (c I i x) j') ?_
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) ?_) (Qs_nonneg I _ _ _ _)
    · exact mul_le_mul_of_nonneg_right (hm1' I (j I i) (B I i) j' x) (norm_nonneg _)
    · rw [Real.rpow_one, ← sum_const_pt I]
      refine le_trans (Finset.sum_le_sum (g := fun _ => m I i x *
        ((m1 I (j I i, B I i) x + m1 I (j I i, B I i) x + m2 I (j I i, B I i) x) *
          (m2 I (j I i, B I i) x + m1 I (j I i, B I i) x * m1 I (j I i, B I i) x))) fun r hr => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => hw0)
      have b1 := hm1' I (j I i) (B I i) r x
      have b1' := hm1' I (j I i) (B I i) j' x
      have b2 := hm2' I (j I i) (B I i) r j' x (Finset.ne_of_mem_erase hr)
      have c1 := hm10 I (j I i, B I i) x
      have c2 := hm20 I (j I i, B I i) x
      have c0 := hm0 I i x
      refine mul_le_mul (hcle I i x r) ?_ (by positivity) c0
      exact mul_le_mul (add_le_add (add_le_add b1 b1') b2)
        (add_le_add b2 (mul_le_mul b1 b1' (norm_nonneg _) c1)) (by positivity) (by positivity)

end CondsAux
end CVNet
