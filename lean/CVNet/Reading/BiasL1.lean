import CVNet.Reading.BiasTable
/-! # Foldwise reading: the bias of the correction -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

/-- Double sum for the ordered fold pair `(k, l)` with source sets `A ⊂ I_k` and `B ⊂ I_l`. -/
noncomputable def Yp (I : Inst.{u} κ) (x : I.Ω) (k l : Fin κ.K) (A B : Finset (Fin I.b)) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, center (tabB I x B) (k, i) (l, j) * center (tabB I x A) (l, j) (k, i)

theorem ChatFold_eq (I : Inst.{u} κ) (h : ℕ) (x : I.Ω) (a : Fin κ.K → Finset (Fin I.b)) :
    I.S.ChatFold κ.T h x a = (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) * ∑ k : Fin κ.K, ∑ l : Fin κ.K,
      if k = l then 0 else Yp I x k l (a k) (a l) := by
  have e : ∀ k l : Fin κ.K, (if k = l then (0 : ℝ) else ∑ i ∈ a k, ∑ j ∈ a l,
      I.S.dcen κ.T x a (k, i) (l, j) * I.S.dcen κ.T x a (l, j) (k, i)) = if k = l then 0 else Yp I x k l (a k) (a l) := by
    intro k l
    by_cases hkl : k = l
    · rw [ite_eq_left hkl, ite_eq_left hkl]
    · rw [ite_eq_right hkl, ite_eq_right hkl]
      unfold Yp
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have h1 : I.S.dcen κ.T x a (k, i) (l, j) = center (tabB I x (a l)) (k, i) (l, j) :=
        I.S.dcen_congr κ.T x (a := a) (a' := fun _ => a l) (k, i) (l, j) rfl
      have h2 : I.S.dcen κ.T x a (l, j) (k, i) = center (tabB I x (a k)) (l, j) (k, i) :=
        I.S.dcen_congr κ.T x (a := a) (a' := fun _ => a k) (l, j) (k, i) rfl
      rw [h1, h2]
  unfold GDSpec.ChatFold
  rw [sum_congr rfl fun k _ => sum_congr rfl fun l _ => e k l]

theorem center_mbar (I : Inst.{u} κ) (h : ℕ) (x : I.Ω) (p q : Pt κ.K I.b) :
    center (mbar I h x) p q = (I.b : ℝ) / h * dsg_foldMean h fun B => if q.2 ∈ B then center (tabB I x B) p q else 0 := by
  rw [← sum_wB_mul]
  unfold center mbar
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun B _ => ?_
  rw [← mul_sum, mul_div_assoc]

theorem foldMean_Yp (I : Inst.{u} κ) {h : ℕ} (hh : 1 ≤ h) (x : I.Ω) (k l : Fin κ.K) :
    dsg_foldMean h (fun A => dsg_foldMean h fun B => Yp I x k l A B)
      = ((h : ℝ) / I.b) ^ 2 * ∑ i : Fin I.b, ∑ j : Fin I.b,
        center (mbar I h x) (k, i) (l, j) * center (mbar I h x) (l, j) (k, i) := by
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hb0 : (I.b : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos (one_le_b_real I)).ne'
  have e1 : ∀ A B : Finset (Fin I.b), Yp I x k l A B = ∑ i : Fin I.b, ∑ j : Fin I.b,
      (if j ∈ B then center (tabB I x B) (k, i) (l, j) else 0) * (if i ∈ A then center (tabB I x A) (l, j) (k, i) else 0) := by
    intro A B
    unfold Yp
    rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ A)]
    have z : ∑ i ∈ univ.filter (fun i => i ∉ A), ∑ j : Fin I.b,
        (if j ∈ B then center (tabB I x B) (k, i) (l, j) else 0) * (if i ∈ A then center (tabB I x A) (l, j) (k, i) else 0)
        = 0 := sum_eq_zero fun i hi => sum_eq_zero fun j _ => by rw [ite_eq_right (mem_filter.1 hi).2, mul_zero]
    rw [z, add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun i hi => ?_
    simp only [hi, ite_true, ite_mul, zero_mul]
    rw [sum_ite_mem, univ_inter]
  have e2 : ∀ A : Finset (Fin I.b), dsg_foldMean h (fun B => Yp I x k l A B) = ∑ i : Fin I.b, ∑ j : Fin I.b,
      dsg_foldMean h (fun B => if j ∈ B then center (tabB I x B) (k, i) (l, j) else 0)
        * (if i ∈ A then center (tabB I x A) (l, j) (k, i) else 0) := by
    intro A
    simp only [e1]
    unfold dsg_foldMean
    rw [dsg_avg_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [dsg_avg_sum]
    exact sum_congr rfl fun j _ => dsg_avg_mul_const _ _ _
  simp only [e2]
  have e3 : dsg_foldMean h (fun A => ∑ i : Fin I.b, ∑ j : Fin I.b,
      dsg_foldMean h (fun B => if j ∈ B then center (tabB I x B) (k, i) (l, j) else 0)
        * (if i ∈ A then center (tabB I x A) (l, j) (k, i) else 0))
      = ∑ i : Fin I.b, ∑ j : Fin I.b, dsg_foldMean h (fun B => if j ∈ B then center (tabB I x B) (k, i) (l, j) else 0)
        * dsg_foldMean h (fun A => if i ∈ A then center (tabB I x A) (l, j) (k, i) else 0) := by
    conv_lhs => unfold dsg_foldMean
    rw [dsg_avg_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [dsg_avg_sum]
    exact sum_congr rfl fun j _ => dsg_avg_const_mul _ _ _
  rw [e3, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [center_mbar, center_mbar]
  field_simp

theorem srcMean_ChatFold (I : Inst.{u} κ) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b) (x : I.Ω) :
    srcMean h (fun a => I.S.ChatFold κ.T h x a) = Qform (center (mbar I h x)) := by
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hb0 : (I.b : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos (one_le_b_real I)).ne'
  have hK : (κ.K : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le two_pos κ.two_le_K).ne'
  simp only [ChatFold_eq]
  rw [dsg_srcMean_const_mul, dsg_srcMean_sum]
  have e1 : ∀ k : Fin κ.K, srcMean h (fun a : Fin κ.K → Finset (Fin I.b) => ∑ l : Fin κ.K,
      if k = l then 0 else Yp I x k l (a k) (a l)) = ∑ l : Fin κ.K, if k = l then 0 else
        ((h : ℝ) / I.b) ^ 2 * ∑ i : Fin I.b, ∑ j : Fin I.b,
          center (mbar I h x) (k, i) (l, j) * center (mbar I h x) (l, j) (k, i) := by
    intro k
    rw [dsg_srcMean_sum]
    refine sum_congr rfl fun l _ => ?_
    by_cases hkl : k = l
    · simp only [hkl, ite_true]; exact dsg_srcMean_const hb 0
    · simp only [hkl, ite_false]
      rw [dsg_srcMean_two hb hkl fun A B => Yp I x k l A B]
      exact foldMean_Yp I hh x k l
  simp only [e1]
  have e2 : Qform (center (mbar I h x)) = (∑ k : Fin κ.K, ∑ l : Fin κ.K, if k = l then 0 else
      ∑ i : Fin I.b, ∑ j : Fin I.b, center (mbar I h x) (k, i) (l, j) * center (mbar I h x) (l, j) (k, i))
      / ((κ.K : ℝ) * I.b) := by
    unfold Qform
    congr 1
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    by_cases hkl : k = l
    · simp [hkl]
    · simp [hkl]
  have e3 : ∀ k l : Fin κ.K, (if k = l then (0 : ℝ) else ((h : ℝ) / I.b) ^ 2 * ∑ i : Fin I.b, ∑ j : Fin I.b,
      center (mbar I h x) (k, i) (l, j) * center (mbar I h x) (l, j) (k, i))
      = ((h : ℝ) / I.b) ^ 2 * if k = l then 0 else ∑ i : Fin I.b, ∑ j : Fin I.b,
        center (mbar I h x) (k, i) (l, j) * center (mbar I h x) (l, j) (k, i) := fun k l => by
    rw [mul_ite, mul_zero]
  simp only [e3, ← mul_sum]
  rw [e2, ← mul_assoc, div_eq_mul_inv _ ((κ.K : ℝ) * I.b), mul_comm _ ((κ.K : ℝ) * I.b)⁻¹]
  congr 1
  field_simp

theorem Qform_sub_le (I : Inst.{u} κ) (M D : Pt κ.K I.b → Pt κ.K I.b → ℝ) {α β γ : ℝ}
    (h1 : ∀ p q, |M p q - D p q| ≤ α) (h2 : ∀ p q, |M p q| ≤ β) (h3 : ∀ p q, |D p q| ≤ γ) :
    |Qform M - Qform D| ≤ I.n * (α * (β + γ)) := by
  have i₀ : Pt κ.K I.b := (⟨0, lt_of_lt_of_le two_pos κ.two_le_K⟩, ⟨0, lt_of_lt_of_le two_pos I.two_le_b⟩)
  have hα : 0 ≤ α := (abs_nonneg _).trans (h1 i₀ i₀)
  have hβ : 0 ≤ β := (abs_nonneg _).trans (h2 i₀ i₀)
  have hγ : 0 ≤ γ := (abs_nonneg _).trans (h3 i₀ i₀)
  have hn : 0 < I.n := I.n_pos
  unfold Qform
  change |_ / I.n - _ / I.n| ≤ _
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn, ← sum_sub_distrib]
  have hterm : ∀ p q : Pt κ.K I.b, |(if p.1 = q.1 then 0 else M p q * M q p) - if p.1 = q.1 then 0 else D p q * D q p|
      ≤ α * (β + γ) := by
    intro p q
    split_ifs
    · rw [sub_zero, abs_zero]; positivity
    · have e : M p q * M q p - D p q * D q p = (M p q - D p q) * M q p + D p q * (M q p - D q p) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc _ ≤ α * β + γ * α := add_le_add (mul_le_mul (h1 p q) (h2 q p) (abs_nonneg _) hα)
            (mul_le_mul (h3 p q) (h1 q p) (abs_nonneg _) hγ)
        _ = _ := by ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => I.n * (α * (β + γ))) fun p _ => ?_).trans
    (le_of_eq ?_))
  · rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q _ => hterm p q).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul, CondsAux.card_pt]
  · rw [sum_const, card_univ, nsmul_eq_mul, CondsAux.card_pt]; ring

theorem bias_L1 (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
    ∫ x, |srcMean h (fun a => I.S.ChatFold κ.T h x a) - Qform (ddot I x)| ∂I.law
      ≤ ((h : ℝ) / I.b + √(1 / I.b)) * (C * I.n ^ ε) := by
  obtain ⟨m, dm, m0, hm⟩ := bias_max.{u} (κ := κ)
  obtain ⟨m', dm', m'0, hm'⟩ := del_max.{u} (κ := κ)
  have dm'' := dm'.reindex (ι' := fun I : Inst.{u} κ => HIx I) fun _ _ => ()
  have dZ : Dom (ι := fun I : Inst.{u} κ => HIx I) (fun I h x => 8 * (I.n * (m I h x * (m I h x + m' I () x)))) 0 :=
    ((Dom.grp_n_dom.mul (dm.mul (dm.add dm''))).grp_const_mul 8).cast (by norm_num)
  have dX : Dom (ι := fun I : Inst.{u} κ => HIx I) (fun I h x =>
      |srcMean h.1 (fun a => I.S.ChatFold κ.T h.1 x a) - Qform (ddot I x)| / ((h.1 : ℝ) / I.b + √(1 / I.b))) 0 := by
    refine dZ.of_le (fun I h x => by positivity) fun I h x => ?_
    have hh0 : (0 : ℝ) < h.1 := by exact_mod_cast h.2.1
    have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
    have hhb : (h.1 : ℝ) / I.b ≤ 1 := (div_le_one hb0).2 (by exact_mod_cast h.2.2)
    have hs1 : √(1 / (I.b : ℝ)) ≤ 1 := by
      have h1 : 1 / (I.b : ℝ) ≤ 1 := (div_le_one hb0).2 (one_le_b_real I)
      exact (Real.sqrt_le_sqrt h1).trans_eq Real.sqrt_one
    have hr : 0 < (h.1 : ℝ) / I.b + √(1 / I.b) := by positivity
    rw [div_le_iff₀ hr, srcMean_ChatFold I h.2.1 h.2.2]
    set r : ℝ := (h.1 : ℝ) / I.b + √(1 / I.b) with hr'
    have hr2 : r ≤ 2 := by linarith
    have n1 := m0 I h x
    have n2 := m'0 I () x
    have a1 : ∀ p q, |center (mbar I h.1 x) p q - ddot I x p q| ≤ 2 * (r * m I h x) := by
      intro p q
      have h1 := center_abs_le I.two_le_b (fun u => mbar I h.1 x (p.1, u) q - I.cv.delTable x (p.1, u) q)
        (fun u => hm I h x (p.1, u) q) p.2
      refine (le_of_eq ?_).trans h1
      congr 1
      unfold ddot center
      rw [sum_sub_distrib]
      ring
    have a3 : ∀ p q, |ddot I x p q| ≤ 2 * m' I () x := fun p q => ddot_abs_le I (fun i j => hm' I i j x) p q
    have a2 : ∀ p q, |center (mbar I h.1 x) p q| ≤ 4 * m I h x + 2 * m' I () x := by
      intro p q
      have h1 := abs_add_le (center (mbar I h.1 x) p q - ddot I x p q) (ddot I x p q)
      rw [sub_add_cancel] at h1
      have h2 : 2 * (r * m I h x) ≤ 4 * m I h x := by nlinarith
      linarith [a1 p q, a3 p q]
    refine (Qform_sub_le I _ _ a1 a2 a3).trans ?_
    have hn : 0 < I.n := I.n_pos
    have h4 : 2 * (r * m I h x) * (4 * m I h x + 2 * m' I () x + 2 * m' I () x) = 8 * (m I h x * (m I h x + m' I () x)) * r := by ring
    rw [h4]
    exact le_of_eq (by ring)
  obtain ⟨C, hC0, hC⟩ := dX.moment 1 hε
  refine ⟨C, hC0, fun I h hh hb => ?_⟩
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have hr : 0 < (h : ℝ) / I.b + √(1 / I.b) := by positivity
  have h1 := hC I ⟨h, hh, hb⟩
  simp only [pow_one, mul_zero, add_zero] at h1
  have e : ∀ x : I.Ω, |srcMean h (fun a => I.S.ChatFold κ.T h x a) - Qform (ddot I x)|
      = ((h : ℝ) / I.b + √(1 / I.b)) * |(|srcMean h (fun a => I.S.ChatFold κ.T h x a) - Qform (ddot I x)|)
        / ((h : ℝ) / I.b + √(1 / I.b))| := fun x => by
    rw [abs_div, abs_abs, abs_of_pos hr]; field_simp
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_const_mul]
  exact mul_le_mul_of_nonneg_left h1 hr.le

end Reading
end CVNet
