import CVNet.Reading.Defs
/-! # Foldwise reading: measurability, integrability and bounds for the centred table -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux

/-- Source design of the fold-wise reading: `h` points per fold. -/
structure FIx (I : Inst.{u} κ) where
  h : ℕ
  a : Fin κ.K → Finset (Fin I.b)
  one_le : 1 ≤ h
  h_le : h ≤ I.b
  card_a : ∀ l, (a l).card = h

/-- Compensation factor 1; only the sources of the source fold are removed. -/
def FIx.src {I : Inst.{u} κ} (q : FIx I) : SrcIx I where
  h := q.h
  a := q.a
  w := 1
  all := false
  one_le := q.one_le
  h_le := q.h_le
  card_a := q.card_a
  hw := by rw [sub_self, abs_zero]; positivity

theorem measurable_dfold (I : Inst.{u} κ) (a : Fin κ.K → Finset (Fin I.b)) (i j : Pt κ.K I.b) :
    Measurable fun x : I.Ω => I.S.dfold κ.T x a i j := tbl_measurable_dtil I 1 false a i j

theorem dfold_same (I : Inst.{u} κ) (x : I.Ω) (a : Fin κ.K → Finset (Fin I.b)) {i j : Pt κ.K I.b} (h : i.1 = j.1) :
    I.S.dfold κ.T x a i j = 0 := by
  unfold GDSpec.dfold GDSpec.dtil; exact ite_eq_left h

theorem am_dfold {I : Inst.{u} κ} (q : FIx I) (i : Pt κ.K I.b) {j : Pt κ.K I.b} (hj : j.2 ∈ q.a j.1) :
    AM I.law fun x : I.Ω => I.S.dfold κ.T x q.a i j := by
  by_cases h : i.1 = j.1
  · have e : (fun x : I.Ω => I.S.dfold κ.T x q.a i j) = fun _ => 0 := funext fun x => dfold_same I x q.a h
    rw [e]; exact AM.const 0
  · exact Pooled.am_of_dom (tbl_dtil_dom (κ := κ)) I ⟨q.src, ⟨(i, j), h, tbl_mem_srcPts.2 hj⟩⟩
      (measurable_dfold I q.a i j)

theorem am_dcen {I : Inst.{u} κ} (q : FIx I) (i : Pt κ.K I.b) {j : Pt κ.K I.b} (hj : j.2 ∈ q.a j.1) :
    AM I.law fun x : I.Ω => I.S.dcen κ.T x q.a i j := by
  unfold GDSpec.dcen center
  exact Pooled.am_sub (am_dfold q i hj) (Pooled.am_div (AM.sum _ fun u _ => am_dfold q (i.1, u) hj) _)

theorem dfold_max : ∃ m : (I : Inst.{u} κ) → FIx I → I.Ω → ℝ, Dom m (-1 / 2) ∧ (∀ I q x, 0 ≤ m I q x) ∧
    ∀ (I : Inst.{u} κ) (q : FIx I) (i j : Pt κ.K I.b) (x : I.Ω), j.2 ∈ q.a j.1 →
      |I.S.dfold κ.T x q.a i j| ≤ m I q x := by
  classical
  have h : Dom (ι := fun I : Inst.{u} κ => FIx I × (Pt κ.K I.b × Pt κ.K I.b))
      (fun I q x => if q.2.1.1 ≠ q.2.2.1 ∧ q.2.2 ∈ srcPts q.1.a then
        I.S.dfold κ.T x q.1.a q.2.1 q.2.2 else 0) (-1 / 2) := by
    refine CondsAux.dom_of_cases (tbl_dtil_dom (κ := κ)) ?_
    rintro I ⟨q, i, j⟩
    by_cases hc : i.1 ≠ j.1 ∧ j ∈ srcPts q.a
    · right
      refine ⟨⟨q.src, ⟨(i, j), hc⟩⟩, fun x => ?_⟩
      simp only [ite_eq_left hc]
      exact le_rfl
    · left
      intro x
      simp only [ite_eq_right hc]
  obtain ⟨m, hm, h0, hle⟩ := Dom.exists_max (F := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b) 2 1
    (fun I => CondsAux.card_le_two I)
    (X := fun I (q : FIx I) (p : Pt κ.K I.b × Pt κ.K I.b) x =>
      if p.1.1 ≠ p.2.1 ∧ p.2 ∈ srcPts q.a then I.S.dfold κ.T x q.a p.1 p.2 else 0) h
  refine ⟨m, hm, h0, fun I q i j x hj => ?_⟩
  by_cases hij : i.1 = j.1
  · rw [dfold_same I x q.a hij, abs_zero]; exact h0 I q x
  · have h1 := hle I q (i, j) x
    simp only [ite_eq_left (show i.1 ≠ j.1 ∧ j ∈ srcPts q.a from ⟨hij, tbl_mem_srcPts.2 hj⟩)] at h1
    exact h1

theorem gram_max : ∃ g : (I : Inst.{u} κ) → FIx I → I.Ω → ℝ, Dom g (-1) ∧ (∀ I q x, 0 ≤ g I q x) ∧
    ∀ (I : Inst.{u} κ) (q : FIx I) (k l : Fin κ.K) (i i' : Fin I.b) (x : I.Ω), i ≠ i' →
      |∑ j ∈ q.a l, I.S.dfold κ.T x q.a (k, i) (l, j) * I.S.dfold κ.T x q.a (k, i') (l, j)|
        ≤ √(q.h : ℝ) * g I q x := by
  classical
  have h : Dom (ι := fun I : Inst.{u} κ => FIx I × (Pt κ.K I.b × Pt κ.K I.b))
      (fun I q x => if q.2.1.1 ≠ q.2.2.1 ∧ q.2.1.2 ≠ q.2.2.2 then
        (∑ j ∈ q.1.a q.2.2.1, I.S.dfold κ.T x q.1.a (q.2.1.1, q.2.1.2) (q.2.2.1, j)
          * I.S.dfold κ.T x q.1.a (q.2.1.1, q.2.2.2) (q.2.2.1, j)) / √(q.1.h : ℝ) else 0) (-1) := by
    refine CondsAux.dom_of_cases (tbl_gram_dom (κ := κ)) ?_
    rintro I ⟨q, p, p'⟩
    by_cases hc : p.1 ≠ p'.1 ∧ p.2 ≠ p'.2
    · right
      refine ⟨(q.src, ⟨((p.1, p'.1), (p.2, p'.2)), hc⟩), fun x => ?_⟩
      simp only [ite_eq_left hc]
      exact le_rfl
    · left
      intro x
      simp only [ite_eq_right hc]
  obtain ⟨g, hg, h0, hle⟩ := Dom.exists_max (F := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b) 2 1
    (fun I => CondsAux.card_le_two I)
    (X := fun I (q : FIx I) (p : Pt κ.K I.b × Pt κ.K I.b) x =>
      if p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 then
        (∑ j ∈ q.a p.2.1, I.S.dfold κ.T x q.a (p.1.1, p.1.2) (p.2.1, j)
          * I.S.dfold κ.T x q.a (p.1.1, p.2.2) (p.2.1, j)) / √(q.h : ℝ) else 0) h
  refine ⟨g, hg, h0, fun I q k l i i' x hii => ?_⟩
  have hs : 0 < √(q.h : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast q.one_le)
  by_cases hkl : k = l
  · have e : ∑ j ∈ q.a l, I.S.dfold κ.T x q.a (k, i) (l, j) * I.S.dfold κ.T x q.a (k, i') (l, j) = 0 :=
      sum_eq_zero fun j _ => by
        rw [dfold_same I x q.a (i := (k, i)) (j := (l, j)) hkl, zero_mul]
    rw [e, abs_zero]
    exact mul_nonneg hs.le (h0 I q x)
  · have h1 := hle I q ((k, i), (l, i')) x
    simp only [ite_eq_left (show k ≠ l ∧ i ≠ i' from ⟨hkl, hii⟩)] at h1
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, mul_comm (g I q x)] at h1
    exact h1

theorem center_gram {b : ℕ} (hb : 2 ≤ b) {J : Type*} (A : Finset J) (D : Fin b → J → ℝ) {p r : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h1 : ∀ u u', u ≠ u' → |∑ j ∈ A, D u j * D u' j| ≤ p) (h2 : ∀ u, |∑ j ∈ A, D u j * D u j| ≤ r)
    {i i' : Fin b} (hi : i ≠ i') :
    |∑ j ∈ A, (D i j - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), D u j) / ((b : ℝ) - 1))
        * (D i' j - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ i'), D u j) / ((b : ℝ) - 1))|
      ≤ 4 * p + 3 * (r / ((b : ℝ) - 1)) := by
  classical
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  set B : ℝ := (b : ℝ) - 1 with hB
  have hB0 : 0 < B := by linarith
  set G : Fin b → Fin b → ℝ := fun u v => ∑ j ∈ A, D u j * D v j with hG
  have hcard : ∀ v : Fin b, ((univ.filter (fun u : Fin b => u ≠ v)).card : ℝ) = B := fun v => CVArray.card_ne v
  have hrow : ∀ (u v : Fin b), ∑ w ∈ univ.filter (fun w : Fin b => w ≠ v), |G u w| ≤ r + B * p := by
    intro u v
    calc ∑ w ∈ univ.filter (fun w : Fin b => w ≠ v), |G u w|
        ≤ ∑ w ∈ univ.filter (fun w : Fin b => w ≠ v), ((if w = u then r else 0) + p) := by
          refine sum_le_sum fun w _ => ?_
          by_cases h : w = u
          · subst h; simp only [ite_true]; linarith [h2 w]
          · simp only [h, ite_false, zero_add]; exact h1 u w (Ne.symm h)
      _ ≤ r + B * p := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard v]
          refine add_le_add ?_ le_rfl
          rw [sum_ite_eq']
          split_ifs <;> linarith
  have hG' : ∀ u v, G u v = G v u := fun u v => sum_congr rfl fun j _ => mul_comm _ _
  have e : ∑ j ∈ A, (D i j - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), D u j) / B)
        * (D i' j - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ i'), D u j) / B)
      = G i i' - (∑ v ∈ univ.filter (fun u : Fin b => u ≠ i'), G i v) / B
        - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), G i' u) / B
        + (∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), ∑ v ∈ univ.filter (fun u : Fin b => u ≠ i'), G u v)
          / B / B := by
    have e1 : ∑ v ∈ univ.filter (fun u : Fin b => u ≠ i'), G i v
        = ∑ j ∈ A, D i j * ∑ v ∈ univ.filter (fun u : Fin b => u ≠ i'), D v j := by
      simp only [hG]; rw [sum_comm]; exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
    have e2 : ∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), G i' u
        = ∑ j ∈ A, D i' j * ∑ v ∈ univ.filter (fun u : Fin b => u ≠ i), D v j := by
      simp only [hG]; rw [sum_comm]; exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
    have e3 : ∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), ∑ v ∈ univ.filter (fun u : Fin b => u ≠ i'), G u v
        = ∑ j ∈ A, (∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), D u j)
            * ∑ v ∈ univ.filter (fun u : Fin b => u ≠ i'), D v j := by
      have e4 : ∀ u, ∑ v ∈ univ.filter (fun u : Fin b => u ≠ i'), G u v
          = ∑ j ∈ A, D u j * ∑ v ∈ univ.filter (fun u : Fin b => u ≠ i'), D v j := by
        intro u
        simp only [hG]; rw [sum_comm]; exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
      simp only [e4]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => (sum_mul _ _ _).symm
    rw [e1, e2, e3, sum_div, sum_div, sum_div, sum_div, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  have t2 : |(∑ v ∈ univ.filter (fun u : Fin b => u ≠ i'), G i v) / B| ≤ r / B + p := by
    rw [abs_div, abs_of_pos hB0, div_le_iff₀ hB0]
    refine (abs_sum_le_sum_abs _ _).trans ((hrow i i').trans (le_of_eq ?_))
    field_simp
  have t3 : |(∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), G i' u) / B| ≤ r / B + p := by
    rw [abs_div, abs_of_pos hB0, div_le_iff₀ hB0]
    refine (abs_sum_le_sum_abs _ _).trans ((hrow i' i).trans (le_of_eq ?_))
    field_simp
  have t4 : |(∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), ∑ v ∈ univ.filter (fun u : Fin b => u ≠ i'), G u v)
      / B / B| ≤ r / B + p := by
    rw [abs_div, abs_div, abs_of_pos hB0, div_le_iff₀ hB0, div_le_iff₀ hB0]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun u _ => (abs_sum_le_sum_abs _ _).trans (hrow u i')).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, hcard i]
    field_simp
  have t1 : |G i i'| ≤ p := h1 i i' hi
  have := abs_add_le (G i i' - (∑ v ∈ univ.filter (fun u : Fin b => u ≠ i'), G i v) / B
        - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), G i' u) / B)
        ((∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), ∑ v ∈ univ.filter (fun u : Fin b => u ≠ i'), G u v)
          / B / B)
  have := abs_sub (G i i' - (∑ v ∈ univ.filter (fun u : Fin b => u ≠ i'), G i v) / B)
        ((∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), G i' u) / B)
  have := abs_sub (G i i') ((∑ v ∈ univ.filter (fun u : Fin b => u ≠ i'), G i v) / B)
  linarith

theorem center_abs_le {b : ℕ} (hb : 2 ≤ b) (f : Fin b → ℝ) {m : ℝ} (hf : ∀ u, |f u| ≤ m) (i : Fin b) :
    |f i - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), f u) / ((b : ℝ) - 1)| ≤ 2 * m := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hB0 : 0 < (b : ℝ) - 1 := by linarith
  have h1 : |(∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), f u) / ((b : ℝ) - 1)| ≤ m := by
    rw [abs_div, abs_of_pos hB0, div_le_iff₀ hB0]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u _ => hf u).trans (le_of_eq ?_))
    rw [sum_const, nsmul_eq_mul, CVArray.card_ne i, mul_comm]
  have h2 := abs_sub (f i) ((∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), f u) / ((b : ℝ) - 1))
  linarith [hf i]

theorem cen_gram_dom : ∃ Y : (I : Inst.{u} κ) → FIx I → I.Ω → ℝ, Dom Y (-1) ∧ (∀ I q x, 0 ≤ Y I q x) ∧
    ∀ (I : Inst.{u} κ) (q : FIx I) (k l : Fin κ.K) (x : I.Ω),
      ∑ i ∈ q.a k, ∑ i' ∈ q.a k,
        (∑ j ∈ q.a l, I.S.dcen κ.T x q.a (k, i) (l, j) * I.S.dcen κ.T x q.a (k, i') (l, j)) ^ 2
        ≤ (q.h : ℝ) ^ 3 * Y I q x ^ 2 := by
  classical
  obtain ⟨m, hm, hm0, hmle⟩ := dfold_max (κ := κ)
  obtain ⟨g, hg, hg0, hgle⟩ := gram_max (κ := κ)
  have hm2 := (hm.pow 2).cexp (show ((2 : ℕ) : ℝ) * (-1 / 2) = -1 by norm_num)
  refine ⟨fun I q x => 4 * g I q x + 10 * m I q x ^ 2, (hg.grp_const_mul 4).add (hm2.grp_const_mul 10),
    fun I q x => by have := hg0 I q x; positivity, fun I q k l x => ?_⟩
  have hh1 : (1 : ℝ) ≤ q.h := by exact_mod_cast q.one_le
  have hh0 : (0 : ℝ) < q.h := by linarith
  have hb2 : (2 : ℝ) ≤ I.b := by exact_mod_cast I.two_le_b
  have hhb : (q.h : ℝ) ≤ I.b := by exact_mod_cast q.h_le
  set G := g I q x
  set M := m I q x
  have hG0 : 0 ≤ G := hg0 I q x
  have hM0 : 0 ≤ M := hm0 I q x
  set s : ℝ := √(q.h : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hh0
  have hs2 : s ^ 2 = q.h := Real.sq_sqrt hh0.le
  have hs1 : 1 ≤ s := by nlinarith
  have hd : ∀ i, |∑ j ∈ q.a l, I.S.dfold κ.T x q.a (k, i) (l, j) * I.S.dfold κ.T x q.a (k, i) (l, j)|
      ≤ q.h * M ^ 2 := by
    intro i
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun _ => M ^ 2) fun j hj => ?_).trans (le_of_eq ?_)
    · rw [abs_mul, sq]
      have := hmle I q (k, i) (l, j) x hj
      exact mul_le_mul this this (abs_nonneg _) hM0
    · rw [sum_const, nsmul_eq_mul, q.card_a l]
  have ho : ∀ i i', i ≠ i' →
      (∑ j ∈ q.a l, I.S.dcen κ.T x q.a (k, i) (l, j) * I.S.dcen κ.T x q.a (k, i') (l, j)) ^ 2
        ≤ q.h * (4 * G + 6 * M ^ 2) ^ 2 := by
    intro i i' hii
    have h1 := center_gram I.two_le_b (q.a l) (fun u j => I.S.dfold κ.T x q.a (k, u) (l, j))
      (p := s * G) (r := q.h * M ^ 2) (by positivity) (by positivity)
      (fun u u' h => hgle I q k l u u' x h) hd hii
    have h2 : q.h * M ^ 2 / ((I.b : ℝ) - 1) ≤ 2 * s * M ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : (q.h : ℝ) ≤ 2 * s * ((I.b : ℝ) - 1) := by nlinarith
      calc q.h * M ^ 2 ≤ (2 * s * ((I.b : ℝ) - 1)) * M ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ = _ := by ring
    have h3 : |∑ j ∈ q.a l, I.S.dcen κ.T x q.a (k, i) (l, j) * I.S.dcen κ.T x q.a (k, i') (l, j)|
        ≤ s * (4 * G + 6 * M ^ 2) := by
      refine (le_of_eq ?_).trans (h1.trans ?_)
      · rfl
      · linarith
    calc _ = |∑ j ∈ q.a l, I.S.dcen κ.T x q.a (k, i) (l, j) * I.S.dcen κ.T x q.a (k, i') (l, j)| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (s * (4 * G + 6 * M ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = _ := by rw [mul_pow, hs2]
  have hd' : ∀ i, (∑ j ∈ q.a l, I.S.dcen κ.T x q.a (k, i) (l, j) * I.S.dcen κ.T x q.a (k, i) (l, j)) ^ 2
      ≤ (q.h : ℝ) ^ 2 * (4 * M ^ 2) ^ 2 := by
    intro i
    have h3 : |∑ j ∈ q.a l, I.S.dcen κ.T x q.a (k, i) (l, j) * I.S.dcen κ.T x q.a (k, i) (l, j)|
        ≤ q.h * (4 * M ^ 2) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (g := fun _ => 4 * M ^ 2) fun j hj => ?_).trans (le_of_eq ?_)
      · have h4 : |I.S.dcen κ.T x q.a (k, i) (l, j)| ≤ 2 * M :=
          center_abs_le I.two_le_b (fun u => I.S.dfold κ.T x q.a (k, u) (l, j))
            (fun u => hmle I q (k, u) (l, j) x hj) i
        rw [abs_mul]
        calc _ ≤ 2 * M * (2 * M) := mul_le_mul h4 h4 (abs_nonneg _) (by positivity)
          _ = _ := by ring
      · rw [sum_const, nsmul_eq_mul, q.card_a l]
    calc _ = |∑ j ∈ q.a l, I.S.dcen κ.T x q.a (k, i) (l, j) * I.S.dcen κ.T x q.a (k, i) (l, j)| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (q.h * (4 * M ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = _ := by rw [mul_pow]
  calc ∑ i ∈ q.a k, ∑ i' ∈ q.a k,
        (∑ j ∈ q.a l, I.S.dcen κ.T x q.a (k, i) (l, j) * I.S.dcen κ.T x q.a (k, i') (l, j)) ^ 2
      ≤ ∑ i ∈ q.a k, ∑ i' ∈ q.a k, ((if i = i' then (q.h : ℝ) ^ 2 * (4 * M ^ 2) ^ 2 else 0)
          + q.h * (4 * G + 6 * M ^ 2) ^ 2) := by
        refine sum_le_sum fun i _ => sum_le_sum fun i' _ => ?_
        by_cases h : i = i'
        · subst h
          simp only [ite_true]
          have : 0 ≤ q.h * (4 * G + 6 * M ^ 2) ^ 2 := by positivity
          linarith [hd' i]
        · simp only [h, ite_false, zero_add]; exact ho i i' h
    _ = q.h * ((q.h : ℝ) ^ 2 * (4 * M ^ 2) ^ 2 + q.h * (q.h * (4 * G + 6 * M ^ 2) ^ 2)) := by
        rw [sum_congr rfl fun i hi => by
          rw [sum_add_distrib, sum_ite_eq, ite_eq_left hi, sum_const, nsmul_eq_mul, q.card_a k]]
        rw [sum_const, nsmul_eq_mul, q.card_a k]
    _ = (q.h : ℝ) ^ 3 * ((4 * M ^ 2) ^ 2 + (4 * G + 6 * M ^ 2) ^ 2) := by ring
    _ ≤ (q.h : ℝ) ^ 3 * (4 * G + 10 * M ^ 2) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 0 ≤ G * M ^ 2 := by positivity
        nlinarith [sq_nonneg M, sq_nonneg G, mul_nonneg (sq_nonneg M) (sq_nonneg M)]

end Reading
end CVNet
