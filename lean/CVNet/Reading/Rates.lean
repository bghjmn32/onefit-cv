import CVNet.Reading.DesignVariance
import CVNet.Reading.Assemble
/-! # Foldwise reading: main theorem with rate `h/n + h^{-1/2} + n^{-1/2}` -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

theorem pair_var (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (h : ℕ) (k l : Fin κ.K),
    1 ≤ h → 2 * h ≤ I.b → k ≠ l →
    ∫ x, srcMean h (fun a : Fin κ.K → Finset (Fin I.b) => (Yp I x k l (a k) (a l)
      - srcMean h fun a : Fin κ.K → Finset (Fin I.b) => Yp I x k l (a k) (a l)) ^ 2) ∂I.law
      ≤ 2 * ((h : ℝ) ^ 3 * (C * I.n ^ (ε - 2))) := by
  obtain ⟨C, hC0, hC⟩ := var_col.{u} κ hε
  refine ⟨C, hC0, fun I h k l hh h2 hkl => ?_⟩
  have hb : h ≤ I.b := by omega
  have hB0 : 0 ≤ (h : ℝ) ^ 3 * (C * I.n ^ (ε - 2)) := by
    have := Real.rpow_nonneg I.n_pos.le (ε - 2); positivity
  have aY := fun A B => am_Yp I k l A B
  have aYr : ∀ A, AM I.law fun x : I.Ω => dsg_foldMean h (Yp I x k l A) :=
    fun A => am_avg I _ (fun B x => Yp I x k l A B) (aY A)
  have aYc : ∀ B, AM I.law fun x : I.Ω => dsg_foldMean h fun A => Yp I x k l A B :=
    fun B => am_avg I _ (fun A x => Yp I x k l A B) fun A => aY A B
  have aμ : AM I.law fun x : I.Ω => dsg_foldMean h fun A => dsg_foldMean h (Yp I x k l A) := am_avg I _ _ aYr
  have e1 : ∀ x : I.Ω, srcMean h (fun a : Fin κ.K → Finset (Fin I.b) => (Yp I x k l (a k) (a l)
      - srcMean h fun a : Fin κ.K → Finset (Fin I.b) => Yp I x k l (a k) (a l)) ^ 2)
      = dsg_foldMean h fun A => dsg_foldMean h fun B => (Yp I x k l A B
        - dsg_foldMean h fun A => dsg_foldMean h (Yp I x k l A)) ^ 2 := by
    intro x
    rw [dsg_srcMean_two hb hkl fun A B => Yp I x k l A B]
    exact dsg_srcMean_two hb hkl fun A B => (Yp I x k l A B - dsg_foldMean h fun A => dsg_foldMean h (Yp I x k l A)) ^ 2
  simp only [e1]
  have a1 : AM I.law fun x : I.Ω => dsg_foldMean h fun A => dsg_foldMean h fun B =>
      (Yp I x k l A B - dsg_foldMean h (Yp I x k l A)) ^ 2 :=
    am_avg I _ _ fun A => am_avg I _ _ fun B => (am_sub (aY A B) (aYr A)).pow 2
  have a2 : AM I.law fun x : I.Ω => dsg_foldMean h fun B => dsg_foldMean h fun A =>
      (Yp I x k l A B - dsg_foldMean h fun A => Yp I x k l A B) ^ 2 :=
    am_avg I _ _ fun B => am_avg I _ _ fun A => (am_sub (aY A B) (aYc B)).pow 2
  have a0 : AM I.law fun x : I.Ω => dsg_foldMean h fun A => dsg_foldMean h fun B =>
      (Yp I x k l A B - dsg_foldMean h fun A => dsg_foldMean h (Yp I x k l A)) ^ 2 :=
    am_avg I _ _ fun A => am_avg I _ _ fun B => (am_sub (aY A B) aμ).pow 2
  refine (integral_mono a0.integrable (a1.add a2).integrable fun x => two_var hb (Yp I x k l)).trans ?_
  rw [integral_add a1.integrable a2.integrable, two_mul]
  refine add_le_add ?_ ?_
  · have h3 : ∫ x, dsg_foldMean h (fun A => dsg_foldMean h fun B =>
        (Yp I x k l A B - dsg_foldMean h (Yp I x k l A)) ^ 2) ∂I.law
        = dsg_foldMean h fun A => ∫ x, dsg_foldMean h (fun B => (Yp I x k l A B - dsg_foldMean h (Yp I x k l A)) ^ 2) ∂I.law :=
      dsg_integral_avg fun A _ => (am_avg I _ _ fun B => (am_sub (aY A B) (aYr A)).pow 2).integrable
    rw [h3]
    exact dsg_avg_le_const hB0 fun A hA => hC I h k l A hh h2 hkl (mem_powersetCard.1 hA).2
  · have h3 : ∫ x, dsg_foldMean h (fun B => dsg_foldMean h fun A =>
        (Yp I x k l A B - dsg_foldMean h fun A => Yp I x k l A B) ^ 2) ∂I.law
        = dsg_foldMean h fun B => ∫ x, dsg_foldMean h (fun A => (Yp I x k l A B - dsg_foldMean h fun A => Yp I x k l A B) ^ 2) ∂I.law :=
      dsg_integral_avg fun B _ => (am_avg I _ _ fun A => (am_sub (aY A B) (aYc B)).pow 2).integrable
    rw [h3]
    refine dsg_avg_le_const hB0 fun B hB => ?_
    have h4 := hC I h l k B hh h2 (Ne.symm hkl) (mem_powersetCard.1 hB).2
    refine le_trans (le_of_eq ?_) h4
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have e2 : ∀ A, Yp I x k l A B = Yp I x l k B A := fun A => Yp_symm I x k l A B
    simp only [e2]

theorem am_srcMean (I : Inst.{u} κ) (h : ℕ) (f : (Fin κ.K → Finset (Fin I.b)) → I.Ω → ℝ) (hf : ∀ a, AM I.law (f a)) :
    AM I.law fun x => srcMean h fun a => f a x := am_avg I (srcs κ.K I.b h) f hf

/-- The double sum of an ordered fold pair `(k,l)` minus its design mean (0 for `k = l`). -/
noncomputable def Zp (I : Inst.{u} κ) (h : ℕ) (k l : Fin κ.K) (a : Fin κ.K → Finset (Fin I.b)) (x : I.Ω) : ℝ :=
  if k = l then 0 else Yp I x k l (a k) (a l) - srcMean h fun a : Fin κ.K → Finset (Fin I.b) => Yp I x k l (a k) (a l)

theorem am_Zp (I : Inst.{u} κ) (h : ℕ) (k l : Fin κ.K) (a : Fin κ.K → Finset (Fin I.b)) : AM I.law (Zp I h k l a) := by
  unfold Zp
  by_cases hkl : k = l
  · simp only [hkl, ite_true]; exact AM.const 0
  · simp only [hkl, ite_false]
    exact am_sub (am_Yp I k l _ _) (am_srcMean I h (fun a x => Yp I x k l (a k) (a l)) fun a => am_Yp I k l _ _)

theorem ChatFold_sub_mean (I : Inst.{u} κ) {h : ℕ} (hb : h ≤ I.b) (a : Fin κ.K → Finset (Fin I.b)) (x : I.Ω) :
    I.S.ChatFold κ.T h x a - srcMean h (fun a => I.S.ChatFold κ.T h x a)
      = (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) * ∑ k, ∑ l, Zp I h k l a x := by
  have e : ∀ a, I.S.ChatFold κ.T h x a = (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) *
      ∑ k, ∑ l, if k = l then 0 else Yp I x k l (a k) (a l) := fun a => ChatFold_eq I h x a
  have em : srcMean h (fun a => I.S.ChatFold κ.T h x a) = (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) *
      ∑ k, ∑ l, srcMean h (fun a : Fin κ.K → Finset (Fin I.b) => if k = l then 0 else Yp I x k l (a k) (a l)) := by
    rw [dsg_srcMean_congr fun a _ => e a, dsg_srcMean_const_mul, dsg_srcMean_sum]
    congr 1
    exact sum_congr rfl fun k _ => dsg_srcMean_sum _ _ _
  rw [e a, em, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  unfold Zp
  by_cases hkl : k = l
  · simp only [hkl, ite_true]; rw [dsg_srcMean_const hb, sub_zero]
  · simp only [hkl, ite_false]

theorem sq_dsum_le (K : ℕ) (f : Fin K → Fin K → ℝ) : (∑ k, ∑ l, f k l) ^ 2 ≤ K * (K * ∑ k, ∑ l, f k l ^ 2) := by
  have s1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin K))) (f := fun k => ∑ l, f k l)
  rw [card_univ, Fintype.card_fin] at s1
  refine s1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have s2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin K))) (f := fun l => f k l)
  rwa [card_univ, Fintype.card_fin] at s2

theorem am_ChatFold_sub (I : Inst.{u} κ) {h : ℕ} (hb : h ≤ I.b) (a : Fin κ.K → Finset (Fin I.b)) :
    AM I.law fun x => I.S.ChatFold κ.T h x a - srcMean h (fun a => I.S.ChatFold κ.T h x a) := by
  have e : (fun x => I.S.ChatFold κ.T h x a - srcMean h (fun a => I.S.ChatFold κ.T h x a))
      = fun x => (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) * ∑ k, ∑ l, Zp I h k l a x :=
    funext fun x => ChatFold_sub_mean I hb a x
  rw [e]
  exact (AM.sum _ fun k _ => AM.sum _ fun l _ => am_Zp I h k l a).const_mul _

theorem design_sq_a (I : Inst.{u} κ) {h : ℕ} (hb : h ≤ I.b) (a : Fin κ.K → Finset (Fin I.b)) :
    ∫ x, (I.S.ChatFold κ.T h x a - srcMean h (fun a => I.S.ChatFold κ.T h x a)) ^ 2 ∂I.law
      ≤ ((I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b))) ^ 2 *
        (κ.K * (κ.K * ∑ k, ∑ l, ∫ x, Zp I h k l a x ^ 2 ∂I.law)) := by
  have aS : ∀ k l, AM I.law fun x => Zp I h k l a x ^ 2 := fun k l => (am_Zp I h k l a).pow 2
  have aT : AM I.law fun x => ((I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b))) ^ 2 *
        (κ.K * (κ.K * ∑ k, ∑ l, Zp I h k l a x ^ 2)) :=
    (((AM.sum _ fun k _ => AM.sum _ fun l _ => aS k l).const_mul _).const_mul _).const_mul _
  refine (integral_mono ((am_ChatFold_sub I hb a).pow 2).integrable aT.integrable fun x => ?_).trans (le_of_eq ?_)
  · show (I.S.ChatFold κ.T h x a - srcMean h (fun a => I.S.ChatFold κ.T h x a)) ^ 2 ≤ _
    rw [ChatFold_sub_mean I hb a x, mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_dsum_le κ.K fun k l => Zp I h k l a x) (sq_nonneg _)
  · rw [integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun k _ => (AM.sum _ fun l _ => aS k l).integrable,
      sum_congr rfl fun k _ => integral_finsetSum _ fun l _ => (aS k l).integrable]

theorem design_var (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (h : ℕ),
    1 ≤ h → 2 * h ≤ I.b →
    srcMean h (fun a => ∫ x, (I.S.ChatFold κ.T h x a - srcMean h fun a => I.S.ChatFold κ.T h x a) ^ 2 ∂I.law)
      ≤ C * I.n ^ ε / h := by
  obtain ⟨C, hC0, hC⟩ := pair_var.{u} κ hε
  refine ⟨2 * C, by positivity, fun I h hh h2 => ?_⟩
  have hb : h ≤ I.b := by omega
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have hK : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  have hn : 0 < I.n := I.n_pos
  refine (dsg_srcMean_mono fun a _ => design_sq_a I hb a).trans ?_
  rw [dsg_srcMean_const_mul, dsg_srcMean_const_mul, dsg_srcMean_const_mul, dsg_srcMean_sum]
  have hB0 : 0 ≤ 2 * ((h : ℝ) ^ 3 * (C * I.n ^ (ε - 2))) := by
    have := Real.rpow_nonneg I.n_pos.le (ε - 2); positivity
  have h5 : ∀ k l : Fin κ.K, srcMean h (fun a => ∫ x, Zp I h k l a x ^ 2 ∂I.law)
      ≤ 2 * ((h : ℝ) ^ 3 * (C * I.n ^ (ε - 2))) := by
    intro k l
    rw [← dsg_integral_srcMean fun a _ => ((am_Zp I h k l a).pow 2).integrable]
    unfold Zp
    by_cases hkl : k = l
    · simp only [hkl, ite_true]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, dsg_srcMean_const hb, integral_zero]
      exact hB0
    · simp only [hkl, ite_false]
      exact hC I h k l hh h2 hkl
  have h4 : ∑ k : Fin κ.K, srcMean h (fun a => ∑ l, ∫ x, Zp I h k l a x ^ 2 ∂I.law)
      ≤ κ.K * (κ.K * (2 * ((h : ℝ) ^ 3 * (C * I.n ^ (ε - 2))))) := by
    refine (sum_le_sum (g := fun _ => κ.K * (2 * ((h : ℝ) ^ 3 * (C * I.n ^ (ε - 2))))) fun k _ => ?_).trans
      (le_of_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]))
    rw [dsg_srcMean_sum]
    exact (sum_le_sum (g := fun _ => 2 * ((h : ℝ) ^ 3 * (C * I.n ^ (ε - 2)))) fun l _ => h5 k l).trans
      (le_of_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hK.le) hK.le)
    (sq_nonneg _)).trans (le_of_eq ?_)
  have h6 : I.n ^ (ε - 2) = I.n ^ ε / I.n ^ 2 := by
    rw [Real.rpow_sub hn]; congr 1; exact Real.rpow_natCast _ 2
  have h7 : I.n = (κ.K : ℝ) * I.b := rfl
  rw [h6]
  obtain ⟨N, hN⟩ : ∃ N, N = I.n ^ ε := ⟨_, rfl⟩
  rw [← hN, h7]
  field_simp

theorem design_L1 (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (h : ℕ),
    1 ≤ h → 2 * h ≤ I.b →
    srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - srcMean h fun a => I.S.ChatFold κ.T h x a| ∂I.law)
      ≤ C * I.n ^ ε * (1 / √(h : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := design_var.{u} κ hε
  refine ⟨C + 1, by positivity, fun I h hh h2 => ?_⟩
  have hb : h ≤ I.b := by omega
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hN1 : 1 ≤ I.n ^ ε := Real.one_le_rpow ((one_le_b_real I).trans (b_le_n I)) hε.le
  obtain ⟨s, hs⟩ : ∃ s, s = √(h : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 hh0
  have hs2 : (h : ℝ) = s ^ 2 := by rw [hs, Real.sq_sqrt hh0.le]
  have h3 : ∀ a ∈ srcs κ.K I.b h, ∫ x, |I.S.ChatFold κ.T h x a - srcMean h fun a => I.S.ChatFold κ.T h x a| ∂I.law
      ≤ s / 2 * ∫ x, (I.S.ChatFold κ.T h x a - srcMean h fun a => I.S.ChatFold κ.T h x a) ^ 2 ∂I.law + 1 / s / 2 :=
    fun a _ => (abs_le_of_sq (am_ChatFold_sub I hb a) hs0).trans (le_of_eq (by ring))
  refine (dsg_srcMean_mono h3).trans ?_
  rw [dsg_srcMean_add, dsg_srcMean_const_mul, dsg_srcMean_const hb, ← hs]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hC I h hh h2) (by positivity)) le_rfl).trans ?_
  rw [hs2]
  have e : s / 2 * (C * I.n ^ ε / s ^ 2) + 1 / s / 2 = (C * I.n ^ ε + 1) / 2 * (1 / s) := by field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : 0 ≤ C * I.n ^ ε := by positivity
  nlinarith

theorem fold_core (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (h : ℕ),
    1 ≤ h → 2 * h ≤ I.b →
    srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - Qform (ddot I x)| ∂I.law)
      ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := design_L1.{u} κ hε
  obtain ⟨C₂, hC₂0, hC₂⟩ := bias_L1.{u} κ hε
  refine ⟨C₁ + κ.K * C₂, by positivity, fun I h hh h2 => ?_⟩
  have hb : h ≤ I.b := by omega
  have hn : 0 < I.n := I.n_pos
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have hK2 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  have hK : (0 : ℝ) < κ.K := by linarith
  have h7 : I.n = (κ.K : ℝ) * I.b := rfl
  have aC : ∀ a, AM I.law fun x => I.S.ChatFold κ.T h x a - srcMean h (fun a => I.S.ChatFold κ.T h x a) :=
    am_ChatFold_sub I hb
  have aQ : AM I.law fun x => Qform (ddot I x) := am_Qc I
  have aF : ∀ a ∈ srcs κ.K I.b h, AM I.law fun x => I.S.ChatFold κ.T h x a := fun a ha =>
    am_ChatFold ⟨h, a, hh, hb, fun k => (mem_srcs.1 ha k)⟩
  have aM : AM I.law fun x => srcMean h (fun a => I.S.ChatFold κ.T h x a) - Qform (ddot I x) := by
    obtain ⟨a0, ha0⟩ := srcs_nonempty (K := κ.K) hb
    have e : (fun x => srcMean h (fun a => I.S.ChatFold κ.T h x a) - Qform (ddot I x))
        = fun x => I.S.ChatFold κ.T h x a0 - (I.S.ChatFold κ.T h x a0 - srcMean h (fun a => I.S.ChatFold κ.T h x a))
          - Qform (ddot I x) := by funext x; ring
    rw [e]
    exact am_sub (am_sub (aF a0 ha0) (aC a0)) aQ
  have h3 : ∀ a ∈ srcs κ.K I.b h, ∫ x, |I.S.ChatFold κ.T h x a - Qform (ddot I x)| ∂I.law
      ≤ ∫ x, |I.S.ChatFold κ.T h x a - srcMean h (fun a => I.S.ChatFold κ.T h x a)| ∂I.law
        + ∫ x, |srcMean h (fun a => I.S.ChatFold κ.T h x a) - Qform (ddot I x)| ∂I.law := by
    intro a _
    have := int_abs_add_le (aC a) aM
    simp only [sub_add_sub_cancel] at this
    exact this
  refine (dsg_srcMean_mono h3).trans ?_
  rw [dsg_srcMean_add, dsg_srcMean_const hb]
  refine (add_le_add (hC₁ I h hh h2) (hC₂ I h hh hb)).trans ?_
  have e1 : (h : ℝ) / I.b = κ.K * ((h : ℝ) / I.n) := by rw [h7]; field_simp
  have e2 : √(1 / (I.b : ℝ)) ≤ κ.K * (1 / √(I.n)) := by
    have e3 : (1 : ℝ) / I.b = κ.K * (1 / I.n) := by rw [h7]; field_simp
    rw [e3, Real.sqrt_mul hK.le, Real.sqrt_div zero_le_one, Real.sqrt_one]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.sqrt_le_left hK.le]
    nlinarith
  obtain ⟨N, hN⟩ : ∃ N, N = I.n ^ ε := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ Real.rpow_pos_of_pos hn _
  rw [← hN, e1]
  have p1 : 0 ≤ (h : ℝ) / I.n := by positivity
  have p2 : 0 ≤ 1 / √(h : ℝ) := by positivity
  have p3 : 0 ≤ 1 / √(I.n) := by positivity
  have q1 : (κ.K * ((h : ℝ) / I.n) + √(1 / (I.b : ℝ))) * (C₂ * N)
      ≤ (κ.K * ((h : ℝ) / I.n) + κ.K * (1 / √(I.n))) * (C₂ * N) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have q2 : 0 ≤ C₁ * N * ((h : ℝ) / I.n) := by positivity
  have q3 : 0 ≤ C₁ * N * (1 / √(I.n)) := by positivity
  have q4 : 0 ≤ κ.K * C₂ * N * (1 / √(h : ℝ)) := by positivity
  nlinarith

theorem fold_L1 (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (h : ℕ), 1 ≤ h → 2 * h ≤ I.b →
    srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
    srcMean h (fun a => ∫ x, |I.VtrFold h a x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
    srcMean h (fun a => pairSignMean fun e => ∫ x, |I.VtrFoldSign h a e x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
    srcMean h (fun a => pairSignMean fun e => ∫ x, |I.VtrFoldOnce h a e x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := fold_core.{u} κ hε
  obtain ⟨C₂, hC₂0, hC₂⟩ := assemble.{u} κ hε
  refine ⟨C₁ + C₂, by positivity, fun I h hh h2 => ?_⟩
  have hb : h ≤ I.b := by omega
  obtain ⟨h1, h3, h4⟩ := hC₂ I h _ hh hb (hC₁ I h hh h2)
  have hn : 0 < I.n := I.n_pos
  obtain ⟨N, hN⟩ : ∃ N, N = I.n ^ ε := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ Real.rpow_pos_of_pos hn _
  simp only [← hN] at h1 h3 h4 ⊢
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨p, hp⟩ : ∃ p, p = (h : ℝ) / I.n := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / √(h : ℝ) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / √(I.n) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  simp only [← hp, ← hs, ← ht] at h1 h3 h4 ⊢
  have a1 : 0 ≤ C₂ * N * p := by positivity
  have a2 : 0 ≤ C₂ * N * s := by positivity
  have e1 : C₁ * N * (p + s + t) + C₂ * N * t ≤ (C₁ + C₂) * N * (p + s + t) := by nlinarith
  have e2 : C₁ * N * (p + s + t) + C₂ * N * (t + s) ≤ (C₁ + C₂) * N * (p + s + t) := by nlinarith
  refine ⟨h1.trans e1, h3.trans e1, ?_, ?_⟩
  · simp only [VtrFoldSign_eq]
    exact (h4 _ coef_ordered fun q x => chatW_ordered I q x).trans e2
  · simp only [VtrFoldOnce_eq]
    exact (h4 _ coef_unordered fun q x => chatW_unordered I q x).trans e2

end Reading
end CVNet
