import EchoFit.BDeriv
/-! # Tails of the group size and of linear statistics, by moment generating functions -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit

variable [Tuning] {A₁ : ℕ}

namespace BlkB
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Tuning] in
/-- Exponential Markov inequality for a sum over the coordinates. -/
theorem chernoff {p : ι → ℝ} (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1) (u v m : ι → ℝ) (a : ℝ)
    (P : Finset ι → Prop) [DecidablePred P]
    (hm : ∀ j, p j * Real.exp (u j) + (1 - p j) * Real.exp (v j) ≤ Real.exp (m j))
    (hP : ∀ G, P G → a ≤ ∑ j, if j ∈ G then u j else v j) :
    Ex p (fun G => if P G then 1 else 0) ≤ Real.exp (∑ j, m j - a) := by
  have e1 : ∀ G : Finset ι, Real.exp (∑ j, if j ∈ G then u j else v j)
      = ∏ j, if j ∈ G then Real.exp (u j) else Real.exp (v j) := by
    intro G
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ => by split <;> rfl
  have e2 : ∀ G : Finset ι, (if P G then (1 : ℝ) else 0)
      ≤ Real.exp (-a) * ∏ j, if j ∈ G then Real.exp (u j) else Real.exp (v j) := by
    intro G
    rw [← e1, ← Real.exp_add]
    split
    · rename_i hG
      exact Real.one_le_exp (by linarith [hP G hG])
    · exact (Real.exp_pos _).le
  refine (Ex_mono h0 h1 e2).trans ?_
  rw [Ex_const_mul, Ex_prod, sub_eq_neg_add, Real.exp_add, Real.exp_sum]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => hm j) (Real.exp_pos _).le
  exact add_nonneg (mul_nonneg (h0 j) (Real.exp_pos _).le) (mul_nonneg (by linarith [h1 j]) (Real.exp_pos _).le)

theorem exp_neg_le {b h : ℕ} {ℓ : ℝ} (S : Scale A₁ b h ℓ) {x : ℝ} (hx : x ≤ -(9 * Real.log (Real.exp 1 * b))) :
    Real.exp x ≤ 1 / (b : ℝ) ^ 9 := by
  have h1 : Real.log (Real.exp 1 * b) = 1 + Real.log b := by
    rw [Real.log_mul (Real.exp_pos 1).ne' S.b_pos.ne', Real.log_exp]
  have h2 : Real.exp (-(9 * Real.log b)) = 1 / (b : ℝ) ^ 9 := by
    rw [Real.exp_neg, one_div, show (9 : ℝ) * Real.log b = ((9 : ℕ) : ℝ) * Real.log b by norm_num, Real.exp_natCast_mul,
      Real.exp_log S.b_pos]
  rw [← h2]
  exact Real.exp_le_exp.mpr (by rw [h1] at hx; linarith)

/-- The group has at most `2h` points, up to probability `b⁻⁹`. -/
theorem tail_upper {b h : ℕ} {ℓ : ℝ} (S : Scale A₁ b h ℓ) {p : Fin b → ℝ} (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1)
    (hs : ∑ j, p j ≤ h) : Ex p (fun G => if 2 * h < G.card then 1 else 0) ≤ 1 / (b : ℝ) ^ 9 := by
  have h2 := chernoff h0 h1 (fun _ => Real.log 2) (fun _ => 0) p (2 * h * Real.log 2) (fun G => 2 * h < G.card)
    (fun j => by
      rw [Real.exp_log two_pos, Real.exp_zero]
      linarith [Real.add_one_le_exp (p j)])
    (fun G hG => by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
      exact_mod_cast hG.le)
  refine h2.trans (exp_neg_le S ?_)
  have h3 := Real.log_two_gt_d9
  have h4 := S.big
  have h5 := S.h_pos
  have h6 := S.one_le_log
  nlinarith

/-- The group has at least `h/4` points, up to probability `b⁻⁹`. -/
theorem tail_lower {b h : ℕ} {ℓ : ℝ} (S : Scale A₁ b h ℓ) :
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => if 4 * G.card < h then 1 else 0) ≤ 1 / (b : ℝ) ^ 9 := by
  have h2 := chernoff (p := fun _ : Fin b => (h : ℝ) / b) (fun _ => S.ratio_nonneg) (fun _ => S.ratio_le_one)
    (fun _ => -Real.log 4) (fun _ => 0) (fun _ => -(3 / 4 * ((h : ℝ) / b))) (-(h / 4 * Real.log 4))
    (fun G => 4 * G.card < h)
    (fun j => by
      rw [Real.exp_neg, Real.exp_log (by norm_num), Real.exp_zero]
      linarith [Real.add_one_le_exp (-(3 / 4 * ((h : ℝ) / b)))])
    (fun G hG => by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_neg, neg_le_neg_iff]
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
      have : (4 : ℝ) * G.card < h := by exact_mod_cast hG
      linarith)
  refine h2.trans (exp_neg_le S ?_)
  have h3 := Real.log_two_lt_d9
  have h4 := S.big
  have h5 := S.h_pos
  have h6 := S.one_le_log
  have h7 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h8 : (b : ℝ) * (h / b) = h := mul_div_cancel₀ _ S.b_pos.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h7]
  nlinarith

omit [Tuning] in
theorem mgf_coord {t x : ℝ} (h0 : 0 ≤ t) (hx : |x| ≤ 1) :
    t * Real.exp (x * (1 - t)) + (1 - t) * Real.exp (x * (0 - t)) ≤ Real.exp (t * x ^ 2) := by
  have h2 := abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)
  have h3 : t * Real.exp x + (1 - t) ≤ Real.exp (t * x + t * x ^ 2) := by
    have h4 := Real.add_one_le_exp (t * x + t * x ^ 2)
    have h5 := mul_le_mul_of_nonneg_left h2.2 h0
    linarith
  have e1 : Real.exp (x * (1 - t)) = Real.exp (x * (0 - t)) * Real.exp x := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (t * x ^ 2) = Real.exp (x * (0 - t)) * Real.exp (t * x + t * x ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2]
  have h6 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (x * (0 - t))).le
  linarith

/-- One side of the tail of a linear statistic. -/
theorem tail_one_side {b h : ℕ} {ℓ : ℝ} (S : Scale A₁ b h ℓ) (ξ : Fin b → ℝ) (hξ : ∀ j, |ξ j| ≤ 2 * ℓ / √(b : ℝ)) :
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G =>
        if 16 * ℓ ^ 2 * √((h : ℝ) / b) < ∑ j, ξ j * dev ((h : ℝ) / b) G j then 1 else 0)
      ≤ Real.exp (-(12 * Real.log (Real.exp 1 * b))) := by
  have hL1 := S.one_le_log
  have hL2 := S.log_le
  have hL3 := S.big
  have ht0 := S.ratio_pos
  have hbt : (b : ℝ) * (h / b) = h := mul_div_cancel₀ _ S.b_pos.ne'
  have hb := S.b_pos
  have hh := S.h_pos
  have hℓ := S.ℓ_pos
  have ht1 := S.ratio_le_one
  generalize (h : ℝ) / b = t at *
  generalize Real.log (Real.exp 1 * b) = L at *
  have hq : 0 < √t := Real.sqrt_pos.mpr ht0
  obtain ⟨s, hs⟩ : ∃ s, s = √L / (ℓ * √t) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hst : s ^ 2 * t * ℓ ^ 2 = L := by
    rw [hs, div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt ht0.le]
    field_simp
  have hx : ∀ j, t * (s * ξ j) ^ 2 ≤ 4 * L / b := by
    intro j
    have h2 : ξ j ^ 2 ≤ 4 * ℓ ^ 2 / b := by
      have h3 := pow_le_pow_left₀ (abs_nonneg _) (hξ j) 2
      rw [sq_abs, div_pow, Real.sq_sqrt hb.le] at h3
      linarith [show (2 * ℓ) ^ 2 / (b : ℝ) = 4 * ℓ ^ 2 / b by ring]
    calc t * (s * ξ j) ^ 2 = s ^ 2 * t * ξ j ^ 2 := by ring
      _ ≤ s ^ 2 * t * (4 * ℓ ^ 2 / b) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * (s ^ 2 * t * ℓ ^ 2) / b := by ring
      _ = _ := by rw [hst]
  have hx1 : ∀ j, |s * ξ j| ≤ 1 := by
    intro j
    rw [← sq_le_one_iff_abs_le_one]
    have h2 := hx j
    rw [le_div_iff₀ hb] at h2
    have h3 : h * (s * ξ j) ^ 2 ≤ 4 * L := by rw [← hbt]; linarith
    nlinarith
  have h2 := chernoff (p := fun _ : Fin b => t) (fun _ => ht0.le) (fun _ => ht1)
    (fun j => s * ξ j * (1 - t)) (fun j => s * ξ j * (0 - t)) (fun j => t * (s * ξ j) ^ 2) (s * (16 * ℓ ^ 2 * √t))
    (fun G => 16 * ℓ ^ 2 * √t < ∑ j, ξ j * dev t G j)
    (fun j => mgf_coord ht0.le (hx1 j))
    (fun G hG => by
      refine (mul_le_mul_of_nonneg_left hG.le hs0).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold dev
      split <;> ring)
  refine h2.trans (Real.exp_le_exp.mpr ?_)
  have h3 : ∑ j, t * (s * ξ j) ^ 2 ≤ 4 * L := by
    refine (Finset.sum_le_sum fun j _ => hx j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hb.ne']
  have h4 : s * (16 * ℓ ^ 2 * √t) = 16 * (ℓ * √L) := by
    rw [hs]; field_simp
  have h5 : √L ≤ ℓ := Real.sqrt_le_iff.mpr ⟨hℓ.le, hL2⟩
  have h6 : √L * √L = L := Real.mul_self_sqrt (by linarith)
  have h7 : L ≤ ℓ * √L := by
    calc L = √L * √L := h6.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)
  rw [h4]
  linarith

end BlkB

open BlkB in
/-- Tails of the group size and of the linear statistic. -/
theorem blockTail (A₁ : ℕ) : BlockTail A₁ := by
  intro b h ℓ S
  refine ⟨fun p h0 h1 hs => tail_upper S h0 h1 hs, tail_lower S, fun ξ hξ => ?_⟩
  have h1 := tail_one_side S ξ hξ
  have h2 := tail_one_side S (fun j => -ξ j) fun j => by rw [abs_neg]; exact hξ j
  have h3 : ∀ G : Finset (Fin b), (if 16 * ℓ ^ 2 * √((h : ℝ) / b) < |∑ j, ξ j * dev ((h : ℝ) / b) G j| then (1 : ℝ) else 0)
      ≤ (if 16 * ℓ ^ 2 * √((h : ℝ) / b) < ∑ j, ξ j * dev ((h : ℝ) / b) G j then (1 : ℝ) else 0)
        + (if 16 * ℓ ^ 2 * √((h : ℝ) / b) < ∑ j, -ξ j * dev ((h : ℝ) / b) G j then (1 : ℝ) else 0) := by
    intro G
    have e : ∑ j, -ξ j * dev ((h : ℝ) / b) G j = -∑ j, ξ j * dev ((h : ℝ) / b) G j := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    have h4 : (0 : ℝ) ≤ if 16 * ℓ ^ 2 * √((h : ℝ) / b) < ∑ j, ξ j * dev ((h : ℝ) / b) G j then (1 : ℝ) else 0 := by
      split <;> norm_num
    have h5 : (0 : ℝ) ≤ if 16 * ℓ ^ 2 * √((h : ℝ) / b) < -∑ j, ξ j * dev ((h : ℝ) / b) G j then (1 : ℝ) else 0 := by
      split <;> norm_num
    by_cases hG : 16 * ℓ ^ 2 * √((h : ℝ) / b) < |∑ j, ξ j * dev ((h : ℝ) / b) G j|
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hG)]
      rcases lt_abs.mp hG with h6 | h6
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h6)]; linarith
      · rw [ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true h6)]; linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hG)]; linarith
  refine (Ex_mono (fun _ => S.ratio_nonneg) (fun _ => S.ratio_le_one) h3).trans ?_
  rw [Ex_add]
  have hL := S.one_le_log
  have h4 : (2 : ℝ) ≤ Real.exp (3 * Real.log (Real.exp 1 * b)) := by
    linarith [Real.add_one_le_exp (3 * Real.log (Real.exp 1 * b))]
  have h5 : Real.exp (-(9 * Real.log (Real.exp 1 * b)))
      = Real.exp (3 * Real.log (Real.exp 1 * b)) * Real.exp (-(12 * Real.log (Real.exp 1 * b))) := by
    rw [← Real.exp_add]; ring_nf
  have h6 := exp_neg_le S (le_refl (-(9 * Real.log (Real.exp 1 * b))))
  have h7 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(12 * Real.log (Real.exp 1 * b)))).le
  linarith

end EchoFit
