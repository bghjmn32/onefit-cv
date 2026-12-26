import EchoFit.COdd
import EchoFit.CAbs
/-! # The mean of the term with the smoothed absolute value

`E[a_j ψ(S_r)]` is `t (1-t) X_{rj} E ψ'(S_r)` up to `t X_{rj}² / τ`, and `E ψ'(S_r)` is at most `C ℓ³ / √h`. -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit.BlkC

variable [Tuning] {A₁ : ℕ}

variable {b h : ℕ} {ℓ : ℝ} {X Y : Fin b → Fin b → ℝ}

omit [Tuning] in
theorem SS_insert_erase (X : Fin b → Fin b → ℝ) (t : ℝ) (G : Finset (Fin b)) (j r : Fin b) :
    SS X t (insert j G) r = SS X t (G.erase j) r + X r j := by
  rw [← SS_insert X t (Finset.notMem_erase j G) r, Finset.insert_erase_eq_insert]

omit [Tuning] in
/-- Mean of the product of one centred indicator and the smoothed absolute value. -/
theorem mean_term {t τ : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hτ : 0 < τ) (X : Fin b → Fin b → ℝ) (r j : Fin b) :
    |Ex (fun _ : Fin b => t) (fun G => psi τ (SS X t G r) * dev t G j)|
      ≤ t * (|X r j| * |Ex (fun _ : Fin b => t) (fun G => gf (SS X t G r / τ))| + X r j ^ 2 / τ) := by
  set rem : Finset (Fin b) → ℝ := fun G =>
    psi τ (SS X t (G.erase j) r + X r j) - psi τ (SS X t (G.erase j) r) - X r j * gf (SS X t G r / τ) with hrem
  have h2 : ∀ G, |rem G| ≤ X r j ^ 2 / τ := by
    intro G
    by_cases hj : j ∈ G
    · have e : SS X t G r = SS X t (G.erase j) r + X r j := by
        rw [← SS_insert_erase, Finset.insert_eq_of_mem hj]
      simp only [hrem]
      rw [e]; exact psi_taylor' hτ _ _
    · have e : SS X t G r = SS X t (G.erase j) r := by rw [Finset.erase_eq_of_notMem hj]
      simp only [hrem]
      rw [e]; exact psi_taylor hτ _ _
  have h1t : 0 ≤ 1 - t := by linarith
  have e : Ex (fun _ : Fin b => t) (fun G => psi τ (SS X t G r) * dev t G j)
      = t * (1 - t) * (X r j * Ex (fun _ : Fin b => t) (fun G => gf (SS X t G r / τ)) + Ex (fun _ : Fin b => t) rem) := by
    rw [Ex_split _ j, ← Ex_const_mul _ (X r j), ← Ex_add, ← Ex_const_mul]
    refine Ex_congr fun G => ?_
    rw [dev_insert_self, dev_erase_self, SS_insert_erase]
    simp only [hrem]; ring
  have h3 : |Ex (fun _ : Fin b => t) rem| ≤ X r j ^ 2 / τ := by
    refine (abs_Ex_le (fun _ => h0) (fun _ => h1) _).trans ?_
    rw [← Ex_const (fun _ : Fin b => t) (X r j ^ 2 / τ)]
    exact Ex_mono (fun _ => h0) (fun _ => h1) h2
  rw [e, abs_mul, abs_of_nonneg (mul_nonneg h0 h1t)]
  have h4 : |X r j * Ex (fun _ : Fin b => t) (fun G => gf (SS X t G r / τ)) + Ex (fun _ : Fin b => t) rem|
      ≤ |X r j| * |Ex (fun _ : Fin b => t) (fun G => gf (SS X t G r / τ))| + X r j ^ 2 / τ := by
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_mul _ _)) h3)
  have h5 : t * (1 - t) ≤ t := by nlinarith
  exact mul_le_mul h5 h4 (abs_nonneg _) h0

/-- Mean of the derivative of the smoothed absolute value of one linear statistic. -/
theorem mean_gf_le (S : Scale A₁ b h ℓ) (M : Mats b ℓ X Y) {lo τ : ℝ} (hlo : 0 < lo) (h1 : lo * √((h : ℝ) / b) ≤ τ)
    (r : Fin b) :
    |Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => gf (SS X ((h : ℝ) / b) G r / τ))|
      ≤ 36 / lo ^ 3 * ℓ ^ 3 / √(h : ℝ) := by
  have hτ := tau_pos S hlo h1
  have hl := S.ℓ_pos
  have h2 := abs_Ex_gf_le S.ratio_nonneg S.ratio_le_one hτ (X r)
  have h3 : ∑ l, |X r l| ^ 3 ≤ 2 * ℓ / √(b : ℝ) * ℓ ^ 2 := by
    calc ∑ l, |X r l| ^ 3 ≤ ∑ l, 2 * ℓ / √(b : ℝ) * X r l ^ 2 := Finset.sum_le_sum fun l _ => by
          rw [← sq_abs (X r l), pow_succ' _ 2]
          exact mul_le_mul_of_nonneg_right (M.Xe r l) (sq_nonneg _)
      _ = 2 * ℓ / √(b : ℝ) * ∑ l, X r l ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (M.rowX r) (by positivity)
  have h4 := ratio_div_cube_le S hlo h1
  have h5 : 0 ≤ (h : ℝ) / b / τ ^ 3 := div_nonneg S.ratio_nonneg (by positivity)
  refine h2.trans ?_
  calc _ ≤ 18 * ((h : ℝ) / b / τ ^ 3) * (2 * ℓ / √(b : ℝ) * ℓ ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 36 * ℓ ^ 3 * ((h : ℝ) / b / τ ^ 3 * (1 / √(b : ℝ))) := by ring
    _ ≤ 36 * ℓ ^ 3 * (1 / (lo ^ 3 * √(h : ℝ))) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by
        have h6 := (sqrt_h_pos S).ne'
        have h7 := hlo.ne'
        field_simp

/-- Constant of the bound on the mean. -/
noncomputable def cM (lo : ℝ) : ℝ := 36 / lo ^ 3 + 1 / lo

theorem TT_mean (S : Scale A₁ b h ℓ) (M : Mats b ℓ X Y) {lo τ : ℝ} (hlo : 0 < lo) (h1 : lo * √((h : ℝ) / b) ≤ τ) :
    |Ex (fun _ : Fin b => (h : ℝ) / b) (TT X Y ((h : ℝ) / b) τ)| ≤ cM lo * ℓ ^ 5 * √(h : ℝ) := by
  have hτ := tau_pos S hlo h1
  have hl := S.ℓ_pos
  have hh := S.h_pos
  have hs := sqrt_h_pos S
  have hs2 : √(h : ℝ) ^ 2 = h := Real.sq_sqrt hh.le
  have hb : 0 < √(b : ℝ) := Real.sqrt_pos.mpr S.b_pos
  have ht := S.ratio_nonneg
  set t := (h : ℝ) / b with htdef
  set κ := 36 / lo ^ 3 * ℓ ^ 3 / √(h : ℝ) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  -- expansion of the mean
  have e : Ex (fun _ : Fin b => t) (TT X Y t τ)
      = ∑ j, ∑ r, Y j r * Ex (fun _ : Fin b => t) (fun G => psi τ (SS X t G r) * dev t G j) := by
    have e1 : ∀ G, TT X Y t τ G = ∑ j, ∑ r, Y j r * (psi τ (SS X t G r) * dev t G j) := fun G => by
      unfold TT vv
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Ex_congr e1]
    simp only [Ex_sum, Ex_const_mul]
  -- one point
  have h2 : ∀ j ∈ (univ : Finset (Fin b)), |∑ r, Y j r * Ex (fun _ : Fin b => t) (fun G => psi τ (SS X t G r) * dev t G j)|
      ≤ t * (κ * ℓ ^ 2 + ℓ ^ 3 / (τ * √(b : ℝ))) := by
    intro j _
    have h3 : ∀ r ∈ (univ : Finset (Fin b)), |Y j r * Ex (fun _ : Fin b => t) (fun G => psi τ (SS X t G r) * dev t G j)|
        ≤ t * κ * (|X r j| * |Y j r|) + t * (ℓ / √(b : ℝ)) / τ * X r j ^ 2 := by
      intro r _
      rw [abs_mul]
      have h4 := mean_term ht S.ratio_le_one hτ X r j
      have h5 := mean_gf_le S M hlo h1 r
      have h6 : |Ex (fun _ : Fin b => t) (fun G => psi τ (SS X t G r) * dev t G j)| ≤ t * (|X r j| * κ + X r j ^ 2 / τ) :=
        h4.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)) le_rfl) ht)
      have h7 : 0 ≤ t * (X r j ^ 2 / τ) := by positivity
      calc _ ≤ |Y j r| * (t * (|X r j| * κ + X r j ^ 2 / τ)) := mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
        _ = t * κ * (|X r j| * |Y j r|) + |Y j r| * (t * (X r j ^ 2 / τ)) := by ring
        _ ≤ t * κ * (|X r j| * |Y j r|) + ℓ / √(b : ℝ) * (t * (X r j ^ 2 / τ)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right (M.Ye j r) h7)
        _ = _ := by ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h3).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc _ ≤ t * κ * ℓ ^ 2 + t * (ℓ / √(b : ℝ)) / τ * ℓ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (M.sum_abs_mul_le j) (by positivity))
            (mul_le_mul_of_nonneg_left (M.colX j) (by positivity))
      _ = _ := by field_simp
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h2).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h8 : ℓ ^ 3 / (τ * √(b : ℝ)) ≤ ℓ ^ 3 / (lo * √(h : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (lo_sqrt_le S h1)
  have h9 : ℓ ^ 3 ≤ ℓ ^ 5 := pow_le_pow_right₀ S.one_le (by norm_num)
  have h10 : (b : ℝ) * t = h := by rw [mul_comm]; exact ratio_mul_b S
  calc _ = h * (κ * ℓ ^ 2 + ℓ ^ 3 / (τ * √(b : ℝ))) := by rw [← h10]; ring
    _ ≤ h * (κ * ℓ ^ 2 + ℓ ^ 3 / (lo * √(h : ℝ))) := mul_le_mul_of_nonneg_left (add_le_add le_rfl h8) hh.le
    _ = √(h : ℝ) * (36 / lo ^ 3 * ℓ ^ 5 + 1 / lo * ℓ ^ 3) := by
        rw [hκ]
        nth_rewrite 1 [← hs2]
        field_simp
    _ ≤ √(h : ℝ) * (36 / lo ^ 3 * ℓ ^ 5 + 1 / lo * ℓ ^ 5) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h9 (by positivity))) hs.le
    _ = _ := by unfold cM; ring

end EchoFit.BlkC
