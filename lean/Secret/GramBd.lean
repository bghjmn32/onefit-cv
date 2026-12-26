import Secret.Probe
import Secret.GramForm
/-! # Size of the Gram expressions and of the error direction -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret

variable {K b d κ : ℕ} {t e0 R : ℝ}

theorem abs_sum_le_const {ι : Type*} (s : Finset ι) (f : ι → ℝ) {M : ℝ} (h : ∀ i ∈ s, |f i| ≤ M) : |∑ i ∈ s, f i| ≤ s.card * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul]

theorem card_erase_real (k : Fin K) : ((univ.erase k).card : ℝ) = K - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by have := k.pos; omega), Nat.cast_one]

theorem inv_sqrt_le_one {a : ℝ} (h : 1 ≤ a) : (√a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 h)

section
variable (S : Scale K b d κ t) {x : Pt K b → Raw d} (hx : RawGood R κ x) (hR : K * (R / κ) ≤ 1 / 2)
include S hx hR

theorem gram_le (m p : Fin K) : |Gm x m p| ≤ 2 := by
  have h1 := S.K2
  have h2 := hx.gram m p
  have h3 : 0 ≤ R / κ := (abs_nonneg _).trans h2
  have h4 : R / κ ≤ 1 := by nlinarith
  have h5 : |Gm x m p| ≤ |dot (gv x m) (gv x p) - if m = p then 1 else 0| + |if m = p then (1 : ℝ) else 0| := by
    have := abs_add_le (dot (gv x m) (gv x p) - if m = p then 1 else 0) (if m = p then (1 : ℝ) else 0)
    simpa [Gm] using this
  have h6 : |if m = p then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> simp
  linarith

theorem QG_le (k l : Fin K) : |QG K (Gm x) k l| ≤ 2 * K := by
  have h1 := S.K2
  unfold QG
  have h2 : |∑ m ∈ univ.erase k, ∑ p ∈ univ.erase l, Gm x m p| ≤ (univ.erase k).card * ((univ.erase l).card * 2) :=
    abs_sum_le_const _ _ fun m _ => abs_sum_le_const _ _ fun p _ => gram_le S hx hR m p
  rw [card_erase_real, card_erase_real] at h2
  have h3 : 0 < (K : ℝ) - 1 := by linarith
  rw [abs_mul, abs_of_pos (inv_pos.2 h3), inv_mul_le_iff₀ h3]
  nlinarith

theorem AG_le (k l : Fin K) : |AG K (Gm x) (b * th K b d) k l| ≤ 4 * K := by
  have h1 := S.K2
  have hβ0 := S.bth0
  have hβ := S.Kbth
  set β := (b : ℝ) * th K b d with hβd
  unfold AG
  have h2 : ∀ m, |∑ p, Gm x m p| ≤ K * 2 := fun m => by
    have := abs_sum_le_const univ (fun p => Gm x m p) fun p _ => gram_le S hx hR m p
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have h3 : ∀ m, |Gm x m l - β * ∑ p, Gm x m p| ≤ 4 := fun m => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hβ0]
    have h4 := gram_le S hx hR m l
    have h5 := mul_le_mul_of_nonneg_left (h2 m) hβ0
    nlinarith
  have h6 := abs_sum_le_const (univ.erase k) (fun m => Gm x m l - β * ∑ p, Gm x m p) fun m _ => h3 m
  rw [card_erase_real] at h6
  have h7 : (√((K : ℝ) - 1))⁻¹ * (√(K : ℝ))⁻¹ ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) (inv_sqrt_le_one (by linarith))).trans (inv_sqrt_le_one (by linarith))
  have h8 : 0 ≤ (√((K : ℝ) - 1))⁻¹ * (√(K : ℝ))⁻¹ := by positivity
  rw [abs_mul, abs_of_nonneg h8]
  calc _ ≤ 1 * |∑ m ∈ univ.erase k, (Gm x m l - β * ∑ p, Gm x m p)| := mul_le_mul_of_nonneg_right h7 (abs_nonneg _)
    _ ≤ _ := by linarith

theorem EG_le (l : Fin K) : |EG K (Gm x) (b * th K b d) l| ≤ (K * R + 2 * K ^ 2) / t ^ 4 := by
  have h1 := S.K2; have h3 := S.t0
  have hβ0 := S.bth0
  have hβ := S.bth
  set β := (b : ℝ) * th K b d with hβd
  have e1 : EG K (Gm x) β l = ∑ p, (Gm x l p - if l = p then 1 else 0) - β * ∑ m, ∑ p, Gm x m p := by
    unfold EG
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    ring
  have e2 := abs_sum_le_const univ (fun p => Gm x l p - if l = p then 1 else 0) fun p _ => hx.gram l p
  have e3 := abs_sum_le_const univ (fun m => ∑ p, Gm x m p) fun m _ => abs_sum_le_const univ (fun p => Gm x m p) fun p _ => gram_le S hx hR m p
  rw [Finset.card_univ, Fintype.card_fin] at e2 e3
  rw [e1]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hβ0]
  have e4 : β * |∑ m, ∑ p, Gm x m p| ≤ (t ^ 4)⁻¹ * (K * (K * 2)) := mul_le_mul hβ e3 (abs_nonneg _) (by positivity)
  rw [S.hκ] at e2
  calc _ ≤ K * (R / t ^ 4) + (t ^ 4)⁻¹ * (K * (K * 2)) := add_le_add e2 e4
    _ = _ := by field_simp

/-- The unknown mean enters the error with a small coefficient. -/
theorem etaF_le (hR0 : 0 < R) (l : Fin K) :
    |dot (fv x l) (uc x) - √((K : ℝ) * b) / K * (th K b d * d)| ≤ √d * ((K * R + 2 * K ^ 2) / t ^ 6) := by
  have h1 := S.K2; have h3 := S.t0
  rw [dot_fv_uc S.hK S.hb S.d1, abs_mul, abs_mul, abs_of_nonneg S.thd0, abs_of_nonneg (by positivity : 0 ≤ √(b : ℝ) / √(K : ℝ))]
  have h2 : √(b : ℝ) / √(K : ℝ) ≤ √d / t ^ 2 := by
    refine le_trans ?_ S.sqrt_b
    exact div_le_self (Real.sqrt_nonneg _) (Real.one_le_sqrt.2 (by linarith))
  have h4 : th K b d * d * (√(b : ℝ) / √(K : ℝ)) ≤ 1 * (√d / t ^ 2) := mul_le_mul S.thd h2 (by positivity) zero_le_one
  refine (mul_le_mul h4 (EG_le S hx hR l) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  field_simp

end

section
variable (S : Scale K b d κ t) {x : Pt K b → Raw d}
include S

/-- Directions `A_l` and `f_l` against a vector that is short against every `g_m`. -/
theorem avec_dir {c : Fin d → ℝ} {M : ℝ} (hc : ∀ m, |dot c (gv x m)| ≤ M) (l : Fin K) : |dot c (avec x l)| ≤ K * M := by
  have h1 := S.K2
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc l)
  rw [dot_avec_right S.hK, abs_mul, abs_of_nonneg (by positivity)]
  have h2 := abs_sum_le_const (univ.erase l) (fun m => dot c (gv x m)) fun m _ => hc m
  rw [card_erase_real] at h2
  have h3 : (√((K : ℝ) - 1))⁻¹ ≤ 1 := inv_sqrt_le_one (by linarith)
  calc _ ≤ 1 * |∑ m ∈ univ.erase l, dot c (gv x m)| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    _ ≤ _ := by nlinarith

theorem fv_dir {c : Fin d → ℝ} {M : ℝ} (hc : ∀ m, |dot c (gv x m)| ≤ M) (l : Fin K) : |dot c (fv x l)| ≤ √d * (2 * M) := by
  have h1 := S.K2
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc l)
  have hβ0 := S.bth0
  have hβ := S.Kbth
  rw [dot_fv_right S.hK S.hb S.d1, abs_mul, abs_of_nonneg (by positivity)]
  have h2 := abs_sum_le_const univ (fun m => dot c (gv x m)) fun m _ => hc m
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : √(d : ℝ) / √(K : ℝ) ≤ √d := div_le_self (Real.sqrt_nonneg _) (Real.one_le_sqrt.2 (by linarith))
  refine mul_le_mul h3 ?_ (abs_nonneg _) (Real.sqrt_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hβ0]
  have h4 := mul_le_mul_of_nonneg_left h2 hβ0
  have h5 := hc l
  nlinarith

end

end Secret
