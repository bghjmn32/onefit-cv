import Secret.Low
import Secret.Iface
/-! # Every block average is a short direction relative to the easy-family covariance -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret

variable {K b d κ : ℕ} {t e0 R : ℝ}

/-- The common small number: relative length of `g_m / √d` in the output of any fold. -/
noncomputable def Bd (K : ℕ) (R e0 t : ℝ) : ℝ := √(2 * K) * (2 * K / t + K * (√R / t + √R / (√e0 * t ^ 2)))

/-- Consequences of a variance bound `N²` on the easy family. -/
structure Dir (R e0 t : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (c : Fin K → Fin d → ℝ) (N : ℝ) : Prop where
  hN : 0 ≤ N
  len : ∀ k, √(dot (c k) (c k)) ≤ √d * (√(2 * K) / √e0) * N
  probe : ∀ k, √(dot (mk x k (c k)) (mk x k (c k))) ≤ √d * √(2 * K) * t ^ 3 * N
  mean : ∀ k, |dot (c k) (uc x)| ≤ √d * √(2 * K) / t ^ 3 * N

theorem dir_of_var (S : Scale K b d κ t) (he : 0 < e0) (he1 : e0 ≤ 1) {x : Pt K b → Raw d} (hx : RawGood R κ x) (hR : K * (R / κ) ≤ 1 / 2)
    (c : Fin K → Fin d → ℝ) {N : ℝ} (hN : 0 ≤ N)
    (hV : dot (fun i => ∑ k, cV false e0 κ x k (c k) (dot (c k) (uc x)) i) (fun i => ∑ k, cV false e0 κ x k (c k) (dot (c k) (uc x)) i) ≤ N ^ 2) :
    Dir R e0 t κ x c N := by
  have h1 := S.K2; have h3 := S.t0; have h5 := S.dR
  have hd0 : √(d : ℝ) ^ 2 = d := Real.sq_sqrt h5.le
  have h2K : √(2 * (K : ℝ)) ^ 2 = 2 * K := Real.sq_sqrt (by positivity)
  have he2 : √e0 ^ 2 = e0 := Real.sq_sqrt he.le
  have he3 : 0 < √e0 := Real.sqrt_pos.2 he
  have key : ∀ k, e0 * dot (c k) (c k) + (t ^ 6)⁻¹ * dot (mk x k (c k)) (mk x k (c k)) + t ^ 6 * dot (c k) (uc x) ^ 2 ≤ 2 * K * (d * N ^ 2) := fun k => by
    have h := var_easy_lower S.hK S.d1 he.le he1 κ x hx.gram hR c (fun k => dot (c k) (uc x)) k
    rw [S.neg_pow, S.pos_pow] at h
    have h6 : 0 < 2 * ((K : ℝ) - 1) := by linarith
    rw [inv_mul_le_iff₀ h6] at h
    refine h.trans ?_
    have h7 := mul_le_mul_of_nonneg_left hV h5.le
    have h8 : 0 ≤ d * N ^ 2 := by positivity
    nlinarith
  have q1 : ∀ k, 0 ≤ dot (c k) (c k) := fun k => dot_self_nonneg _
  have q2 : ∀ k, 0 ≤ dot (mk x k (c k)) (mk x k (c k)) := fun k => dot_self_nonneg _
  refine ⟨hN, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h := key k
    have a1 : 0 ≤ (t ^ 6)⁻¹ * dot (mk x k (c k)) (mk x k (c k)) := mul_nonneg (by positivity) (q2 k)
    have a2 : 0 ≤ t ^ 6 * dot (c k) (uc x) ^ 2 := by positivity
    rw [mul_pow, mul_pow, div_pow, hd0, h2K, he2]
    rw [show (d : ℝ) * (2 * K / e0) * N ^ 2 = 2 * K * (d * N ^ 2) / e0 by ring, le_div_iff₀ he]
    linarith
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h := key k
    have a1 : 0 ≤ e0 * dot (c k) (c k) := mul_nonneg he.le (q1 k)
    have a2 : 0 ≤ t ^ 6 * dot (c k) (uc x) ^ 2 := by positivity
    have a3 : (t ^ 6)⁻¹ * dot (mk x k (c k)) (mk x k (c k)) ≤ 2 * K * (d * N ^ 2) := by linarith
    rw [inv_mul_le_iff₀ (by positivity)] at a3
    rw [mul_pow, mul_pow, mul_pow, hd0, h2K]
    calc _ ≤ _ := a3
      _ = _ := by ring
  · have h := key k
    have a1 : 0 ≤ e0 * dot (c k) (c k) := mul_nonneg he.le (q1 k)
    have a2 : 0 ≤ (t ^ 6)⁻¹ * dot (mk x k (c k)) (mk x k (c k)) := mul_nonneg (by positivity) (q2 k)
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, div_pow, mul_pow, hd0, h2K, ← pow_mul]
    rw [show (d : ℝ) * (2 * K) / t ^ (3 * 2) * N ^ 2 = 2 * K * (d * N ^ 2) / t ^ 6 by ring, le_div_iff₀ (by positivity)]
    linarith

/-- **Probe bound.** -/
theorem dir_gv (S : Scale K b d κ t) (he : 0 < e0) (hR0 : 0 < R) {x : Pt K b → Raw d} (hx : RawGood R κ x) {c : Fin K → Fin d → ℝ} {N : ℝ}
    (D : Dir R e0 t κ x c N) (k m : Fin K) : |dot (c k) (gv x m)| ≤ √d * N * Bd K R e0 t := by
  have h1 := S.K2; have h3 := S.t0; have h5 := S.dR; have hN := D.hN
  have he3 : 0 < √e0 := Real.sqrt_pos.2 he
  set Λ := √(2 * (K : ℝ)) with hΛ
  have hΛ0 : 0 ≤ Λ := Real.sqrt_nonneg _
  set B1 := √R / t + √R / (√e0 * t ^ 2) with hB1
  have hB10 : 0 ≤ B1 := by positivity
  have hR2 : √R ^ 2 = R := Real.sq_sqrt hR0.le
  have off : ∀ m, m ≠ k → |dot (c k) (gv x m)| ≤ √d * N * (Λ * B1) := fun m hm => by
    have e1 : dot (c k) (gv x m) = dot (mk x k (c k)) (qv x m) + dot (c k) (fun j => gv x m j - mkT x k (qv x m) j) := by
      rw [← dot_mkT, ← NetPrice.dot_add_right]
      congr 1
      funext j; ring
    have e2 : √(dot (qv x m) (qv x m)) ≤ √R / t ^ 4 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, (hx.probe m).trans (le_of_eq ?_)⟩
      rw [div_pow, hR2, S.hκ]
    have e3 : √(dot (fun j => gv x m j - mkT x k (qv x m) j) (fun j => gv x m j - mkT x k (qv x m) j)) ≤ √R / t ^ 2 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, (hx.resid k m hm).trans (le_of_eq ?_)⟩
      rw [div_pow, hR2, S.hκ]; ring
    have e4 := abs_dot_le' (D.probe k) e2
    have e5 := abs_dot_le' (D.len k) e3
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add e4 e5).trans (le_of_eq ?_))
    rw [hB1, ← hΛ]; field_simp
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have b0 : 0 ≤ √(d : ℝ) * N * (Λ * B1) := by positivity
  by_cases hm : m = k
  · subst hm
    have e1 : dot (c m) (gv x m) = (th K b d * √((b : ℝ) * d))⁻¹ * dot (c m) (uc x) - ∑ p ∈ univ.erase m, dot (c m) (gv x p) := by
      have hne : th K b d * √((b : ℝ) * d) ≠ 0 := by
        have h2 := S.b1
        have : 0 < th K b d := by unfold th; positivity
        have : 0 < √((b : ℝ) * d) := Real.sqrt_pos.2 (by positivity)
        positivity
      rw [uc_eq S.hb S.d1, NetPrice.dot_smul_right, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      unfold gs1
      rw [NetPrice.dot_sum_right univ (c m) fun p j => gv x p j, ← Finset.add_sum_erase univ _ (Finset.mem_univ m)]
      ring
    have e2 : |∑ p ∈ univ.erase m, dot (c m) (gv x p)| ≤ K * (√d * N * (Λ * B1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun p hp => off p (Finset.ne_of_mem_erase hp)).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset m univ) fun _ _ _ => b0).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e3 : |(th K b d * √((b : ℝ) * d))⁻¹ * dot (c m) (uc x)| ≤ 2 * K * t ^ 2 * (√d * Λ / t ^ 3 * N) := by
      rw [abs_mul, abs_of_nonneg (by unfold th; positivity)]
      exact mul_le_mul S.th_inv (D.mean m) (abs_nonneg _) (by positivity)
    rw [e1]
    refine (abs_sub _ _).trans ((add_le_add e3 e2).trans (le_of_eq ?_))
    unfold Bd
    rw [← hB1, ← hΛ]; field_simp
  · refine (off m hm).trans ?_
    unfold Bd
    rw [← hB1, ← hΛ]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hΛ0) (by positivity)
    have : 0 ≤ 2 * (K : ℝ) / t := by positivity
    nlinarith

end Secret
