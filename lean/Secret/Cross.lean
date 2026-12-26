import Secret.HatLaw
import Secret.GramBd
/-! # Covariance of the error with a direction of the output weights -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret

theorem amul {a a' A A' : ℝ} (h : |a| ≤ A) (h' : |a'| ≤ A') : |a * a'| ≤ A * A' := by
  rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)

theorem aadd {a a' A A' : ℝ} (h : |a| ≤ A) (h' : |a'| ≤ A') : |a + a'| ≤ A + A' := (abs_add_le _ _).trans (add_le_add h h')

variable {K b d κ : ℕ} {t e0 R h : ℝ}

/-- `(2K)^K`, a bound for all powers of `⟨A_k, A_l⟩` that occur. -/
noncomputable def DK (K : ℕ) : ℝ := (2 * (K : ℝ)) ^ K

/-- Constant in the bound for the covariance of the error with the output weights. -/
noncomputable def YK (K : ℕ) : ℝ := 2 * DK K + 4 * K ^ 3 * DK K + 8 * K

/-- The hypotheses of the comparison for one set of raw data. -/
structure Cmp (K b d κ : ℕ) (t e0 R h : ℝ) (x : Pt K b → Raw d) : Prop where
  S : Scale K b d κ t
  he : 0 < e0
  he1 : e0 ≤ 1
  hR0 : 0 < R
  hx : RawGood R κ x
  hR : K * (R / κ) ≤ 1 / 2
  hh : 0 < h
  hh1 : h ≤ 1
  hB : Bd K R e0 t ≤ h
  hP : √(2 * K) * √R / t ≤ h
  hE : √(2 * K) * (K * R + 2 * K ^ 2) / t ^ 3 ≤ h

section
variable {x : Pt K b → Raw d} (C : Cmp K b d κ t e0 R h x)
include C

theorem Cmp.pow_le {k l : Fin K} {n : ℕ} (hn : n ≤ K) : |QG K (Gm x) k l ^ n| ≤ DK K := by
  have h1 := C.S.K2
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (QG_le C.S C.hx C.hR k l) n).trans (pow_le_pow_right₀ (by linarith) hn)

theorem cmp_gv {c : Fin K → Fin d → ℝ} {N : ℝ} (D : Dir R e0 t κ x c N) (k m : Fin K) : |dot (c k) (gv x m)| ≤ √d * N * h :=
  (dir_gv C.S C.he C.hR0 C.hx D k m).trans (mul_le_mul_of_nonneg_left C.hB (mul_nonneg (Real.sqrt_nonneg _) D.hN))

theorem cmp_cross {c : Fin K → Fin d → ℝ} {N : ℝ} (D : Dir R e0 t κ x c N) (k l : Fin K) :
    |dot (cV true e0 κ x k (c k) (dot (c k) (uc x))) (cV true e0 κ x l (fv x l) (etaF x l))| ≤ N * h * YK K := by
  have S := C.S
  have h1 := S.K2; have h3 := S.t0; have h5 := S.dR; have hN := D.hN; have hh := C.hh
  have a1 : |dot (c k) (fv x l)| ≤ √d * (2 * (√d * N * h)) := fv_dir S (fun m => cmp_gv C D k m) l
  have a2 : |dot (c k) (avec x l)| ≤ K * (√d * N * h) := avec_dir S (fun m => cmp_gv C D k m) l
  have a3 : |dot (avec x k) (fv x l)| ≤ √d * (4 * K) := by
    rw [dot_avec_fv S.hK S.hb S.d1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (AG_le S C.hx C.hR k l) (Real.sqrt_nonneg _)
  have a4 : |dot (mk x k (c k)) (mk x l (fv x l))| ≤ √d * √(2 * K) * t ^ 3 * N * (√R * t ^ 2 * √d) := by
    refine abs_dot_le' (D.probe k) (Real.sqrt_le_iff.2 ⟨by positivity, (C.hx.held l).trans (le_of_eq ?_)⟩)
    rw [mul_pow, mul_pow, Real.sq_sqrt C.hR0.le, Real.sq_sqrt h5.le, S.hκ]; ring
  have a5 := D.mean k
  have a6 : |etaF x l| ≤ √d * ((K * R + 2 * K ^ 2) / t ^ 6) := etaF_le S C.hx C.hR C.hR0 l
  rw [dot_cV true C.he.le C.he1, dot_avec_avec S.hK, S.neg_pow, S.pos_pow, ite_eq_left rfl]
  have q0 := QG_le S C.hx C.hR k l
  have q1 : |QG K (Gm x) k l ^ (K - 1)| ≤ DK K := C.pow_le (by omega)
  have q2 : |QG K (Gm x) k l ^ (K - 2)| ≤ DK K := C.pow_le (by omega)
  have hD0 : 0 ≤ DK K := (abs_nonneg _).trans q1
  have e1 : |1 - e0| ≤ 1 := by rw [abs_le]; constructor <;> linarith [C.he, C.he1]
  have e2 : |e0| ≤ 1 := by rw [abs_le]; constructor <;> linarith [C.he, C.he1]
  have e3 : |(K : ℝ) - 1| ≤ K := by rw [abs_le]; constructor <;> linarith
  have e4 : |(t ^ 6)⁻¹| ≤ (t ^ 6)⁻¹ := (abs_of_nonneg (by positivity)).le
  have e5 : |t ^ 6| ≤ t ^ 6 := (abs_of_nonneg (by positivity)).le
  have e6 : |(d : ℝ)⁻¹| ≤ (d : ℝ)⁻¹ := (abs_of_nonneg (by positivity)).le
  have b1 := amul e6 (aadd (amul e1 (aadd (amul q1 a1) (amul e3 (amul q2 (amul a2 a3))))) (amul q0 (aadd (aadd (amul e2 a1) (amul e4 a4)) (amul e5 (amul a5 a6)))))
  refine b1.trans ?_
  have hs : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt h5.le
  have c4 : (t ^ 6)⁻¹ * (√d * √(2 * K) * t ^ 3 * N * (√R * t ^ 2 * √d)) = d * N * (√(2 * K) * √R / t) := by
    calc _ = (√(d : ℝ) * √(d : ℝ)) * N * (√(2 * K) * √R) * ((t ^ 6)⁻¹ * (t ^ 3 * t ^ 2)) := by ring
      _ = _ := by rw [hs]; field_simp
  have c5 : t ^ 6 * (√d * √(2 * K) / t ^ 3 * N * (√d * ((K * R + 2 * K ^ 2) / t ^ 6))) = d * N * (√(2 * K) * (K * R + 2 * K ^ 2) / t ^ 3) := by
    calc _ = (√(d : ℝ) * √(d : ℝ)) * N * (√(2 * K) * (K * R + 2 * K ^ 2)) * (t ^ 6 * (1 / t ^ 3 * (1 / t ^ 6))) := by ring
      _ = _ := by rw [hs]; field_simp
  have c1 : √d * (2 * (√d * N * h)) = d * N * (2 * h) := by
    calc _ = (√(d : ℝ) * √(d : ℝ)) * N * (2 * h) := by ring
      _ = _ := by rw [hs]
  have c2 : K * (√d * N * h) * (√d * (4 * K)) = d * N * (4 * K ^ 2 * h) := by
    calc _ = (√(d : ℝ) * √(d : ℝ)) * N * (4 * K ^ 2 * h) := by ring
      _ = _ := by rw [hs]
  rw [c4, c5, c1, c2]
  have hdN : 0 ≤ (d : ℝ) * N := by positivity
  have d4 := mul_le_mul_of_nonneg_left C.hP hdN
  have d5 := mul_le_mul_of_nonneg_left C.hE hdN
  have hK0 : (0 : ℝ) ≤ 2 * K := by linarith
  have f1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl (1 * (d * N * (2 * h)))) d4) d5) hK0
  have f2 := add_le_add (le_refl (1 * (DK K * (d * N * (2 * h)) + K * (DK K * (d * N * (4 * K ^ 2 * h)))))) f1
  refine (mul_le_mul_of_nonneg_left f2 (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)).trans (le_of_eq ?_)
  unfold YK
  field_simp
  ring

/-- Relative size of the weight-weight difference. -/
theorem cmp_wt {c : Fin K → Fin d → ℝ} {N : ℝ} (D : Dir R e0 t κ x c N) (k l : Fin K) :
    |(d : ℝ)⁻¹ * ((1 - e0) * (((K : ℝ) - 1) * dot (avec x k) (avec x l) ^ (K - 2))) * dot (c k) (avec x l)| ≤ K ^ 2 * DK K * h / √d * N := by
  have S := C.S
  have h1 := S.K2; have h5 := S.dR; have hN := D.hN; have hh := C.hh
  have a2 : |dot (c k) (avec x l)| ≤ K * (√d * N * h) := avec_dir S (fun m => cmp_gv C D k m) l
  have q2 : |dot (avec x k) (avec x l) ^ (K - 2)| ≤ DK K := by rw [dot_avec_avec S.hK]; exact C.pow_le (by omega)
  have e1 : |1 - e0| ≤ 1 := by rw [abs_le]; constructor <;> linarith [C.he, C.he1]
  have e3 : |(K : ℝ) - 1| ≤ K := by rw [abs_le]; constructor <;> linarith
  have e6 : |(d : ℝ)⁻¹| ≤ (d : ℝ)⁻¹ := (abs_of_nonneg (by positivity)).le
  refine (amul (amul e6 (amul e1 (amul e3 q2))) a2).trans (le_of_eq ?_)
  have hs : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.2 h5).ne'
  have hs2 : (d : ℝ)⁻¹ * √d = 1 / √d := by
    rw [inv_mul_eq_div, div_eq_div_iff h5.ne' hs, one_mul, Real.mul_self_sqrt h5.le]
  calc _ = ((d : ℝ)⁻¹ * √d) * (K ^ 2 * DK K * h * N) := by ring
    _ = _ := by rw [hs2]; ring

end

end Secret
