import CVNet.Multistep.Defs
import CVNet.Multistep.Switch
/-! # Linear multistep methods satisfy the hypotheses -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- Hypotheses for linear multistep methods. They match `GDHyp` item by item; the initial value
is replaced by `base`, the update coefficients by `coef`, and the gradient map may change with
the step. -/
structure MHyp (S : MSpec Z Θ E K b) (P : Measure Z) (T : ℕ) (A C₀ C M : ℝ) (c : ℕ) (Cp : ℕ → ℝ) : Prop where
  base_le : ∀ k, ∀ j ≤ T, ‖S.base k j‖ ≤ C₀
  coef_le : ∀ j ≤ T, ∀ r < j, |S.coef j r| ≤ A
  wt_le : ∀ k, ∀ t < T, ∀ s, |S.wt k t s| ≤ A
  grad_smooth : ∀ t z, ContDiff ℝ 3 (S.grad t z)
  grad_le : ∀ t < T, ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (S.grad t z) e‖ ≤ C * (1 + ‖e‖) ^ c
  score_smooth : ∀ z, ContDiff ℝ 3 (S.score z)
  score_le : ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (S.score z) e‖ ≤ C * (1 + ‖e‖) ^ c
  score_bdd : ∀ z e, |S.score z e| ≤ M
  dir_int : ∀ (q : ℕ) (ϑ : Θ), Integrable (fun z => ‖S.read z ϑ‖ ^ q) P
  dir_mom : ∀ (q : ℕ) (ϑ : Θ), ∫ z, ‖S.read z ϑ‖ ^ q ∂P ≤ Cp q * ‖ϑ‖ ^ q
  op_int : ∀ q : ℕ, Integrable (fun x : Pt K b → Z => stackNorm S.read x ^ q) (sampleLaw K b P)
  op_mom : ∀ q : ℕ, ∫ x, stackNorm S.read x ^ q ∂sampleLaw K b P ≤ Cp q * √((K : ℝ) * b) ^ q

/-- Growth constants of the enlarged gradient and score. -/
noncomputable def multiC (T c : ℕ) (A C : ℝ) : ℝ :=
  (T * ((T + 1) * A * (8 * swC T)) + 1) * (((2 : ℝ) ^ T) ^ 3 * ((2 : ℝ) ^ T) ^ c * C)

namespace MSpec
variable {S : MSpec Z Θ E K b} {P : Measure Z} {T : ℕ} {A C₀ C M : ℝ} {c : ℕ} {Cp : ℕ → ℝ}

theorem abs_cf_le (hA : 0 ≤ A) (h : ∀ j ≤ T, ∀ r < j, |S.coef j r| ≤ A) (r : ℕ) (j : Fin (T + 1)) : |S.cf T r j| ≤ A := by
  unfold cf
  split_ifs with hr
  · rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ (r + 1))⁻¹)]
    have h1 := h j (Nat.lt_succ_iff.mp j.isLt) r hr
    have h2 : ((2 : ℝ) ^ (r + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    calc ((2 : ℝ) ^ (r + 1))⁻¹ * |S.coef j r| ≤ 1 * A := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
      _ = A := one_mul A
  · simpa using hA

theorem norm_proj_pow_le {J r : ℕ} (hr : r ≤ T) (j : Fin J) : ‖(Blk.proj ((2 : ℝ) ^ r) j : Blk J E →L[ℝ] E)‖ ≤ (2 : ℝ) ^ T := by
  refine (Blk.norm_proj_le _ j).trans ?_
  rw [abs_of_pos (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) hr

theorem toGD_grad_le (hA : 0 ≤ A) (hC : 0 ≤ C) (h : MHyp S P T A C₀ C M c Cp) (z : Z) (e : Blk (T + 1) E) {i : ℕ}
    (hi : i ≤ 3) : ‖iteratedFDeriv ℝ i ((S.toGD T (swt T) (swt_meas T)).grad z) e‖ ≤ multiC T c A C * (1 + ‖e‖) ^ c := by
  set D : ℝ := (2 : ℝ) ^ T with hD
  have hD1 : 1 ≤ D := one_le_pow₀ (by norm_num)
  set G : ℝ := D ^ 3 * D ^ c * C * (1 + ‖e‖) ^ c with hG
  have hG0 : 0 ≤ G := by positivity
  have hs0 : 0 ≤ swC T := zero_le_one.trans (one_le_swC T)
  have hsm : ∀ r : Fin T, ContDiff ℝ 3 fun e : Blk (T + 1) E =>
      swt T r (Blk.clk (T + 1) E e) • S.grad r z (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc e) := fun r =>
    ((swt_smooth T r).comp (Blk.clk (T + 1) E).contDiff).smul
      ((h.grad_smooth r z).comp (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc : Blk (T + 1) E →L[ℝ] E).contDiff)
  have hterm : ∀ r : Fin T, ‖iteratedFDeriv ℝ i (fun e : Blk (T + 1) E => (Blk.spread (S.cf T r) : E →L[ℝ] Blk (T + 1) E)
      (swt T r (Blk.clk (T + 1) E e) • S.grad r z (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc e))) e‖
      ≤ (T + 1) * A * (8 * (swC T * G)) := by
    intro r
    have h1 : ‖(Blk.spread (S.cf T r) : E →L[ℝ] Blk (T + 1) E)‖ ≤ (T + 1) * A := by
      have := Blk.norm_spread_le (V := E) (S.cf T r) (abs_cf_le hA h.coef_le r)
      simpa using this
    refine norm_iter_comp_left_le (hsm r) _ h1 hi e ?_
    refine poly_smul ((swt_smooth T r).comp (Blk.clk (T + 1) E).contDiff)
      ((h.grad_smooth r z).comp (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc : Blk (T + 1) E →L[ℝ] E).contDiff)
      (fun l hl => ?_) (fun l hl => ?_) hi
    · refine (norm_iter_comp_right_le (swt_smooth T r) (Blk.clk (T + 1) E) hl e).trans ?_
      calc ‖iteratedFDeriv ℝ l (swt T r) (Blk.clk (T + 1) E e)‖ * ‖Blk.clk (T + 1) E‖ ^ l
          ≤ swC T * 1 := mul_le_mul (swt_bound r.isLt hl _) (pow_le_one₀ (ContinuousLinearMap.opNorm_nonneg _) Blk.norm_clk_le)
            (by positivity) hs0
        _ = swC T := mul_one _
    · exact poly_comp_right (h.grad_smooth r z) hC (h.grad_le r r.isLt z) _ hD1 (norm_proj_pow_le r.isLt.le _) hl e
  have hsum : iteratedFDeriv ℝ i ((S.toGD T (swt T) (swt_meas T)).grad z) e
      = ∑ r : Fin T, iteratedFDeriv ℝ i (fun e : Blk (T + 1) E => (Blk.spread (S.cf T r) : E →L[ℝ] Blk (T + 1) E)
          (swt T r (Blk.clk (T + 1) E e) • S.grad r z (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc e))) e := by
    have h1 := iteratedFDeriv_sum (𝕜 := ℝ) (u := (univ : Finset (Fin T))) (i := i)
      (f := fun (r : Fin T) (e : Blk (T + 1) E) => (Blk.spread (S.cf T r) : E →L[ℝ] Blk (T + 1) E)
          (swt T r (Blk.clk (T + 1) E e) • S.grad r z (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc e)))
      (fun r _ => ((Blk.spread (S.cf T r) : E →L[ℝ] Blk (T + 1) E).contDiff.comp (hsm r)).of_le (by exact_mod_cast hi))
    have h2 := congrFun h1 e
    rw [Finset.sum_apply] at h2
    exact h2
  rw [hsum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun r _ => hterm r).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : multiC T c A C * (1 + ‖e‖) ^ c = (T * ((T + 1) * A * (8 * swC T)) + 1) * G := by
    rw [multiC, hG]; ring
  rw [h3]
  nlinarith

theorem toGD_score_le (hA : 0 ≤ A) (hC : 0 ≤ C) (h : MHyp S P T A C₀ C M c Cp) (z : Z) (e : Blk (T + 1) E) {i : ℕ}
    (hi : i ≤ 3) : ‖iteratedFDeriv ℝ i ((S.toGD T (swt T) (swt_meas T)).score z) e‖ ≤ multiC T c A C * (1 + ‖e‖) ^ c := by
  have hD1 : 1 ≤ (2 : ℝ) ^ T := one_le_pow₀ (by norm_num)
  have hs0 : 0 ≤ swC T := zero_le_one.trans (one_le_swC T)
  have h1 := poly_comp_right (h.score_smooth z) hC (h.score_le z)
    (Blk.proj ((2 : ℝ) ^ T) (Fin.last T) : Blk (T + 1) E →L[ℝ] E) hD1 (norm_proj_pow_le le_rfl _) hi e
  refine LE.le.trans h1 ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold multiC
  exact le_mul_of_one_le_left (by positivity) (by
    have : 0 ≤ (T : ℝ) * ((T + 1) * A * (8 * swC T)) := by positivity
    linarith)

theorem toGD_stackNorm_le (S : MSpec Z Θ E K b) (T : ℕ) (x : Pt K b → Z) :
    stackNorm (S.toGD T (swt T) (swt_meas T)).read x ≤ stackNorm S.read x + √((K : ℝ) * b) := by
  have hX := stackNorm_nonneg S.read x
  have hn : (0 : ℝ) ≤ (K : ℝ) * b := by positivity
  refine stackNorm_le_of _ _ fun a ha => ?_
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : ∑ s, ‖(S.toGD T (swt T) (swt_meas T)).read (x s) a‖ ^ 2
      = (∑ j, ∑ s, ‖S.read (x s) (a.fst j)‖ ^ 2) + (K : ℝ) * b * a.snd ^ 2 := by
    have h2 : ∀ s : Pt K b, ‖(S.toGD T (swt T) (swt_meas T)).read (x s) a‖ ^ 2
        = (∑ j, ‖S.read (x s) (a.fst j)‖ ^ 2) + a.snd ^ 2 := fun s => Blk.norm_sq _
    simp only [h2]
    rw [sum_add_distrib, sum_comm, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
  rw [h1]
  have h3 : ∑ j, ∑ s, ‖S.read (x s) (a.fst j)‖ ^ 2 ≤ stackNorm S.read x ^ 2 * ∑ j, ‖a.fst j‖ ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => stack_sq_le S.read x (a.fst j)
  have h4 : ∑ j, ‖a.fst j‖ ^ 2 + a.snd ^ 2 ≤ 1 := by
    rw [← Blk.norm_sq]; exact pow_le_one₀ (norm_nonneg a) ha
  have h5 : 0 ≤ ∑ j, ‖a.fst j‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have h6 : (stackNorm S.read x + √((K : ℝ) * b)) ^ 2
      = stackNorm S.read x ^ 2 + 2 * stackNorm S.read x * √((K : ℝ) * b) + (K : ℝ) * b := by
    rw [add_sq, Real.sq_sqrt hn]
  rw [h6]
  have h7 : 0 ≤ 2 * stackNorm S.read x * √((K : ℝ) * b) := by positivity
  have h8 : stackNorm S.read x ^ 2 * ∑ j, ‖a.fst j‖ ^ 2 ≤ stackNorm S.read x ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg a.snd]) (sq_nonneg _)
  have h9 : (K : ℝ) * b * a.snd ^ 2 ≤ (K : ℝ) * b * 1 := mul_le_mul_of_nonneg_left (by linarith) hn
  linarith

theorem toGD_read_pow_le (S : MSpec Z Θ E K b) (T q : ℕ) (z : Z) (a : Blk (T + 1) Θ) :
    ‖(S.toGD T (swt T) (swt_meas T)).read z a‖ ^ q
      ≤ ((T : ℝ) + 2) ^ q * ((∑ j, ‖S.read z (a.fst j)‖ ^ q) + |a.snd| ^ q) := by
  have h1 : ‖(S.toGD T (swt T) (swt_meas T)).read z a‖ ≤ (∑ j, ‖S.read z (a.fst j)‖) + |a.snd| := Blk.norm_le_sum _
  have h2 := sum_pow_le_card (s := (univ : Finset (Option (Fin (T + 1))))) ⟨none, mem_univ _⟩
    (fun o => o.elim |a.snd| fun j => ‖S.read z (a.fst j)‖)
    (fun o _ => by cases o <;> simp) (N := (T : ℝ) + 2)
    (by simp only [card_univ, Fintype.card_option, Fintype.card_fin]; push_cast; linarith)
    (by have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
        linarith) q
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some] at h2
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 q).trans ?_
  rw [add_comm, add_comm (∑ j, ‖S.read z (a.fst j)‖ ^ q)]
  exact h2

end MSpec
end
end CVNet
