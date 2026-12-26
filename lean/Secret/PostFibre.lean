import Secret.PostRepl
import Secret.Glue
/-! # The posterior comparison given all hidden constants but one matrix -/

open MeasureTheory ProbabilityTheory Finset Filter
open CVNet (Pt sampleLaw GDSpec)
open PriceOfTable (TVLe)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal Topology

namespace Secret

variable {K b d : ℕ}

/-- The Gram matrix of the fold vectors is invertible, with a bound for the solution. -/
theorem exists_z (hK : 2 ≤ K) (x : Pt K b → Raw d) {δ : ℝ} (hG : ∀ m p : Fin K, |dot (gv x m) (gv x p) - if m = p then 1 else 0| ≤ δ)
    (hδ : K * δ ≤ 1 / 2) (v : Fin K → ℝ) :
    ∃ z : Fin K → ℝ, (∀ k, ∑ l, dot (avec x k) (avec x l) * z l = v k) ∧ 0 ≤ ∑ k, z k * v k ∧ ∑ k, z k * v k ≤ 2 * K * ∑ k, v k ^ 2 := by
  have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h3 : 0 < 2 * ((K : ℝ) - 1) := by linarith
  let f : (Fin K → ℝ) →ₗ[ℝ] (Fin K → ℝ) := Matrix.mulVecLin (Matrix.of fun k l => dot (avec x k) (avec x l))
  have hf : ∀ z k, f z k = ∑ l, dot (avec x k) (avec x l) * z l := fun z k => rfl
  have hq : ∀ z, ∑ k, ∑ l, dot (avec x k) (avec x l) * (z k * z l) = ∑ k, z k * f z k := fun z => by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h4 := quad_Q hK x hG hδ z
    rw [hq, hz] at h4
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h4
    rw [inv_mul_le_iff₀ h3, mul_zero] at h4
    have h5 : ∑ k, z k ^ 2 = 0 := le_antisymm h4 (Finset.sum_nonneg fun k _ => sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _] at h5
    funext k
    exact pow_eq_zero_iff two_ne_zero |>.1 (h5 k (Finset.mem_univ k))
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.1 inj v
  have h4 := quad_Q hK x hG hδ z
  rw [hq, hz, inv_mul_le_iff₀ h3] at h4
  have h5 : 0 ≤ ∑ k, z k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have h6 : 0 ≤ ∑ k, v k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have h7 := Finset.sum_mul_sq_le_sq_mul_sq univ z v
  set T := ∑ k, z k * v k
  have hT : 0 ≤ T := by
    by_contra hc
    nlinarith
  refine ⟨z, fun k => by rw [← hf, hz], hT, ?_⟩
  change T ≤ _
  rcases hT.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h8 : T * T ≤ 2 * (K - 1) * T * ∑ k, v k ^ 2 := by
      rw [← sq]; exact h7.trans (mul_le_mul_of_nonneg_right h4 h6)
    have h9 : T ≤ 2 * (K - 1) * ∑ k, v k ^ 2 := by
      refine le_of_mul_le_mul_right ?_ h0
      calc T * T ≤ _ := h8
        _ = _ := by ring
    nlinarith

theorem dot_Bk {e0 : ℝ} (he : 0 ≤ e0) (x : Pt K b → Raw d) (k l : Fin K) : dot (Bk e0 x k) (Bk e0 x l) = e0 * (d : ℝ)⁻¹ * dot (avec x k) (avec x l) := by
  unfold Bk
  rw [NetPrice.dot_smul_left, NetPrice.dot_smul_right]
  have h1 : sc d * sc d = (d : ℝ)⁻¹ := by unfold sc; rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  have h2 : √e0 * √e0 = e0 := Real.mul_self_sqrt he
  calc _ = (√e0 * √e0) * (sc d * sc d) * dot (avec x k) (avec x l) := by ring
    _ = _ := by rw [h1, h2]

/-- **Fixed remaining hidden constants.** -/
theorem post_fibre (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 1 ≤ d) (hard : Bool) {e0 : ℝ} (he : 0 < e0) (κ : ℕ) (x : Pt K b → Raw d) {δ : ℝ}
    (hG : ∀ m p : Fin K, |dot (gv x m) (gv x p) - if m = p then 1 else 0| ≤ δ) (hδ : K * δ ≤ 1 / 2) (y : Hid K d → ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hy : 2 * K * (∑ k, nu κ x y k ^ 2) / e0 * √d ≤ s ^ 3) :
    TVLe (((gs (Fin d × Fin d)).prod (gs (Fin d))).map fun q => (wvec hard e0 κ (repl y q.1, postv x q.2) x,
        linErr (meanOf (postv x q.2)) x (wvec hard e0 κ (repl y q.1, postv x q.2) x)))
      (((gs (Fin d × Fin d)).prod (gaussianReal 0 1)).map fun q => (wcirc hard e0 κ x (repl y q.1),
        fcirc hard e0 κ x (repl y q.1) + tauOf (wcirc hard e0 κ x (repl y q.1)) b * q.2)) (13 * s + 96 / d) := by
  have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hth : 0 < th K b d := by unfold th; positivity
  obtain ⟨z', hz, hT0, hT⟩ := exists_z hK x hG hδ (nu κ x y)
  set ϑ := √(th K b d) with hϑ
  have hϑ2 : ϑ ^ 2 = th K b d := Real.sq_sqrt hth.le
  let p : Fin d → ℝ := fun j => ∑ k, z' k * (d / e0) * Bk e0 x k j
  have hBp : ∀ k, dot (Bk e0 x k) p = nu κ x y k := fun k => by
    rw [NetPrice.dot_sum_right univ (Bk e0 x k) fun l j => z' l * (d / e0) * Bk e0 x l j, ← hz k]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [NetPrice.dot_smul_right, dot_Bk he.le]
    field_simp
  have hpp : dot p p = d / e0 * ∑ k, z' k * nu κ x y k := by
    have h1 : dot p p = ∑ k, z' k * (d / e0) * dot (Bk e0 x k) p := by
      rw [show dot p p = dot (fun j => ∑ k, z' k * (d / e0) * Bk e0 x k j) p from rfl, NetPrice.dot_sum_left univ (fun l j => z' l * (d / e0) * Bk e0 x l j) p]
      exact Finset.sum_congr rfl fun l _ => NetPrice.dot_smul_left _ _ _
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hBp]; ring
  have hq : 0 < dot (fun j => ∑ k, Bk e0 x k j) (fun j => ∑ k, Bk e0 x k j) := by
    have h1 : dot (fun j => ∑ k, Bk e0 x k j) (fun j => ∑ k, Bk e0 x k j) = e0 * (d : ℝ)⁻¹ * ∑ k, ∑ l, dot (avec x k) (avec x l) * (1 * 1) := by
      rw [NetPrice.dot_sum_left univ (Bk e0 x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [NetPrice.dot_sum_right univ (Bk e0 x k) (Bk e0 x), Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [dot_Bk he.le]; ring
    have h3 := quad_Q hK x hG hδ fun _ => 1
    have h4 : 0 < (2 * ((K : ℝ) - 1))⁻¹ * ∑ _k : Fin K, (1 : ℝ) ^ 2 := by
      have : 0 < (K : ℝ) - 1 := by linarith
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      positivity
    rw [h1]
    exact mul_pos (by positivity) (h4.trans_le h3)
  have hρ : ϑ ^ 2 * dot p p * √d ≤ s ^ 3 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) hy
    rw [hϑ2, hpp]
    have h1 : th K b d * d ≤ 1 := by
      unfold th; rw [inv_mul_le_iff₀ (by positivity), mul_one]
      have : 0 ≤ (K : ℝ) * b := by positivity
      linarith
    calc th K b d * (d / e0 * ∑ k, z' k * nu κ x y k) = (th K b d * d) * ((∑ k, z' k * nu κ x y k) / e0) := by ring
      _ ≤ 1 * ((∑ k, z' k * nu κ x y k) / e0) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact div_le_div_of_nonneg_right hT he.le
  let F1 : (Fin d × Fin d → ℝ) × (Fin d → ℝ) → (Fin K → Fin d → ℝ) × ℝ := fun q => (Wm (Bk e0 x) (rr hard e0 κ x y) (fun a => q.1 a + ϑ * p a.2 * q.2 a.1),
    -dot q.2 (Ws (Wm (Bk e0 x) (rr hard e0 κ x y) (fun a => q.1 a + ϑ * p a.2 * q.2 a.1))))
  let F2 : (Fin d × Fin d → ℝ) × ℝ → (Fin K → Fin d → ℝ) × ℝ := fun q => (Wm (Bk e0 x) (rr hard e0 κ x y) q.1, -(ϑ * (d * dot p (fun j => ∑ k, Bk e0 x k j)))
    + √(dot (Ws (Wm (Bk e0 x) (rr hard e0 κ x y) q.1)) (Ws (Wm (Bk e0 x) (rr hard e0 κ x y) q.1))) * q.2)
  have key : TVLe (((gs (Fin d × Fin d)).prod (gs (Fin d))).map F1) (((gs (Fin d × Fin d)).prod (gaussianReal 0 1)).map F2) (13 * s + 96 / d) :=
    post_fixed hd (Bk e0 x) (rr hard e0 κ x y) p hs hs1 hq hρ
  let Λ : (Fin K → Fin d → ℝ) × ℝ → (Fin K → Fin d → ℝ) × ℝ := fun q => (q.1, linErr (uc x) x q.1 + √((K : ℝ) * b) / K * ϑ * q.2)
  have mΛ : Measurable Λ := measurable_fst.prodMk ((Measurable.linErr measurable_const measurable_const measurable_fst).add (measurable_snd.const_mul _))
  have mW : Measurable fun q : (Fin d × Fin d → ℝ) × (Fin d → ℝ) => Wm (Bk e0 x) (rr hard e0 κ x y) (fun a => q.1 a + ϑ * p a.2 * q.2 a.1) := by
    refine (measurable_Wm _ _).comp ?_
    fun_prop
  have mW' : Measurable (fun q : (Fin d × Fin d → ℝ) × ℝ => Wm (Bk e0 x) (rr hard e0 κ x y) q.1) := (measurable_Wm _ _).comp measurable_fst
  have mF1 : Measurable F1 := mW.prodMk ((measurable_snd.dotv (measurable_Ws.comp mW)).neg)
  have mF2 : Measurable F2 := mW'.prodMk (measurable_const.add ((((measurable_Ws.comp mW').dotv (measurable_Ws.comp mW')).sqrt).mul measurable_snd))
  have key2 := key.map mΛ
  rw [Measure.map_map mΛ mF1, Measure.map_map mΛ mF2] at key2
  have hW : ∀ (h : Fin d × Fin d → ℝ) (g : Fin d → ℝ), Wm (Bk e0 x) (rr hard e0 κ x y) (fun a => h a + ϑ * p a.2 * g a.1) = wvec hard e0 κ (repl y h, postv x g) x := fun h g => by
    funext k i
    rw [wvec_repl hK hb hd]
    have h1 : mv (fun a => h a + ϑ * p a.2 * g a.1) (Bk e0 x k) i = mv h (Bk e0 x k) i + ϑ * dot (Bk e0 x k) p * g i := by
      unfold mv dot
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    show rr hard e0 κ x y k i + mv (fun a => h a + ϑ * p a.2 * g a.1) (Bk e0 x k) i = _
    rw [h1, hBp]; ring
  have e1 : Λ ∘ F1
      = fun q => (wvec hard e0 κ (repl y q.1, postv x q.2) x, linErr (meanOf (postv x q.2)) x (wvec hard e0 κ (repl y q.1, postv x q.2) x)) := by
    funext q
    simp only [Function.comp, Λ, F1, hW]
    rw [linErr_shift hd]
  have hpq : dot p (fun j => ∑ k, Bk e0 x k j) = ∑ k, nu κ x y k := by
    rw [NetPrice.dot_sum_right univ p (Bk e0 x)]
    exact Finset.sum_congr rfl fun k _ => by rw [dot_comm, hBp]
  have e2 : Λ ∘ F2
      = fun q => (wcirc hard e0 κ x (repl y q.1), fcirc hard e0 κ x (repl y q.1) + tauOf (wcirc hard e0 κ x (repl y q.1)) b * q.2) := by
    funext q
    simp only [Function.comp, Λ, F2, hpq]
    unfold fcirc
    rw [wcirc_repl hK hb hd]
    refine Prod.ext rfl ?_
    have h1 : ∑ k, (κ : ℝ) ^ (3 / 4 : ℝ) * dot (sig (repl y q.1)) (avec x k) = ∑ k, nu κ x y k := rfl
    have h3 : tauOf (Wm (Bk e0 x) (rr hard e0 κ x y) q.1) b = √((K : ℝ) * b) / K * ϑ
        * √(dot (Ws (Wm (Bk e0 x) (rr hard e0 κ x y) q.1)) (Ws (Wm (Bk e0 x) (rr hard e0 κ x y) q.1))) := rfl
    simp only [h1, h3]
    rw [show meanOf (postv x 0) = uc x from rfl, ← hϑ2]
    ring
  rw [e1, e2] at key2
  exact key2

end Secret
