import OpenInterp.HardEq
/-! # The hard family: smoothness at `ε = 0` and the linear limit

The equations are affine with an invertible linear part at `ε = 0`; the implicit function theorem gives a solution that is
continuously differentiable near every point `(0, v, w)`, and by uniqueness it is the solution chosen in `etaK`. At `ε = 0`
held-out residuals and target are linear in the normal numbers and the counts, with the coefficients `mco` and `psi`. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal ContDiff

namespace OpenInterp
namespace Hard
open PriceOfTable TwoStepNetwork OpenPrice

/-! ## Smoothness of the equations -/

section Smooth
variable (π : IPrm) {K b : ℕ}

/-- The variables together with the unknown. -/
abbrev VE (K b : ℕ) := VH K b × (Pt K b → ℝ)

lemma smooth_dt (s : Pt K b → ℝ) : ContDiff ℝ 1 fun x : VE K b => dt x.2 s := by unfold dt; fun_prop
lemma smooth_wt (σ : Typ K b) : ContDiff ℝ 1 fun x : VE K b => wt x.1.1.1 x.1.1.2 σ := by unfold wt; fun_prop
lemma smooth_eps : ContDiff ℝ 1 fun x : VE K b => x.1.1.1 := by fun_prop
lemma smooth_Uh : ContDiff ℝ 1 fun x : VE K b => Uh π x.1.1.1 x.1.2 x.2 := by unfold Uh; fun_prop
lemma smooth_Nh (k : Fin K) (j : Pt K b) : ContDiff ℝ 1 fun x : VE K b => Nh π k x.1.1.1 x.1.1.2 x.2 j := by
  unfold Nh
  exact ContDiff.sum fun σ _ => ((smooth_wt σ).mul ((smooth_dt (sv σ)).mul
    (dsh_comp _ (smooth_eps.mul (smooth_dt (sv σ)))))).mul contDiff_const
lemma smooth_Ch (k : Fin K) (j : Pt K b) : ContDiff ℝ 1 fun x : VE K b => Ch π k x.1.1.2 j := by unfold Ch; fun_prop
lemma smooth_Fh (k : Fin K) (j : Pt K b) : ContDiff ℝ 1 fun x : VE K b => Fh π k x.1.1.1 x.1.1.2 x.1.2 x.2 j := by
  unfold Fh
  exact (((by fun_prop : ContDiff ℝ 1 fun x : VE K b => π.σ₀ * x.1.2 (some j)).add (smooth_Uh π)).add
    (contDiff_const.mul (smooth_Nh π k j))).add (contDiff_const.mul (smooth_Ch π k j))
lemma smooth_Gh (k : Fin K) (j : Pt K b) : ContDiff ℝ 1 fun x : VE K b => Gh π k x.1.1.1 x.1.1.2 x.1.2 x.2 j := by
  unfold Gh
  by_cases hj : j.1 = k
  · simp only [ite_eq_left hj]; fun_prop
  · simp only [ite_eq_right hj]; exact smooth_Fh π k j
lemma smooth_Vh (k : Fin K) : ContDiff ℝ 1 fun x : VE K b => Vh π k x.1.1.1 x.1.1.2 x.1.2 x.2 := by
  unfold Vh
  exact (((smooth_Uh π).pow 2).add contDiff_const).add (contDiff_const.mul (ContDiff.sum fun σ _ =>
    (smooth_wt σ).mul ((contDiff_const.add (smooth_eps.mul (smooth_dt (sv σ)))).sinh.pow 2)))

/-! ## The linear part at `ε = 0` -/

lemma dt_add (e e' s : Pt K b → ℝ) : dt (e + e') s = dt e s + dt e' s := by
  unfold dt; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => add_mul _ _ _
lemma dt_smul (c : ℝ) (e s : Pt K b → ℝ) : dt (c • e) s = c * dt e s := by
  unfold dt; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

lemma wt_zero (v : Typ K b → ℝ) (σ : Typ K b) : wt 0 v σ = (Fintype.card (Typ K b) : ℝ)⁻¹ := by
  unfold wt; rw [zero_mul, add_zero]

/-- At `ε = 0` the contribution of the noise features is a linear function of `e`. -/
lemma Nh_zero (k : Fin K) (v : Typ K b → ℝ) (e : Pt K b → ℝ) (j : Pt K b) :
    Nh π k 0 v e j = ∑ σ : Typ K b, (Fintype.card (Typ K b) : ℝ)⁻¹ * (dt e (sv σ) * Real.cosh (π.s₀ * Sk k (sv σ))) * sv σ j := by
  unfold Nh
  exact Finset.sum_congr rfl fun σ _ => by rw [wt_zero, zero_mul, dsh_zero]

/-- The linear part of the equations at `ε = 0`. -/
noncomputable def Lh (k : Fin K) : (Pt K b → ℝ) →ₗ[ℝ] (Pt K b → ℝ) where
  toFun e j := if j.1 = k then e j else π.A * ∑ l, e l + π.θ * Nh π k 0 0 e j
  map_add' e e' := by
    funext j
    by_cases hj : j.1 = k
    · simp only [Pi.add_apply, ite_eq_left hj]
    · simp only [Pi.add_apply, ite_eq_right hj, Nh_zero, dt_add, Finset.sum_add_distrib, add_mul, mul_add]; ring
  map_smul' c e := by
    funext j
    by_cases hj : j.1 = k
    · simp only [Pi.smul_apply, ite_eq_left hj, RingHom.id_apply]
    · have e1 : ∀ σ : Typ K b, (Fintype.card (Typ K b) : ℝ)⁻¹ * (c * dt e (sv σ) * Real.cosh (π.s₀ * Sk k (sv σ))) * sv σ j
          = c * ((Fintype.card (Typ K b) : ℝ)⁻¹ * (dt e (sv σ) * Real.cosh (π.s₀ * Sk k (sv σ))) * sv σ j) := fun σ => by ring
      simp only [Pi.smul_apply, ite_eq_right hj, Nh_zero, dt_smul, smul_eq_mul, RingHom.id_apply, e1, ← Finset.mul_sum]
      ring

lemma Gh_affine (k : Fin K) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) (e : Pt K b → ℝ) (j : Pt K b) :
    Gh π k 0 v w e j = Lh π k e j + Gh π k 0 v w 0 j := by
  show _ = (if j.1 = k then e j else π.A * ∑ l, e l + π.θ * Nh π k 0 0 e j) + _
  unfold Gh
  by_cases hj : j.1 = k
  · simp only [ite_eq_left hj, Pi.zero_apply, add_zero]
  · have h0 : Nh π k 0 v (0 : Pt K b → ℝ) j = 0 := by
      rw [Nh_zero]; exact Finset.sum_eq_zero fun σ _ => by unfold dt; simp
    have h1 : Nh π k 0 v e j = Nh π k 0 0 e j := by rw [Nh_zero, Nh_zero]
    simp only [ite_eq_right hj]
    unfold Fh Uh
    rw [h0, h1]
    simp only [zero_mul, add_zero, Pi.zero_apply, Finset.sum_const_zero, mul_zero]
    ring

end Smooth

/-! ## The implicit function theorem -/

section Implicit
variable {π : IPrm} {K b : ℕ}

lemma wt_zero_pos (v : Typ K b → ℝ) (σ : Typ K b) : 0 < wt 0 v σ := by rw [wt_zero]; exact inv_pos.2 card_Typ_pos

lemma Lh_inj (hπ : π.Valid K b) (k : Fin K) : Function.Injective (Lh π (b := b) k) := fun e e' h =>
  Gh_inj (0 : Option (Pt K b) → ℝ) hπ.A_pos.le hπ.θ_pos (wt_zero_pos 0) fun j => by
    rw [Gh_affine π k 0 0 e j, Gh_affine π k 0 0 e' j, h]

/-- **At `ε = 0` the equations have a solution, and the solution is continuously differentiable near this point.** -/
theorem etaK_smooth (hπ : π.Valid K b) (k : Fin K) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) :
    (∀ j, Gh π k 0 v w (etaK π k ((0, v), w)) j = 0) ∧ ContDiffAt ℝ 1 (etaK π k) (((0, v), w) : VH K b) := by
  let M : (Pt K b → ℝ) ≃ₗ[ℝ] (Pt K b → ℝ) := LinearEquiv.ofInjectiveEndo (Lh π k) (Lh_inj hπ k)
  have hM : ∀ e, M e = Lh π k e := fun e => rfl
  obtain ⟨e₀, he₀⟩ : ∃ e₀, ∀ j, Gh π k 0 v w e₀ j = 0 := ⟨M.symm fun j => -Gh π k 0 v w 0 j, fun j => by
    rw [Gh_affine, ← hM, LinearEquiv.apply_symm_apply]; ring⟩
  let f : VH K b × (Pt K b → ℝ) → Pt K b → ℝ := fun x j => Gh π k x.1.1.1 x.1.1.2 x.1.2 x.2 j
  have hf : ContDiff ℝ 1 f := contDiff_pi.2 fun j => smooth_Gh π k j
  let q₀ : VH K b := ((0, v), w)
  have cdf : ContDiffAt ℝ 1 f (q₀, e₀) := hf.contDiffAt
  have if₂ : (fderiv ℝ f (q₀, e₀) ∘L .inr ℝ (VH K b) (Pt K b → ℝ)).IsInvertible := by
    refine ⟨M.toContinuousLinearEquiv, ?_⟩
    have h1 : HasFDerivAt (fun e => f (q₀, e)) (fderiv ℝ f (q₀, e₀) ∘L .inr ℝ (VH K b) (Pt K b → ℝ)) e₀ :=
      ((hf.differentiable one_ne_zero (q₀, e₀)).hasFDerivAt).comp e₀ (hasFDerivAt_prodMk_right q₀ e₀)
    have h2 : HasFDerivAt (fun e => f (q₀, e)) (M.toContinuousLinearEquiv : (Pt K b → ℝ) →L[ℝ] (Pt K b → ℝ)) e₀ := by
      have e : (fun e => f (q₀, e)) = fun e => M.toContinuousLinearEquiv e + fun j => Gh π k 0 v w 0 j :=
        funext fun e => funext fun j => Gh_affine π k v w e j
      rw [e]; exact M.toContinuousLinearEquiv.hasFDerivAt.add_const _
    exact h2.unique h1
  have h3 : ∀ᶠ x in 𝓝 q₀, f (x, cdf.implicitFunction one_ne_zero if₂ x) = f (q₀, e₀) :=
    cdf.eventually_apply_implicitFunction one_ne_zero if₂
  have h4 : ∀ᶠ x in 𝓝 q₀, ∀ σ, 0 < wt x.1.1 x.1.2 σ := eventually_all.2 fun σ => by
    have c : Continuous fun x : VH K b => wt x.1.1 x.1.2 σ := by unfold wt; fun_prop
    exact continuousAt_const.eventually_lt c.continuousAt (wt_zero_pos v σ)
  have h5 : etaK π k =ᶠ[𝓝 q₀] cdf.implicitFunction one_ne_zero if₂ := by
    filter_upwards [h3, h4] with x h6 h7
    exact etaK_eq hπ.A_pos.le hπ.θ_pos h7 fun j => (congrFun h6 j).trans (he₀ j)
  refine ⟨?_, (cdf.contDiffAt_implicitFunction one_ne_zero if₂).congr_of_eventuallyEq h5⟩
  rw [etaK_eq (q := ((0, v), w)) hπ.A_pos.le hπ.θ_pos (wt_zero_pos v) he₀]; exact he₀

/-- **Held-out residuals and target are continuously differentiable near every point with `ε = 0`.** -/
theorem Zh_smooth (hπ : π.Valid K b) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) (t : Option (Pt K b)) :
    ContDiffAt ℝ 1 (fun q : VH K b => Zh π q t) (((0, v), w) : VH K b) := by
  have hq : ∀ k, ContDiffAt ℝ 1 (fun q : VH K b => ((q, etaK π k q) : VE K b)) ((0, v), w) := fun k =>
    contDiffAt_id.prodMk (etaK_smooth hπ k v w).2
  have cp : ∀ (g : VE K b → ℝ) (k : Fin K), ContDiff ℝ 1 g →
      ContDiffAt ℝ 1 (fun q : VH K b => g (q, etaK π k q)) (((0, v), w) : VH K b) := fun g k hg =>
    ContDiffAt.comp (g := g) (f := fun q : VH K b => ((q, etaK π k q) : VE K b)) (((0, v), w) : VH K b) hg.contDiffAt (hq k)
  cases t with
  | some i => exact cp (fun x => Fh π i.1 x.1.1.1 x.1.1.2 x.1.2 x.2 i) i.1 (smooth_Fh π i.1 i)
  | none =>
    refine ContDiffAt.div_const (ContDiffAt.sum fun k _ => ?_) _
    exact cp (fun x => Uh π x.1.1.1 x.1.2 x.2 - x.1.1.1 / (2 * π.lam0 K b) * Vh π k x.1.1.1 x.1.1.2 x.1.2 x.2) k
      ((smooth_Uh π).sub ((smooth_eps.div_const _).mul (smooth_Vh π k)))

end Implicit

/-! ## Values at `ε = 0` -/

section Zero
variable {π : IPrm} {K b : ℕ}

/-- `c₁ = cosh^{L-2} s₀ (1 + L sinh² s₀)`. -/
noncomputable def cone (π : IPrm) (K b : ℕ) : ℝ := π.ch ^ ((K - 1) * b - 2) * (1 + Lr K b * π.sh ^ 2)

lemma g1_eq (π : IPrm) (K b : ℕ) : π.g1 K b = π.A * Lr K b / (π.A * Lr K b + π.θ * cone π K b) := rfl

lemma cone_pos (hK : 2 ≤ K) (hb : 1 ≤ b) : 0 < cone π K b := by
  have := Lr_pos (b := b) hK hb; have := ch_pos (π := π)
  unfold cone; positivity

lemma g1_pos (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) : 0 < π.g1 K b := by
  have := Lr_pos (b := b) hK hb; have := cone_pos (π := π) hK hb; have := hπ.A_pos; have := hπ.θ_pos
  rw [g1_eq]; positivity

lemma g1_lt (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) : π.g1 K b < 1 := by
  have h1 := Lr_pos (b := b) hK hb; have h2 := cone_pos (π := π) hK hb; have h3 := hπ.A_pos; have h4 := hπ.θ_pos
  have h5 := mul_pos h3 h1; have h6 := mul_pos h4 h2
  rw [g1_eq, div_lt_one (by linarith)]; linarith

/-- On a held-out point the contribution of the unknown vanishes at `ε = 0`. -/
lemma Nh_out (v : Typ K b → ℝ) {e : Pt K b → ℝ} (i : Pt K b) (he : ∀ j, j.1 = i.1 → e j = 0) : Nh π i.1 0 v e i = 0 := by
  have h := Av_flip i (fun s => dt e s * Real.cosh (π.s₀ * Sk i.1 s)) fun s s' hs => by
    have a : Sk i.1 s = Sk i.1 s' := Finset.sum_congr rfl fun l hl => hs l fun e => mem_outFold.1 hl (by rw [e])
    have a2 : dt e s = dt e s' := Finset.sum_congr rfl fun l _ => by
      by_cases hl : l = i
      · rw [he l (by rw [hl]), zero_mul, zero_mul]
      · rw [hs l hl]
    show dt e s * _ = dt e s' * _
    rw [a, a2]
  rw [Nh_zero, ← h]
  unfold Av
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- The sum over the training points of the contribution of the unknown. -/
lemma Nh_sum (hL : 2 ≤ (K - 1) * b) (v : Typ K b → ℝ) {e : Pt K b → ℝ} (k : Fin K) (he : ∀ j, j.1 = k → e j = 0) :
    ∑ j ∈ outFold K b k, Nh π k 0 v e j = cone π K b * ∑ j, e j := by
  have h1 : ∑ j ∈ outFold K b k, Nh π k 0 v e j
      = Av fun σ : Typ K b => ∑ l, e l * (Sk k (sv σ) * Real.cosh (π.s₀ * Sk k (sv σ)) * sv σ l) := by
    simp only [Nh_zero]
    rw [Finset.sum_comm]
    unfold Av
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have a : ∑ l, e l * (Sk k (sv σ) * Real.cosh (π.s₀ * Sk k (sv σ)) * sv σ l)
        = Sk k (sv σ) * Real.cosh (π.s₀ * Sk k (sv σ)) * dt e (sv σ) := by
      unfold dt; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [a, ← Finset.mul_sum]
    show _ * Sk k (sv σ) = _
    ring
  rw [h1, Av_sum]
  simp only [Av_mul_left]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l.1 = k
  · rw [he l hl]; ring
  · rw [Av_cosh k (mem_outFold.2 hl) hL]; unfold cone IPrm.ch IPrm.sh; ring

/-- The common shift at `ε = 0`. -/
lemma Uh_zero (hπ : π.Valid K b) (hK : 3 ≤ K) (hb : 1 ≤ b) (k : Fin K) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) :
    Uh π 0 w (etaK π k ((0, v), w)) = (1 - π.g1 K b) * (π.τH * w none)
      - π.g1 K b / Lr K b * (π.σ₀ * ∑ j ∈ outFold K b k, w (some j) + π.θ * ∑ σ, v σ * π.Hk k (sv σ)) := by
  have hL := Lr_pos (b := b) (by omega : 2 ≤ K) hb
  have hc := cone_pos (π := π) (K := K) (b := b) (by omega) hb
  have hA := hπ.A_pos
  have hθ := hπ.θ_pos
  have hL2 : 2 ≤ (K - 1) * b := by
    calc 2 ≤ K - 1 := by omega
      _ ≤ (K - 1) * b := Nat.le_mul_of_pos_right _ hb
  have h0 := (etaK_smooth hπ k v w).1
  generalize etaK π k ((0, v), w) = e at *
  have he : ∀ j : Pt K b, j.1 = k → e j = 0 := fun j hj => by
    have := h0 j; unfold Gh at this; rwa [ite_eq_left hj] at this
  have h1 : ∑ j ∈ outFold K b k, Fh π k 0 v w e j = 0 := Finset.sum_eq_zero fun j hj => by
    have := h0 j; unfold Gh at this; rwa [ite_eq_right (mem_outFold.1 hj)] at this
  have h2 : ∑ j ∈ outFold K b k, Ch π k v j = ∑ σ, v σ * π.Hk k (sv σ) := by
    unfold Ch
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    show _ = v σ * (Sk k (sv σ) * Real.sinh (π.s₀ * Sk k (sv σ)))
    rw [mul_comm (Sk k (sv σ))]; rfl
  have h3 : π.σ₀ * ∑ j ∈ outFold K b k, w (some j) + Lr K b * Uh π 0 w e + π.θ * (cone π K b * ∑ j, e j)
      + π.θ * ∑ σ, v σ * π.Hk k (sv σ) = 0 := by
    refine Eq.trans ?_ h1
    rw [← h2, ← Nh_sum hL2 v k he]
    unfold Fh
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_outFold, nsmul_eq_mul]
    rfl
  have h4 : Uh π 0 w e = π.τH * w none + π.A * ∑ j, e j := by unfold Uh; ring
  have hD : 0 < π.A * Lr K b + π.θ * cone π K b := by positivity
  rw [g1_eq]
  generalize π.σ₀ * ∑ j ∈ outFold K b k, w (some j) = a at *
  generalize ∑ σ, v σ * π.Hk k (sv σ) = a' at *
  generalize Uh π 0 w e = U at *
  generalize ∑ j, e j = E at *
  generalize π.τH * w none = T at *
  field_simp
  have h5 : π.A * E = U - T := by linarith
  linear_combination π.A * h3 - π.θ * cone π K b * h5

/-- **The limit is linear** in the normal numbers and the counts. -/
theorem Zh_zero (hπ : π.Valid K b) (hK : 3 ≤ K) (hb : 1 ≤ b) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) (t : Option (Pt K b)) :
    Zh π ((0, v), w) t = ∑ c, π.mco t c * w c + ∑ σ, v σ * π.psi t (sv σ) := by
  have hL := Lr_pos (b := b) (by omega : 2 ≤ K) hb
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  rw [Fintype.sum_option]
  cases t with
  | some i =>
    show Fh π i.1 0 v w (etaK π i.1 ((0, v), w)) i = _
    have he : ∀ j : Pt K b, j.1 = i.1 → etaK π i.1 ((0, v), w) j = 0 := fun j hj => by
      have := (etaK_smooth hπ i.1 v w).1 j; unfold Gh at this; rwa [ite_eq_left hj] at this
    unfold Fh
    rw [Nh_out v i he, Uh_zero hπ hK hb]
    have e2 : ∑ σ, v σ * π.psi (some i) (sv σ)
        = π.θ * Ch π i.1 v i - π.g1 K b * π.θ / Lr K b * ∑ σ, v σ * π.Hk i.1 (sv σ) := by
      unfold Ch
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      show v σ * (π.θ * (Real.sinh (π.s₀ * Sk i.1 (sv σ)) * sv σ i) - π.g1 K b * π.θ / Lr K b * π.Hk i.1 (sv σ)) = _
      ring
    have e3 : ∑ j : Pt K b, π.mco (some i) (some j) * w (some j)
        = π.σ₀ * w (some i) - π.σ₀ * (π.g1 K b / Lr K b) * ∑ j ∈ outFold K b i.1, w (some j) := by
      have a : ∀ j : Pt K b, π.mco (some i) (some j) * w (some j)
          = (if i = j then π.σ₀ * w (some j) else 0) - π.σ₀ * (π.g1 K b / Lr K b) * if j.1 ≠ i.1 then w (some j) else 0 :=
        fun j => by
          unfold IPrm.mco
          by_cases h1 : i = j
          · subst h1; simp
          · by_cases h2 : j.1 = i.1
            · simp [h1, h2]
            · simp only [h1, h2, ite_true, ite_false, ne_eq, not_false_eq_true]; ring
      simp only [a]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
      unfold outFold
      rw [Finset.sum_filter]
    have e4 : π.mco (some i) none = (1 - π.g1 K b) * π.τH := rfl
    rw [e2, e3, e4]; ring
  | none =>
    show (∑ k : Fin K, (Uh π 0 w (etaK π k ((0, v), w)) - 0 / (2 * π.lam0 K b) * Vh π k 0 v w (etaK π k ((0, v), w)))) / K = _
    simp only [zero_div, zero_mul, sub_zero, Uh_zero hπ hK hb]
    have e1 : ∑ σ, v σ * π.psi (none : Option (Pt K b)) (sv σ)
        = -(π.g1 K b * π.θ / Lr K b * ((∑ k : Fin K, ∑ σ, v σ * π.Hk k (sv σ)) / K)) := by
      rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      show v σ * -(π.g1 K b * π.θ / Lr K b * ((∑ k : Fin K, π.Hk k (sv σ)) / K)) = _
      rw [← Finset.mul_sum]; ring
    have e2 : ∑ j : Pt K b, π.mco (none : Option (Pt K b)) (some j) * w (some j)
        = -(π.g1 K b * π.σ₀ / (K * b) * ∑ j : Pt K b, w (some j)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => neg_mul _ _
    have e3 : ∑ k : Fin K, ((1 - π.g1 K b) * (π.τH * w none) - π.g1 K b / Lr K b * (π.σ₀ * ∑ j ∈ outFold K b k, w (some j)
          + π.θ * ∑ σ, v σ * π.Hk k (sv σ)))
        = K * ((1 - π.g1 K b) * (π.τH * w none)) - π.g1 K b / Lr K b * (π.σ₀ * (((K : ℝ) - 1) * ∑ j : Pt K b, w (some j))
          + π.θ * ∑ k : Fin K, ∑ σ, v σ * π.Hk k (sv σ)) := by
      rw [← sum_fold_out fun j => w (some j)]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    have e4 : π.mco (none : Option (Pt K b)) none = (1 - π.g1 K b) * π.τH := rfl
    rw [e1, e2, e3, e4, Prm.Lr_eq (by omega)]
    generalize (∑ k : Fin K, ∑ σ, v σ * π.Hk k (sv σ)) = q1
    generalize ∑ j : Pt K b, w (some j) = q2
    field_simp
    ring

end Zero

end Hard
end OpenInterp
