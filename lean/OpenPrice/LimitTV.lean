import OpenPrice.Cov
import OpenPrice.GaussLaw
/-! # The limit theorem: with many noise features the hard population looks like the easy one

`limit_tv`: as `p → ∞`, the held-out residuals on the hard population have the law they have on the easy population, up to
`o(1)` in total variation, while the target keeps an independent Gaussian part of variance `(2 λ₀ ε)² s²`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OpenPrice
open PriceOfTable TwoStepNetwork

/-! ## Smoothness -/

namespace Prm
variable {h : ℕ} (π : Prm h) {K b : ℕ}

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma smooth_avgOut (k : Fin K) {f : E → Pt K b → ℝ} (hf : ∀ j, ContDiff ℝ 1 fun q => f q j) :
    ContDiff ℝ 1 fun q => avgOut k (f q) := by
  unfold avgOut
  exact (ContDiff.sum fun j _ => hf j).div_const _

/-- The space of all variables `((ε, v), w)`. -/
abbrev Vars (K b : ℕ) := (ℝ × (Typ K b → ℝ)) × (Option (Pt K b) → ℝ)

lemma smooth_rho (j : Pt K b) : ContDiff ℝ 1 fun q : Vars K b => π.rho q.2 j := by unfold rho; fun_prop

lemma smooth_mE (k : Fin K) (s : Pt K b → ℝ) : ContDiff ℝ 1 fun q : Vars K b => π.mE q.1.1 q.2 k s := by
  unfold mE
  exact contDiff_const.add ((by fun_prop : ContDiff ℝ 1 fun q : Vars K b => q.1.1).mul
    (smooth_avgOut k fun j => (π.smooth_rho j).mul contDiff_const))

lemma smooth_v (σ : Typ K b) : ContDiff ℝ 1 fun q : Vars K b => q.1.2 σ := by fun_prop
lemma smooth_e : ContDiff ℝ 1 fun q : Vars K b => q.1.1 := by fun_prop

lemma smooth_R1 (k : Fin K) (j : Pt K b) : ContDiff ℝ 1 fun q : Vars K b => π.R1 q.1.1 q.1.2 q.2 k j := by
  unfold R1
  exact ((contDiff_const.mul (π.smooth_rho j)).sub (contDiff_const.mul (smooth_avgOut k fun j => π.smooth_rho j))).sub
    (contDiff_const.mul (ContDiff.sum fun σ _ => (smooth_v σ).mul ((π.smooth_mE k _).mul contDiff_const)))

lemma smooth_nE (k : Fin K) (s : Pt K b → ℝ) : ContDiff ℝ 1 fun q : Vars K b => π.nE q.1.1 q.1.2 q.2 k s := by
  unfold nE
  exact contDiff_const.add (smooth_e.mul (smooth_avgOut k fun j => (π.smooth_R1 k j).mul contDiff_const))

lemma smooth_BE (k : Fin K) (s : Pt K b → ℝ) : ContDiff ℝ 1 fun q : Vars K b => π.BE q.1.1 q.1.2 q.2 k s := by
  unfold BE
  exact ((π.smooth_mE k s).add (π.smooth_nE k s)).mul (contDiff_prod fun l _ =>
    contDiff_const.add (contDiff_const.mul ((π.smooth_mE k s).mul (π.smooth_nE k s))))

lemma smooth_sh (k : Fin K) : ContDiff ℝ 1 fun q : Vars K b => π.sh q.1.1 q.1.2 q.2 k := by
  unfold sh
  exact contDiff_const.mul ((smooth_avgOut k fun j => π.smooth_rho j).add (smooth_avgOut k fun j => π.smooth_R1 k j))

lemma smooth_YY (i : Pt K b) : ContDiff ℝ 1 fun q : Vars K b => π.YY q.1.1 q.1.2 q.2 i := by
  unfold YY
  exact ((π.smooth_rho i).neg.add (π.smooth_sh i.1)).add
    (contDiff_const.mul (ContDiff.sum fun σ _ => (smooth_v σ).mul ((π.smooth_BE i.1 _).mul contDiff_const)))

lemma smooth_Uk (k : Fin K) : ContDiff ℝ 1 fun q : Vars K b => π.Uk q.1.1 q.1.2 q.2 k := by
  unfold Uk
  exact (by fun_prop : ContDiff ℝ 1 fun q : Vars K b => π.τH * q.2 none).add (π.smooth_sh k)

lemma smooth_Vk (k : Fin K) : ContDiff ℝ 1 fun q : Vars K b => π.Vk q.1.1 q.1.2 q.2 k := by
  unfold Vk Av
  exact (((π.smooth_Uk k).pow 2).add contDiff_const).add (contDiff_const.mul
    (((ContDiff.sum fun σ _ => (π.smooth_BE k _).pow 2).div_const _).add
      (smooth_e.mul (ContDiff.sum fun σ _ => (smooth_v σ).mul ((π.smooth_BE k _).pow 2)))))

lemma smooth_XX : ContDiff ℝ 1 fun q : Vars K b => π.XX q.1.1 q.1.2 q.2 := by
  unfold XX
  exact (ContDiff.sum fun k _ => (π.smooth_Uk k).sub ((smooth_e.div_const _).mul (π.smooth_Vk k))).div_const _

lemma smooth_FF (t : Option (Pt K b)) : ContDiff ℝ 1 fun q : Vars K b => π.FF q.1.1 q.1.2 q.2 t := by
  cases t with
  | none => exact π.smooth_XX
  | some i => exact π.smooth_YY i

end Smooth

/-! ## The normal numbers can be recovered from residuals and target -/

/-- The linear map from the normal numbers to (target, held-out residuals) in the limit. -/
noncomputable def ML : (Option (Pt K b) → ℝ) →ₗ[ℝ] Option (Pt K b) → ℝ := (Matrix.of (π.mco (K := K) (b := b))).mulVecLin

lemma ML_apply (w : Option (Pt K b) → ℝ) (t : Option (Pt K b)) : π.ML w t = ∑ c, π.mco t c * w c := rfl

/-- The part of the counts. -/
noncomputable def Nv (v : Typ K b → ℝ) (t : Option (Pt K b)) : ℝ := ∑ σ, v σ * π.psi t (sv σ)

variable {π}

lemma sum_oo_mul' (i : Pt K b) (f : Pt K b → ℝ) : ∑ a, oo i a * f a = ∑ a, f a - ∑ t : Fin b, f (i.1, t) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have e : ∀ k : Fin K, ∑ t : Fin b, oo i (k, t) * f (k, t)
      = ∑ t : Fin b, f (k, t) - if k = i.1 then ∑ t : Fin b, f (k, t) else 0 := fun k => by
    unfold oo
    by_cases hk : k = i.1
    · simp [hk]
    · simp [hk]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem ML_inj (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) : Function.Injective (π.ML (K := K) (b := b)) := by
  have hL := Lr_pos hK hb
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hσ := hπ.σ₀_pos
  have hτ := hπ.τH_pos
  have hc : 0 < 1 - π.cb := by linarith [hπ.cb_lt]
  have hc0 : 0 < π.cb := mul_pos hπ.A_pos (by linarith [hπ.κ_lt])
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  set S : ℝ := ∑ a : Pt K b, w (some a) with hS
  set F : Fin K → ℝ := fun k => ∑ t : Fin b, w (some (k, t)) with hF
  have h1 : (1 - π.cb) * π.τH * w none - π.cb * π.σ₀ / (K * b) * S = 0 := by
    have := congrFun hw none
    rw [ML_apply, Fintype.sum_option] at this
    have e : ∑ a : Pt K b, π.mco none (some a) * w (some a) = -(π.cb * π.σ₀ / (K * b) * S) := by
      rw [hS, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by show -(π.cb * π.σ₀ / (K * b)) * _ = _; ring
    rw [e] at this
    exact this
  have h2 : ∀ i : Pt K b, (1 - π.cb) * π.τH * w none + π.σ₀ * (w (some i) - π.cb / Lr K b * (S - F i.1)) = 0 := fun i => by
    have := congrFun hw (some i)
    rw [ML_apply, Fintype.sum_option] at this
    have e : ∑ a : Pt K b, π.mco (some i) (some a) * w (some a)
        = π.σ₀ * (w (some i) - π.cb / Lr K b * (S - F i.1)) := by
      rw [← sum_oo_mul' i fun a => w (some a), Finset.mul_sum]
      have : w (some i) = ∑ a : Pt K b, if i = a then w (some a) else 0 := by simp
      rw [this, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mco_split]
      by_cases hi : i = a <;> simp only [hi, ite_true, ite_false] <;> ring
    rw [e] at this
    exact this
  have hSF : ∑ k, F k = S := by rw [hS, Fintype.sum_prod_type]
  have hsum : (K * b : ℝ) * ((1 - π.cb) * π.τH * w none) + π.σ₀ * (S - π.cb * S) = 0 := by
    have : ∑ i : Pt K b, ((1 - π.cb) * π.τH * w none + π.σ₀ * (w (some i) - π.cb / Lr K b * (S - F i.1))) = 0 :=
      Finset.sum_eq_zero fun i _ => h2 i
    have s1 : ∑ i : Pt K b, F i.1 = b * S := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, hSF]
    have s2 : ∀ i : Pt K b, (1 - π.cb) * π.τH * w none + π.σ₀ * (w (some i) - π.cb / Lr K b * (S - F i.1))
        = ((1 - π.cb) * π.τH * w none - π.σ₀ * (π.cb / Lr K b) * S) + π.σ₀ * w (some i) + π.σ₀ * (π.cb / Lr K b) * F i.1 :=
      fun i => by ring
    simp only [s2, Finset.sum_add_distrib, ← Finset.mul_sum, s1, ← hS, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    have e : π.cb / Lr K b * ((K : ℝ) * b * S - b * S) = π.cb * S := by rw [Lr_eq hK]; field_simp
    linear_combination this + π.σ₀ * e
  have hS0 : S = 0 := by
    have h3 : (K * b : ℝ) * ((1 - π.cb) * π.τH * w none) = π.cb * π.σ₀ * S := by
      have : (1 - π.cb) * π.τH * w none = π.cb * π.σ₀ / (K * b) * S := by linarith
      rw [this]; field_simp
    rw [h3] at hsum
    have : π.σ₀ * S = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hσ.ne'
  have hw0 : w none = 0 := by
    rw [hS0, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by positivity)
  have h4 : ∀ i : Pt K b, w (some i) = -(π.cb / Lr K b) * F i.1 := fun i => by
    have := h2 i
    rw [hw0, hS0, mul_zero, zero_add] at this
    have := (mul_eq_zero.1 this).resolve_left hσ.ne'
    linarith
  have hF0 : ∀ k, F k = 0 := fun k => by
    have : F k = ∑ _t : Fin b, -(π.cb / Lr K b) * F k := by
      conv_lhs => rw [hF]
      exact Finset.sum_congr rfl fun t _ => h4 (k, t)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have h5 : F k * (1 + b * (π.cb / Lr K b)) = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_right (by positivity)
  funext t
  cases t with
  | none => exact hw0
  | some i => rw [h4, hF0, mul_zero]; rfl

/-- `ML` as an equivalence. -/
noncomputable def Meq (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) : (Option (Pt K b) → ℝ) ≃ₗ[ℝ] Option (Pt K b) → ℝ :=
  LinearEquiv.ofInjectiveEndo π.ML (ML_inj hπ hK hb)

lemma Meq_apply (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (w : Option (Pt K b) → ℝ) : Meq hπ hK hb w = π.ML w := rfl

lemma FF_zero' (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) :
    π.FF 0 v w = fun t => Meq hπ hK hb w t + π.Nv v t := funext fun t => FF_zero hπ hK hb v w t

/-- Given the counts in a bounded set, the numbers for `ε` and for `0` have nearly the same law. -/
theorem FF_near (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ Metric.closedBall (0 : Typ K b → ℝ) R,
      TVLe ((stdG (Option (Pt K b))).map (π.FF ε v)) ((stdG (Option (Pt K b))).map (π.FF 0 v)) η := by
  set e := Meq hπ hK hb with he
  let T : ℝ → (Typ K b → ℝ) → (Option (Pt K b) → ℝ) → Option (Pt K b) → ℝ := fun ε v w =>
    e.symm fun t => π.FF ε v w t - π.Nv v t
  have cN : ∀ t, ContDiff ℝ 1 fun q : Vars K b => π.Nv q.1.2 t := fun t => by
    unfold Nv
    exact ContDiff.sum fun σ _ => (smooth_v σ).mul contDiff_const
  have hT : ContDiff ℝ 1 fun q : Vars K b => T q.1.1 q.1.2 q.2 :=
    (LinearMap.toContinuousLinearMap (e.symm : (Option (Pt K b) → ℝ) →ₗ[ℝ] (Option (Pt K b) → ℝ))).contDiff.comp
      (contDiff_pi.2 fun t => (π.smooth_FF t).sub (cN t))
  have h0 : ∀ v w, T 0 v w = w := fun v w => by
    show e.symm (fun t => π.FF 0 v w t - π.Nv v t) = w
    rw [LinearEquiv.symm_apply_eq]
    funext t
    rw [FF_zero' hπ hK hb]; simp [he]
  filter_upwards [perturb_unif hT h0 (isCompact_closedBall (0 : Typ K b → ℝ) R) hη] with ε hε v hv
  have mS : Measurable fun (x : Option (Pt K b) → ℝ) t => e x t + π.Nv v t := by
    have : Measurable (e : (Option (Pt K b) → ℝ) → Option (Pt K b) → ℝ) :=
      (LinearMap.toContinuousLinearMap (e : (Option (Pt K b) → ℝ) →ₗ[ℝ] (Option (Pt K b) → ℝ))).continuous.measurable
    fun_prop
  have mT : Measurable (T ε v) := (hT.continuous.comp (by fun_prop : Continuous fun w : Option (Pt K b) → ℝ => ((ε, v), w))).measurable
  have := (hε v hv).map mS
  rw [Measure.map_map mS mT] at this
  have e1 : (fun (x : Option (Pt K b) → ℝ) t => e x t + π.Nv v t) ∘ T ε v = π.FF ε v := by
    funext w t
    show e (e.symm fun t => π.FF ε v w t - π.Nv v t) t + π.Nv v t = _
    rw [LinearEquiv.apply_symm_apply]; ring
  have e2 : (fun (x : Option (Pt K b) → ℝ) t => e x t + π.Nv v t) = π.FF 0 v :=
    funext fun w => (FF_zero' hπ hK hb v w).symm
  rwa [e1, e2] at this

end Prm

/-! ## Assembly -/

section Final
variable {h : ℕ} {π : Prm h} {K b : ℕ}

/-- From the `n + 1` centred numbers to (table, target). -/
noncomputable def post (π : Prm h) (p : ℕ) (y : Option (Pt K b) → ℝ) : (Pt K b → ℝ) × ℝ :=
  (fun i => π.lam0 - eps p * y (some i), π.lam0 ^ 2 - 2 * π.lam0 * eps p * y none)

lemma measurable_post (p : ℕ) : Measurable (post (K := K) (b := b) π p) := by unfold post; fun_prop

lemma measurable_FF (ε : ℝ) : Measurable fun q : (Typ K b → ℝ) × (Option (Pt K b) → ℝ) => π.FF ε q.1 q.2 :=
  Measurable.of_eval fun t => ((π.smooth_FF t).continuous.comp
    (by fun_prop : Continuous fun q : (Typ K b → ℝ) × (Option (Pt K b) → ℝ) => ((ε, q.1), q.2))).measurable

lemma measurable_cnt (p : ℕ) : Measurable (cnt : (Fin p → Pt K b → ℝ) → Typ K b → ℝ) :=
  measurable_sumLaw (X := hits) measurable_hits p

/-- `drawLaw` from the columns of signs and `n + 1` standard normal numbers. -/
lemma mp_draw (p : ℕ) (τH : ℝ) : MeasurePreserving
    (fun q : (Fin p → Pt K b → ℝ) × (Option (Pt K b) → ℝ) => (τH * q.2 none, (fun i => q.2 (some i)), q.1))
    ((Measure.pi fun _ : Fin p => colLaw K b).prod (stdG (Option (Pt K b)))) (drawLaw K b p τH) := by
  set M := Measure.pi fun _ : Fin p => colLaw K b with hM
  have a1 := (MeasurePreserving.id M).prod (mp_opt (α := Pt K b))
  have a2 := Measure.measurePreserving_swap (μ := M) (ν := (gaussianReal 0 1).prod (stdG (Pt K b)))
  have a3 := measurePreserving_prodAssoc (gaussianReal 0 1) (stdG (Pt K b)) M
  have a4 : MeasurePreserving (fun x : ℝ => τH * x) (gaussianReal 0 1) (gaussianReal 0 (Real.toNNReal (τH ^ 2))) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact (Real.toNNReal_of_nonneg (sq_nonneg τH)).symm
  have a5 := a4.prod (MeasurePreserving.id ((stdG (Pt K b)).prod M))
  exact a5.comp (a3.comp (a2.comp a1))

lemma measurable_hardMap_draw (p : ℕ) : Measurable (hardMap (K := K) (b := b) π p) := by
  have m1 : ∀ i, Measurable fun q : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => res0 π p q.1 q.2.1 i := fun i => by
    unfold res0; fun_prop
  have mA : ∀ (k : Fin K) {f : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) → Pt K b → ℝ}, (∀ i, Measurable fun q => f q i) →
      Measurable fun q => avgOut k (f q) := fun k f hf => by
    unfold avgOut; exact (Finset.measurable_sum _ fun i _ => hf i).div_const _
  have mz : ∀ u i, Measurable fun q : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => q.2.2 u i := fun u i => by fun_prop
  have m2 : ∀ k u, Measurable fun q : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => mOne q.2.2 (res0 π p q.1 q.2.1) k u :=
    fun k u => mA k fun i => (m1 i).mul (mz u i)
  have m3 : ∀ k j, Measurable fun q : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) =>
      resOne (π.cst K b p) q.2.2 (res0 π p q.1 q.2.1) k j := fun k j => by
    unfold resOne
    exact ((m1 j).sub ((mA k m1).const_mul _)).sub ((Finset.measurable_sum _ fun u _ => (m2 k u).mul (mz u j)).const_mul _)
  have m4 : ∀ k u, Measurable fun q : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) =>
      mTwo (π.cst K b p) q.2.2 (res0 π p q.1 q.2.1) k u := fun k u => mA k fun i => (m3 k i).mul (mz u i)
  have m5 : ∀ k u, Measurable fun q : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) =>
      slope (π.cst K b p) q.2.2 (res0 π p q.1 q.2.1) k u := fun k u => by
    unfold slope
    exact (((m2 k u).add (m4 k u)).const_mul _).mul
      (Finset.measurable_prod _ fun l _ => (((m2 k u).mul (m4 k u)).const_mul _).const_add _)
  have m6 : ∀ k, Measurable fun q : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) =>
      shiftK (π.cst K b p) q.2.2 (res0 π p q.1 q.2.1) k := fun k => by
    unfold shiftK
    exact ((mA k m1).add (mA k (m3 k))).const_mul _
  refine (Measurable.of_eval fun i => ?_).prodMk ?_
  · unfold resOut
    exact ((m1 i).sub (m6 i.1)).sub (Finset.measurable_sum _ fun u _ => (m5 i.1 u).mul (mz u i))
  · unfold riskBar riskK
    have ms : Measurable fun q : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => π.r₀ - eps p * q.1 := by fun_prop
    exact (Finset.measurable_sum _ fun k _ => (((ms.sub (m6 k)).pow_const 2).add_const _).add
      (Finset.measurable_sum _ fun u _ => (m5 k u).pow_const 2)).div_const _

/-- The hard law from the counts and the normal numbers. -/
lemma hardLaw_eq (hK : 2 ≤ K) (hb : 1 ≤ b) (h0 : π.lam0 ≠ 0) {p : ℕ} (hp : 0 < p) :
    hardLaw K b π p = ((sumLaw (colLaw K b) hits p).prod (stdG (Option (Pt K b)))).map
      fun q => post π p (π.FF (eps p) q.1 q.2) := by
  have hL := Lr_pos hK hb
  set M := Measure.pi fun _ : Fin p => colLaw K b with hM
  have mp := mp_draw (K := K) (b := b) p π.τH
  have mF : Measurable fun q : (Typ K b → ℝ) × (Option (Pt K b) → ℝ) => post π p (π.FF (eps p) q.1 q.2) :=
    (measurable_post p).comp (measurable_FF (eps p))
  have e1 : (sumLaw (colLaw K b) hits p).prod (stdG (Option (Pt K b)))
      = (M.prod (stdG (Option (Pt K b)))).map (Prod.map cnt id) := by
    have := Measure.map_prod_map M (stdG (Option (Pt K b))) (measurable_cnt (K := K) (b := b) p) measurable_id
    rw [Measure.map_id] at this
    exact this
  unfold hardLaw
  rw [← mp.map_eq, Measure.map_map (measurable_hardMap_draw p) mp.measurable, e1,
    Measure.map_map mF ((measurable_cnt p).prodMap measurable_id)]
  refine Measure.map_congr ?_
  have hs : ∀ᵐ ζ ∂M, ∀ u j, ζ u j = 1 ∨ ζ u j = -1 := by
    rw [ae_all_iff]
    intro u
    exact (measurePreserving_eval (fun _ : Fin p => colLaw K b) u).quasiMeasurePreserving.ae col_signs
  have hs' := (Measure.quasiMeasurePreserving_fst (μ := M) (ν := stdG (Option (Pt K b)))).ae hs
  filter_upwards [hs'] with q hq
  have er : res0 π p (π.τH * q.2 none) (fun i => q.2 (some i)) = rr π p q.2 := by
    funext i; unfold res0 rr Prm.rho; ring
  show hardMap π p (π.τH * q.2 none, (fun i => q.2 (some i)), q.1) = post π p (π.FF (eps p) (cnt q.1) q.2)
  unfold hardMap
  simp only [er]
  refine Prod.ext (funext fun i => ?_) ?_
  · exact resOut_eq π hL hp hq i
  · exact riskBar_eq π (by omega) hL hp h0 hq

/-! ### The law for `ε = 0` -/

/-- With Gaussian counts the limit is a Gaussian vector with coefficients `uu`. -/
lemma zero_gauss (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    ((linG (cntCo (K := K) (b := b))).prod (stdG (Option (Pt K b)))).map (fun q => π.FF 0 q.1 q.2) = linG π.uu := by
  have mA := measurable_linG (cntCo (K := K) (b := b))
  have e1 : (linG (cntCo (K := K) (b := b))).prod (stdG (Option (Pt K b)))
      = ((stdG (Typ K b)).prod (stdG (Option (Pt K b)))).map (Prod.map (fun x σ => ∑ τ, cntCo σ τ * x τ) id) := by
    have := Measure.map_prod_map (stdG (Typ K b)) (stdG (Option (Pt K b))) mA measurable_id
    rw [Measure.map_id] at this
    exact this
  have mp := mp_sum (α := Typ K b) (β := Option (Pt K b))
  rw [e1, Measure.map_map (measurable_FF 0) (mA.prodMap measurable_id), ← mp.map_eq,
    Measure.map_map ((measurable_FF 0).comp (mA.prodMap measurable_id)) mp.measurable]
  unfold linG
  congr 1
  funext x t
  show π.FF 0 (fun σ => ∑ τ, cntCo σ τ * x (.inl τ)) (fun c => x (.inr c)) t = _
  rw [π.FF_zero hπ hK hb, Fintype.sum_sum_type, add_comm]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have := sum_hit (K := K) (b := b) (s := sv τ) (fun j => sg_cases _) (π.psi t)
  show _ = (√(Fintype.card (Typ K b) : ℝ))⁻¹ * (π.psi t (sv τ) - Av fun τ : Typ K b => π.psi t (sv τ)) * x (.inl τ)
  rw [← this, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ => by unfold cntCo; ring

/-- The reference law is the easy law with an independent Gaussian part in the target. -/
lemma ref_law (hπ : π.Valid K b) (hh : 1 ≤ h) (hK : 2 ≤ K) (hb : 1 ≤ b) (p : ℕ) :
    (linG (π.refc (K := K) (b := b))).map (post π p) = gaussTarget (easyLaw K b π p) (centre K b π)
      (Real.toNNReal ((2 * π.lam0 * eps p) ^ 2 * π.s2 K b)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hs := Prm.s2_nonneg hπ hh hK hb
  have a4 : ∀ {c v : ℝ}, c ^ 2 = v → MeasurePreserving (fun x : ℝ => c * x) (gaussianReal 0 1) (gaussianReal 0 (Real.toNNReal v)) :=
    fun {c v} e => by
      refine ⟨by fun_prop, ?_⟩
      rw [gaussianReal_map_const_mul, mul_zero, mul_one, ← e]
      congr 1
      exact (Real.toNNReal_of_nonneg (sq_nonneg c)).symm
  have m1 := a4 (c := √(π.β K b)) (Real.sq_sqrt hπ.β_pos.le)
  have m2 := a4 (c := 2 * π.lam0 * eps p * √(π.s2 K b)) (v := (2 * π.lam0 * eps p) ^ 2 * π.s2 K b) (by
    rw [mul_pow, Real.sq_sqrt hs])
  have b1 := (MeasurePreserving.id (gaussianReal 0 1)).prod (mp_opt (α := Pt K b))
  have b2 := b1.comp (mp_opt (α := Option (Pt K b)))
  have b3 := (Measure.measurePreserving_swap (μ := gaussianReal 0 1) (ν := (gaussianReal 0 1).prod (stdG (Pt K b)))).comp b2
  have mf : Measurable fun (q : ℝ × (Pt K b → ℝ)) i => π.lam0 - eps p * (q.1 + √(π.D K b) * q.2 i) := by fun_prop
  have b4 : MeasurePreserving (fun (q : ℝ × (Pt K b → ℝ)) i => π.lam0 - eps p * (q.1 + √(π.D K b) * q.2 i))
      ((gaussianReal 0 (Real.toNNReal (π.β K b))).prod (stdG (Pt K b))) (easyLaw K b π p) := ⟨mf, rfl⟩
  have b5 := ((b4.comp (m1.prod (MeasurePreserving.id (stdG (Pt K b))))).prod m2).comp b3
  have mc : Measurable (centre K b π) := by unfold centre; fun_prop
  unfold gaussTarget linG
  rw [← b5.map_eq, Measure.map_map (measurable_gaussShift mc) b5.measurable,
    Measure.map_map (measurable_post p) (measurable_linG _)]
  congr 1
  funext x
  have e1 : ∀ i : Pt K b, ∑ c, π.refc (some i) c * x c = √(π.β K b) * x (some none) + √(π.D K b) * x (some (some i)) := fun i => by
    rw [Fintype.sum_option, Fintype.sum_option]
    show 0 * x none + (√(π.β K b) * x (some none) + ∑ a : Pt K b, (if i = a then √(π.D K b) else 0) * x (some (some a))) = _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have e2 : ∑ c, π.refc none c * x c = -√(π.s2 K b) * x none + (π.γ K b * √(π.β K b) * x (some none)
      + π.γ K b * √(π.D K b) / (K * b) * ∑ a : Pt K b, x (some (some a))) := by
    rw [Fintype.sum_option, Fintype.sum_option, Finset.mul_sum]; rfl
  refine Prod.ext (funext fun i => ?_) ?_
  · show π.lam0 - eps p * ∑ c, π.refc (some i) c * x c = π.lam0 - eps p * (√(π.β K b) * x (some none) + √(π.D K b) * x (some (some i)))
    rw [e1]
  · show π.lam0 ^ 2 - 2 * π.lam0 * eps p * ∑ c, π.refc none c * x c
      = centre K b π (fun i => π.lam0 - eps p * (√(π.β K b) * x (some none) + √(π.D K b) * x (some (some i))))
        + 2 * π.lam0 * eps p * √(π.s2 K b) * x none
    rw [e2]
    unfold centre
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring

/-! ### Tightness and the theorem -/

/-- The counts stay bounded. -/
lemma counts_tight {η : ℝ} (hη : 0 < η) : ∃ R : ℝ, ∀ᶠ p in atTop,
    (sumLaw (colLaw K b) hits p).real (Metric.closedBall (0 : Typ K b → ℝ) R)ᶜ ≤ η := by
  obtain ⟨R, hR⟩ := exists_ball (linG (cntCo (K := K) (b := b))) (η := η / 2) (by linarith)
  refine ⟨R + 1, ?_⟩
  set F : Set (Typ K b → ℝ) := (Metric.ball 0 (R + 1))ᶜ with hF
  have cF : IsClosed F := Metric.isOpen_ball.isClosed_compl
  have l1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (counts_clt (K := K) (b := b)) cF
  have l2 : (linG (cntCo (K := K) (b := b))) F < ENNReal.ofReal η := by
    have sub : F ⊆ (Metric.closedBall 0 R)ᶜ := compl_subset_compl.2 (Metric.closedBall_subset_ball (by linarith))
    refine (measure_mono sub).trans_lt ?_
    rw [← ofReal_measureReal (μ := linG (cntCo (K := K) (b := b)))]
    exact (ENNReal.ofReal_lt_ofReal_iff hη).2 (by linarith)
  filter_upwards [eventually_lt_of_limsup_lt (l1.trans_lt l2)] with p hp
  have sub : (Metric.closedBall (0 : Typ K b → ℝ) (R + 1))ᶜ ⊆ F := compl_subset_compl.2 Metric.ball_subset_closedBall
  have := isProb_sumLaw (colLaw K b) measurable_hits p
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hη.le ((measure_mono sub).trans hp.le)

/-- At `ε = 0`: replacing the counts by their Gaussian limit costs little in total variation. -/
lemma zero_near (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) {η : ℝ} (hη : 0 < η) : ∀ᶠ p in atTop,
    TVLe (((sumLaw (colLaw K b) hits p).prod (stdG (Option (Pt K b)))).map fun q => π.FF 0 q.1 q.2) (linG π.uu) η := by
  set e := Prm.Meq hπ hK hb with he
  let S : (Typ K b → ℝ) → Option (Pt K b) → ℝ := fun v => e.symm (π.Nv v)
  have cN : Continuous fun v : Typ K b → ℝ => π.Nv v := continuous_pi fun t => by unfold Prm.Nv; fun_prop
  have cS : Continuous S :=
    (LinearMap.toContinuousLinearMap (e.symm : (Option (Pt K b) → ℝ) →ₗ[ℝ] (Option (Pt K b) → ℝ))).continuous.comp cN
  have me : Measurable (e : (Option (Pt K b) → ℝ) → Option (Pt K b) → ℝ) :=
    (LinearMap.toContinuousLinearMap (e : (Option (Pt K b) → ℝ) →ₗ[ℝ] (Option (Pt K b) → ℝ))).continuous.measurable
  have key : ∀ (μ : Measure (Typ K b → ℝ)) [IsProbabilityMeasure μ],
      (smear 1 (μ.map S)).map e = (μ.prod (stdG (Option (Pt K b)))).map fun q => π.FF 0 q.1 q.2 := fun μ _ => by
    have h1 : (μ.map S).prod (stdG (Option (Pt K b))) = (μ.prod (stdG (Option (Pt K b)))).map (Prod.map S id) := by
      have := Measure.map_prod_map μ (stdG (Option (Pt K b))) cS.measurable measurable_id
      rw [Measure.map_id] at this
      exact this
    unfold smear
    rw [h1, Measure.map_map (measurable_smear 1) (cS.measurable.prodMap measurable_id),
      Measure.map_map me ((measurable_smear 1).comp (cS.measurable.prodMap measurable_id))]
    congr 1
    funext q
    have h2 : (fun i => S q.1 i + 1 * q.2 i) = S q.1 + q.2 := by funext i; simp
    show e (fun i => S q.1 i + 1 * q.2 i) = _
    rw [h2, map_add, LinearEquiv.apply_symm_apply, Prm.FF_zero' hπ hK hb]
    funext t
    exact add_comm _ _
  have lim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (counts_clt (K := K) (b := b)) cS
  filter_upwards [smear_tendsto one_pos lim hη] with p hp
  have := isProb_sumLaw (colLaw K b) measurable_hits p
  have h3 := hp.map me
  rw [← zero_gauss hπ hK hb, ← key, ← key]
  exact h3

/-- **Limit theorem.** As the number `p` of noise features grows, the joint law of held-out residuals and target on the hard
population is, in total variation, that of the held-out residuals on the easy population together with a target that keeps an
independent Gaussian part. -/
theorem limit_tv (hK : 2 ≤ K) (hb : 1 ≤ b) (hh : 1 ≤ h) (hπ : π.Valid K b) : LimitTV K b π := by
  intro η hη
  have h0 : π.lam0 ≠ 0 := (mul_pos hπ.r₀_pos (by linarith [hπ.cb_lt])).ne'
  obtain ⟨R, hR⟩ := counts_tight (K := K) (b := b) (η := η / 3) (by linarith)
  have lim : Tendsto eps atTop (𝓝 0) := by
    unfold eps
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have near := lim.eventually (Prm.FF_near hπ hK hb R (η := η / 3) (by linarith))
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 (((hR.and near).and (zero_near hπ hK hb (η := η / 3) (by linarith))).and
    (eventually_gt_atTop 0))
  refine ⟨p₀, fun p hp => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp₀ p hp
  have pS := isProb_sumLaw (colLaw K b) measurable_hits p
  have t1 := tvLe_mix (sumLaw (colLaw K b) hits p) (stdG (Option (Pt K b))) (measurable_FF (π := π) (eps p))
    (measurable_FF (π := π) 0) Metric.isClosed_closedBall.measurableSet (by linarith) h1 h2
  have t2 := (t1.trans h3).map (measurable_post (K := K) (b := b) (π := π) p)
  have e1 : linG (π.uu (K := K) (b := b)) = linG π.refc := linG_congr fun i j => by
    rw [Prm.uu_mul, Prm.refc_mul hπ hh hK hb]
  rw [Measure.map_map (measurable_post p) (measurable_FF (eps p)), e1, ref_law hπ hh hK hb] at t2
  have t3 : TVLe (hardLaw K b π p) (gaussTarget (easyLaw K b π p) (centre K b π)
      (Real.toNNReal ((2 * π.lam0 * eps p) ^ 2 * π.s2 K b))) η := by
    rw [hardLaw_eq hK hb h0 h4]
    exact t2.mono (by linarith)
  refine ⟨?_, t3⟩
  have mc : Measurable (centre K b π) := by unfold centre; fun_prop
  have t4 := t3.map measurable_fst
  have e2 : (gaussTarget (easyLaw K b π p) (centre K b π) (Real.toNNReal ((2 * π.lam0 * eps p) ^ 2 * π.s2 K b))).map Prod.fst
      = easyLaw K b π p := by
    unfold gaussTarget
    rw [Measure.map_map measurable_fst (measurable_gaussShift mc)]
    exact Measure.map_fst_prod.trans (by simp)
  rwa [e2] at t4

end Final

end OpenPrice
