import OpenPrice.Main
/-! # The textbook interval on both families, and many data points -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenPrice
open PriceOfTable TwoStepNetwork

variable {p h K b : ℕ}

/-! ## The hard family: held-out losses minus target, for every location

In units of `ε` the loss at the point `i` minus the target is `-2 λ₀ Z_i`. At `ε = 0` the vector `Z` does not depend on the
location `ϑ` and is an invertible linear image of the normal numbers plus a function of the counts. -/

section Hard
variable {π : Prm h}

/-- `Z_i = Y_i - ε Y_i² / (2 λ₀) - X`. -/
noncomputable def ZZ (π : Prm h) (ε : ℝ) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) (i : Pt K b) : ℝ :=
  π.FF ε v w (some i) - ε / (2 * π.lam0) * π.FF ε v w (some i) ^ 2 - π.FF ε v w none

/-- All variables: `((ε, (counts, ϑ)), normal numbers)`. -/
abbrev Vz (K b : ℕ) := (ℝ × ((Typ K b → ℝ) × ℝ)) × (Pt K b → ℝ)

lemma smooth_wv (o : Option (Pt K b)) : ContDiff ℝ 1 fun q : Vz K b => wv π q.1.2.2 q.2 o := by
  cases o with
  | none => exact (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).div_const _
  | some a => exact contDiff_pi.1 contDiff_snd a

lemma smooth_vars : ContDiff ℝ 1 fun q : Vz K b => ((q.1.1, q.1.2.1), wv π q.1.2.2 q.2) :=
  ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).prodMk
    (contDiff_pi.2 fun o => smooth_wv o)

lemma smooth_FFm (o : Option (Pt K b)) (m : Vz K b → Prm.Vars K b) (hm : ContDiff ℝ 1 m) :
    ContDiff ℝ 1 fun q : Vz K b => π.FF (m q).1.1 (m q).1.2 (m q).2 o := (π.smooth_FF (K := K) (b := b) o).comp hm

lemma smooth_ZZ (i : Pt K b) : ContDiff ℝ 1 fun q : Vz K b => ZZ π q.1.1 q.1.2.1 (wv π q.1.2.2 q.2) i := by
  have f : ∀ o, ContDiff ℝ 1 fun q : Vz K b => π.FF q.1.1 q.1.2.1 (wv π q.1.2.2 q.2) o := fun o =>
    smooth_FFm (π := π) o (fun q => ((q.1.1, q.1.2.1), wv π q.1.2.2 q.2)) smooth_vars
  have e : ContDiff ℝ 1 fun q : Vz K b => q.1.1 / (2 * π.lam0) := (contDiff_fst.comp contDiff_fst).div_const _
  exact ((f (some i)).sub (e.mul ((f (some i)).pow 2))).sub (f none)

/-- Coefficients of the normal numbers in `Z` at `ε = 0`. -/
noncomputable def mz (π : Prm h) (K b : ℕ) : (Pt K b → ℝ) →ₗ[ℝ] Pt K b → ℝ :=
  (Matrix.of fun i a : Pt K b => π.mco (some i) (some a) - π.mco none (some a)).mulVecLin

lemma mz_apply (g : Pt K b → ℝ) (i : Pt K b) :
    mz π K b g i = ∑ a, π.mco (some i) (some a) * g a - ∑ a, π.mco (none : Option (Pt K b)) (some a) * g a := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => sub_mul _ _ _

/-- The part of the counts. -/
noncomputable def Nz (π : Prm h) (v : Typ K b → ℝ) (i : Pt K b) : ℝ := π.Nv v (some i) - π.Nv v none

/-- At `ε = 0` the first normal number, the location, drops out. -/
lemma ZZ_zero (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) (i : Pt K b) :
    ZZ π 0 v w i = mz π K b (tl' w) i + Nz π v i := by
  unfold ZZ
  rw [zero_div, zero_mul, sub_zero, Prm.FF_zero hπ hK hb, Prm.FF_zero hπ hK hb, Fintype.sum_option, Fintype.sum_option,
    mz_apply]
  have e : π.mco (some i) none = π.mco (none : Option (Pt K b)) none := rfl
  rw [e]; unfold Nz Prm.Nv tl'; ring

lemma mz_inj (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) : Function.Injective (mz π K b) := by
  have hτ := hπ.τH_pos
  have hc : 0 < 1 - π.cb := by linarith [hπ.cb_lt]
  refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
  obtain ⟨c, hc'⟩ : ∃ c, c = ∑ a, π.mco (none : Option (Pt K b)) (some a) * g a := ⟨_, rfl⟩
  let w : Option (Pt K b) → ℝ := fun o => o.elim (-c / ((1 - π.cb) * π.τH)) g
  have h1 : (1 - π.cb) * π.τH * (-c / ((1 - π.cb) * π.τH)) = -c := by field_simp
  have hw : π.ML (K := K) (b := b) w = 0 := by
    funext t
    rw [Prm.ML_apply, Fintype.sum_option]
    cases t with
    | none =>
      show (1 - π.cb) * π.τH * (-c / ((1 - π.cb) * π.τH)) + ∑ a, π.mco (none : Option (Pt K b)) (some a) * g a = 0
      rw [h1, ← hc']; ring
    | some i =>
      show (1 - π.cb) * π.τH * (-c / ((1 - π.cb) * π.τH)) + ∑ a, π.mco (some i) (some a) * g a = 0
      have := congrFun hg i
      rw [mz_apply, ← hc'] at this
      have h2 : ∑ a, π.mco (some i) (some a) * g a - c = 0 := this
      rw [h1]; linarith
  have := (injective_iff_map_eq_zero _).1 (Prm.ML_inj hπ hK hb) w hw
  funext a
  exact congrFun this (some a)

/-- Given bounded counts and a bounded location, `Z` for small `ε` and `Z` for `ε = 0` have nearly the same law. -/
theorem ZZ_near (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (R Λ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ Metric.closedBall (0 : Typ K b → ℝ) R, ∀ ϑ : ℝ, |ϑ| ≤ Λ →
      TVLe ((stdG (Pt K b)).map fun g => ZZ π ε v (wv π ϑ g)) ((stdG (Pt K b)).map fun g => ZZ π 0 v (wv π ϑ g)) δ := by
  set e := LinearEquiv.ofInjectiveEndo (mz π K b) (mz_inj hπ hK hb) with he
  have ea : ∀ g, e g = mz π K b g := fun g => rfl
  let T : ℝ → ((Typ K b → ℝ) × ℝ) → (Pt K b → ℝ) → Pt K b → ℝ := fun ε q g =>
    e.symm fun i => ZZ π ε q.1 (wv π q.2 g) i - Nz π q.1 i
  have cN : ∀ i, ContDiff ℝ 1 fun q : Vz K b => Nz π q.1.2.1 i := fun i => by
    unfold Nz Prm.Nv; fun_prop
  have hT : ContDiff ℝ 1 fun q : Vz K b => T q.1.1 q.1.2 q.2 :=
    (LinearMap.toContinuousLinearMap (e.symm : (Pt K b → ℝ) →ₗ[ℝ] (Pt K b → ℝ))).contDiff.comp
      (contDiff_pi.2 fun i => (smooth_ZZ i).sub (cN i))
  have h0 : ∀ q g, T 0 q g = g := fun q g => by
    show e.symm (fun i => ZZ π 0 q.1 (wv π q.2 g) i - Nz π q.1 i) = g
    rw [LinearEquiv.symm_apply_eq]
    funext i
    rw [ZZ_zero hπ hK hb, ea]
    show mz π K b g i + Nz π q.1 i - Nz π q.1 i = _
    ring
  have cB : IsCompact (Metric.closedBall (0 : Typ K b → ℝ) R ×ˢ Set.Icc (-Λ) Λ) := (isCompact_closedBall _ _).prod isCompact_Icc
  filter_upwards [perturb_unif hT h0 cB hδ] with ε hε v hv ϑ hϑ
  have mS : Measurable fun (x : Pt K b → ℝ) i => e x i + Nz π v i := by
    have : Measurable (e : (Pt K b → ℝ) → Pt K b → ℝ) :=
      (LinearMap.toContinuousLinearMap (e : (Pt K b → ℝ) →ₗ[ℝ] (Pt K b → ℝ))).continuous.measurable
    fun_prop
  have mT : Measurable (T ε (v, ϑ)) :=
    (hT.continuous.comp (by fun_prop : Continuous fun g : Pt K b → ℝ => ((ε, (v, ϑ)), g))).measurable
  have h1 := (hε (v, ϑ) ⟨hv, abs_le.1 hϑ⟩).map mS
  rw [Measure.map_map mS mT] at h1
  have e1 : (fun (x : Pt K b → ℝ) i => e x i + Nz π v i) ∘ T ε (v, ϑ) = fun g => ZZ π ε v (wv π ϑ g) := by
    funext g i
    show e (e.symm fun i => ZZ π ε v (wv π ϑ g) i - Nz π v i) i + Nz π v i = _
    rw [LinearEquiv.apply_symm_apply]; ring
  have e2 : (fun (x : Pt K b → ℝ) i => e x i + Nz π v i) = fun g => ZZ π 0 v (wv π ϑ g) := by
    funext g i
    rw [ZZ_zero hπ hK hb, ea]; rfl
  rwa [e1, e2] at h1

/-- Covariance of `Z` in the limit: `D` on the diagonal plus `C/n` everywhere. -/
lemma gram_Z (hπ : π.Valid K b) (hh : 1 ≤ h) (hK : 2 ≤ K) (hb : 1 ≤ b) (i j : Pt K b) :
    ∑ c, (π.uu (some i) c - π.uu none c) * (π.uu (some j) c - π.uu none c)
      = ∑ o, zref (π.C K b / ((K : ℝ) * b)) (π.D K b) i o * zref (π.C K b / ((K : ℝ) * b)) (π.D K b) j o := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hD : 0 < π.D K b := Prm.D_pos hπ
  have hC : 0 ≤ π.C K b := by unfold Prm.C Lr; positivity
  have hQ := Prm.Q_pos hπ hK hb
  have e : ∀ c, (π.uu (some i) c - π.uu none c) * (π.uu (some j) c - π.uu none c)
      = π.uu (some i) c * π.uu (some j) c - π.uu none c * π.uu (some i) c - π.uu none c * π.uu (some j) c
        + π.uu none c * π.uu none c := fun c => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Prm.uu_mul]
  rw [Prm.gram_some_some hπ hh hK hb, Prm.gram_none_some hπ hh hK hb, Prm.gram_none_some hπ hh hK hb,
    Prm.gram_none_none hπ hK hb, Fintype.sum_option]
  have r : zref (π.C K b / ((K : ℝ) * b)) (π.D K b) i none * zref (π.C K b / ((K : ℝ) * b)) (π.D K b) j none
      + ∑ a : Pt K b, zref (π.C K b / ((K : ℝ) * b)) (π.D K b) i (some a) * zref (π.C K b / ((K : ℝ) * b)) (π.D K b) j (some a)
      = π.C K b / ((K : ℝ) * b) + if i = j then π.D K b else 0 := by
    show √(π.C K b / ((K : ℝ) * b)) * √(π.C K b / ((K : ℝ) * b))
      + ∑ a : Pt K b, (if i = a then √(π.D K b) else 0) * (if j = a then √(π.D K b) else 0) = _
    rw [Real.mul_self_sqrt (by positivity)]
    congr 1
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_zero, Real.mul_self_sqrt hD.le]
  rw [r]
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = π.D K b / ((K : ℝ) * b) + π.β K b := ⟨_, rfl⟩
  have hγ : π.γ K b = 1 - π.ϖ K b / Q := by rw [hQ']; rfl
  have hs : π.s2 K b = (π.D K b + π.C K b) / ((K : ℝ) * b) - π.ϖ K b ^ 2 / Q := by rw [hQ']; rfl
  have hβ : π.β K b = Q - π.D K b / ((K : ℝ) * b) := by rw [hQ']; ring
  rw [← hQ'] at hQ
  rw [← hQ', hγ, hs]
  have hQ0 := hQ.ne'
  rw [hβ]
  field_simp
  ring

/-- Difference between held-out residuals and target. -/
def df (y : Option (Pt K b) → ℝ) : Pt K b → ℝ := fun i => y (some i) - y none

lemma measurable_df : Measurable (df (K := K) (b := b)) := by unfold df; fun_prop

lemma measurable_ZZ (ε ϑ : ℝ) :
    Measurable fun q : (Typ K b → ℝ) × (Pt K b → ℝ) => ZZ π ε q.1 (wv π ϑ q.2) :=
  Measurable.of_eval fun i => ((smooth_ZZ (π := π) i).continuous.comp
    (by fun_prop : Continuous fun q : (Typ K b → ℝ) × (Pt K b → ℝ) => ((ε, (q.1, ϑ)), q.2))).measurable

lemma ZZ_zero_df (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) : ZZ π 0 v w = df (π.FF 0 v w) := by
  funext i
  unfold ZZ df
  rw [zero_div, zero_mul, sub_zero]

lemma ZZ_zero_loc (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) (ϑ : ℝ) :
    ZZ π 0 v (wv π ϑ (tl' w)) = ZZ π 0 v w := by
  funext i
  rw [ZZ_zero hπ hK hb, ZZ_zero hπ hK hb]
  have : tl' (wv π ϑ (tl' w)) = tl' w := rfl
  rw [this]

/-- The limit law of `Z`. -/
lemma uu_df (hπ : π.Valid K b) (hh : 1 ≤ h) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    (linG (π.uu (K := K) (b := b))).map df = linG (zref (π.C K b / ((K : ℝ) * b)) (π.D K b)) := by
  have : (linG (π.uu (K := K) (b := b))).map df = linG fun i c => π.uu (some i) c - π.uu none c := by
    unfold linG
    rw [Measure.map_map measurable_df (measurable_linG _)]
    congr 1; funext x i
    show ∑ c, π.uu (some i) c * x c - ∑ c, π.uu none c * x c = _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => (sub_mul _ _ _).symm
  rw [this]
  exact linG_congr fun i j => gram_Z hπ hh hK hb i j

/-- At `ε = 0` the law of `Z` is the image of the law of residuals and target, for every location. -/
lemma zero_law (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (μ : Measure (Typ K b → ℝ)) [IsProbabilityMeasure μ] (ϑ : ℝ) :
    ((μ.prod (stdG (Option (Pt K b)))).map fun q => π.FF 0 q.1 q.2).map df
      = (μ.prod (stdG (Pt K b))).map fun q => ZZ π 0 q.1 (wv π ϑ q.2) := by
  have mp := (MeasurePreserving.id μ).prod (mp_tl (K := K) (b := b))
  have mZ := measurable_ZZ (K := K) (b := b) (π := π) 0 ϑ
  have e : (df ∘ fun q : (Typ K b → ℝ) × (Option (Pt K b) → ℝ) => π.FF 0 q.1 q.2)
      = (fun q : (Typ K b → ℝ) × (Pt K b → ℝ) => ZZ π 0 q.1 (wv π ϑ q.2)) ∘ Prod.map id tl' := by
    funext q
    exact ((ZZ_zero_loc hπ hK hb q.1 q.2 ϑ).trans (ZZ_zero_df q.1 q.2)).symm
  rw [Measure.map_map measurable_df (measurable_FF 0), e, ← Measure.map_map mZ mp.measurable, mp.map_eq]
  rfl

/-- At `ε = 0` the law of `Z` is close to the Gaussian law with common part `C/n` and independent parts `D`. -/
lemma ZZ_ref (hπ : π.Valid K b) (hh : 1 ≤ h) (hK : 2 ≤ K) (hb : 1 ≤ b) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ p in atTop, ∀ ϑ : ℝ,
    TVLe (((sumLaw (colLaw K b) hits p).prod (stdG (Pt K b))).map fun q => ZZ π 0 q.1 (wv π ϑ q.2))
      (linG (zref (π.C K b / ((K : ℝ) * b)) (π.D K b))) δ := by
  filter_upwards [zero_near hπ hK hb hδ] with p hp ϑ
  have pS := isProb_sumLaw (colLaw K b) measurable_hits p
  have h1 := hp.map measurable_df
  rwa [uu_df hπ hh hK hb, zero_law hπ hK hb _ ϑ] at h1

/-- **The hard family, uniformly over its members**: the vector of losses minus target, in its own units, is close in total
variation to the Gaussian vector with common part `C/n` and independent parts `D`. -/
theorem ZZ_limit (hπ : π.Valid K b) (hh : 1 ≤ h) (hK : 2 ≤ K) (hb : 1 ≤ b) (Λ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in atTop, ∀ ϑ : ℝ, |ϑ| ≤ Λ →
      TVLe (((sumLaw (colLaw K b) hits p).prod (stdG (Pt K b))).map fun q => ZZ π (eps p) q.1 (wv π ϑ q.2))
        (linG (zref (π.C K b / ((K : ℝ) * b)) (π.D K b))) δ := by
  obtain ⟨R, hR⟩ := counts_tight (K := K) (b := b) (η := δ / 3) (by linarith)
  filter_upwards [hR, eps_tendsto.eventually (ZZ_near hπ hK hb R Λ (δ := δ / 3) (by linarith)),
    ZZ_ref hπ hh hK hb (δ := δ / 3) (by linarith)] with p h1 h2 h3 ϑ hϑ
  have pS := isProb_sumLaw (colLaw K b) measurable_hits p
  have t1 := tvLe_mix (sumLaw (colLaw K b) hits p) (stdG (Pt K b)) (measurable_ZZ (π := π) (eps p) ϑ)
    (measurable_ZZ (π := π) 0 ϑ) Metric.isClosed_closedBall.measurableSet (by linarith) h1 fun v hv => h2 v hv ϑ hϑ
  exact (t1.trans (h3 ϑ)).mono (by linarith)

/-- Coverage of `R̂ ± t √(D̂/n)` on a member of the hard family, through `Z`. -/
theorem ival_cover_hard {𝒰 : Type*} [MeasurableSpace 𝒰] (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (hp : 1 ≤ p)
    {η ν' : ℝ} {ω : Fin h → ℝ} (hω : ∀ l, ω l ≠ 0) (hc : cst η ν' ω = π.cst K b p) (ϑ : ℝ) (ν : Measure 𝒰)
    [IsProbabilityMeasure ν] (t : ℝ) :
    lpCoverage η ω (hardPop π p ν' ϑ) ν (ival K b 𝒰 t)
      = (((sumLaw (colLaw K b) hits p).prod (stdG (Pt K b))).map fun q => ZZ π (eps p) q.1 (wv π ϑ q.2)).real
        (pivotEv K b t) := by
  have hl : π.lam0 ≠ 0 := (mul_pos hπ.r₀_pos (by linarith [hπ.cb_lt])).ne'
  have hL := Lr_pos (b := b) hK hb
  have e0 := eps_pos hp
  have hτ := hπ.τH_pos
  have mV := measurableSet_pivotEv (K := K) (b := b) t
  have mZ := measurable_ZZ (K := K) (b := b) (π := π) (eps p) ϑ
  unfold hardPop
  rw [ival_cover hb, sampleLaw_pop, map_measureReal_apply (measurable_mkSmp _ _ _ _) (measurableSet_cover hb η ω _ t),
    map_measureReal_apply mZ mV, ← (mp_counts (p := p)).measureReal_preimage (mZ mV).nullMeasurableSet]
  refine measureReal_congr ?_
  filter_upwards [srcLaw_ae, srcLaw_signs] with w hw hζ
  have es := mkSmp_wv (p := p) hτ.ne' ν' ϑ w
  have e2 : Rbar (openRule p η ω) (pop p ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀)) (mkSmp ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀) w)
      = π.lam0 ^ 2 - 2 * π.lam0 * eps p * π.XX (eps p) (cnt w.2.2) (wv π ϑ w.2.1) := by
    have h1 : π.τH * wv π ϑ w.2.1 none = ϑ := mul_div_cancel₀ _ hτ.ne'
    have h2 := riskBar_eq π (w := wv π ϑ w.2.1) (by omega) hL hp hl hζ
    rw [h1] at h2
    rw [es, Rbar_pop η ν' _ _ hω hw, hc, mul_pow]; exact h2
  have e1 : lossTable (openRule p η ω) (mkSmp ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀) w)
      = fun i => (π.lam0 ^ 2 - 2 * π.lam0 * eps p * π.XX (eps p) (cnt w.2.2) (wv π ϑ w.2.1))
        + (-(2 * π.lam0 * eps p)) * ZZ π (eps p) (cnt w.2.2) (wv π ϑ w.2.1) i := by
    funext i
    rw [es, lossTable_smp η ν' _ _ hω hw, hc, resOut_eq π hL hp hζ]
    show _ = _ + _ * (π.YY (eps p) (cnt w.2.2) (wv π ϑ w.2.1) i
      - eps p / (2 * π.lam0) * π.YY (eps p) (cnt w.2.2) (wv π ϑ w.2.1) i ^ 2 - π.XX (eps p) (cnt w.2.2) (wv π ϑ w.2.1))
    field_simp; ring
  show |Rhat (lossTable (openRule p η ω) (mkSmp ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀) w))
      - Rbar (openRule p η ω) (pop p ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀)) (mkSmp ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀) w)|
    ≤ t * √(Dhat (lossTable (openRule p η ω) (mkSmp ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀) w)) / ((K : ℝ) * b)) ↔ _
  rw [e1, e2]
  exact pivot_affine (by omega) hb _ (by simp [hl, e0.ne']) t _

/-- **Coverage on every member of the hard family.** For many features the interval `R̂ ± t √(D̂/n)` covers with a
probability close to `tCover` at `t / √(1 + C/D)`: it behaves as if it were shorter by the factor `√(1 + C/D)`. -/
theorem cover_near_hard.{w} (hπ : π.Valid K b) (hh : 1 ≤ h) (hK : 2 ≤ K) (hb : 1 ≤ b) (Λ t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p₀ : ℕ, 1 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p → ∀ (η ν' : ℝ) (ω : Fin h → ℝ), (∀ l, ω l ≠ 0) → cst η ν' ω = π.cst K b p →
      ∀ ϑ : ℝ, |ϑ| ≤ Λ → ∀ (𝒰 : Type w) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
        |lpCoverage η ω (hardPop π p ν' ϑ) ν (ival K b 𝒰 t) - tCover K b (t / √(1 + π.C K b / π.D K b))| ≤ δ := by
  obtain ⟨p₁, hp₁⟩ := eventually_atTop.1 (ZZ_limit hπ hh hK hb Λ hδ)
  refine ⟨max p₁ 1, le_max_right _ _, fun p hp η ν' ω hω hc ϑ hϑ 𝒰 _ ν _ => ?_⟩
  have hC : 0 ≤ π.C K b := by unfold Prm.C Lr; positivity
  rw [ival_cover_hard hπ hK hb ((le_max_right _ _).trans hp) hω hc ϑ ν t, ← gauss_pivot (by omega) hb hC (Prm.D_pos hπ) t]
  exact hp₁ p ((le_max_left _ _).trans hp) ϑ hϑ _ (measurableSet_pivotEv t)

end Hard

/-! ## Many data points -/

/-- **The price for the open rule with many data points.** `q` odd, `3 ≤ q ≤ K - 1`, an adapter with `(q+1)/2` layers,
`μ = q ((K-2)/(K-1))^{q-1}`. With `⌊K/2⌋` layers, `q` the odd number among `K-2` and `K-1`, this is
`μ_K = (K-1) ((K-2)/(K-1))^{K-2}` (`depthLim_top`). For every large fold size `b` and then every large number `p` of features
there are a step size, a public starting point and two families of populations with fair-coin labels, `PE ϑ` with
`C = 0 < D` and `PH ϑ` with `|C / D - μ| ≤ ε`, `|ϑ| ≤ Λ`, such that on both families all `K` classifiers `sign f_k` have
accuracy at least `1 - ε` with probability at least `1 - ε`, and
(i) on every `PE ϑ` the textbook interval `R̂ ± z_{α/2} √(D̂/n)` covers with probability `1 - α ± ε` and has expected width
between `1 - ε` times and once `2 z_{α/2} √(D/n)`;
(ii) on every `PH ϑ` it covers only with probability `2 Φ(z_{α/2} / √(1 + μ)) - 1 ± ε`;
(iii) every measurable confidence set computed from all labels, all held-out predictions and an independent seed that covers
with probability at least `1 - α - δ` on all `PH ϑ` has on some `PE ϑ` an expected width of at least `√(1 + μ) - ε` times
`2 z_{α/2} √(D/n)`;
(iv) the interval with `z_{α/2}` multiplied by `√(1 + μ) + ε` covers with probability at least `1 - α` on every member of both
families and has there an expected width of at most `√(1 + μ) + ε` times `2 z_{α/2} √(D/n)`. -/
theorem open_price_limit.{w} {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (hqK : q ≤ K - 1) {α ε μ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hε : 0 < ε) (hμ : μ = depthLim K q) :
    ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ (Λ δ : ℝ) (p₀ : ℕ), 0 < Λ ∧ 0 < δ ∧ ∀ p : ℕ, p₀ ≤ p →
      ∃ (η : ℝ) (ω : Fin ((q - 1) / 2) → ℝ) (PE PH : ℝ → Measure (Feat p × ℝ)), 0 < η ∧ (∀ l, 0 < ω l) ∧
        (∀ ϑ, IsProbabilityMeasure (PE ϑ) ∧ IsProbabilityMeasure (PH ϑ) ∧
          (PE ϑ).map Prod.snd = signCoin ∧ (PH ϑ).map Prod.snd = signCoin) ∧
        (∀ ϑ, Cn K b (openRule p η ω) (PE ϑ) = 0 ∧ 0 < Dn K b (openRule p η ω) (PE ϑ)) ∧
        (∀ ϑ : ℝ, |ϑ| ≤ Λ → 0 < Dn K b (openRule p η ω) (PH ϑ) ∧
          |Cn K b (openRule p η ω) (PH ϑ) / Dn K b (openRule p η ω) (PH ϑ) - μ| ≤ ε) ∧
        (∀ ϑ : ℝ, |ϑ| ≤ Λ → 1 - ε ≤ (sampleLaw K b (PE ϑ)).real {x | ∀ k, 1 - ε ≤ foldAcc η ω (PE ϑ) x k} ∧
          1 - ε ≤ (sampleLaw K b (PH ϑ)).real {x | ∀ k, 1 - ε ≤ foldAcc η ω (PH ϑ) x k}) ∧
        ∀ (𝒰 : Type w) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
          (∀ ϑ : ℝ, |ϑ| ≤ Λ → |lpCoverage η ω (PE ϑ) ν (ival K b 𝒰 (zq (α / 2))) - (1 - α)| ≤ ε ∧
            ENNReal.ofReal ((1 - ε) * plainWidth ((K : ℝ) * b) α (Dn K b (openRule p η ω) (PE ϑ)))
              ≤ lpWidth η ω (PE ϑ) ν (ival K b 𝒰 (zq (α / 2))) ∧
            lpWidth η ω (PE ϑ) ν (ival K b 𝒰 (zq (α / 2)))
              ≤ ENNReal.ofReal (plainWidth ((K : ℝ) * b) α (Dn K b (openRule p η ω) (PE ϑ)))) ∧
          (∀ ϑ : ℝ, |ϑ| ≤ Λ →
            |lpCoverage η ω (PH ϑ) ν (ival K b 𝒰 (zq (α / 2))) - (2 * Phi (zq (α / 2) / √(1 + μ)) - 1)| ≤ ε) ∧
          (∀ C : Set (((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ), MeasurableSet C →
            (∀ ϑ : ℝ, |ϑ| ≤ Λ → 1 - α - δ ≤ lpCoverage η ω (PH ϑ) ν C) →
            ∃ ϑ : ℝ, |ϑ| ≤ Λ ∧
              ENNReal.ofReal ((√(1 + μ) - ε) * plainWidth ((K : ℝ) * b) α (Dn K b (openRule p η ω) (PE ϑ)))
                ≤ lpWidth η ω (PE ϑ) ν C) ∧
          ∀ ϑ : ℝ, |ϑ| ≤ Λ →
            1 - α ≤ lpCoverage η ω (PE ϑ) ν (ival K b 𝒰 ((√(1 + μ) + ε) * zq (α / 2))) ∧
            1 - α ≤ lpCoverage η ω (PH ϑ) ν (ival K b 𝒰 ((√(1 + μ) + ε) * zq (α / 2))) ∧
            lpWidth η ω (PE ϑ) ν (ival K b 𝒰 ((√(1 + μ) + ε) * zq (α / 2)))
              ≤ ENNReal.ofReal ((√(1 + μ) + ε) * plainWidth ((K : ℝ) * b) α (Dn K b (openRule p η ω) (PE ϑ))) ∧
            lpWidth η ω (PH ϑ) ν (ival K b 𝒰 ((√(1 + μ) + ε) * zq (α / 2)))
              ≤ ENNReal.ofReal ((√(1 + μ) + ε) * plainWidth ((K : ℝ) * b) α (Dn K b (openRule p η ω) (PH ϑ))) := by
  subst hμ
  have hh : 1 ≤ (q - 1) / 2 := by obtain ⟨j, hj⟩ := hq; omega
  have hq' : 2 * ((q - 1) / 2) + 1 ≤ K - 1 := by obtain ⟨j, hj⟩ := hq; omega
  obtain ⟨z, hz'⟩ : ∃ z, z = zq (α / 2) := ⟨_, rfl⟩
  have hz : 0 < z := by rw [hz']; exact zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hΦ : 2 * Phi z - 1 = 1 - α := by rw [hz', Phi_zq (by linarith) (by linarith)]; ring
  obtain ⟨M, hM⟩ : ∃ M, M = √(1 + depthLim K q) := ⟨_, rfl⟩
  have M1 : 1 ≤ M := by
    rw [hM]; exact Real.one_le_sqrt.2 (by linarith [depthLim_nonneg (K := K) (by omega) q])
  have M0 : 0 < M := by linarith
  rw [← hz', ← hM]
  have g2 : z < (M + ε) * z / M := by rw [lt_div_iff₀ M0]; nlinarith
  have g1 : z < (M + ε) * z := by nlinarith
  obtain ⟨ε', ε0, ε1, ε2, ε3⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ε' ≤ (2 * Phi ((M + ε) * z) - 1) - (1 - α)
      ∧ ε' ≤ (2 * Phi ((M + ε) * z / M) - 1) - (1 - α) := by
    have h1 := Phi_strictMono g1
    have h2 := Phi_strictMono g2
    exact ⟨min ε (min ((2 * Phi ((M + ε) * z) - 1) - (1 - α)) ((2 * Phi ((M + ε) * z / M) - 1) - (1 - α))),
      lt_min hε (lt_min (by linarith) (by linarith)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have t0 : 0 ≤ (M + ε) * z := by positivity
  obtain ⟨ρ₁, r1, c1⟩ := cover_limit (K := K) (by omega) hq hqK hz.le (half_pos ε0)
  obtain ⟨ρ₂, r2, c2⟩ := cover_limit (K := K) (by omega) hq hqK t0 (half_pos ε0)
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (((((tCover_near (K := K) (by omega) hz.le (half_pos ε0)).and
    (tCover_near (K := K) (by omega) t0 (half_pos ε0))).and (c1.and c2)).and
    ((factor_near (by omega) hq hqK (half_pos hε)).and (eventually_ge_atTop 2))).and
    (width_near_easy.{w} (h := (q - 1) / 2) (K := K) (by omega) hε))
  refine ⟨b₀, fun b hb => ?_⟩
  obtain ⟨⟨⟨⟨t1, t2⟩, t3, t4⟩, ⟨t5, t6⟩, hb2⟩, t7⟩ := hb₀ b hb
  have hb1 : 1 ≤ b := by omega
  obtain ⟨π, Λ, δ, hπ, hl, hl1, hD, hΛ, hδ, hr, p₁, hp₁, H⟩ :=
    open_price_core.{w} (h := (q - 1) / 2) (by omega) hb1 hq' hh hα hα1 (lt_min (half_pos hε) (lt_min r1 r2))
  have s1 := t3 _ (hr.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s2 := t4 _ (hr.trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [← hM] at s1 s2 t5
  rw [hΦ] at t1
  obtain ⟨p₂, -, E1⟩ := cover_near_easy.{w} (K := K) (b := b) (by omega) hb1 hl hD Λ z (half_pos ε0)
  obtain ⟨p₃, -, E2⟩ := cover_near_easy.{w} (K := K) (b := b) (by omega) hb1 hl hD Λ ((M + ε) * z) (half_pos ε0)
  obtain ⟨p₄, -, G1⟩ := cover_near_hard.{w} hπ hh (by omega) hb1 Λ z (half_pos ε0)
  obtain ⟨p₅, -, G2⟩ := cover_near_hard.{w} hπ hh (by omega) hb1 Λ ((M + ε) * z) (half_pos ε0)
  obtain ⟨p₆, -, W⟩ := t7 π hl hD Λ
  obtain ⟨p₇, -, A⟩ := accuracy_near hπ (by omega) hb1 hl1 Λ hε
  refine ⟨Λ, δ, p₁ + p₂ + p₃ + p₄ + p₅ + p₆ + p₇, hΛ, hδ, fun p hp => ?_⟩
  obtain ⟨η, ν', ω, hη, -, hω, hc⟩ := exists_start_prm (p := p) (by omega) hb1 hπ (by omega)
  have hω' : ∀ l, ω l ≠ 0 := fun l => (hω l).ne'
  refine ⟨η, ω, easyPop K b π p, hardPop π p ν', hη, hω,
    fun ϑ => ⟨inferInstance, inferInstance, pop_label _ _ _ _, pop_label _ _ _ _⟩,
    easyPop_moments (by omega) hb1 hD (by omega) η hω', fun ϑ hϑ => ?_, A p (by omega) η ν' ω hω' hc, fun 𝒰 _ ν _ =>
      ⟨fun ϑ hϑ => ⟨?_, ?_, ?_⟩, fun ϑ hϑ => ?_, fun C hC hcov => ?_, fun ϑ hϑ => ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · obtain ⟨g1, g2⟩ := (H p (by omega) η ν' ω hω' hc).1 ϑ hϑ
    have h3 : min (ε / 2) (min ρ₁ ρ₂) ≤ ε / 2 := min_le_left _ _
    refine ⟨g1, (abs_sub_le _ (ratio K b ((q - 1) / 2)) _).trans ?_⟩
    linarith
  · have h1 := abs_le.1 (E1 p (by omega) η ω hω' ϑ hϑ 𝒰 ν)
    have h2 := abs_le.1 t1
    rw [abs_le]; constructor <;> linarith
  · have h1 := W p (by omega) η ω hω' ϑ hϑ 𝒰 ν z hz.le
    unfold plainWidth; rw [← hz']; exact h1
  · refine (ival_width (by omega) hb2 η ω _ (memLp_easy η hω' _ _) ν hz.le).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    unfold plainWidth; rw [← hz']; rfl
  · have h1 := abs_le.1 (G1 p (by omega) η ν' ω hω' hc ϑ hϑ 𝒰 ν)
    have h2 := abs_le.1 s1
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨ϑ, h1, h2⟩ := (H p (by omega) η ν' ω hω' hc).2 𝒰 ν C hC hcov
    refine ⟨ϑ, h1, (ENNReal.ofReal_le_ofReal ?_).trans h2⟩
    have h3 : min (ε / 2) (min ρ₁ ρ₂) ≤ ε / 2 := min_le_left _ _
    refine mul_le_mul_of_nonneg_right (by linarith) ?_
    unfold plainWidth; rw [← hz']; positivity
  · have h1 := abs_le.1 (E2 p (by omega) η ω hω' ϑ hϑ 𝒰 ν)
    have h2 := abs_le.1 t2
    linarith
  · have h1 := abs_le.1 (G2 p (by omega) η ν' ω hω' hc ϑ hϑ 𝒰 ν)
    have h2 := abs_le.1 s2
    linarith
  · refine (ival_width (by omega) hb2 η ω _ (memLp_easy η hω' _ _) ν t0).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    unfold plainWidth; rw [← hz']; unfold easyPop; ring
  · refine (ival_width (by omega) hb2 η ω _ (memLp_hard hπ (by omega) hb1 (by omega) hω' hc ϑ) ν t0).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    unfold plainWidth; rw [← hz']; ring

end OpenPrice
