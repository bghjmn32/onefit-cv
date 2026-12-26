import OpenInterp.HardMeas
import OpenInterp.PerturbLoc
/-! # The hard family for many features: joint law of held-out residuals and target

`jointH`: with the location drawn from `N(0, τ_H²)`, the joint law of the table of held-out residuals and the target is, in total
variation, close to the image under `post` of the Gaussian vector with coefficients `uu`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice
namespace Hard

/-! ## The normal numbers can be recovered from residuals and target -/

section Inj
variable (π : IPrm) {K b : ℕ}

/-- The linear map from the normal numbers to (target, held-out residuals) in the limit. -/
noncomputable def Mh : (Option (Pt K b) → ℝ) →ₗ[ℝ] Option (Pt K b) → ℝ := (Matrix.of (π.mco (K := K) (b := b))).mulVecLin

lemma Mh_apply (w : Option (Pt K b) → ℝ) (t : Option (Pt K b)) : Mh π w t = ∑ c, π.mco t c * w c := rfl

/-- The part of the counts. -/
noncomputable def Nu (v : Typ K b → ℝ) (t : Option (Pt K b)) : ℝ := ∑ σ, v σ * π.psi t (sv σ)

/-- The numbers at `ε = 0`. -/
noncomputable def Z0 (q : (Typ K b → ℝ) × (Option (Pt K b) → ℝ)) (t : Option (Pt K b)) : ℝ := Mh π q.2 t + Nu π q.1 t

variable {π}

lemma Zh_eq_Z0 (hπ : π.Valid K b) (hK : 3 ≤ K) (hb : 1 ≤ b) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) :
    Zh π ((0, v), w) = Z0 π (v, w) := funext fun t => Zh_zero hπ hK hb v w t

lemma sum_out (k : Fin K) (f : Pt K b → ℝ) : ∑ j ∈ outFold K b k, f j = ∑ j, f j - ∑ t : Fin b, f (k, t) := by
  have h1 : ∑ j ∈ outFold K b k, f j = ∑ j : Pt K b, (f j - if j.1 = k then f j else 0) := by
    unfold outFold
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : j.1 = k <;> simp [h]
  have h2 : ∑ j : Pt K b, (if j.1 = k then f j else 0) = ∑ t : Fin b, f (k, t) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k (fun k' _ hk => Finset.sum_eq_zero fun t _ => ite_eq_right hk)
      fun h => absurd (Finset.mem_univ _) h]
    exact Finset.sum_congr rfl fun t _ => ite_eq_left rfl
  rw [h1, Finset.sum_sub_distrib, h2]

lemma mco_some_sum (i : Pt K b) (x : Pt K b → ℝ) : ∑ j : Pt K b, π.mco (some i) (some j) * x j
    = π.σ₀ * x i - π.σ₀ * (π.g1 K b / Lr K b) * ∑ j ∈ outFold K b i.1, x j := by
  have a : ∀ j : Pt K b, π.mco (some i) (some j) * x j
      = (if i = j then π.σ₀ * x j else 0) - π.σ₀ * (π.g1 K b / Lr K b) * if j.1 ≠ i.1 then x j else 0 := fun j => by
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

lemma mco_none_sum (x : Pt K b → ℝ) : ∑ j : Pt K b, π.mco (none : Option (Pt K b)) (some j) * x j
    = -(π.g1 K b * π.σ₀ / (K * b) * ∑ j : Pt K b, x j) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => neg_mul _ _

theorem Mh_inj (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) : Function.Injective (Mh π (K := K) (b := b)) := by
  have hL := Lr_pos (b := b) hK hb
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hσ := hπ.σ₀_pos
  have hτ := hπ.τH_pos
  have hg := g1_pos hπ hK hb
  have hg1 : 0 < 1 - π.g1 K b := by linarith [g1_lt hπ hK hb]
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ a : Pt K b, w (some a) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin K → ℝ, F = fun k => ∑ t : Fin b, w (some (k, t)) := ⟨_, rfl⟩
  have hSF : ∑ k, F k = S := by rw [hS, hF, Fintype.sum_prod_type]
  have h1 : (1 - π.g1 K b) * π.τH * w none - π.g1 K b * π.σ₀ / (K * b) * S = 0 := by
    have h := congrFun hw none
    rw [Mh_apply, Fintype.sum_option, mco_none_sum fun a => w (some a), ← hS] at h
    have e : π.mco (none : Option (Pt K b)) none = (1 - π.g1 K b) * π.τH := rfl
    rw [e] at h
    exact (sub_eq_add_neg _ _).trans h
  have h2 : ∀ i : Pt K b, (1 - π.g1 K b) * π.τH * w none
      + (π.σ₀ * w (some i) - π.σ₀ * (π.g1 K b / Lr K b) * (S - F i.1)) = 0 := fun i => by
    have h := congrFun hw (some i)
    rw [Mh_apply, Fintype.sum_option, mco_some_sum i fun a => w (some a), sum_out i.1 fun a => w (some a), ← hS] at h
    have e : π.mco (some i) none = (1 - π.g1 K b) * π.τH := rfl
    rw [e] at h
    rw [hF]; exact h
  obtain ⟨T, hT⟩ : ∃ T, T = (1 - π.g1 K b) * π.τH * w none := ⟨_, rfl⟩
  rw [← hT] at h1
  simp only [← hT] at h2
  have s1 : ∑ i : Pt K b, F i.1 = b * S := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, hSF]
  have hLe : (K : ℝ) * b = Lr K b + b := by rw [Prm.Lr_eq hK]; ring
  have hsum : (K : ℝ) * b * T + (π.σ₀ * S - π.σ₀ * π.g1 K b * S) = 0 := by
    have h := Finset.sum_eq_zero fun i (_ : i ∈ (Finset.univ : Finset (Pt K b))) => h2 i
    have s2 : ∀ i : Pt K b, T + (π.σ₀ * w (some i) - π.σ₀ * (π.g1 K b / Lr K b) * (S - F i.1))
        = (T - π.σ₀ * (π.g1 K b / Lr K b) * S) + π.σ₀ * w (some i) + π.σ₀ * (π.g1 K b / Lr K b) * F i.1 := fun i => by ring
    simp only [s2, Finset.sum_add_distrib, ← Finset.mul_sum, s1, ← hS, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at h
    push_cast at h
    have e : π.g1 K b / Lr K b * ((K : ℝ) * b * S - b * S) = π.g1 K b * S := by rw [hLe]; field_simp; ring
    linear_combination h + π.σ₀ * e
  have hS0 : S = 0 := by
    have h3 : (K : ℝ) * b * T = π.g1 K b * π.σ₀ * S := by
      have : T = π.g1 K b * π.σ₀ / (K * b) * S := by linarith
      rw [this]; field_simp
    rw [h3] at hsum
    have : π.σ₀ * S = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hσ.ne'
  have hT0 : T = 0 := by rw [hS0, mul_zero, sub_zero] at h1; exact h1
  have hw0 : w none = 0 := by
    rw [hT0] at hT
    exact (mul_eq_zero.1 hT.symm).resolve_left (mul_pos hg1 hτ).ne'
  have h4 : ∀ i : Pt K b, w (some i) = -(π.g1 K b / Lr K b) * F i.1 := fun i => by
    have h := h2 i
    rw [hT0, hS0] at h
    have h' : π.σ₀ * (w (some i) + π.g1 K b / Lr K b * F i.1) = 0 := by linarith
    have := (mul_eq_zero.1 h').resolve_left hσ.ne'
    linarith
  have hF0 : ∀ k, F k = 0 := fun k => by
    have h : F k = ∑ _t : Fin b, -(π.g1 K b / Lr K b) * F k := by
      conv_lhs => rw [hF]
      exact Finset.sum_congr rfl fun t _ => h4 (k, t)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h5 : F k * (1 + b * (π.g1 K b / Lr K b)) = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_right (by positivity)
  funext t
  cases t with
  | none => exact hw0
  | some i => rw [h4, hF0, mul_zero]; rfl

/-- `Mh` as an equivalence. -/
noncomputable def Meh (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) : (Option (Pt K b) → ℝ) ≃ₗ[ℝ] Option (Pt K b) → ℝ :=
  LinearEquiv.ofInjectiveEndo (Mh π) (Mh_inj hπ hK hb)

lemma continuous_Nu : Continuous fun v : Typ K b → ℝ => Nu π v := continuous_pi fun t => by unfold Nu; fun_prop
lemma continuous_Mh : Continuous (Mh π : (Option (Pt K b) → ℝ) → Option (Pt K b) → ℝ) :=
  (LinearMap.toContinuousLinearMap (Mh π (K := K) (b := b))).continuous
lemma measurable_Z0 : Measurable (Z0 π (K := K) (b := b)) := by
  have c : Continuous (Z0 π (K := K) (b := b)) := continuous_pi fun t =>
    ((continuous_apply t).comp (continuous_Mh.comp continuous_snd)).add
      ((continuous_apply t).comp (continuous_Nu.comp continuous_fst))
  exact c.measurable
lemma measurable_postH (p : ℕ) : Measurable (π.post p : (Option (Pt K b) → ℝ) → (Pt K b → ℝ) × ℝ) := by
  unfold IPrm.post; fun_prop

end Inj

/-! ## The law for `ε = 0` -/

section Zero
variable {π : IPrm} {K b : ℕ}

/-- With Gaussian counts the limit is a Gaussian vector with coefficients `uu`. -/
lemma Z0_gauss : ((linG (cntCo (K := K) (b := b))).prod (stdG (Option (Pt K b)))).map (Z0 π) = linG π.uu := by
  have mA := measurable_linG (cntCo (K := K) (b := b))
  have e1 : (linG (cntCo (K := K) (b := b))).prod (stdG (Option (Pt K b)))
      = ((stdG (Typ K b)).prod (stdG (Option (Pt K b)))).map (Prod.map (fun x σ => ∑ τ, cntCo σ τ * x τ) id) := by
    have := Measure.map_prod_map (stdG (Typ K b)) (stdG (Option (Pt K b))) mA measurable_id
    rw [Measure.map_id] at this
    exact this
  have mp := mp_sum (α := Typ K b) (β := Option (Pt K b))
  rw [e1, Measure.map_map measurable_Z0 (mA.prodMap measurable_id), ← mp.map_eq,
    Measure.map_map (measurable_Z0.comp (mA.prodMap measurable_id)) mp.measurable]
  unfold linG
  congr 1
  funext x t
  show Z0 π (fun σ => ∑ τ, cntCo σ τ * x (.inl τ), fun c => x (.inr c)) t = _
  rw [Fintype.sum_sum_type, add_comm]
  unfold Z0
  rw [Mh_apply]
  congr 1
  unfold Nu
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have := sum_hit (K := K) (b := b) (s := sv τ) (fun j => sg_cases _) (π.psi t)
  show _ = (√(Fintype.card (Typ K b) : ℝ))⁻¹ * (π.psi t (sv τ) - Av fun τ : Typ K b => π.psi t (sv τ)) * x (.inl τ)
  rw [← this, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ => by unfold cntCo; ring

/-- At `ε = 0`: replacing the counts by their Gaussian limit costs little in total variation. -/
lemma Z0_near (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) {η : ℝ} (hη : 0 < η) : ∀ᶠ p in atTop,
    TVLe (((sumLaw (colLaw K b) hits p).prod (stdG (Option (Pt K b)))).map (Z0 π)) (linG π.uu) η := by
  let e := Meh hπ hK hb
  have he : ∀ w, e w = Mh π w := fun w => rfl
  let S : (Typ K b → ℝ) → Option (Pt K b) → ℝ := fun v => e.symm (Nu π v)
  have cS : Continuous S :=
    (LinearMap.toContinuousLinearMap (e.symm : (Option (Pt K b) → ℝ) →ₗ[ℝ] (Option (Pt K b) → ℝ))).continuous.comp continuous_Nu
  have me : Measurable (e : (Option (Pt K b) → ℝ) → Option (Pt K b) → ℝ) := continuous_Mh.measurable
  have key : ∀ (μ : Measure (Typ K b → ℝ)) [IsProbabilityMeasure μ],
      (smear 1 (μ.map S)).map e = (μ.prod (stdG (Option (Pt K b)))).map (Z0 π) := fun μ _ => by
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
    rw [h2, map_add, LinearEquiv.apply_symm_apply, he]
    funext t
    exact add_comm _ _
  have lim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (counts_clt (K := K) (b := b)) cS
  filter_upwards [smear_tendsto one_pos lim hη] with p hp
  have := isProb_sumLaw (colLaw K b) measurable_hits p
  have h3 := hp.map me
  rw [← Z0_gauss, ← key, ← key]
  exact h3

end Zero

/-! ## The joint law -/

section Joint
variable {π : IPrm} {K b : ℕ}

/-- **Small `ε`**: given good signs with bounded counts, the numbers for `ε = p^{-1/2}` and for `0` have nearly the same law. -/
theorem Zh_near (hS : SolFacts) (hπ : π.Valid K b) (hK : 3 ≤ K) (hb : 1 ≤ b) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ ζ : Fin p → Pt K b → ℝ, Good ζ → cnt ζ ∈ Metric.closedBall (0 : Typ K b → ℝ) R →
      TVLe ((stdG (Option (Pt K b))).map fun w => Zh π ((eps p, cnt ζ), w))
        ((stdG (Option (Pt K b))).map fun w => Z0 π (cnt ζ, w)) η := by
  have h := perturb_loc_aff (T := fun ε v w => Zh π ((ε, v), w)) (isCompact_closedBall (0 : Typ K b → ℝ) R)
    (Meh hπ (by omega) hb) (ℓ := Nu π)
    (fun v _ => (contDiff_pi.2 fun t => by unfold Nu; fun_prop : ContDiff ℝ 1 (Nu π (K := K) (b := b))).contDiffAt)
    (fun v _ w t => congrFun (Zh_eq_Z0 hπ hK hb v w) t)
    (fun v _ w => contDiffAt_pi.2 fun t => Zh_smooth hπ v w t) hη
  filter_upwards [eps_tendsto.eventually h, eventually_gt_atTop 0] with p h1 h2 ζ hζ hv
  exact h1 (cnt ζ) hv (measurable_Zh hS hπ (by omega) hb h2 hζ).aemeasurable

/-- Rearranging the random draws. -/
lemma jointH_law (hS : SolFacts) (hπ : π.Valid K b) {p : ℕ} (hp : 0 < p) :
    ((gaussianReal 0 (Real.toNNReal (π.τH ^ 2))).prod (drawI K b p)).map
      (fun c => gd c.2.2 (π.outH c.1 c.2.1 c.2.2 : (Pt K b → ℝ) × ℝ))
    = ((Measure.pi fun _ : Fin p => colLaw K b).prod (stdG (Option (Pt K b)))).map
      fun c => gd c.1 (π.outH (π.τH * c.2 none) (fun i => c.2 (some i)) c.1 : (Pt K b → ℝ) × ℝ) := by
  have mp := mp_draw (K := K) (b := b) p π.τH
  have m : Measurable fun c : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) =>
      gd c.2.2 (π.outH c.1 c.2.1 c.2.2 : (Pt K b → ℝ) × ℝ) :=
    (measurable_gd (X := ℝ × (Pt K b → ℝ)) (F := fun x ζ => (π.outH x.1 x.2 ζ : (Pt K b → ℝ) × ℝ)) fun ζ hζ =>
      (continuous_outH hS hπ hp hζ).measurable).comp
        (by fun_prop : Measurable fun c : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => ((c.1, c.2.1), c.2.2))
  have e : (gaussianReal 0 (Real.toNNReal (π.τH ^ 2))).prod (drawI K b p) = drawLaw K b p π.τH := rfl
  rw [e, ← mp.map_eq, Measure.map_map m mp.measurable]
  rfl

end Joint

end Hard

open Hard in
/-- **The hard family for many features.** Joint law of the table of held-out residuals and the target when the location is
`N(0, τ_H²)`: close in total variation to the law of `post` of the Gaussian vector with coefficients `uu`. -/
theorem jointH {K b : ℕ} (h : SolFacts) (hP : PatAll K b) {π : IPrm} (hK : 3 ≤ K) (hb : 1 ≤ b) (hπ : π.Valid K b) :
    JointH π K b := by
  intro η hη
  obtain ⟨R, hR⟩ := good_counts hP (η := η / 3) (by linarith)
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 (((hR.and (Zh_near h hπ hK hb R (η := η / 3) (by linarith))).and
    (Z0_near hπ (by omega) hb (η := η / 3) (by linarith))).and (eventually_gt_atTop 0))
  refine ⟨p₀, fun p hp => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp₀ p hp
  have mP := measurable_postH (π := π) (K := K) (b := b) p
  have mc := measurable_cnt (K := K) (b := b) p
  have m0 : Measurable fun q : (Fin p → Pt K b → ℝ) × (Option (Pt K b) → ℝ) => Z0 π (cnt q.1, q.2) :=
    measurable_Z0.comp (mc.prodMap measurable_id)
  have t1 := tvLe_mix (Measure.pi fun _ : Fin p => colLaw K b) (stdG (Option (Pt K b))) (measurable_gdOut h hπ h4)
    (mP.comp m0) (measurableSet_good_counts R) (by linarith : (0 : ℝ) ≤ η / 3) h1 fun ζ hζ => by
      have mz : Measurable fun w : Option (Pt K b) → ℝ => Z0 π (cnt ζ, w) := measurable_Z0.comp
        (by fun_prop : Measurable fun w : Option (Pt K b) → ℝ => ((cnt ζ, w) : (Typ K b → ℝ) × (Option (Pt K b) → ℝ)))
      have h5 := (h2 ζ hζ.1 hζ.2).map mP
      rw [Measure.map_map mP (measurable_Zh h hπ (by omega) hb h4 hζ.1), Measure.map_map mP mz] at h5
      have e1 : (fun w : Option (Pt K b) → ℝ => gd ζ (π.outH (π.τH * w none) (fun i => w (some i)) ζ : (Pt K b → ℝ) × ℝ))
          = π.post p ∘ fun w => Zh π ((eps p, cnt ζ), w) := by
        funext w
        rw [gd_of hζ.1, outH_eq h hπ (by omega) hb h4 hζ.1]; rfl
      show TVLe ((stdG (Option (Pt K b))).map fun w => gd ζ _) _ _
      rw [e1]; exact h5
  have e2 : ((Measure.pi fun _ : Fin p => colLaw K b).prod (stdG (Option (Pt K b)))).map
      ((π.post p) ∘ fun q : (Fin p → Pt K b → ℝ) × (Option (Pt K b) → ℝ) => Z0 π (cnt q.1, q.2))
      = (((sumLaw (colLaw K b) hits p).prod (stdG (Option (Pt K b)))).map (Z0 π)).map (π.post p) := by
    have a : (sumLaw (colLaw K b) hits p).prod (stdG (Option (Pt K b)))
        = ((Measure.pi fun _ : Fin p => colLaw K b).prod (stdG (Option (Pt K b)))).map (Prod.map cnt id) := by
      have := Measure.map_prod_map (Measure.pi fun _ : Fin p => colLaw K b) (stdG (Option (Pt K b))) mc measurable_id
      rw [Measure.map_id] at this
      exact this
    rw [a, Measure.map_map measurable_Z0 (mc.prodMap measurable_id), Measure.map_map mP (measurable_Z0.comp (mc.prodMap measurable_id))]
    rfl
  rw [e2] at t1
  rw [jointH_law h hπ h4]
  exact (t1.trans (h3.map mP)).mono (by linarith)

end OpenInterp
