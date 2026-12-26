import OpenInterp.HardLimit
/-! # The hard family for many features: centred losses at a fixed location

`pivH`: uniformly over the locations `|ϑ| ≤ Λ`, the vector of held-out losses minus target, in its own units, is close in total
variation to the Gaussian vector with coefficients `uu (some i) - uu none`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice
namespace Hard

section Piv
variable {π : IPrm} {K b : ℕ}

/-- The normal numbers for a fixed location: the first one is `ϑ / τ_H`. -/
noncomputable def wloc (π : IPrm) (ϑ : ℝ) (g : Pt K b → ℝ) (o : Option (Pt K b)) : ℝ := o.elim (ϑ / π.τH) g

/-- `Y_i - X - (ε / (2 λ₀)) Y_i²`: the centred loss of the point `i` in its own units. -/
noncomputable def Qh (π : IPrm) (q : VH K b) (i : Pt K b) : ℝ :=
  Zh π q (some i) - Zh π q none - q.1.1 / (2 * π.lam0 K b) * Zh π q (some i) ^ 2

/-- **Centred losses, exactly.** -/
theorem piv_eq (hS : SolFacts) (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) {p : ℕ} (hp : 0 < p) {ζ : Fin p → Pt K b → ℝ}
    (hζ : Good ζ) (ϑ : ℝ) (g : Pt K b → ℝ) :
    (π.piv p (π.outH ϑ g ζ) : Pt K b → ℝ) = Qh π ((eps p, cnt ζ), wloc π ϑ g) := by
  have he : eps p ≠ 0 := (eps_pos hp).ne'
  have hl : π.lam0 K b ≠ 0 := (lam_pos hπ).ne'
  have h1 : π.τH * wloc π ϑ g none = ϑ := mul_div_cancel₀ _ hπ.τH_pos.ne'
  have e := outH_eq hS hπ hK hb hp hζ (wloc π ϑ g)
  rw [h1] at e
  have e' : π.outH ϑ g ζ = π.post p (Zh π ((eps p, cnt ζ), wloc π ϑ g)) := e
  funext i
  rw [e']
  unfold IPrm.piv IPrm.post Qh
  field_simp
  ring

/-- Coefficients of the normal numbers at `ε = 0`. -/
noncomputable def Mz (π : IPrm) (K b : ℕ) : (Pt K b → ℝ) →ₗ[ℝ] Pt K b → ℝ :=
  (Matrix.of fun i a : Pt K b => π.mco (some i) (some a) - π.mco none (some a)).mulVecLin

lemma Mz_apply (g : Pt K b → ℝ) (i : Pt K b) :
    Mz π K b g i = ∑ a, π.mco (some i) (some a) * g a - ∑ a, π.mco (none : Option (Pt K b)) (some a) * g a := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => sub_mul _ _ _

/-- The part of the counts. -/
noncomputable def Nd (π : IPrm) (v : Typ K b → ℝ) (i : Pt K b) : ℝ := Nu π v (some i) - Nu π v none

/-- The centred losses at `ε = 0`. -/
noncomputable def Q0 (π : IPrm) (q : (Typ K b → ℝ) × (Pt K b → ℝ)) (i : Pt K b) : ℝ := Mz π K b q.2 i + Nd π q.1 i

/-- Residuals minus target. -/
def dff (y : Option (Pt K b) → ℝ) (i : Pt K b) : ℝ := y (some i) - y none

lemma measurable_dff : Measurable (dff (K := K) (b := b)) := by unfold dff; fun_prop

/-- At `ε = 0` the location drops out. -/
lemma dff_Z0 (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) : dff (Z0 π (v, w)) = Q0 π (v, fun i => w (some i)) := by
  funext i
  show Mh π w (some i) + Nu π v (some i) - (Mh π w none + Nu π v none) = Mz π K b (fun i => w (some i)) i + Nd π v i
  rw [Mh_apply, Mh_apply, Fintype.sum_option, Fintype.sum_option, Mz_apply]
  have e : π.mco (some i) none = π.mco (none : Option (Pt K b)) none := rfl
  rw [e]; unfold Nd; ring

lemma Qh_zero (hπ : π.Valid K b) (hK : 3 ≤ K) (hb : 1 ≤ b) (v : Typ K b → ℝ) (ϑ : ℝ) (g : Pt K b → ℝ) (i : Pt K b) :
    Qh π ((0, v), wloc π ϑ g) i = Mz π K b g i + Nd π v i := by
  have h := congrFun (dff_Z0 (π := π) v (wloc π ϑ g)) i
  unfold Qh
  rw [zero_div, zero_mul, sub_zero, Zh_eq_Z0 hπ hK hb]
  exact h

lemma Mz_inj (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) : Function.Injective (Mz π K b) := by
  have hc : 0 < (1 - π.g1 K b) * π.τH := mul_pos (by linarith [g1_lt hπ hK hb]) hπ.τH_pos
  refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
  obtain ⟨c, hc'⟩ : ∃ c, c = ∑ a, π.mco (none : Option (Pt K b)) (some a) * g a := ⟨_, rfl⟩
  let w : Option (Pt K b) → ℝ := fun o => o.elim (-c / ((1 - π.g1 K b) * π.τH)) g
  have h1 : (1 - π.g1 K b) * π.τH * (-c / ((1 - π.g1 K b) * π.τH)) = -c := mul_div_cancel₀ _ hc.ne'
  have hw : Mh π (K := K) (b := b) w = 0 := by
    funext t
    rw [Mh_apply, Fintype.sum_option]
    cases t with
    | none =>
      show (1 - π.g1 K b) * π.τH * (-c / ((1 - π.g1 K b) * π.τH)) + ∑ a, π.mco (none : Option (Pt K b)) (some a) * g a = 0
      rw [h1, ← hc']; ring
    | some i =>
      show (1 - π.g1 K b) * π.τH * (-c / ((1 - π.g1 K b) * π.τH)) + ∑ a, π.mco (some i) (some a) * g a = 0
      have := congrFun hg i
      rw [Mz_apply, ← hc'] at this
      have h2 : ∑ a, π.mco (some i) (some a) * g a - c = 0 := this
      rw [h1]; linarith
  have := (injective_iff_map_eq_zero _).1 (Mh_inj hπ hK hb) w hw
  funext a
  exact congrFun this (some a)

/-- All variables: `((ε, (counts, ϑ)), normal numbers)`. -/
abbrev VP (K b : ℕ) := (ℝ × ((Typ K b → ℝ) × ℝ)) × (Pt K b → ℝ)

lemma smooth_wloc (o : Option (Pt K b)) : ContDiff ℝ 1 fun q : VP K b => wloc π q.1.2.2 q.2 o := by
  cases o with
  | none => exact (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).div_const _
  | some a => exact contDiff_pi.1 contDiff_snd a

lemma Qh_smooth (hπ : π.Valid K b) (v : Typ K b → ℝ) (ϑ : ℝ) (g : Pt K b → ℝ) (i : Pt K b) :
    ContDiffAt ℝ 1 (fun q : VP K b => Qh π ((q.1.1, q.1.2.1), wloc π q.1.2.2 q.2) i) (((0 : ℝ), (v, ϑ)), g) := by
  have hm : ContDiff ℝ 1 fun q : VP K b => (((q.1.1, q.1.2.1), wloc π q.1.2.2 q.2) : VH K b) :=
    ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).prodMk
      (contDiff_pi.2 fun o => smooth_wloc o)
  have f : ∀ t, ContDiffAt ℝ 1 (fun q : VP K b => Zh π ((q.1.1, q.1.2.1), wloc π q.1.2.2 q.2) t) (((0 : ℝ), (v, ϑ)), g) := fun t =>
    ContDiffAt.comp (g := fun q : VH K b => Zh π q t) (f := fun q : VP K b => (((q.1.1, q.1.2.1), wloc π q.1.2.2 q.2) : VH K b))
      (((0 : ℝ), (v, ϑ)), g) (Zh_smooth hπ v (wloc π ϑ g) t) hm.contDiffAt
  have e : ContDiffAt ℝ 1 (fun q : VP K b => q.1.1 / (2 * π.lam0 K b)) (((0 : ℝ), (v, ϑ)), g) :=
    ((contDiff_fst.comp contDiff_fst).div_const _).contDiffAt
  exact ((f (some i)).sub (f none)).sub (e.mul ((f (some i)).pow 2))

lemma measurable_wloc (ϑ : ℝ) : Measurable (wloc π ϑ : (Pt K b → ℝ) → Option (Pt K b) → ℝ) :=
  Measurable.of_eval fun o => by
    cases o with
    | none => exact measurable_const
    | some a => exact measurable_pi_apply a

lemma measurable_Qh (hS : SolFacts) (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) {p : ℕ} (hp : 0 < p) {ζ : Fin p → Pt K b → ℝ}
    (hζ : Good ζ) (ϑ : ℝ) : Measurable fun g : Pt K b → ℝ => Qh π ((eps p, cnt ζ), wloc π ϑ g) := by
  have m := (measurable_Zh hS hπ hK hb hp hζ).comp (measurable_wloc (π := π) ϑ)
  have mt : ∀ t, Measurable fun g : Pt K b → ℝ => Zh π ((eps p, cnt ζ), wloc π ϑ g) t := fun t => (measurable_pi_apply t).comp m
  exact Measurable.of_eval fun i => ((mt (some i)).sub (mt none)).sub (((mt (some i)).pow_const 2).const_mul _)

/-- **Small `ε`**, uniformly over bounded counts and bounded locations. -/
theorem Qh_near (hS : SolFacts) (hπ : π.Valid K b) (hK : 3 ≤ K) (hb : 1 ≤ b) (R Λ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ ζ : Fin p → Pt K b → ℝ, Good ζ → cnt ζ ∈ Metric.closedBall (0 : Typ K b → ℝ) R → ∀ ϑ : ℝ, |ϑ| ≤ Λ →
      TVLe ((stdG (Pt K b)).map fun g => Qh π ((eps p, cnt ζ), wloc π ϑ g))
        ((stdG (Pt K b)).map fun g => Q0 π (cnt ζ, g)) η := by
  have cB : IsCompact (Metric.closedBall (0 : Typ K b → ℝ) R ×ˢ Set.Icc (-Λ) Λ) := (isCompact_closedBall _ _).prod isCompact_Icc
  have h := perturb_loc_aff (V := (Typ K b → ℝ) × ℝ) (T := fun ε q g => Qh π ((ε, q.1), wloc π q.2 g)) cB
    (LinearEquiv.ofInjectiveEndo (Mz π K b) (Mz_inj hπ (by omega) hb)) (ℓ := fun q => Nd π q.1)
    (fun q _ => (contDiff_pi.2 fun i => by unfold Nd Nu; fun_prop :
      ContDiff ℝ 1 fun q : (Typ K b → ℝ) × ℝ => Nd π q.1).contDiffAt)
    (fun q _ g i => Qh_zero hπ hK hb q.1 q.2 g i)
    (fun q _ g => contDiffAt_pi.2 fun i => Qh_smooth hπ q.1 q.2 g i) hη
  filter_upwards [eps_tendsto.eventually h, eventually_gt_atTop 0] with p h1 h2 ζ hζ hv ϑ hϑ
  exact h1 (cnt ζ, ϑ) ⟨hv, abs_le.1 hϑ⟩ (measurable_Qh hS hπ (by omega) hb h2 hζ ϑ).aemeasurable

/-! ### The law for `ε = 0` -/

lemma measurable_Q0 : Measurable (Q0 π (K := K) (b := b)) := by
  have cM : Continuous (Mz π K b : (Pt K b → ℝ) → Pt K b → ℝ) := (LinearMap.toContinuousLinearMap (Mz π K b)).continuous
  have cN : Continuous fun v : Typ K b → ℝ => Nd π v := continuous_pi fun i =>
    ((continuous_apply (some i)).comp continuous_Nu).sub ((continuous_apply none).comp continuous_Nu)
  have c : Continuous (Q0 π (K := K) (b := b)) := continuous_pi fun i =>
    ((continuous_apply i).comp (cM.comp continuous_snd)).add ((continuous_apply i).comp (cN.comp continuous_fst))
  exact c.measurable

/-- The numbers of the points are standard normal. -/
lemma mp_some : MeasurePreserving (fun w : Option (Pt K b) → ℝ => fun i => w (some i)) (stdG (Option (Pt K b))) (stdG (Pt K b)) :=
  (measurePreserving_snd (μ := gaussianReal 0 1) (ν := stdG (Pt K b))).comp mp_opt

/-- At `ε = 0` the law of the centred losses is close to its Gaussian limit. -/
lemma Q0_near (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) {η : ℝ} (hη : 0 < η) : ∀ᶠ p in atTop,
    TVLe (((sumLaw (colLaw K b) hits p).prod (stdG (Pt K b))).map (Q0 π))
      (linG fun (i : Pt K b) c => π.uu (some i) c - π.uu none c) η := by
  filter_upwards [Z0_near hπ hK hb hη] with p hp
  have pS := isProb_sumLaw (colLaw K b) measurable_hits p
  have h1 := hp.map measurable_dff
  have e1 : (linG (π.uu (K := K) (b := b))).map dff = linG fun (i : Pt K b) c => π.uu (some i) c - π.uu none c := by
    unfold linG
    rw [Measure.map_map measurable_dff (measurable_linG _)]
    congr 1; funext x i
    show ∑ c, π.uu (some i) c * x c - ∑ c, π.uu none c * x c = _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => (sub_mul _ _ _).symm
  have mp := (MeasurePreserving.id (sumLaw (colLaw K b) hits p)).prod (mp_some (K := K) (b := b))
  have e2 : (((sumLaw (colLaw K b) hits p).prod (stdG (Option (Pt K b)))).map (Z0 π)).map dff
      = ((sumLaw (colLaw K b) hits p).prod (stdG (Pt K b))).map (Q0 π) := by
    rw [Measure.map_map measurable_dff measurable_Z0, ← mp.map_eq, Measure.map_map measurable_Q0 mp.measurable]
    congr 1; funext q
    exact dff_Z0 q.1 q.2
  rwa [e1, e2] at h1

/-- For a good sign matrix the centred losses are a measurable function of the normal numbers. -/
lemma measurable_gdPiv (hS : SolFacts) (hπ : π.Valid K b) {p : ℕ} (hp : 0 < p) (ϑ : ℝ) :
    Measurable fun c : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => gd c.2 (π.piv p (π.outH ϑ c.1 c.2) : Pt K b → ℝ) :=
  measurable_gd (F := fun g ζ => (π.piv p (π.outH ϑ g ζ) : Pt K b → ℝ)) fun ζ hζ => by
    have c := (continuous_outH hS hπ hp hζ).comp (by fun_prop : Continuous fun g : Pt K b → ℝ => (ϑ, g))
    unfold IPrm.piv
    exact (continuous_pi fun i => ((((continuous_apply i).comp (continuous_fst.comp c)).pow 2).sub
      (continuous_snd.comp c)).div_const _).measurable

end Piv

end Hard

open Hard in
/-- **The hard family for many features, at a fixed location**: uniformly over `|ϑ| ≤ Λ`, held-out losses minus target in their
own units are close in total variation to the Gaussian vector with coefficients `uu (some i) - uu none`. -/
theorem pivH {K b : ℕ} (h : SolFacts) (hP : PatAll K b) {π : IPrm} (hK : 3 ≤ K) (hb : 1 ≤ b) (hπ : π.Valid K b) :
    PivH π K b := by
  intro Λ η hη
  obtain ⟨R, hR⟩ := good_counts hP (η := η / 3) (by linarith)
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 (((hR.and (Qh_near h hπ hK hb R Λ (η := η / 3) (by linarith))).and
    (Q0_near hπ (by omega) hb (η := η / 3) (by linarith))).and (eventually_gt_atTop 0))
  refine ⟨p₀, fun p hp ϑ hϑ => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp₀ p hp
  have mc := measurable_cnt (K := K) (b := b) p
  have mF := measurable_gdPiv (K := K) (b := b) h hπ h4 ϑ
  have t1 := tvLe_mix (Measure.pi fun _ : Fin p => colLaw K b) (stdG (Pt K b)) (mF.comp measurable_swap)
    ((measurable_Q0 (π := π)).comp (mc.prodMap measurable_id)) (measurableSet_good_counts R) (by linarith : (0 : ℝ) ≤ η / 3) h1
    fun ζ hζ => by
      have h5 := h2 ζ hζ.1 hζ.2 ϑ hϑ
      have e1 : (fun g : Pt K b → ℝ => gd ζ (π.piv p (π.outH ϑ g ζ) : Pt K b → ℝ))
          = fun g => Qh π ((eps p, cnt ζ), wloc π ϑ g) := by
        funext g
        rw [gd_of hζ.1, piv_eq h hπ (by omega) hb h4 hζ.1]
      show TVLe ((stdG (Pt K b)).map fun g => gd ζ (π.piv p (π.outH ϑ g ζ) : Pt K b → ℝ))
        ((stdG (Pt K b)).map fun g => Q0 π (cnt ζ, g)) (η / 3)
      rw [e1]; exact h5
  have e2 : ((Measure.pi fun _ : Fin p => colLaw K b).prod (stdG (Pt K b))).map (Q0 π ∘ Prod.map cnt id)
      = ((sumLaw (colLaw K b) hits p).prod (stdG (Pt K b))).map (Q0 π) := by
    have a : (sumLaw (colLaw K b) hits p).prod (stdG (Pt K b))
        = ((Measure.pi fun _ : Fin p => colLaw K b).prod (stdG (Pt K b))).map (Prod.map cnt id) := by
      have := Measure.map_prod_map (Measure.pi fun _ : Fin p => colLaw K b) (stdG (Pt K b)) mc measurable_id
      rw [Measure.map_id] at this
      exact this
    rw [a, Measure.map_map measurable_Q0 (mc.prodMap measurable_id)]
  have e3 : ((Measure.pi fun _ : Fin p => colLaw K b).prod (stdG (Pt K b))).map
      ((fun c : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => gd c.2 (π.piv p (π.outH ϑ c.1 c.2) : Pt K b → ℝ)) ∘ Prod.swap)
      = (drawI K b p).map fun c => gd c.2 (π.piv p (π.outH ϑ c.1 c.2) : Pt K b → ℝ) := by
    rw [← Measure.map_map mF measurable_swap, Measure.prod_swap]; rfl
  rw [e2, e3] at t1
  exact (t1.trans h3).mono (by linarith)

end OpenInterp
