import PolyPrice.Resample
import PolyPrice.TrainStat
/-! # The hard side: covering `R̄` is almost covering the unsquashed target -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology

namespace PolyPrice.Train
open NetPrice CVNet

section
variable {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {H : ℝ} {Y : Z → ℝ}

/-- `t ↦ E f_H(Y + t)`. -/
noncomputable def sqE (P : Measure Z) (H : ℝ) (Y : Z → ℝ) (t : ℝ) : ℝ := ∫ ζ, sq H (Y ζ + t) ∂P

/-- Its derivative `E [1 - tanh²((Y + t)/H)]`. -/
noncomputable def sqD (P : Measure Z) (H : ℝ) (Y : Z → ℝ) (t : ℝ) : ℝ := ∫ ζ, (1 - (sq H (Y ζ + t) / H) ^ 2) ∂P

lemma sq_div_eq (hH : 0 < H) (x : ℝ) : sq H x / H = Real.tanh (x / H) := by
  unfold sq; rw [mul_div_cancel_left₀ _ hH.ne']

lemma dsq_pos (hH : 0 < H) (x : ℝ) : 0 < 1 - (sq H x / H) ^ 2 := by
  rw [sq_div_eq hH]
  have h2 : Real.tanh (x / H) ^ 2 < 1 := by
    rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _) two_ne_zero
  linarith

lemma dsq_le (x : ℝ) : 1 - (sq H x / H) ^ 2 ≤ 1 := by linarith [sq_nonneg (sq H x / H)]

lemma one_sub_dsq_le (hH : 0 < H) (x : ℝ) : 1 - (1 - (sq H x / H) ^ 2) ≤ x ^ 2 / H ^ 2 := by
  rw [sq_div_eq hH, sub_sub_cancel, ← div_pow, ← sq_abs (Real.tanh _), ← sq_abs (x / H)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_le _) 2

lemma measurable_dsq (mY : Measurable Y) (t : ℝ) : Measurable fun ζ => 1 - (sq H (Y ζ + t) / H) ^ 2 :=
  measurable_const.sub ((((measurable_sq H).comp (mY.add_const t)).div_const H).pow_const 2)

lemma integrable_dsq (hH : 0 < H) (mY : Measurable Y) (t : ℝ) : Integrable (fun ζ => 1 - (sq H (Y ζ + t) / H) ^ 2) P :=
  Integrable.of_bound (measurable_dsq mY t).aestronglyMeasurable 1 (ae_of_all _ fun ζ => by
    rw [Real.norm_of_nonneg (dsq_pos hH _).le]; exact dsq_le _)

lemma hasDerivAt_sqE (hH : 0 < H) (mY : Measurable Y) (t : ℝ) : HasDerivAt (sqE P H Y) (sqD P H Y t) t := by
  have mF : ∀ t : ℝ, AEStronglyMeasurable (fun ζ => sq H (Y ζ + t)) P := fun t =>
    ((measurable_sq H).comp (mY.add_const t)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (F := fun t ζ => sq H (Y ζ + t))
    (F' := fun t ζ => 1 - (sq H (Y ζ + t) / H) ^ 2) (x₀ := t) (s := Set.univ) (bound := fun _ => (1 : ℝ))
    Filter.univ_mem (Filter.Eventually.of_forall mF)
    (Integrable.of_bound (mF t) H (ae_of_all _ fun ζ => abs_sq_le hH _))
    (measurable_dsq mY t).aestronglyMeasurable
    (ae_of_all _ fun ζ t _ => by rw [Real.norm_of_nonneg (dsq_pos hH _).le]; exact dsq_le _)
    (integrable_const _)
    (ae_of_all _ fun ζ t _ => (hasDerivAt_sq hH (Y ζ + t)).comp_const_add (Y ζ) t)).2

lemma sqD_pos (hH : 0 < H) (mY : Measurable Y) (t : ℝ) : 0 < sqD P H Y t := by
  unfold sqD
  rw [integral_pos_iff_support_of_nonneg (fun ζ => (dsq_pos hH _).le) (integrable_dsq hH mY t)]
  have : Function.support (fun ζ => 1 - (sq H (Y ζ + t) / H) ^ 2) = Set.univ :=
    Set.eq_univ_of_forall fun ζ => (dsq_pos hH _).ne'
  rw [this, measure_univ]; exact one_pos

lemma sqD_le (hH : 0 < H) (mY : Measurable Y) (t : ℝ) : sqD P H Y t ≤ 1 := by
  have h := integral_mono (integrable_dsq (P := P) hH mY t) (integrable_const (1 : ℝ)) fun ζ => dsq_le _
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

lemma strictMono_sqE (hH : 0 < H) (mY : Measurable Y) : StrictMono (sqE P H Y) :=
  strictMono_of_deriv_pos fun t => by rw [(hasDerivAt_sqE hH mY t).deriv]; exact sqD_pos hH mY t

lemma one_sub_sqD_le (hH : 0 < H) (oY : Mo P Y) (mY : Measurable Y) (t : ℝ) :
    1 - sqD P H Y t ≤ 2 * (∫ ζ, Y ζ ^ 2 ∂P + t ^ 2) / H ^ 2 := by
  have e : 1 - sqD P H Y t = ∫ ζ, (1 - (1 - (sq H (Y ζ + t) / H) ^ 2)) ∂P := by
    rw [integral_sub (integrable_const _) (integrable_dsq hH mY t)]
    simp [sqD]
  have i2 : Integrable (fun ζ => 2 * (Y ζ ^ 2 + t ^ 2) / H ^ 2) P :=
    ((((oY.pow 2).int).add (integrable_const _)).const_mul 2).div_const _
  rw [e]
  refine (integral_mono ((integrable_const _).sub (integrable_dsq hH mY t)) i2 fun ζ => ?_).trans (le_of_eq ?_)
  · refine (one_sub_dsq_le hH _).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    nlinarith [sq_nonneg (Y ζ - t)]
  · rw [integral_div, integral_const_mul, integral_add (oY.pow 2).int (integrable_const _)]
    simp

end

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {P : Measure Z} [IsProbabilityMeasure P]
  {Y : Fin K → (Pt K b → Z) → Z → ℝ} {t : Fin K → (Pt K b → Z) → ℝ} {C₄ ℓ D₀ H : ℝ}

/-- Slope of `R̄` along the translation direction (divided by `λ`), averaged over the folds. -/
noncomputable def slp (P : Measure Z) (H : ℝ) (Y : Fin K → (Pt K b → Z) → Z → ℝ) (t : Fin K → (Pt K b → Z) → ℝ)
    (x : Pt K b → Z) : ℝ := (∑ k, sqD P H (Y k x) (t k x)) / K

lemma measurable_slp (mY : ∀ k, Measurable fun q : (Pt K b → Z) × Z => Y k q.1 q.2) (mt : ∀ k, Measurable (t k)) :
    Measurable (slp P H Y t) := by
  refine (Finset.measurable_fun_sum _ fun k _ => ?_).div_const _
  have m : Measurable fun q : (Pt K b → Z) × Z => 1 - (sq H (Y k q.1 q.2 + t k q.1) / H) ^ 2 :=
    measurable_const.sub ((((measurable_sq H).comp ((mY k).add ((mt k).comp measurable_fst))).div_const H).pow_const 2)
  exact m.stronglyMeasurable.integral_prod_right'.measurable

lemma slp_mem (hK : 2 ≤ K) (hH : 0 < H) (mY : ∀ k x, Measurable (Y k x)) (x : Pt K b → Z) :
    0 ≤ slp P H Y t x ∧ slp P H Y t x ≤ 1 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  refine ⟨div_nonneg (Finset.sum_nonneg fun k _ => (sqD_pos hH (mY k x) _).le) hK0.le, ?_⟩
  unfold slp
  rw [div_le_one hK0]
  refine (Finset.sum_le_sum fun k _ => sqD_le hH (mY k x) _).trans (le_of_eq ?_)
  simp

theorem Mdl.slp_near (h : Mdl P Y t C₄ ℓ D₀) (hH : 1 ≤ H) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    ∫⁻ x, ENNReal.ofReal (1 - slp P H Y t x) ∂sampleLaw K b P ≤ ENNReal.ofReal (2 * (D₀ + ℓ) / H) := by
  have hH0 : 0 < H := by linarith
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hn := nr_pos hK hb
  have hn1 : 1 ≤ (K : ℝ) * b := by
    have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  let G : (Pt K b → Z) → ℝ := fun x => (∑ k, 2 * (∫ ζ, Y k x ζ ^ 2 ∂P + t k x ^ 2) / H ^ 2) / K
  have hpt : ∀ x, 1 - slp P H Y t x ≤ G x := by
    intro x
    have e : 1 - slp P H Y t x = (∑ k, (1 - sqD P H (Y k x) (t k x))) / K := by
      unfold slp
      rw [Finset.sum_sub_distrib, sub_div]
      simp [hK0.ne']
    rw [e]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => one_sub_sqD_le hH0 (h.oYx k x) (h.mYx k x) _) hK0.le
  have G0 : ∀ x, 0 ≤ G x := fun x => div_nonneg (Finset.sum_nonneg fun k _ => by
    have : 0 ≤ ∫ ζ, Y k x ζ ^ 2 ∂P := integral_nonneg fun ζ => sq_nonneg _
    positivity) hK0.le
  have iY : ∀ k, Integrable (fun x => ∫ ζ, Y k x ζ ^ 2 ∂P) (sampleLaw K b P) := fun k =>
    ((h.oY k).pow 2).int.integral_prod_left
  have it : ∀ k, Integrable (fun x => t k x ^ 2) (sampleLaw K b P) := fun k => ((h.ot k).pow 2).int
  have ik : ∀ k, Integrable (fun x => 2 * (∫ ζ, Y k x ζ ^ 2 ∂P + t k x ^ 2) / H ^ 2) (sampleLaw K b P) := fun k =>
    (((iY k).add (it k)).const_mul 2).div_const _
  have iG : Integrable G (sampleLaw K b P) := (integrable_finsetSum _ fun k _ => ik k).div_const _
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal iG (ae_of_all _ G0)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [G]
  rw [integral_div, integral_finsetSum _ fun k _ => ik k, div_le_iff₀ hK0]
  have hk : ∀ k, ∫ x, 2 * (∫ ζ, Y k x ζ ^ 2 ∂P + t k x ^ 2) / H ^ 2 ∂sampleLaw K b P ≤ 2 * (D₀ + ℓ) / H := by
    intro k
    rw [integral_div, integral_const_mul, integral_add (iY k) (it k), ← integral_prod _ ((h.oY k).pow 2).int, h.Y2 k]
    have h0 : 0 ≤ ∫ x, t k x ^ 2 ∂sampleLaw K b P := integral_nonneg fun x => sq_nonneg _
    have h1 : ∫ x, t k x ^ 2 ∂sampleLaw K b P ≤ ℓ := (le_mul_of_one_le_left h0 hn1).trans (h.t2 k)
    have h2 : 0 ≤ D₀ := (h.Y2 k) ▸ integral_nonneg fun q => sq_nonneg _
    refine (div_le_div_of_nonneg_left (by positivity) hH0 (by nlinarith : H ≤ H ^ 2)).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) hH0.le
  refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end

section
variable {K b m r d : ℕ}

/-- Translates `(ξ, ζ)` by `s` along `(a·1, c·1)`. -/
def shf (a c s : ℝ) (f : Fl K b m r d) : Fl K b m r d :=
  (f.1, (f.2.1, ((fun p => f.2.2.1 p + s * a), fun p => f.2.2.2 p + s * c)))

lemma wk_shf (a c s : ℝ) (f : Fl K b m r d) (k : Fin K) : wk (shf a c s f) k = wk f k := rfl
lemma vk_shf (a c s : ℝ) (f : Fl K b m r d) (k : Fin K) : vk (shf a c s f) k = vk f k := rfl

lemma rh_shf {kap a c : ℝ} (h : kap * a + √(1 - kap ^ 2) * c = 1) (s : ℝ) (f : Fl K b m r d) :
    rh kap (shf a c s f) = fun p => rh kap f p + s := by
  funext p
  show kap * (f.2.2.1 p + s * a) + √(1 - kap ^ 2) * (f.2.2.2 p + s * c) = kap * f.2.2.1 p + √(1 - kap ^ 2) * f.2.2.2 p + s
  linear_combination s * h

lemma tk_add_const (hK : 2 ≤ K) (hb : 1 ≤ b) (k : Fin K) (e : Pt K b → ℝ) (s : ℝ) : tk k (fun p => e p + s) = tk k e + s := by
  have hL := Lr_pos hK hb
  unfold tk
  rw [Finset.sum_add_distrib, mul_add]
  have : ∑ _a ∈ univ.filter (fun a : Pt K b => a.1 ≠ k), s = Lr K b * s := by
    rw [← card_off hK k, Finset.sum_mul]; simp
  rw [this, inv_mul_cancel_left₀ hL.ne']

lemma mn_add_const (hK : 2 ≤ K) (hb : 1 ≤ b) (e : Pt K b → ℝ) (s : ℝ) : mn (fun p => e p + s) = mn e + s := by
  have hK0 : (K : ℝ) ≠ 0 := by have : 0 < K := by omega
                               exact_mod_cast this.ne'
  rw [← mean_tk hK hb, ← mean_tk hK hb]
  simp only [tk_add_const hK hb, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma tab_shf (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : Bool) {tau lam kap a c : ℝ} (h : kap * a + √(1 - kap ^ 2) * c = 1)
    (ha : tau * a = -lam) (s : ℝ) (f : Fl K b m r d) : tab hd tau lam kap (shf a c s f) = tab hd tau lam kap f := by
  funext p
  have e1 : tab hd tau lam kap (shf a c s f) p = (√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, (f.2.1 h p * ∏ s, yy f h s p.1 p
      + ∑ s, dot (vv f h s p.1) (bev hd f (h, s) p)) + tau * (f.2.2.1 p + s * a) + lam * tk p.1 (rh kap (shf a c s f)) := rfl
  rw [e1, rh_shf h, tk_add_const hK hb]
  unfold tab
  linear_combination s * ha

lemma tgt_shf (hK : 2 ≤ K) (hb : 1 ≤ b) {lam kap a c : ℝ} (h : kap * a + √(1 - kap ^ 2) * c = 1) (s : ℝ)
    (f : Fl K b m r d) : tgt lam kap (shf a c s f) = tgt lam kap f + lam * s := by
  unfold tgt; rw [rh_shf h, mn_add_const hK hb]; ring

/-- A direction in the noise space. -/
noncomputable def dirU (a c g : ℝ) : Pt K b ⊕ Pt K b → ℝ := Sum.elim (fun _ => g * a) fun _ => g * c

lemma dirU_unit {a c g : ℝ} (hg : g ^ 2 * (((K : ℝ) * b) * (a ^ 2 + c ^ 2)) = 1) :
    dot (dirU (K := K) (b := b) a c g) (dirU a c g) = 1 := by
  rw [← hg]
  unfold dot dirU
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Resamples once along that direction. -/
noncomputable def rsF (a c g : ℝ) (w : Fl K b m r d × ℝ) : Fl K b m r d :=
  shf a c ((w.2 - dot (dirU a c g) (Sum.elim w.1.2.2.1 w.1.2.2.2)) * g) w.1

theorem mp_rsF {a c g : ℝ} (hu : dot (dirU (K := K) (b := b) a c g) (dirU a c g) = 1) :
    MeasurePreserving (rsF a c g : Fl K b m r d × ℝ → _) ((flM K b m r d).prod (gaussianReal 0 1)) (flM K b m r d) := by
  have hj : MeasurePreserving (fun q : (Pt K b → ℝ) × (Pt K b → ℝ) => (Sum.elim q.1 q.2 : Pt K b ⊕ Pt K b → ℝ))
      ((gs (Pt K b)).prod (gs (Pt K b))) (gs (Pt K b ⊕ Pt K b)) := ⟨measurable_join, gs_join⟩
  have hs : MeasurePreserving (fun x : Pt K b ⊕ Pt K b → ℝ => ((fun i => x (Sum.inl i)), fun j => x (Sum.inr j)))
      (gs (Pt K b ⊕ Pt K b)) ((gs (Pt K b)).prod (gs (Pt K b))) := ⟨by fun_prop, gs_sum⟩
  have h1 := hs.comp ((mp_rsp hu).comp (hj.prod (MeasurePreserving.id (gaussianReal 0 1))))
  have h2 := ((MeasurePreserving.id (Measure.pi fun _ : Fin m => gs (Pt K b))).prod h1).comp
    (measurePreserving_prodAssoc (Measure.pi fun _ : Fin m => gs (Pt K b)) ((gs (Pt K b)).prod (gs (Pt K b))) (gaussianReal 0 1))
  have h3 := ((MeasurePreserving.id ((ftM K b m r d).prod ((ftM K b m r d).prod (ftM K b m r d)))).prod h2).comp
    (measurePreserving_prodAssoc ((ftM K b m r d).prod ((ftM K b m r d).prod (ftM K b m r d)))
      ((Measure.pi fun _ : Fin m => gs (Pt K b)).prod ((gs (Pt K b)).prod (gs (Pt K b)))) (gaussianReal 0 1))
  refine (show (rsF a c g : Fl K b m r d × ℝ → _) = _ from ?_) ▸ h3
  funext w
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun p => ?_) (funext fun p => ?_)))
  · show w.1.2.2.1 p + (w.2 - dot (dirU a c g) (Sum.elim w.1.2.2.1 w.1.2.2.2)) * g * a
        = w.1.2.2.1 p + (w.2 - dot (dirU a c g) (Sum.elim w.1.2.2.1 w.1.2.2.2)) * (g * a)
    ring
  · show w.1.2.2.2 p + (w.2 - dot (dirU a c g) (Sum.elim w.1.2.2.1 w.1.2.2.2)) * g * c
        = w.1.2.2.2 p + (w.2 - dot (dirU a c g) (Sum.elim w.1.2.2.1 w.1.2.2.2)) * (g * c)
    ring

end

section
variable {K b m r d : ℕ}

lemma Yx_shf (hcw : cw K b d = (Lr K b)⁻¹) (tau : ℝ) (hd : Bool) (kap a c s : ℝ) (f : Fl K b m r d) (k : Fin K) :
    Yx tau k (smp hd kap (shf a c s f)) = Yx tau k (smp hd kap f) := by
  have e1 := (Wx_smp (hd := hd) (kap := kap) hcw (shf a c s f) k).trans (Wx_smp (hd := hd) (kap := kap) hcw f k).symm
  have e2 := (Vx_smp (hd := hd) (kap := kap) hcw (shf a c s f) k).trans (Vx_smp (hd := hd) (kap := kap) hcw f k).symm
  funext ζ
  unfold Yx
  rw [e1, e2]

lemma tx_shf (hK : 2 ≤ K) (hb : 1 ≤ b) (lam : ℝ) (hd : Bool) {kap a c : ℝ} (h : kap * a + √(1 - kap ^ 2) * c = 1) (s : ℝ)
    (f : Fl K b m r d) (k : Fin K) : tx lam k (smp hd kap (shf a c s f)) = tx lam k (smp hd kap f) + lam * s := by
  have e1 := tx_smp (hd := hd) (kap := kap) lam (shf a c s f) k
  have e2 := tx_smp (hd := hd) (kap := kap) lam f k
  rw [e1, e2, rh_shf h, tk_add_const hK hb, mul_add]

lemma risk_shf (hK : 2 ≤ K) (hb : 1 ≤ b) (hr : 1 ≤ r) (hcw : cw K b d = (Lr K b)⁻¹) {T : ℕ} (hT : stp r ≤ T)
    (H tau lam : ℝ) (hd : Bool) {kap a c : ℝ} (h : kap * a + √(1 - kap ^ 2) * c = 1) (s : ℝ) (f : Fl K b m r d) (k : Fin K) :
    ((specP H tau lam m r d K b).toCV T).risk (popP hd kap m r d) (smp hd kap (shf a c s f)) k ∅
      = sqE (popP hd kap m r d) H (Yx tau k (smp hd kap f)) (tx lam k (smp hd kap f) + lam * s) := by
  unfold CVArray.risk sqE
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  have e0 := phi_x (d := d) hr H tau lam hT (smp hd kap (shf a c s f)) k ζ
  rw [Yx_shf hcw, tx_shf hK hb lam hd h] at e0
  exact e0

section
attribute [local irreducible] specP popP smp tab tgt sqE sqD Yx tx flM

lemma Rbar_shf (hK : 2 ≤ K) (hb : 1 ≤ b) (hr : 1 ≤ r) (hcw : cw K b d = (Lr K b)⁻¹) {T : ℕ} (hT : stp r ≤ T)
    (H tau lam : ℝ) (hd : Bool) {kap a c : ℝ} (h : kap * a + √(1 - kap ^ 2) * c = 1) (s : ℝ) (f : Fl K b m r d) :
    ((specP H tau lam m r d K b).toCV T).Rbar (popP hd kap m r d) (smp hd kap (shf a c s f))
      = (∑ k, sqE (popP hd kap m r d) H (Yx tau k (smp hd kap f)) (tx lam k (smp hd kap f) + lam * s)) / K :=
  congrArg (fun u : ℝ => u / (K : ℝ)) (Finset.sum_congr rfl fun k _ => risk_shf hK hb hr hcw hT H tau lam hd h s f k)

lemma slp_shf (hK : 2 ≤ K) (hb : 1 ≤ b) (hcw : cw K b d = (Lr K b)⁻¹) (H tau lam : ℝ) (hd : Bool) {kap a c : ℝ}
    (h : kap * a + √(1 - kap ^ 2) * c = 1) (s : ℝ) (f : Fl K b m r d) :
    slp (popP hd kap m r d) H (Yx tau) (tx lam) (smp hd kap (shf a c s f))
      = (∑ k, sqD (popP hd kap m r d) H (Yx tau k (smp hd kap f)) (tx lam k (smp hd kap f) + lam * s)) / K :=
  congrArg (fun u : ℝ => u / (K : ℝ)) (Finset.sum_congr rfl fun k _ => by rw [Yx_shf hcw, tx_shf hK hb lam hd h])

/-- Displacement along the resampling direction. -/
noncomputable def shz (a c g : ℝ) (f : Fl K b m r d) (z : ℝ) : ℝ := (z - dot (dirU a c g) (Sum.elim f.2.2.1 f.2.2.2)) * g

lemma rsF_eq (a c g : ℝ) (f : Fl K b m r d) (z : ℝ) : rsF a c g (f, z) = shf a c (shz a c g f z) f := rfl

lemma hasDerivAt_shz (a c g lam : ℝ) (f : Fl K b m r d) (z : ℝ) : HasDerivAt (fun z => lam * shz a c g f z) (lam * g) z := by
  have h1 := (((hasDerivAt_id z).sub_const (dot (dirU a c g) (Sum.elim f.2.2.1 f.2.2.2))).mul_const g).const_mul lam
  rw [one_mul] at h1
  exact h1

lemma measurable_Yx1 (tau : ℝ) (k : Fin K) (x : Pt K b → Zp m r d) : Measurable (Yx tau k x) :=
  (measurable_Yx tau k).comp measurable_prodMk_left

lemma hasDerivAt_RbarR (hK : 2 ≤ K) (hb : 1 ≤ b) (hr : 1 ≤ r) (hcw : cw K b d = (Lr K b)⁻¹) {T : ℕ} (hT : stp r ≤ T)
    {H : ℝ} (hH : 0 < H) (tau lam : ℝ) (hd : Bool) {kap a c : ℝ} (g : ℝ) (h : kap * a + √(1 - kap ^ 2) * c = 1)
    (f : Fl K b m r d) (z : ℝ) :
    HasDerivAt (fun z => ((specP H tau lam m r d K b).toCV T).Rbar (popP hd kap m r d) (smp hd kap (rsF a c g (f, z))))
      (lam * g * slp (popP hd kap m r d) H (Yx tau) (tx lam) (smp hd kap (rsF a c g (f, z)))) z := by
  have hS : ∀ u : ℝ, HasDerivAt
      (fun u => (∑ k, sqE (popP hd kap m r d) H (Yx tau k (smp hd kap f)) (tx lam k (smp hd kap f) + u)) / (K : ℝ))
      ((∑ k, sqD (popP hd kap m r d) H (Yx tau k (smp hd kap f)) (tx lam k (smp hd kap f) + u)) / K) u := fun u =>
    (HasDerivAt.fun_sum fun k _ => (hasDerivAt_sqE hH (measurable_Yx1 tau k _) _).comp_const_add _ u).div_const _
  have h2 := (hS (lam * shz a c g f z)).comp z (hasDerivAt_shz a c g lam f z)
  have e1 : (fun z => ((specP H tau lam m r d K b).toCV T).Rbar (popP hd kap m r d) (smp hd kap (rsF a c g (f, z))))
      = (fun u => (∑ k, sqE (popP hd kap m r d) H (Yx tau k (smp hd kap f)) (tx lam k (smp hd kap f) + u)) / (K : ℝ))
        ∘ fun z => lam * shz a c g f z :=
    funext fun z => by rw [rsF_eq]; exact Rbar_shf hK hb hr hcw hT H tau lam hd h _ f
  have e2 : slp (popP hd kap m r d) H (Yx tau) (tx lam) (smp hd kap (rsF a c g (f, z)))
      = (∑ k, sqD (popP hd kap m r d) H (Yx tau k (smp hd kap f)) (tx lam k (smp hd kap f) + lam * shz a c g f z)) / K := by
    rw [rsF_eq]; exact slp_shf hK hb hcw H tau lam hd h _ f
  rw [e1, e2, mul_comm]
  exact h2

lemma inj_RbarR (hK : 2 ≤ K) (hb : 1 ≤ b) (hr : 1 ≤ r) (hcw : cw K b d = (Lr K b)⁻¹) {T : ℕ} (hT : stp r ≤ T)
    {H : ℝ} (hH : 0 < H) (tau : ℝ) {lam : ℝ} (hl : lam ≠ 0) (hd : Bool) {kap a c g : ℝ} (hg : g ≠ 0)
    (h : kap * a + √(1 - kap ^ 2) * c = 1) (f : Fl K b m r d) :
    Function.Injective fun z =>
      ((specP H tau lam m r d K b).toCV T).Rbar (popP hd kap m r d) (smp hd kap (rsF a c g (f, z))) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hSm : StrictMono fun u : ℝ =>
      (∑ k, sqE (popP hd kap m r d) H (Yx tau k (smp hd kap f)) (tx lam k (smp hd kap f) + u)) / (K : ℝ) := fun u u' huu => by
    have hne : (univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    exact div_lt_div_of_pos_right (Finset.sum_lt_sum_of_nonempty hne fun k _ =>
      strictMono_sqE hH (measurable_Yx1 tau k _) (by linarith)) hK0
  intro z z' hz
  have e : ∀ z, ((specP H tau lam m r d K b).toCV T).Rbar (popP hd kap m r d) (smp hd kap (rsF a c g (f, z)))
      = (∑ k, sqE (popP hd kap m r d) H (Yx tau k (smp hd kap f)) (tx lam k (smp hd kap f) + lam * shz a c g f z)) / (K : ℝ) :=
    fun z => by rw [rsF_eq]; exact Rbar_shf hK hb hr hcw hT H tau lam hd h _ f
  have h1 := hSm.injective ((e z).symm.trans (hz.trans (e z')))
  have h3 : lam * ((z - dot (dirU a c g) (Sum.elim f.2.2.1 f.2.2.2)) * g)
      = lam * ((z' - dot (dirU a c g) (Sum.elim f.2.2.1 f.2.2.2)) * g) := h1
  have h2 : lam * g * (z - z') = 0 := by linear_combination h3
  have h4 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hl hg)
  linarith

lemma tgt_rsF (hK : 2 ≤ K) (hb : 1 ≤ b) (lam : ℝ) {kap a c : ℝ} (g : ℝ) (h : kap * a + √(1 - kap ^ 2) * c = 1)
    (f : Fl K b m r d) (z : ℝ) : tgt lam kap (rsF a c g (f, z))
      = (tgt lam kap f - lam * g * dot (dirU a c g) (Sum.elim f.2.2.1 f.2.2.2)) + lam * g * z := by
  rw [rsF_eq, tgt_shf hK hb h, shz]; ring

variable {𝒰 : Type*} [MeasurableSpace 𝒰]

theorem set_hard (hK : 2 ≤ K) (hb : 1 ≤ b) (hr : 1 ≤ r) (hcw : cw K b d = (Lr K b)⁻¹) {T : ℕ} (hT : stp r ≤ T)
    {H : ℝ} (hH : 0 < H) {tau lam : ℝ} (hl : lam ≠ 0) (hd : Bool) {kap a c g : ℝ}
    (h : kap * a + √(1 - kap ^ 2) * c = 1) (ha : tau * a = -lam) (hg0 : g ≠ 0)
    (hg : g ^ 2 * (((K : ℝ) * b) * (a ^ 2 + c ^ 2)) = 1) {M : ℝ} (hM : 1 ≤ M)
    (mtab : Measurable (tab hd tau lam kap : Fl K b m r d → Pt K b → ℝ)) (mtgt : Measurable (tgt lam kap : Fl K b m r d → ℝ))
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    ((flM K b m r d).prod ν) {w | ((tab hd tau lam kap w.1, w.2),
        ((specP H tau lam m r d K b).toCV T).Rbar (popP hd kap m r d) (smp hd kap w.1)) ∈ C}
      ≤ ((flM K b m r d).prod ν) {w | ((tab hd tau lam kap w.1, w.2), tgt lam kap w.1) ∈ C}
        + (∫⁻ f, ENNReal.ofReal (1 - slp (popP hd kap m r d) H (Yx tau) (tx lam) (smp hd kap f)) ∂flM K b m r d
          + ENNReal.ofReal (1 / M ^ 2)
          + ENNReal.ofReal ((M + 1) / |lam * g|) * ∫⁻ f, ENNReal.ofReal
            |((specP H tau lam m r d K b).toCV T).Rbar (popP hd kap m r d) (smp hd kap f) - tgt lam kap f| ∂flM K b m r d) := by
  have mpS := mp_smp (K := K) (b := b) (m := m) (r := r) (d := d) hd kap
  have mR : Measurable (((specP H tau lam m r d K b).toCV T).Rbar (popP hd kap m r d)) :=
    (Finset.measurable_fun_sum _ fun k _ => ((specP H tau lam m r d K b).toCV T).measurable_risk _ k ∅).div_const _
  have msl : Measurable (slp (popP hd kap m r d) H (Yx (K := K) (b := b) tau) (tx lam)) :=
    measurable_slp (measurable_Yx tau) (measurable_tx lam)
  have q01 : ∀ f : Fl K b m r d, 0 ≤ slp (popP hd kap m r d) H (Yx tau) (tx lam) (smp hd kap f) ∧
      slp (popP hd kap m r d) H (Yx tau) (tx lam) (smp hd kap f) ≤ 1 := fun f =>
    slp_mem hK hH (fun k x => measurable_Yx1 tau k x) _
  exact set_move (mp_rsF (dirU_unit hg)) mtab mtgt (mR.comp mpS.measurable) (msl.comp mpS.measurable)
    (fun f z => by rw [rsF_eq]; exact tab_shf hK hb hd h ha _ f) (mul_ne_zero hl hg0) (tgt_rsF hK hb lam g h)
    (hasDerivAt_RbarR hK hb hr hcw hT hH tau lam hd g h) (inj_RbarR hK hb hr hcw hT hH tau hl hd hg0 h)
    (fun f => (q01 f).1) (fun f => (q01 f).2) hM ν hC

end
end
end PolyPrice.Train
