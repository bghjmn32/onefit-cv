import PolyPrice.AsymMdl
/-! # The star-shaped pair: from covering `R̄` to covering the unsquashed target -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Asym
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train

section
variable {b m r d : ℕ}

lemma hasDerivAt_avg {K : ℕ} {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {H : ℝ} (hH : 0 < H)
    {Y : Fin K → Z → ℝ} (mY : ∀ k, Measurable (Y k)) (t : Fin K → ℝ) {R S sh : ℝ → ℝ} {g' z : ℝ}
    (hR : ∀ z, R z = (∑ k, sqE P H (Y k) (t k + sh z)) / (K : ℝ)) (hS : ∀ z, S z = (∑ k, sqD P H (Y k) (t k + sh z)) / (K : ℝ))
    (hsh : HasDerivAt sh g' z) : HasDerivAt R (g' * S z) z := by
  have h1 : ∀ u : ℝ, HasDerivAt (fun u => (∑ k, sqE P H (Y k) (t k + u)) / (K : ℝ)) ((∑ k, sqD P H (Y k) (t k + u)) / K) u :=
    fun u => (HasDerivAt.fun_sum fun k _ => (hasDerivAt_sqE hH (mY k) _).comp_const_add _ u).div_const _
  have h2 := (h1 (sh z)).comp z hsh
  have e1 : R = (fun u => (∑ k, sqE P H (Y k) (t k + u)) / (K : ℝ)) ∘ sh := funext hR
  rw [e1, hS, mul_comm]
  exact h2

lemma inj_avg {K : ℕ} (hK : 0 < K) {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {H : ℝ} (hH : 0 < H)
    {Y : Fin K → Z → ℝ} (mY : ∀ k, Measurable (Y k)) (t : Fin K → ℝ) {R sh : ℝ → ℝ}
    (hR : ∀ z, R z = (∑ k, sqE P H (Y k) (t k + sh z)) / (K : ℝ)) (hsh : Function.Injective sh) : Function.Injective R := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hSm : StrictMono fun u : ℝ => (∑ k, sqE P H (Y k) (t k + u)) / (K : ℝ) := fun u u' huu => by
    have hne : (univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, mem_univ _⟩
    exact div_lt_div_of_pos_right (Finset.sum_lt_sum_of_nonempty hne fun k _ => strictMono_sqE hH (mY k) (by linarith)) hK0
  intro z z' hz
  exact hsh (hSm.injective ((hR z).symm.trans (hz.trans (hR z'))))

lemma tabS_shf (hr : 1 ≤ r) (hb : 1 ≤ b) (hd : Bool) {tau lam kap a c : ℝ} (h : kap * a + √(1 - kap ^ 2) * c = 1)
    (ha : tau * a = -lam) (s : ℝ) (f : Fl (r + 1) b m r d) : tabS hd tau lam kap (shf a c s f) = tabS hd tau lam kap f := by
  have hK : 2 ≤ r + 1 := by omega
  funext p
  have e1 : tabS hd tau lam kap (shf a c s f) p = TS hd f p + tau * (f.2.2.1 p + s * a) + lam * tk p.1 (rh kap (shf a c s f)) := rfl
  rw [e1, rh_shf h, tk_add_const hK hb]
  unfold tabS
  linear_combination s * ha

lemma YU_shf (tau : ℝ) (hd : Bool) (kap a c s : ℝ) (f : Fl (r + 1) b m r d) (k : Fin (r + 1)) :
    YU tau k (Train.smp hd kap (shf a c s f)) = YU tau k (Train.smp hd kap f) := rfl

lemma risk_shfS (hr : 1 ≤ r) (hb : 1 ≤ b) (H tau lam : ℝ) (hd : Bool) {kap a c : ℝ} (h : kap * a + √(1 - kap ^ 2) * c = 1)
    (s : ℝ) (f : Fl (r + 1) b m r d) (k : Fin (r + 1)) :
    (cvS H tau lam m r d b).risk (popP hd kap m r d) (Train.smp hd kap (shf a c s f)) k ∅
      = sqE (popP hd kap m r d) H (YU tau k (Train.smp hd kap f)) (tx lam k (Train.smp hd kap f) + lam * s) := by
  unfold CVArray.risk sqE
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  have e0 := phiS (d := d) H tau lam (Train.smp hd kap (shf a c s f)) k ζ
  rw [YU_shf, tx_shf (by omega) hb lam hd h] at e0
  exact e0

section
attribute [local irreducible] cvS popP Train.smp tabS tgt sqE sqD YU tx flM

lemma Rbar_shfS (hr : 1 ≤ r) (hb : 1 ≤ b) (H tau lam : ℝ) (hd : Bool) {kap a c : ℝ} (h : kap * a + √(1 - kap ^ 2) * c = 1)
    (s : ℝ) (f : Fl (r + 1) b m r d) : (cvS H tau lam m r d b).Rbar (popP hd kap m r d) (Train.smp hd kap (shf a c s f))
      = (∑ k, sqE (popP hd kap m r d) H (YU tau k (Train.smp hd kap f)) (tx lam k (Train.smp hd kap f) + lam * s)) / ((r + 1 : ℕ) : ℝ) :=
  congrArg (fun u : ℝ => u / ((r + 1 : ℕ) : ℝ)) (Finset.sum_congr rfl fun k _ => risk_shfS hr hb H tau lam hd h s f k)

lemma slp_shfS (hr : 1 ≤ r) (hb : 1 ≤ b) (H tau lam : ℝ) (hd : Bool) {kap a c : ℝ} (h : kap * a + √(1 - kap ^ 2) * c = 1)
    (s : ℝ) (f : Fl (r + 1) b m r d) : slp (popP hd kap m r d) H (YU tau) (tx lam) (Train.smp hd kap (shf a c s f))
      = (∑ k, sqD (popP hd kap m r d) H (YU tau k (Train.smp hd kap f)) (tx lam k (Train.smp hd kap f) + lam * s)) / ((r + 1 : ℕ) : ℝ) :=
  congrArg (fun u : ℝ => u / ((r + 1 : ℕ) : ℝ)) (Finset.sum_congr rfl fun k _ => by rw [YU_shf, tx_shf (by omega) hb lam hd h])

lemma measurable_YU1 (tau : ℝ) (k : Fin (r + 1)) (x : Pt (r + 1) b → Zp m r d) : Measurable (YU tau k x) :=
  (measurable_YU tau k).comp measurable_prodMk_left

lemma Rbar_rs (hr : 1 ≤ r) (hb : 1 ≤ b) (H tau lam : ℝ) (hd : Bool) {kap a c : ℝ} (g : ℝ)
    (h : kap * a + √(1 - kap ^ 2) * c = 1) (f : Fl (r + 1) b m r d) (z : ℝ) :
    (cvS H tau lam m r d b).Rbar (popP hd kap m r d) (Train.smp hd kap (rsF a c g (f, z)))
      = (∑ k, sqE (popP hd kap m r d) H (YU tau k (Train.smp hd kap f)) (tx lam k (Train.smp hd kap f) + lam * shz a c g f z))
        / ((r + 1 : ℕ) : ℝ) := by
  rw [rsF_eq]; exact Rbar_shfS hr hb H tau lam hd h _ f

lemma slp_rs (hr : 1 ≤ r) (hb : 1 ≤ b) (H tau lam : ℝ) (hd : Bool) {kap a c : ℝ} (g : ℝ)
    (h : kap * a + √(1 - kap ^ 2) * c = 1) (f : Fl (r + 1) b m r d) (z : ℝ) :
    slp (popP hd kap m r d) H (YU tau) (tx lam) (Train.smp hd kap (rsF a c g (f, z)))
      = (∑ k, sqD (popP hd kap m r d) H (YU tau k (Train.smp hd kap f)) (tx lam k (Train.smp hd kap f) + lam * shz a c g f z))
        / ((r + 1 : ℕ) : ℝ) := by
  rw [rsF_eq]; exact slp_shfS hr hb H tau lam hd h _ f

lemma hasDerivAt_RbarS (hr : 1 ≤ r) (hb : 1 ≤ b) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) (hd : Bool) {kap a c : ℝ} (g : ℝ)
    (h : kap * a + √(1 - kap ^ 2) * c = 1) (f : Fl (r + 1) b m r d) (z : ℝ) :
    HasDerivAt (fun z => (cvS H tau lam m r d b).Rbar (popP hd kap m r d) (Train.smp hd kap (rsF a c g (f, z))))
      (lam * g * slp (popP hd kap m r d) H (YU tau) (tx lam) (Train.smp hd kap (rsF a c g (f, z)))) z :=
  hasDerivAt_avg (K := r + 1) (P := popP hd kap m r d) hH (Y := fun k => YU tau k (Train.smp hd kap f))
    (fun k => measurable_YU1 tau k _) (fun k => tx lam k (Train.smp hd kap f))
    (R := fun z => (cvS H tau lam m r d b).Rbar (popP hd kap m r d) (Train.smp hd kap (rsF a c g (f, z))))
    (S := fun z => slp (popP hd kap m r d) H (YU tau) (tx lam) (Train.smp hd kap (rsF a c g (f, z))))
    (sh := fun z => lam * shz a c g f z) (Rbar_rs hr hb H tau lam hd g h f) (slp_rs hr hb H tau lam hd g h f)
    (hasDerivAt_shz a c g lam f z)

lemma inj_RbarS (hr : 1 ≤ r) (hb : 1 ≤ b) {H : ℝ} (hH : 0 < H) (tau : ℝ) {lam : ℝ} (hl : lam ≠ 0) (hd : Bool) {kap a c g : ℝ}
    (hg : g ≠ 0) (h : kap * a + √(1 - kap ^ 2) * c = 1) (f : Fl (r + 1) b m r d) :
    Function.Injective fun z => (cvS H tau lam m r d b).Rbar (popP hd kap m r d) (Train.smp hd kap (rsF a c g (f, z))) := by
  refine inj_avg (K := r + 1) (Nat.succ_pos r) (P := popP hd kap m r d) hH (Y := fun k => YU tau k (Train.smp hd kap f))
    (fun k => measurable_YU1 tau k _) (fun k => tx lam k (Train.smp hd kap f)) (sh := fun z => lam * shz a c g f z)
    (Rbar_rs hr hb H tau lam hd g h f) ?_
  intro z z' h1
  have h3 : lam * ((z - dot (dirU a c g) (Sum.elim f.2.2.1 f.2.2.2)) * g)
      = lam * ((z' - dot (dirU a c g) (Sum.elim f.2.2.1 f.2.2.2)) * g) := h1
  have h2 : lam * g * (z - z') = 0 := by linear_combination h3
  have h4 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hl hg)
  linarith

variable {𝒰 : Type*} [MeasurableSpace 𝒰]

theorem set_hardS (hr : 1 ≤ r) (hb : 1 ≤ b) {H : ℝ} (hH : 0 < H) {tau lam : ℝ} (hl : lam ≠ 0) (hd : Bool) {kap a c g : ℝ}
    (h : kap * a + √(1 - kap ^ 2) * c = 1) (ha : tau * a = -lam) (hg0 : g ≠ 0)
    (hg : g ^ 2 * ((((r + 1 : ℕ) : ℝ) * b) * (a ^ 2 + c ^ 2)) = 1) {M : ℝ} (hM : 1 ≤ M)
    (mtab : Measurable (tabS hd tau lam kap : Fl (r + 1) b m r d → Pt (r + 1) b → ℝ))
    (mtgt : Measurable (tgt lam kap : Fl (r + 1) b m r d → ℝ))
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {C : Set (((Pt (r + 1) b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    ((flM (r + 1) b m r d).prod ν) {w | ((tabS hd tau lam kap w.1, w.2),
        (cvS H tau lam m r d b).Rbar (popP hd kap m r d) (Train.smp hd kap w.1)) ∈ C}
      ≤ ((flM (r + 1) b m r d).prod ν) {w | ((tabS hd tau lam kap w.1, w.2), tgt lam kap w.1) ∈ C}
        + (∫⁻ f, ENNReal.ofReal (1 - slp (popP hd kap m r d) H (YU tau) (tx lam) (Train.smp hd kap f)) ∂flM (r + 1) b m r d
          + ENNReal.ofReal (1 / M ^ 2)
          + ENNReal.ofReal ((M + 1) / |lam * g|) * ∫⁻ f, ENNReal.ofReal
            |(cvS H tau lam m r d b).Rbar (popP hd kap m r d) (Train.smp hd kap f) - tgt lam kap f| ∂flM (r + 1) b m r d) := by
  have hK : 2 ≤ r + 1 := by omega
  have mpS := mp_smp (K := r + 1) (b := b) (m := m) (r := r) (d := d) hd kap
  have mR : Measurable ((cvS H tau lam m r d b).Rbar (popP hd kap m r d)) :=
    (Finset.measurable_fun_sum _ fun k _ => (cvS H tau lam m r d b).measurable_risk _ k ∅).div_const _
  have msl : Measurable (slp (popP hd kap m r d) H (YU (b := b) tau) (tx lam)) :=
    measurable_slp (measurable_YU tau) (measurable_tx lam)
  have q01 : ∀ f : Fl (r + 1) b m r d, 0 ≤ slp (popP hd kap m r d) H (YU tau) (tx lam) (Train.smp hd kap f) ∧
      slp (popP hd kap m r d) H (YU tau) (tx lam) (Train.smp hd kap f) ≤ 1 := fun f =>
    slp_mem hK hH (fun k x => measurable_YU1 tau k x) _
  exact set_move (mp_rsF (dirU_unit hg)) mtab mtgt (mR.comp mpS.measurable) (msl.comp mpS.measurable)
    (fun f z => by rw [rsF_eq]; exact tabS_shf hr hb hd h ha _ f) (mul_ne_zero hl hg0) (tgt_rsF hK hb lam g h)
    (hasDerivAt_RbarS hr hb hH tau lam hd g h) (inj_RbarS hr hb hH tau hl hd hg0 h)
    (fun f => (q01 f).1) (fun f => (q01 f).2) hM ν hC

end

lemma condVar_trnS (H tau lam : ℝ) (hd : Bool) (kap : ℝ) (x : Pt (r + 1) b → Zp m r d) (k : Fin (r + 1)) :
    (cvS H tau lam m r d b).condVar (popP hd kap m r d) x k ∅
      = (cvS H tau lam m r d b).condVar (popP false 0 m r d) (fun p => trn (x p)) k ∅ := by
  obtain ⟨F, hF⟩ : ∃ F : Rd m r d → ℝ, F = fun q => sq H ((√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, (q.2.2.1 h
      * ∏ s, dot (WU k x (h, s)) (q.1 (h, s)) + ∑ s, dot (VU k x (h, s)) (q.2.1 (h, s))) + tau * q.2.2.2 + tx lam k x) := ⟨_, rfl⟩
  have mF : Measurable F := by
    rw [hF]
    refine (measurable_sq H).comp ?_
    unfold dot
    fun_prop
  have e1 : ∀ ζ, (cvS H tau lam m r d b).φ x k ∅ ζ = F (prj ζ) := fun ζ => by
    rw [hF]; exact phiS H tau lam x k ζ
  have e2 : ∀ ζ, (cvS H tau lam m r d b).φ (fun p => trn (x p)) k ∅ ζ = F (prj ζ) := fun ζ => by
    rw [hF]; exact phiS H tau lam (fun p => trn (x p)) k ζ
  have h1 : ∀ (hd : Bool) (kap : ℝ), ∫ ζ, F (prj ζ) ∂popP hd kap m r d = ∫ q, F q ∂((FM m r d).prod (ncM m r d)) :=
    fun hd kap => mp_int (mp_prj hd kap) mF.aestronglyMeasurable
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ q, F q ∂((FM m r d).prod (ncM m r d)) := ⟨_, rfl⟩
  have h2 : ∀ (hd : Bool) (kap : ℝ), ∫ ζ, (F (prj ζ) - I) ^ 2 ∂popP hd kap m r d = ∫ q, (F q - I) ^ 2 ∂((FM m r d).prod (ncM m r d)) :=
    fun hd kap => mp_int (mp_prj hd kap) (F := fun q => (F q - I) ^ 2) ((mF.sub_const I).pow_const 2).aestronglyMeasurable
  unfold CVArray.condVar CVArray.risk
  simp only [e1, e2, h1, ← hI, h2]

lemma int_condVar_trnS (H tau lam : ℝ) (hd : Bool) {kap : ℝ} (hk : kap ^ 2 ≤ 1) (k : Fin (r + 1)) :
    ∫ x, (cvS H tau lam m r d b).condVar (popP hd kap m r d) x k ∅ ∂sampleLaw (r + 1) b (popP hd kap m r d)
      = ∫ y, (cvS H tau lam m r d b).condVar (popP false 0 m r d) y k ∅ ∂sampleLaw (r + 1) b ((popP false 0 m r d).map trn) := by
  have mg : Measurable fun y => (cvS H tau lam m r d b).condVar (popP false 0 m r d) y k ∅ :=
    CVArray.measurable_condVar _ _ k ∅
  have h := int_sample_map (popP hd kap m r d) measurable_trn mg (fun x => condVar_trnS H tau lam hd kap x k)
  rw [map_trn hd hk] at h
  exact h

theorem Dn_sameS (H tau lam : ℝ) (hd hd' : Bool) {kap kap' : ℝ} (hk : kap ^ 2 ≤ 1) (hk' : kap' ^ 2 ≤ 1) :
    (cvS H tau lam m r d b).Dn (popP hd kap m r d) = (cvS H tau lam m r d b).Dn (popP hd' kap' m r d) := by
  have e := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (r + 1))) = Finset.univ) fun k _ =>
    (int_condVar_trnS (m := m) (r := r) (d := d) (b := b) H tau lam hd hk k).trans
      (int_condVar_trnS (m := m) (r := r) (d := d) (b := b) H tau lam hd' hk' k).symm
  exact congrArg (fun t : ℝ => t / ((r + 1 : ℕ) : ℝ)) e

end
end PolyPrice.Asym
