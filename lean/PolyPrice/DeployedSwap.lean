import PolyPrice.DeployedPairGap
/-! # On the hard pair a set read from the loss tables covers the two targets with the same probability

`pair_swap`: for every `s > 0` there is a height `H₁` such that for every squashing height `H ≥ H₁`, every sample size and every measurable
set `C` read from the loss table and an independent seed, `P(R(f_n) ∈ C) ≤ P(R̄ ∈ C) + s` on the hard population.

A set may be thin and scattered, so closeness of the two targets is not enough. The argument resamples the labels along one direction that
leaves the table unchanged: along it both targets, and the common Gaussian target `λ ρ̄`, move strictly and at almost the same speed
(`set_move`). For `R̄` this is `set_hard` of the library, used here for the complement of `C`; for `R(f_n)` it is `set_all`. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet PolyPrice

/-! ## The deployed risk along the direction of the resampling -/
section
variable {K b m r d : ℕ}

lemma Wa_shf (hd : Bool) (kap a c s : ℝ) (f : Fl K b m r d) : Wa (smp hd kap (shf a c s f)) = Wa (smp hd kap f) := rfl
lemma Va_shf (hd : Bool) (kap a c s : ℝ) (f : Fl K b m r d) : Va (smp hd kap (shf a c s f)) = Va (smp hd kap f) := rfl
/-- `λ` times the mean label of the sample is the Gaussian target. -/
lemma ta_smp (hd : Bool) (lam kap : ℝ) (f : Fl K b m r d) : ta lam (smp hd kap f) = tgt lam kap f := rfl

/-- The slope of the deployed risk along the resampling, relative to the slope of the Gaussian target. -/
noncomputable def qa (hd : Bool) (kap H tau lam : ℝ) (x : Pt K b → Zp m r d) : ℝ :=
  sqD (popP hd kap m r d) H (Yf tau (Wa x) (Va x)) (ta lam x)

/-- The deployed risk after a shift by `s`. -/
lemma Ra_shf (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : Bool) (H tau lam : ℝ) {kap a c : ℝ} (h : kap * a + √(1 - kap ^ 2) * c = 1) (s : ℝ)
    (f : Fl K b m r d) : Ra hd kap H tau lam (smp hd kap (shf a c s f))
      = sqE (popP hd kap m r d) H (Yf tau (Wa (smp hd kap f)) (Va (smp hd kap f))) (tgt lam kap f + lam * s) := by
  have e : ta lam (smp hd kap (shf a c s f)) = tgt lam kap f + lam * s := (ta_smp hd lam kap _).trans (tgt_shf hK hb h s f)
  have e0 : Ra hd kap H tau lam (smp hd kap (shf a c s f)) = sqE (popP hd kap m r d) H
      (Yf tau (Wa (smp hd kap (shf a c s f))) (Va (smp hd kap (shf a c s f)))) (ta lam (smp hd kap (shf a c s f))) := rfl
  rw [e0, e, Wa_shf, Va_shf]

/-- The relative slope after a shift by `s`. -/
lemma qa_shf (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : Bool) (H tau lam : ℝ) {kap a c : ℝ} (h : kap * a + √(1 - kap ^ 2) * c = 1) (s : ℝ)
    (f : Fl K b m r d) : qa hd kap H tau lam (smp hd kap (shf a c s f))
      = sqD (popP hd kap m r d) H (Yf tau (Wa (smp hd kap f)) (Va (smp hd kap f))) (tgt lam kap f + lam * s) := by
  have e : ta lam (smp hd kap (shf a c s f)) = tgt lam kap f + lam * s := (ta_smp hd lam kap _).trans (tgt_shf hK hb h s f)
  unfold qa
  rw [e, Wa_shf, Va_shf]

lemma measurable_Ya (tau : ℝ) : Measurable fun q : (Pt K b → Zp m r d) × Zp m r d => Yf tau (Wa q.1) (Va q.1) q.2 := by
  have mB : ∀ (a : Pt K b) (i : Sl m r) (j : Fin d), Measurable fun x : Pt K b → Zp m r d => (x a).1.2.1 i j := fun a i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp
      (measurable_pi_apply a)))))
  have mA : ∀ (a : Pt K b) (i : Sl m r) (j : Fin d), Measurable fun x : Pt K b → Zp m r d => (x a).1.1 i j := fun a i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply a))))
  have mg : ∀ (a : Pt K b) (h : Fin m), Measurable fun x : Pt K b → Zp m r d => (x a).2.1 h := fun a h =>
    (measurable_pi_apply h).comp (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply a)))
  have mW : ∀ (i : Sl m r) (j : Fin d), Measurable fun x : Pt K b → Zp m r d => Wa x i j := fun i j =>
    (Finset.measurable_fun_sum _ fun a _ => mB a i j).const_mul _
  have mV : ∀ (i : Sl m r) (j : Fin d), Measurable fun x : Pt K b → Zp m r d => Va x i j := fun i j =>
    (Finset.measurable_fun_sum _ fun a _ => ((mg a i.1).mul (Finset.measurable_fun_prod _ fun s' _ =>
      Finset.measurable_fun_sum _ fun l _ => (mA a (i.1, s') l).mul (mW (i.1, s') l))).mul (mA a i j)).const_mul _
  have zA : ∀ (i : Sl m r) (j : Fin d), Measurable fun z : Zp m r d => z.1.1 i j := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
  have zB : ∀ (i : Sl m r) (j : Fin d), Measurable fun z : Zp m r d => z.1.2.2 i j := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have zg : ∀ h : Fin m, Measurable fun z : Zp m r d => z.2.1 h := fun h =>
    (measurable_pi_apply h).comp (measurable_fst.comp measurable_snd)
  have zx : Measurable fun z : Zp m r d => z.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  unfold Yf
  refine ((Finset.measurable_fun_sum _ fun h _ => Measurable.add (((zg h).comp measurable_snd).mul
    (Finset.measurable_fun_prod _ fun s _ => ?_)) (Finset.measurable_fun_sum _ fun s _ => ?_)).const_mul _).add
    ((zx.comp measurable_snd).const_mul _)
  · exact Finset.measurable_fun_sum _ fun l _ => ((mW (h, s) l).comp measurable_fst).mul ((zA (h, s) l).comp measurable_snd)
  · exact Finset.measurable_fun_sum _ fun l _ => ((mV (h, s) l).comp measurable_fst).mul ((zB (h, s) l).comp measurable_snd)

lemma measurable_ta (lam : ℝ) : Measurable (ta lam : (Pt K b → Zp m r d) → ℝ) :=
  ((Finset.measurable_fun_sum _ fun a _ => measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_pi_apply a)))).const_mul _).const_mul _

lemma measurable_Ra (hd : Bool) (kap H tau lam : ℝ) : Measurable (Ra hd kap H tau lam : (Pt K b → Zp m r d) → ℝ) := by
  have m1 : Measurable fun q : (Pt K b → Zp m r d) × Zp m r d => sq H (Yf tau (Wa q.1) (Va q.1) q.2 + ta lam q.1) :=
    (measurable_sq H).comp ((measurable_Ya tau).add ((measurable_ta lam).comp measurable_fst))
  exact m1.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_qa (hd : Bool) (kap H tau lam : ℝ) : Measurable (qa hd kap H tau lam : (Pt K b → Zp m r d) → ℝ) := by
  have m1 : Measurable fun q : (Pt K b → Zp m r d) × Zp m r d => 1 - (sq H (Yf tau (Wa q.1) (Va q.1) q.2 + ta lam q.1) / H) ^ 2 :=
    measurable_const.sub ((((measurable_sq H).comp ((measurable_Ya tau).add ((measurable_ta lam).comp measurable_fst))).div_const H).pow_const 2)
  exact m1.stronglyMeasurable.integral_prod_right'.measurable

section
attribute [local irreducible] popP smp tab tgt sqE sqD flM Wa Va

/-- Along the resampling the deployed risk is differentiable, with slope `λ g` times `qa`. -/
lemma hasDerivAt_RaR (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : Bool) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) {kap a c : ℝ} (g : ℝ)
    (h : kap * a + √(1 - kap ^ 2) * c = 1) (f : Fl K b m r d) (z : ℝ) :
    HasDerivAt (fun z => Ra hd kap H tau lam (smp hd kap (rsF a c g (f, z))))
      (lam * g * qa hd kap H tau lam (smp hd kap (rsF a c g (f, z)))) z := by
  have h1 := (hasDerivAt_sqE (P := popP hd kap m r d) hH (measurable_Yf tau (Wa (smp hd kap f)) (Va (smp hd kap f)))
    (tgt lam kap f + lam * shz a c g f z)).comp_const_add (tgt lam kap f) (lam * shz a c g f z)
  have h2 := h1.comp z (hasDerivAt_shz a c g lam f z)
  have e1 : (fun z => Ra hd kap H tau lam (smp hd kap (rsF a c g (f, z))))
      = (fun u => sqE (popP hd kap m r d) H (Yf tau (Wa (smp hd kap f)) (Va (smp hd kap f))) (tgt lam kap f + u))
        ∘ fun z => lam * shz a c g f z :=
    funext fun z => by rw [rsF_eq]; exact Ra_shf hK hb hd H tau lam h _ f
  have e2 : qa hd kap H tau lam (smp hd kap (rsF a c g (f, z)))
      = sqD (popP hd kap m r d) H (Yf tau (Wa (smp hd kap f)) (Va (smp hd kap f))) (tgt lam kap f + lam * shz a c g f z) := by
    rw [rsF_eq]; exact qa_shf hK hb hd H tau lam h _ f
  rw [e1, e2, mul_comm]
  exact h2

/-- Along the resampling the deployed risk is injective. -/
lemma inj_RaR (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : Bool) {H : ℝ} (hH : 0 < H) (tau : ℝ) {lam : ℝ} (hl : lam ≠ 0) {kap a c g : ℝ} (hg : g ≠ 0)
    (h : kap * a + √(1 - kap ^ 2) * c = 1) (f : Fl K b m r d) :
    Function.Injective fun z => Ra hd kap H tau lam (smp hd kap (rsF a c g (f, z))) := by
  intro z z' hz
  have e : ∀ z, Ra hd kap H tau lam (smp hd kap (rsF a c g (f, z))) = sqE (popP hd kap m r d) H
      (Yf tau (Wa (smp hd kap f)) (Va (smp hd kap f))) (tgt lam kap f + lam * shz a c g f z) :=
    fun z => by rw [rsF_eq]; exact Ra_shf hK hb hd H tau lam h _ f
  have h1 := (strictMono_sqE (P := popP hd kap m r d) hH (measurable_Yf tau _ _)).injective ((e z).symm.trans (hz.trans (e z')))
  have h3 : lam * ((z - dot (dirU a c g) (Sum.elim f.2.2.1 f.2.2.2)) * g)
      = lam * ((z' - dot (dirU a c g) (Sum.elim f.2.2.1 f.2.2.2)) * g) := add_left_cancel h1
  have h2 : lam * g * (z - z') = 0 := by linear_combination h3
  have h4 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hl hg)
  linarith

variable {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- **From the deployed risk to the Gaussian target**, for every measurable set read from the unsquashed table and a seed. -/
theorem set_all (hK : 2 ≤ K) (hb : 1 ≤ b) {H : ℝ} (hH : 0 < H) {tau lam : ℝ} (hl : lam ≠ 0) (hd : Bool) {kap a c g : ℝ}
    (h : kap * a + √(1 - kap ^ 2) * c = 1) (ha : tau * a = -lam) (hg0 : g ≠ 0)
    (hg : g ^ 2 * (((K : ℝ) * b) * (a ^ 2 + c ^ 2)) = 1) {M : ℝ} (hM : 1 ≤ M)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    ((flM K b m r d).prod ν) {w | ((tab hd tau lam kap w.1, w.2), Ra hd kap H tau lam (smp hd kap w.1)) ∈ C}
      ≤ ((flM K b m r d).prod ν) {w | ((tab hd tau lam kap w.1, w.2), tgt lam kap w.1) ∈ C}
        + (∫⁻ f, ENNReal.ofReal (1 - qa hd kap H tau lam (smp hd kap f)) ∂flM K b m r d
          + ENNReal.ofReal (1 / M ^ 2)
          + ENNReal.ofReal ((M + 1) / |lam * g|) * ∫⁻ f, ENNReal.ofReal
            |Ra hd kap H tau lam (smp hd kap f) - tgt lam kap f| ∂flM K b m r d) := by
  have mpS := mp_smp (K := K) (b := b) (m := m) (r := r) (d := d) hd kap
  exact set_move (mp_rsF (dirU_unit hg)) (measurable_tabP hd tau lam kap) (measurable_tgtP lam kap)
    ((measurable_Ra hd kap H tau lam).comp mpS.measurable) ((measurable_qa hd kap H tau lam).comp mpS.measurable)
    (fun f z => by rw [rsF_eq]; exact tab_shf hK hb hd h ha _ f) (mul_ne_zero hl hg0) (tgt_rsF hK hb lam g h)
    (hasDerivAt_RaR hK hb hd hH tau lam g h) (inj_RaR hK hb hd hH tau hl hg0 h)
    (fun f => (sqD_pos hH (measurable_Yf tau _ _) _).le) (fun f => sqD_le hH (measurable_Yf tau _ _) _) hM ν hC

end
end

/-! ## The three error terms -/
section
variable {m r d K b : ℕ} {hd : Bool} {kap : ℝ}

lemma one_sub_qa_le {H : ℝ} (hH : 0 < H) (tau lam : ℝ) (x : Pt K b → Zp m r d) :
    1 - qa hd kap H tau lam x ≤ 2 * (Sa tau x + ta lam x ^ 2) / H ^ 2 := by
  have h := one_sub_sqD_le hH (mo_Yf_z (hd := hd) (kap := kap) tau (Wa x) (Va x)) (measurable_Yf tau _ _) (ta lam x)
  rw [show ∫ ζ, Yf tau (Wa x) (Va x) ζ ^ 2 ∂popP hd kap m r d = Sa tau x from int_Yf_two tau _ _] at h
  exact h

lemma one_le_nr (hK : 2 ≤ K) (hb : 1 ≤ b) : 1 ≤ (K : ℝ) * b := by
  have a1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have a2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  nlinarith

/-- The relative slope of the deployed risk is close to one on average. -/
lemma qa_near (hK : 2 ≤ K) (hb : 1 ≤ b) (hk : kap ^ 2 ≤ 1) (tau lam : ℝ) {H B : ℝ} (hH : 1 ≤ H) (hB : 0 ≤ B)
    (hS : ∫ x, Sa tau x ^ 2 ∂sampleLaw K b (popP hd kap m r d) ≤ B) :
    ∫⁻ x, ENNReal.ofReal (1 - qa hd kap H tau lam x) ∂sampleLaw K b (popP hd kap m r d)
      ≤ ENNReal.ofReal (2 * (1 + B + 2 * lam ^ 2) / H) := by
  have hH0 : 0 < H := by linarith
  have hn1 := one_le_nr hK hb
  obtain ⟨G, hG⟩ : ∃ G : (Pt K b → Zp m r d) → ℝ, G = fun x => 2 * (1 + Sa tau x ^ 2 + ta lam x ^ 2) / H ^ 2 := ⟨_, rfl⟩
  have i1 : Integrable (fun x : Pt K b → Zp m r d => ta lam x ^ 2) (sampleLaw K b (popP hd kap m r d)) := ((mo_ta hk lam).pow 2).int
  have i2 : Integrable (fun x : Pt K b → Zp m r d => Sa tau x ^ 2) (sampleLaw K b (popP hd kap m r d)) := ((mo_Sa tau).pow 2).int
  have i3 : Integrable (fun x : Pt K b → Zp m r d => 1 + Sa tau x ^ 2) (sampleLaw K b (popP hd kap m r d)) := (integrable_const _).add i2
  have i4 : Integrable (fun x : Pt K b → Zp m r d => 1 + Sa tau x ^ 2 + ta lam x ^ 2) (sampleLaw K b (popP hd kap m r d)) := i3.add i1
  have iG : Integrable G (sampleLaw K b (popP hd kap m r d)) := by rw [hG]; exact (i4.const_mul 2).div_const _
  have G0 : ∀ x, 0 ≤ G x := fun x => by rw [hG]; positivity
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (?_ : _ ≤ G x)).trans ?_
  · refine (one_sub_qa_le hH0 tau lam x).trans ?_
    rw [hG]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Sa tau x - 1)]) (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal iG (ae_of_all _ G0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have t1 := ta_mom (m := m) (r := r) (d := d) (hd := hd) hK hb hk lam
  have t0 : 0 ≤ ∫ x, ta lam x ^ 2 ∂sampleLaw K b (popP hd kap m r d) := integral_nonneg fun x => sq_nonneg _
  have t2 : ∫ x, ta lam x ^ 2 ∂sampleLaw K b (popP hd kap m r d) ≤ 2 * lam ^ 2 := (le_mul_of_one_le_left t0 hn1).trans t1
  have s0 : 0 ≤ ∫ x, Sa tau x ^ 2 ∂sampleLaw K b (popP hd kap m r d) := integral_nonneg fun x => sq_nonneg _
  have e : ∫ x, G x ∂sampleLaw K b (popP hd kap m r d) = 2 * (1 + ∫ x, Sa tau x ^ 2 ∂sampleLaw K b (popP hd kap m r d)
      + ∫ x, ta lam x ^ 2 ∂sampleLaw K b (popP hd kap m r d)) / H ^ 2 := by
    rw [hG, integral_div, integral_const_mul, integral_add i3 i1, integral_add (integrable_const _) i2, integral_const, probReal_univ,
      one_smul]
  rw [e]
  exact div_le_div₀ (by positivity) (by linarith) hH0 (by nlinarith)

/-- `√n E|R(f_n) - λ ρ̄| ≤ (6 λ² + B) / H`. -/
lemma Ra_L1 (hK : 2 ≤ K) (hb : 1 ≤ b) (hk : kap ^ 2 ≤ 1) (tau lam : ℝ) {H B : ℝ} (hH : 1 ≤ H) (hB : 0 ≤ B)
    (hS : ∫ x, Sa tau x ^ 2 ∂sampleLaw K b (popP hd kap m r d) ≤ B) :
    Integrable (fun x => |Ra hd kap H tau lam x - ta lam x|) (sampleLaw K b (popP hd kap m r d)) ∧
      √((K : ℝ) * b) * ∫ x, |Ra hd kap H tau lam x - ta lam x| ∂sampleLaw K b (popP hd kap m r d) ≤ (6 * lam ^ 2 + B) / H := by
  have hH0 : 0 < H := by linarith
  have hn1 := one_le_nr hK hb
  obtain ⟨i4, h4⟩ := Ga_mom (hd := hd) hK hb hk tau lam hH hB hS
  have m1 : Measurable fun x : Pt K b → Zp m r d => |Ra hd kap H tau lam x - ta lam x| :=
    ((measurable_Ra hd kap H tau lam).sub (measurable_ta lam)).abs
  have i : Integrable (fun x : Pt K b → Zp m r d => |Ra hd kap H tau lam x - ta lam x|) (sampleLaw K b (popP hd kap m r d)) := by
    refine i4.mono' m1.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.2 hn1)).trans (Ra_near hH0 hn1 tau lam x)
  refine ⟨i, ?_⟩
  rw [← integral_const_mul]
  exact (integral_mono (i.const_mul _) i4 fun x => Ra_near hH0 hn1 tau lam x).trans h4

end

/-- The error of a change of target is `1/M² + O(1/H)`. -/
lemma move_err {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q D : Ω → ℝ} {n v lam M H A B : ℝ} (hn : 0 < n) (hv : 0 < v) (hl : lam ≠ 0)
    (hM : 1 ≤ M) (hH : 0 < H) (hA : 0 ≤ A) (hB : 0 ≤ B) (h1 : ∫⁻ x, ENNReal.ofReal (1 - q x) ∂μ ≤ ENNReal.ofReal (A / H)) (D0 : ∀ x, 0 ≤ D x)
    (iD : Integrable D μ) (h3 : √n * ∫ x, D x ∂μ ≤ B / H) :
    ∫⁻ x, ENNReal.ofReal (1 - q x) ∂μ + ENNReal.ofReal (1 / M ^ 2) + ENNReal.ofReal ((M + 1) / |lam * (√n * √v)⁻¹|)
        * ∫⁻ x, ENNReal.ofReal (D x) ∂μ
      ≤ ENNReal.ofReal (1 / M ^ 2 + (A + (M + 1) * √v / |lam| * B) / H) := by
  have hrn : 0 < √n := Real.sqrt_pos.2 hn
  have hrv : 0 < √v := Real.sqrt_pos.2 hv
  have hla : 0 < |lam| := abs_pos.2 hl
  have hW : 0 ≤ (M + 1) * √v / |lam| := by positivity
  have e3 : ENNReal.ofReal ((M + 1) / |lam * (√n * √v)⁻¹|) * ∫⁻ x, ENNReal.ofReal (D x) ∂μ
      ≤ ENNReal.ofReal ((M + 1) * √v / |lam| * (B / H)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal iD (ae_of_all _ D0), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (M + 1) / |lam * (√n * √v)⁻¹| * ∫ x, D x ∂μ = (M + 1) * √v / |lam| * (√n * ∫ x, D x ∂μ) := by
      rw [abs_mul, abs_of_pos (inv_pos.2 (mul_pos hrn hrv))]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h3 hW
  refine (add_le_add (add_le_add h1 le_rfl) e3).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-! ## The swap -/
section
universe v

/-- **On the hard pair every measurable set read from the loss table covers `R(f_n)` with at most the probability with which it covers
`R̄`, up to `s`**, once the squashing height is large; uniformly in the sample size, the number of steps, the seed and the set. -/
theorem pair_swap {K r : ℕ} (hK : 2 ≤ K) (hr : 1 ≤ r) {m : ℕ} (hm : 1 ≤ m) {tau : ℝ} (ht0 : 0 < tau) (ht : tau ^ 2 ≤ 1) {lam : ℝ}
    (hl : lam ≠ 0) (hd : Bool) {kap : ℝ} (hk : kap ^ 2 < 1) {s : ℝ} (hs : 0 < s) :
    ∃ H₁ : ℝ, 1 ≤ H₁ ∧ ∀ (b T : ℕ), 1 ≤ b → stp r ≤ T → ∀ H : ℝ, H₁ ≤ H → ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰)
      [IsProbabilityMeasure ν] (C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)), MeasurableSet C →
      ((flM K b m r ((K - 1) * b)).prod ν).real {w | ((tab hd tau lam kap w.1, w.2), Ra hd kap H tau lam (smp hd kap w.1)) ∈ C}
        ≤ ((flM K b m r ((K - 1) * b)).prod ν).real {w | ((tab hd tau lam kap w.1, w.2),
            ((specP H tau lam m r ((K - 1) * b) K b).toCV T).Rbar (popP hd kap m r ((K - 1) * b)) (smp hd kap w.1)) ∈ C} + s := by
  obtain ⟨C₁, hC₁, h1⟩ := Sa_mom (K := K) (r := r) (by omega) hr
  obtain ⟨C₂, hC₂, h2⟩ := mdl_pop (K := K) (r := r) hK hr
  have hm4 := one_le_m4
  have hk1 : kap ^ 2 ≤ 1 := hk.le
  obtain ⟨B, hB⟩ : ∃ B, B = 4 * (m : ℝ) * (m * C₁) + 4 * (m * r) * (m * r * C₁) + 2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hC40 : 0 ≤ C4 C₂ lam m r := by unfold C4; positivity
  -- the direction of the resampling
  have h34 : 0 < √(1 - kap ^ 2) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨a, ha⟩ : ∃ a, a = -lam / tau := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - kap * a) / √(1 - kap ^ 2) := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := by rw [ha]; exact div_ne_zero (neg_ne_zero.2 hl) ht0.ne'
  have hv : 0 < a ^ 2 + c ^ 2 := by positivity
  have h : kap * a + √(1 - kap ^ 2) * c = 1 := by rw [hc, mul_div_cancel₀ _ h34.ne']; ring
  have hta : tau * a = -lam := by rw [ha, mul_div_cancel₀ _ ht0.ne']
  -- the constants
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + 8 / s := ⟨_, rfl⟩
  have hs8 : 0 < 8 / s := by positivity
  have hM1 : 1 ≤ M := by rw [hM]; linarith
  have hMs : 1 / M ^ 2 ≤ s / 8 := by
    have a1 : 8 / s ≤ M ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hs] at a1
    linarith
  have hla : 0 < |lam| := abs_pos.2 hl
  obtain ⟨W, hW⟩ : ∃ W, W = (M + 1) * √(a ^ 2 + c ^ 2) / |lam| := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨A₁, hA₁⟩ : ∃ A, A = 2 * (1 + B + 2 * lam ^ 2) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A, A = 2 * ((1 + tau ^ 2) + 2 * lam ^ 2) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ A, A = 6 * lam ^ 2 + B := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ A, A = 3 * (2 * lam ^ 2) + C4 C₂ lam m r := ⟨_, rfl⟩
  have hA10 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have hA20 : 0 ≤ A₂ := by rw [hA₂]; positivity
  have hB10 : 0 ≤ B₁ := by rw [hB₁]; positivity
  have hB20 : 0 ≤ B₂ := by rw [hB₂]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (A₁ + W * B₁) + (A₂ + W * B₂) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  refine ⟨max 1 (2 * Q / s), le_max_left _ _, fun b T hb hT H hH 𝒰 _ ν _ C hC => ?_⟩
  have hH1 : 1 ≤ H := (le_max_left _ _).trans hH
  have hH0 : 0 < H := by linarith
  have hQH : Q / H ≤ s / 2 := by
    have a1 : 2 * Q / s ≤ H := (le_max_right _ _).trans hH
    rw [div_le_iff₀ hs] at a1
    rw [div_le_iff₀ hH0]; linarith
  have hd0 : 1 ≤ (K - 1) * b := Nat.mul_pos (by omega) hb
  have hdn : (((K - 1) * b : ℕ) : ℝ) ≤ (K : ℝ) * b := by exact_mod_cast Nat.mul_le_mul_right b (Nat.sub_le K 1)
  have hn := nr_pos hK hb
  have hcw := cw_eq (b := b) hK hb
  obtain ⟨g, hg⟩ : ∃ g, g = (√((K : ℝ) * b) * √(a ^ 2 + c ^ 2))⁻¹ := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  have hg1 : g ^ 2 * (((K : ℝ) * b) * (a ^ 2 + c ^ 2)) = 1 := by
    rw [hg, inv_pow, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hv.le]
    exact inv_mul_cancel₀ (mul_pos hn hv).ne'
  have mpS := mp_smp (K := K) (b := b) (m := m) (r := r) (d := (K - 1) * b) hd kap
  have Md := h2 m hm tau lam ht b ((K - 1) * b) hb hd0 hcw hd kap hk1
  have hS := (h1 m b ((K - 1) * b) hm hb hd0 hdn hd kap tau ht).trans_eq hB.symm
  -- the deployed risk
  have u1 := set_all (m := m) (r := r) (d := (K - 1) * b) hK hb hH0 hl hd h hta hg0.ne' hg1 hM1 ν hC
  have u2 : ∫⁻ f, ENNReal.ofReal (1 - qa hd kap H tau lam (smp hd kap f)) ∂flM K b m r ((K - 1) * b) ≤ ENNReal.ofReal (A₁ / H) := by
    rw [mpS.lintegral_comp (f := fun x => ENNReal.ofReal (1 - qa hd kap H tau lam x))
      (measurable_const.sub (measurable_qa hd kap H tau lam)).ennreal_ofReal, hA₁]
    exact qa_near hK hb hk1 tau lam hH1 hB0 hS
  obtain ⟨u3, u4⟩ := Ra_L1 (hd := hd) hK hb hk1 tau lam hH1 hB0 hS
  have u5 : Integrable (fun f => |Ra hd kap H tau lam (smp hd kap f) - tgt lam kap f|) (flM K b m r ((K - 1) * b)) :=
    mpS.integrable_comp_of_integrable u3
  have u6 : √((K : ℝ) * b) * ∫ f, |Ra hd kap H tau lam (smp hd kap f) - tgt lam kap f| ∂flM K b m r ((K - 1) * b) ≤ B₁ / H := by
    rw [hB₁]
    refine le_trans (le_of_eq ?_) u4
    congr 1
    exact mp_int mpS u3.aestronglyMeasurable
  rw [hg] at u1
  have u7 := u1.trans (add_le_add le_rfl (move_err hn hv hl hM1 hH0 hA10 hB10 u2 (fun f => abs_nonneg _) u5 u6))
  -- the average fold risk, for the complement of the set
  have v1 := set_hard (m := m) (r := r) (d := (K - 1) * b) hK hb hr hcw hT hH0 hl hd h hta hg0.ne' hg1 hM1
    (measurable_tabP hd tau lam kap) (measurable_tgtP lam kap) ν hC.compl
  have v2 : ∫⁻ f, ENNReal.ofReal (1 - slp (popP hd kap m r ((K - 1) * b)) H (Yx (K := K) (b := b) tau) (tx lam) (smp hd kap f))
      ∂flM K b m r ((K - 1) * b) ≤ ENNReal.ofReal (A₂ / H) := by
    have msl : Measurable (slp (popP hd kap m r ((K - 1) * b)) H (Yx (K := K) (b := b) tau) (tx lam)) := measurable_slp Md.mY Md.mt
    rw [mpS.lintegral_comp (f := fun z => ENNReal.ofReal (1 - slp (popP hd kap m r ((K - 1) * b)) H (Yx (K := K) (b := b) tau) (tx lam) z))
      (measurable_const.sub msl).ennreal_ofReal, hA₂]
    exact Md.slp_near hH1 hK hb
  obtain ⟨v3, v4⟩ := Md.Rbar_near (fun x k ζ => phi_x (K := K) (b := b) (m := m) (d := (K - 1) * b) hr H tau lam hT x k ζ)
    (fun x k B ζ => bdd_x (K := K) (b := b) (m := m) (r := r) (d := (K - 1) * b) hH0 tau lam T x k B ζ) hH1 hK hb
  simp only [ta_eq hK hb] at v3 v4
  have v5 : Integrable (fun f => |((specP H tau lam m r ((K - 1) * b) K b).toCV T).Rbar (popP hd kap m r ((K - 1) * b)) (smp hd kap f)
      - tgt lam kap f|) (flM K b m r ((K - 1) * b)) := mpS.integrable_comp_of_integrable v3
  have v6 : √((K : ℝ) * b) * ∫ f, |((specP H tau lam m r ((K - 1) * b) K b).toCV T).Rbar (popP hd kap m r ((K - 1) * b)) (smp hd kap f)
      - tgt lam kap f| ∂flM K b m r ((K - 1) * b) ≤ B₂ / H := by
    rw [hB₂]
    refine le_trans (le_of_eq ?_) v4
    congr 1
    exact mp_int mpS v3.aestronglyMeasurable
  rw [hg] at v1
  have v7 := v1.trans (add_le_add le_rfl (move_err hn hv hl hM1 hH0 hA20 hB20 v2 (fun f => abs_nonneg _) v5 v6))
  -- pass to real numbers
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (flM K b m r ((K - 1) * b)).prod ν := ⟨_, rfl⟩
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  rw [← hμ] at u7 v7 ⊢
  have real : ∀ {X Y : Set (Fl K b m r ((K - 1) * b) × 𝒰)} {e : ℝ}, 0 ≤ e → μ X ≤ μ Y + ENNReal.ofReal e → μ.real X ≤ μ.real Y + e := by
    intro X Y e he hXY
    have a1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hXY
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he] at a1
    exact a1
  rw [← hW] at u7 v7
  have w1 := real (by positivity) u7
  have w2 := real (by positivity) v7
  have mt : Measurable fun w : Fl K b m r ((K - 1) * b) × 𝒰 => (tab hd tau lam kap w.1, w.2) :=
    ((measurable_tabP hd tau lam kap).comp measurable_fst).prodMk measurable_snd
  have mg1 : Measurable fun w : Fl K b m r ((K - 1) * b) × 𝒰 => tgt lam kap w.1 := (measurable_tgtP lam kap).comp measurable_fst
  have mR1 : Measurable fun w : Fl K b m r ((K - 1) * b) × 𝒰 =>
      ((specP H tau lam m r ((K - 1) * b) K b).toCV T).Rbar (popP hd kap m r ((K - 1) * b)) (smp hd kap w.1) :=
    (measurable_Rbarx _ _).comp (mpS.measurable.comp measurable_fst)
  have c1 := probReal_compl_eq_one_sub (μ := μ) ((mt.prodMk mR1) hC)
  have c2 := probReal_compl_eq_one_sub (μ := μ) ((mt.prodMk mg1) hC)
  have w3 : 1 - μ.real {w | ((tab hd tau lam kap w.1, w.2),
        ((specP H tau lam m r ((K - 1) * b) K b).toCV T).Rbar (popP hd kap m r ((K - 1) * b)) (smp hd kap w.1)) ∈ C}
      ≤ 1 - μ.real {w | ((tab hd tau lam kap w.1, w.2), tgt lam kap w.1) ∈ C} + (1 / M ^ 2 + (A₂ + W * B₂) / H) :=
    (le_of_eq c1.symm).trans (w2.trans (add_le_add (le_of_eq c2) le_rfl))
  have w4 : (A₁ + W * B₁) / H + (A₂ + W * B₂) / H = Q / H := by rw [hQ]; ring
  linarith

end
end PolyPrice.Train
