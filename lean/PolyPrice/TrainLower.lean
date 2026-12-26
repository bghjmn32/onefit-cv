import PolyPrice.TrainSet
import PolyPrice.TrainTrans
import PolyPrice.SetRead
import PolyPrice.SameD
/-! # Lower bound: reading only the loss table costs the factor `√(1+c)` -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet PolyPrice
universe v

/-- The degree: `r = 1` for one step, `r = K - 1` for two or more steps. -/
def rT (K T : ℕ) : ℕ := if T = 1 then 1 else K - 1

lemma one_le_rT {K : ℕ} (hK : 2 ≤ K) (T : ℕ) : 1 ≤ rT K T := by
  unfold rT; split_ifs <;> omega

lemma stp_rT {K T : ℕ} (hT : 1 ≤ T) : stp (rT K T) ≤ T := by
  unfold rT
  split_ifs with h
  · subst h; exact le_of_eq rfl
  · exact (stp_le _).trans (by omega)

lemma cr_rT {K : ℕ} (hK : 2 ≤ K) (T : ℕ) : cr K (rT K T) = if T = 1 then 1 else muLim K := by
  unfold rT
  split_ifs with h
  · unfold cr; simp
  · unfold cr muLim
    rw [show K - 1 - 1 = K - 2 by omega, Nat.cast_sub (by omega), Nat.cast_one]

lemma cr_nonneg {K : ℕ} (hK : 2 ≤ K) (r : ℕ) : 0 ≤ cr K r := by
  have h : (2 : ℝ) ≤ K := by exact_mod_cast hK
  unfold cr
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)

lemma kE_mem {K : ℕ} (hK : 2 ≤ K) (r : ℕ) (tau : ℝ) : 0 ≤ kE K r tau ∧ kE K r tau ≤ 1 := by
  have h := cr_nonneg hK r
  have h2 := sq_nonneg tau
  unfold kE
  exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩

/-- Leading term of the width. -/
noncomputable def Gw (α c x : ℝ) : ℝ := √(1 + c) * zq ((α + x) / 2) - x

lemma choose_x {α c ε : ℝ} (h0 : 0 < α) (h1 : α < 1) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ x, 0 < x ∧ x < 1 ∧ x < ε / 2 ∧ α + x < 1 ∧ 0 < Gw α c x ∧
      (√(1 + c) - ε) * zq (α / 2) * √(1 + 2 * x) < Gw α c x := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have c1 : ContinuousAt (Gw α c) 0 := by
    have hq : ContinuousAt (fun x : ℝ => zq ((α + x) / 2)) 0 := by
      refine ContinuousAt.comp (g := zq) (f := fun x : ℝ => (α + x) / 2) ?_ (by fun_prop)
      simp only [add_zero]
      exact zq_continuousAt (by linarith) (by linarith)
    unfold Gw
    exact (continuousAt_const.mul hq).sub continuousAt_id
  have e0 : Gw α c 0 = √(1 + c) * zq (α / 2) := by unfold Gw; simp
  have c2 : ContinuousAt (fun x : ℝ => (√(1 + c) - ε) * zq (α / 2) * √(1 + 2 * x)) 0 := by fun_prop
  have hs : 0 < √(1 + c) := Real.sqrt_pos.2 (by linarith)
  have t1 : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < Gw α c x := c1.eventually (lt_mem_nhds (by rw [e0]; positivity))
  have t2 : ∀ᶠ x in 𝓝 (0 : ℝ), (√(1 + c) - ε) * zq (α / 2) * √(1 + 2 * x) < Gw α c x := by
    refine c2.eventually_lt c1 ?_
    rw [e0]; simp only [mul_zero, add_zero, Real.sqrt_one, mul_one]
    nlinarith
  have t3 : ∀ᶠ x in 𝓝 (0 : ℝ), x < 1 := gt_mem_nhds one_pos
  have t6 : ∀ᶠ x in 𝓝 (0 : ℝ), x < ε / 2 := gt_mem_nhds (half_pos hε)
  have t4 : ∀ᶠ x in 𝓝 (0 : ℝ), α + x < 1 := by
    have : ContinuousAt (fun x : ℝ => α + x) 0 := by fun_prop
    exact this.eventually (gt_mem_nhds (by simpa using h1))
  have t5 := ((t1.and t2).and ((t3.and t6).and t4)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨x, ⟨⟨a1, a2⟩, ⟨a3, a6⟩, a4⟩, a5⟩ := (t5.and self_mem_nhdsWithin).exists
  exact ⟨x, a5, a3, a6, a4, a1, a2⟩

lemma final_num {α c ε x n D V : ℝ} (h0 : 0 < α) (_h1 : α < 1) (hc : 0 ≤ c) (hx : 0 < x) (hαx : α + x < 1)
    (hF : 0 < Gw α c x) (hG : (√(1 + c) - ε) * zq (α / 2) * √(1 + 2 * x) < Gw α c x) (hn : 0 < n) (hD : D ≤ 1 + 2 * x) (hV : 1 + c ≤ V) :
    (√(1 + c) - ε) * (2 * zq (α / 2) * √(D / n)) ≤ 2 * √(V / n) * zq ((α + x) / 2) - 2 * (x / √n) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hzx : 0 < zq ((α + x) / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hsn : 0 < √n := Real.sqrt_pos.2 hn
  have e2 : √(V / n) = √V / √n := Real.sqrt_div (by linarith) n
  have h2 : 2 / √n * Gw α c x ≤ 2 * √(V / n) * zq ((α + x) / 2) - 2 * (x / √n) := by
    rw [e2]
    have h3 : √(1 + c) * zq ((α + x) / 2) ≤ √V * zq ((α + x) / 2) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hV) hzx.le
    have h4 : 2 / √n * Gw α c x ≤ 2 / √n * (√V * zq ((α + x) / 2) - x) :=
      mul_le_mul_of_nonneg_left (by unfold Gw; linarith) (by positivity)
    refine h4.trans (le_of_eq ?_)
    ring
  refine le_trans ?_ h2
  have hD' : √(D / n) ≤ √(1 + 2 * x) / √n := by
    rw [← Real.sqrt_div (by linarith)]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hD hn.le)
  rcases le_total 0 (√(1 + c) - ε) with hs | hs
  · calc (√(1 + c) - ε) * (2 * zq (α / 2) * √(D / n)) ≤ (√(1 + c) - ε) * (2 * zq (α / 2) * (√(1 + 2 * x) / √n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD' (by positivity)) hs
      _ = 2 / √n * ((√(1 + c) - ε) * zq (α / 2) * √(1 + 2 * x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG.le (by positivity)
  · have h5 : (√(1 + c) - ε) * (2 * zq (α / 2) * √(D / n)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs (by positivity)
    exact h5.trans (by positivity)

section
variable {K : ℕ}

/-- The hard example at sample size `b`: feature dimension `(K-1) b`, correlation `1/2` on the
hard side and `κE` on the easy side. -/
noncomputable def duoP (hK : 2 ≤ K) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) {κE : ℝ} (hκ : κE ^ 2 ≤ 1) (T m r : ℕ)
    {b : ℕ} (hb : 2 ≤ b) : Duo (tabK K T m r hK hH lam) b where
  two_le_b := hb
  Z := Zp m r ((K - 1) * b)
  Θ := Tp m r ((K - 1) * b)
  E := Ep m r
  S := specP H tau lam m r ((K - 1) * b) K b
  PH := popP true (1 / 2) m r ((K - 1) * b)
  PE := popP false κE m r ((K - 1) * b)
  hypH := hyp_all hK (by omega) hH tau lam true (by norm_num) T m r
    (by exact_mod_cast Nat.mul_le_mul_right b (Nat.sub_le K 1))
  hypE := hyp_all hK (by omega) hH tau lam false hκ T m r
    (by exact_mod_cast Nat.mul_le_mul_right b (Nat.sub_le K 1))
  trainLoss := fun _ => Psi
  isGrad := fun _ e => hasGradientAt_Psi e
  fullBatch := fun _ _ _ => rfl
  sameInit := fun _ _ => rfl
  noMomentum := fun _ => rfl
  noDecay := fun _ => ⟨rfl, rfl⟩

lemma measurable_tabP {m r d b : ℕ} (hd : Bool) (tau lam kap : ℝ) :
    Measurable (tab hd tau lam kap : Fl K b m r d → Pt K b → ℝ) := by
  refine Measurable.of_eval fun p => ?_
  have h1 : ∀ (h : Fin m) (s : Fin r) (k : Fin K) (q : Pt K b), Measurable fun f : Fl K b m r d => yy f h s k q := fun h s k q => by
    unfold yy wv dot; fun_prop
  have h2 : ∀ (h : Fin m) (s : Fin r) (k : Fin K) (j : Fin d), Measurable fun f : Fl K b m r d => vv f h s k j := fun h s k j => by
    unfold vv
    refine (Finset.measurable_fun_sum _ fun a _ => ?_).const_mul _
    exact ((by fun_prop : Measurable fun f : Fl K b m r d => f.2.1 h a).mul
      (Finset.measurable_fun_prod _ fun s' _ => h1 h s' k a)).mul (by fun_prop)
  have h3 : ∀ (h : Fin m) (s : Fin r) (j : Fin d), Measurable fun f : Fl K b m r d => bev hd f (h, s) p j := fun h s j => by
    unfold bev; cases hd <;> fun_prop
  have h4 : ∀ h : Fin m, Measurable fun f : Fl K b m r d => ∏ s, yy f h s p.1 p := fun h =>
    Finset.measurable_fun_prod _ fun s _ => h1 h s p.1 p
  have h5 : ∀ (h : Fin m) (s : Fin r), Measurable fun f : Fl K b m r d => dot (vv f h s p.1) (bev hd f (h, s) p) := fun h s => by
    unfold dot
    exact Finset.measurable_fun_sum _ fun j _ => (h2 h s p.1 j).mul (h3 h s j)
  have h6 : ∀ h : Fin m, Measurable fun f : Fl K b m r d =>
      f.2.1 h p * ∏ s, yy f h s p.1 p + ∑ s, dot (vv f h s p.1) (bev hd f (h, s) p) := fun h =>
    ((by fun_prop : Measurable fun f : Fl K b m r d => f.2.1 h p).mul (h4 h)).add
      (Finset.measurable_fun_sum _ fun s _ => h5 h s)
  have h7 : Measurable fun f : Fl K b m r d => (√(((r : ℝ) + 1) * m))⁻¹ *
      ∑ h, (f.2.1 h p * ∏ s, yy f h s p.1 p + ∑ s, dot (vv f h s p.1) (bev hd f (h, s) p)) :=
    (Finset.measurable_fun_sum _ fun h _ => h6 h).const_mul _
  have h8 : Measurable fun f : Fl K b m r d => tau * f.2.2.1 p := by fun_prop
  have h9 : Measurable fun f : Fl K b m r d => lam * tk p.1 (rh kap f) := by unfold tk rh; fun_prop
  exact (h7.add h8).add h9

lemma measurable_tgtP {m r d b : ℕ} (lam kap : ℝ) : Measurable (tgt lam kap : Fl K b m r d → ℝ) := by
  unfold tgt mn rh; fun_prop

lemma measurable_tblx {Z : Type*} [MeasurableSpace Z] {b : ℕ} (A : CVArray Z K b) :
    Measurable fun (x : Pt K b → Z) p => A.loss x p ∅ := Measurable.of_eval fun p => A.measurable_loss p ∅

lemma measurable_Rbarx {Z : Type*} [MeasurableSpace Z] {b : ℕ} (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] :
    Measurable (A.Rbar P) := by
  unfold CVArray.Rbar
  exact (Finset.measurable_fun_sum _ fun k _ => A.measurable_risk P k ∅).div_const _

lemma measurable_sqv {ι : Type*} (H : ℝ) : Measurable fun (e : ι → ℝ) p => sq H (e p) :=
  Measurable.of_eval fun p => (measurable_sq H).comp (measurable_pi_apply p)

end

lemma exists_H {M y : ℝ} (hM : 0 ≤ M) (hy : 0 < y) : ∃ H : ℝ, 1 ≤ H ∧ M / H ≤ y := by
  refine ⟨1 + M / y, by have : 0 ≤ M / y := by positivity
                        linarith, ?_⟩
  have h0 : 0 < 1 + M / y := by positivity
  rw [div_le_iff₀ h0, mul_add, mul_one, mul_div_cancel₀ _ hy.ne']
  linarith

lemma hard_move {K : ℕ} (hK : 2 ≤ K) {m r b T : ℕ} (hb : 1 ≤ b) (hr : 1 ≤ r) (hstp : stp r ≤ T) {x H C₄ C₅ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hH : 1 ≤ H)
    (hmd : Mdl (popP true (1 / 2) m r ((K - 1) * b)) (Yx (K := K) (b := b) x) (tx (lamC K r x)) C₅ (2 * lamC K r x ^ 2) (1 + x ^ 2))
    (hint : Integrable (fun f => |((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).Rbar (popP true (1 / 2) m r ((K - 1) * b))
          (smp true (1 / 2) f) - tgt (lamC K r x) (1 / 2) f|) (flM K b m r ((K - 1) * b)))
    (herr : √((K : ℝ) * b) * ∫ f, |((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).Rbar (popP true (1 / 2) m r ((K - 1) * b))
          (smp true (1 / 2) f) - tgt (lamC K r x) (1 / 2) f| ∂flM K b m r ((K - 1) * b) ≤ (6 * lamC K r x ^ 2 + C₄) / H)
    {a c : ℝ} (ha : a = -lamC K r x / x) (hc : c = (1 - a / 2) / √(1 - (1 / 2) ^ 2))
    (y1 : 2 * ((1 + x ^ 2) + 2 * lamC K r x ^ 2) / H ≤ x / 16)
    (y2 : (4 / x + 1) * √(a ^ 2 + c ^ 2) / |lamC K r x| * (6 * lamC K r x ^ 2 + C₄) / H ≤ x / 16)
    {𝒰 : Type*} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] {C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    ((flM K b m r ((K - 1) * b)).prod ν) {w | ((tab true x (lamC K r x) (1 / 2) w.1, w.2),
        ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).Rbar (popP true (1 / 2) m r ((K - 1) * b)) (smp true (1 / 2) w.1)) ∈ C}
      ≤ ((flM K b m r ((K - 1) * b)).prod ν) {w | ((tab true x (lamC K r x) (1 / 2) w.1, w.2), tgt (lamC K r x) (1 / 2) w.1) ∈ C}
        + ENNReal.ofReal (x / 4) := by
  have hH0 : 0 < H := by linarith
  have hn := nr_pos hK hb
  have hsn : 0 < √((K : ℝ) * b) := Real.sqrt_pos.2 hn
  have hcr := cr_nonneg hK r
  obtain ⟨l, hl⟩ : ∃ l, l = lamC K r x := ⟨_, rfl⟩
  have hl0 : l ≠ 0 := by
    rw [hl]; unfold lamC
    have h1 : 0 < 1 + x ^ 2 + cr K r := by positivity
    exact div_ne_zero (by nlinarith) hx.ne'
  rw [← hl] at hmd hint herr ha y1 y2 ⊢
  have ha0 : a ≠ 0 := by rw [ha]; exact div_ne_zero (neg_ne_zero.2 hl0) hx.ne'
  have hs : 0 < a ^ 2 + c ^ 2 := by positivity
  have hss : 0 < √(a ^ 2 + c ^ 2) := Real.sqrt_pos.2 hs
  have h34 : 0 < √(1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.2 (by norm_num)
  have h : (1 / 2 : ℝ) * a + √(1 - (1 / 2 : ℝ) ^ 2) * c = 1 := by
    rw [hc, mul_div_cancel₀ _ h34.ne']; ring
  have hta : x * a = -l := by rw [ha, mul_div_cancel₀ _ hx.ne']
  obtain ⟨g, hg⟩ : ∃ g, g = (√((K : ℝ) * b) * √(a ^ 2 + c ^ 2))⁻¹ := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  have hg1 : g ^ 2 * (((K : ℝ) * b) * (a ^ 2 + c ^ 2)) = 1 := by
    rw [hg, inv_pow, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hs.le]
    exact inv_mul_cancel₀ (mul_pos hn hs).ne'
  have hM : 1 ≤ 4 / x := by rw [le_div_iff₀ hx]; linarith
  have key := set_hard (m := m) (r := r) (d := (K - 1) * b) hK hb hr (cw_eq (b := b) hK hb) hstp hH0 hl0 true h hta hg0.ne' hg1 hM
    (measurable_tabP true x l (1 / 2)) (measurable_tgtP l (1 / 2)) ν hC
  refine key.trans (add_le_add_right ?_ _)
  have mpS := mp_smp (K := K) (b := b) (m := m) (r := r) (d := (K - 1) * b) true (1 / 2)
  have e1 : ∫⁻ f, ENNReal.ofReal (1 - slp (popP true (1 / 2) m r ((K - 1) * b)) H (Yx (K := K) (b := b) x) (tx l) (smp true (1 / 2) f))
      ∂flM K b m r ((K - 1) * b) ≤ ENNReal.ofReal (x / 16) := by
    have msl : Measurable (slp (popP true (1 / 2) m r ((K - 1) * b)) H (Yx (K := K) (b := b) x) (tx l)) :=
      measurable_slp hmd.mY hmd.mt
    rw [mpS.lintegral_comp (f := fun z => ENNReal.ofReal (1 - slp (popP true (1 / 2) m r ((K - 1) * b)) H (Yx (K := K) (b := b) x) (tx l) z))
      (measurable_const.sub msl).ennreal_ofReal]
    exact (hmd.slp_near hH hK hb).trans (ENNReal.ofReal_le_ofReal y1)
  have e2 : ENNReal.ofReal (1 / (4 / x) ^ 2) ≤ ENNReal.ofReal (x / 16) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_pow, one_div_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have e3 : ENNReal.ofReal ((4 / x + 1) / |l * g|) * ∫⁻ f, ENNReal.ofReal
      |((specP H x l m r ((K - 1) * b) K b).toCV T).Rbar (popP true (1 / 2) m r ((K - 1) * b)) (smp true (1 / 2) f) - tgt l (1 / 2) f|
        ∂flM K b m r ((K - 1) * b) ≤ ENNReal.ofReal (x / 16) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun f => abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ y2)
    obtain ⟨J, hJ⟩ : ∃ J, J = ∫ f, |((specP H x l m r ((K - 1) * b) K b).toCV T).Rbar (popP true (1 / 2) m r ((K - 1) * b))
        (smp true (1 / 2) f) - tgt l (1 / 2) f| ∂flM K b m r ((K - 1) * b) := ⟨_, rfl⟩
    rw [← hJ] at herr ⊢
    have hla : 0 < |l| := abs_pos.2 hl0
    have e : (4 / x + 1) / |l * g| * J = (4 / x + 1) * √(a ^ 2 + c ^ 2) / |l| * (√((K : ℝ) * b) * J) := by
      rw [abs_mul, abs_of_pos hg0, hg]
      field_simp
    rw [e]
    have hA : 0 ≤ (4 / x + 1) * √(a ^ 2 + c ^ 2) / |l| := by positivity
    exact (mul_le_mul_of_nonneg_left herr hA).trans (le_of_eq (mul_div_assoc _ _ _).symm)
  calc _ ≤ ENNReal.ofReal (x / 16) + ENNReal.ofReal (x / 16) + ENNReal.ofReal (x / 16) := add_le_add (add_le_add e1 e2) e3
    _ = ENNReal.ofReal (x / 16 + x / 16 + x / 16) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (x / 4) := ENNReal.ofReal_le_ofReal (by linarith)

theorem lower_params (core : CoreStmt) (var : VarStmt) (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hε : 0 < ε) :
    ∃ (m r : ℕ) (H : ℝ) (hH : 0 < H) (tau lam κE : ℝ) (hκ : κE ^ 2 ≤ 1) (δ : ℝ), 0 < δ ∧ ∀ b (hb : 2 ≤ b),
      (|(duoP hK hH tau lam hκ T m r hb).dH - 1| ≤ ε ∧ |(duoP hK hH tau lam hκ T m r hb).dE - 1| ≤ ε ∧
        |(duoP hK hH tau lam hκ T m r hb).s2H - (1 + if T = 1 then 1 else muLim K)| ≤ ε ∧
        |(duoP hK hH tau lam hκ T m r hb).s2E - 1| ≤ ε) ∧
      (1 ≤ (duoP hK hH tau lam hκ T m r hb).s2H ∧ 1 ≤ (duoP hK hH tau lam hκ T m r hb).s2E ∧
        1 ≤ (duoP hK hH tau lam hκ T m r hb).dE ∧
        |(duoP hK hH tau lam hκ T m r hb).s2E - (duoP hK hH tau lam hκ T m r hb).dE| ≤ ε) ∧
      (∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)),
        MeasurableSet C → 1 - α - δ ≤ tableSetCover (duoP hK hH tau lam hκ T m r hb).hard ν C →
          ENNReal.ofReal ((√(1 + if T = 1 then 1 else muLim K) - ε)
              * (2 * zq (α / 2) * √((duoP hK hH tau lam hκ T m r hb).dE / ((K : ℝ) * b))))
            ≤ tableSetSize (duoP hK hH tau lam hκ T m r hb).easy ν C) ∧
      TableAlike.{v} (duoP hK hH tau lam hκ T m r hb) ε ∧
      (duoP hK hH tau lam hκ T m r hb).dH = (duoP hK hH tau lam hκ T m r hb).dE := by
  rw [← cr_rT hK T]
  have hr := one_le_rT hK T
  have hstp := stp_rT (K := K) hT
  obtain ⟨r, hrd⟩ : ∃ r, r = rT K T := ⟨_, rfl⟩
  rw [← hrd] at hr hstp ⊢
  have hc := cr_nonneg hK r
  obtain ⟨x, hx, hx1, hxε, hαx, hF, hG⟩ := choose_x hα hα1 hc hε
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.le hx1.le
  have hx3 : x ^ 2 ≤ x := by nlinarith
  obtain ⟨m, hm, hcore⟩ := core K r hK hr x hx hx1.le (x / 4) (by positivity)
  obtain ⟨C₄, hC0, hst⟩ := stat_all var hK hr hm hx2 (lamC K r x)
  obtain ⟨C₅, -, hmd⟩ := mdl_pop hK hr
  obtain ⟨hk0, hk1⟩ := kE_mem hK r x
  have hk2 : kE K r x ^ 2 ≤ 1 := pow_le_one₀ hk0 hk1
  obtain ⟨a, ha⟩ : ∃ a, a = -lamC K r x / x := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = (1 - a / 2) / √(1 - (1 / 2 : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨M₁, hM1⟩ : ∃ M, M = (1 + x ^ 2 + 32 * C₄) + (1 + x ^ 2 + cr K r + 32 * K * C₄) := ⟨_, rfl⟩
  obtain ⟨M₂, hM2⟩ : ∃ M, M = 2 * ((1 + x ^ 2) + 2 * lamC K r x ^ 2) := ⟨_, rfl⟩
  obtain ⟨M₃, hM3⟩ : ∃ M, M = (4 / x + 1) * √(a ^ 2 + c ^ 2) / |lamC K r x| * (6 * lamC K r x ^ 2 + C₄) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = min (x ^ 2 / 16) (ε / 4) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hM10 : 0 ≤ M₁ := by rw [hM1]; positivity
  have hM20 : 0 ≤ M₂ := by rw [hM2]; positivity
  have hM30 : 0 ≤ M₃ := by rw [hM3]; positivity
  obtain ⟨H, hH1, hHy⟩ := exists_H (M := M₁ + M₂ + M₃) (by positivity) hy0
  have hH0 : 0 < H := by linarith
  have y0 : y ≤ x ^ 2 / 16 := hy ▸ min_le_left _ _
  have y1 : y ≤ x / 16 := by linarith
  have y3 : y ≤ ε / 4 := hy ▸ min_le_right _ _
  have hKC : 0 ≤ 32 * (K : ℝ) * C₄ := by positivity
  have hxx := sq_nonneg x
  have b2 : (1 + x ^ 2 + 32 * C₄) / H ≤ y := (div_le_div_of_nonneg_right (by linarith) hH0.le).trans hHy
  have b3 : (sTar true K r x + 32 * K * C₄) / H ≤ y := by
    refine (div_le_div_of_nonneg_right ?_ hH0.le).trans hHy
    unfold sTar; rw [ite_eq_left rfl]; linarith
  have b4 : (sTar false K r x + 32 * K * C₄) / H ≤ y := by
    refine (div_le_div_of_nonneg_right ?_ hH0.le).trans hHy
    unfold sTar; rw [ite_eq_right (by simp)]; linarith
  have b5 : 2 * ((1 + x ^ 2) + 2 * lamC K r x ^ 2) / H ≤ x / 16 := by
    rw [← hM2]; exact ((div_le_div_of_nonneg_right (by linarith) hH0.le).trans hHy).trans y1
  have b6 : (4 / x + 1) * √(a ^ 2 + c ^ 2) / |lamC K r x| * (6 * lamC K r x ^ 2 + C₄) / H ≤ x / 16 := by
    rw [← hM3]; exact ((div_le_div_of_nonneg_right (by linarith) hH0.le).trans hHy).trans y1
  refine ⟨m, r, H, hH0, x, lamC K r x, kE K r x, hk2, x / 4, by positivity, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := by omega
  obtain ⟨p1, p2, p3, p4⟩ := hst b T hb1 hstp true (1 / 2) (by norm_num) (by norm_num) H hH1
  obtain ⟨q1, q2, -, -⟩ := hst b T hb1 hstp false (kE K r x) hk0 hk1 H hH1
  have hcw := cw_eq (b := b) hK hb1
  have hn := nr_pos hK hb1
  have p1' := abs_le.1 (p1.trans b3)
  have p2' := abs_le.1 (p2.trans b2)
  have q1' := abs_le.1 (q1.trans b4)
  have q2' := abs_le.1 (q2.trans b2)
  have sT : sTar true K r x = 1 + x ^ 2 + cr K r := by unfold sTar; rw [ite_eq_left rfl]
  have sF : sTar false K r x = 1 + x ^ 2 := by unfold sTar; rw [ite_eq_right (by simp), add_zero]
  rw [sT] at p1'
  rw [sF] at q1'
  obtain ⟨s2H, e1⟩ : ∃ s, s = ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).s2 (popP true (1 / 2) m r ((K - 1) * b)) := ⟨_, rfl⟩
  obtain ⟨dH, e2⟩ : ∃ s, s = ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).Dn (popP true (1 / 2) m r ((K - 1) * b)) := ⟨_, rfl⟩
  obtain ⟨s2E, e3⟩ : ∃ s, s = ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).s2 (popP false (kE K r x) m r ((K - 1) * b)) := ⟨_, rfl⟩
  obtain ⟨dE, e4⟩ : ∃ s, s = ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T).Dn (popP false (kE K r x) m r ((K - 1) * b)) := ⟨_, rfl⟩
  rw [← e1] at p1'
  rw [← e2] at p2'
  rw [← e3] at q1'
  rw [← e4] at q2'
  have f1 : (duoP hK hH0 x (lamC K r x) hk2 T m r hb).s2H = s2H := e1.symm
  have f2 : (duoP hK hH0 x (lamC K r x) hk2 T m r hb).dH = dH := e2.symm
  have f3 : (duoP hK hH0 x (lamC K r x) hk2 T m r hb).s2E = s2E := e3.symm
  have f4 : (duoP hK hH0 x (lamC K r x) hk2 T m r hb).dE = dE := e4.symm
  have f5 : dH = dE := by
    rw [e2, e4]
    exact Dn_same hr H x (lamC K r x) hstp true false (by norm_num) hk2
  rw [f1, f2, f3, f4]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, f5⟩
  · rw [abs_le]; constructor <;> linarith [p2'.1, p2'.2]
  · rw [abs_le]; constructor <;> linarith [q2'.1, q2'.2]
  · rw [abs_le]; constructor <;> linarith [p1'.1, p1'.2]
  · rw [abs_le]; constructor <;> linarith [q1'.1, q1'.2]
  · linarith [p1'.1]
  · linarith [q1'.1]
  · linarith [q2'.1]
  · rw [abs_le]; constructor <;> linarith [q1'.1, q1'.2, q2'.1, q2'.2]
  · intro 𝒰 _ ν _ C hC hcov
    obtain ⟨Q, hQ, tvE, tvH⟩ := hcore b ((K - 1) * b) hb1 le_rfl
    have hV0 : 0 < (1 + x ^ 2 + cr K r) / ((K : ℝ) * b) := by positivity
    have hd1 : 1 ≤ (K - 1) * b := by
      have : 1 ≤ K - 1 := by omega
      exact Nat.mul_pos this hb1
    have mgn : Measurable (mn : (Pt K b → ℝ) → ℝ) := by unfold mn; fun_prop
    have hcov' : 1 - (α + x / 4) ≤ tableSetCover (duoP hK hH0 x (lamC K r x) hk2 T m r hb).hard ν C := by linarith
    have mC1 : MeasurableSet {w : ((Pt K b → ℝ) × 𝒰) × ℝ | (((fun p => sq H (w.1.1 p)), w.1.2), w.2) ∈ C} :=
      (((((measurable_sqv H).comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk
        measurable_snd) : Measurable _) hC
    have hmove := hard_move (T := T) hK hb1 hr hstp hx hx1 hH1
      (hmd m hm x (lamC K r x) hx2 b ((K - 1) * b) hb1 hd1 hcw true (1 / 2) (by norm_num)) p3 p4 ha hcd b5 b6 ν mC1
    have key := lower_move (mp_smp (K := K) (b := b) (m := m) (r := r) (d := (K - 1) * b) true (1 / 2))
      (mp_smp (K := K) (b := b) (m := m) (r := r) (d := (K - 1) * b) false (kE K r x))
      (measurable_tblx ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T))
      (measurable_tblx ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T))
      (measurable_Rbarx ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T) (popP true (1 / 2) m r ((K - 1) * b)))
      (measurable_tabP true x (lamC K r x) (1 / 2)) (measurable_tabP false x (lamC K r x) (kE K r x))
      (measurable_tgtP (lamC K r x) (1 / 2)) (measurable_sqv H)
      (fun f => funext fun p => loss_eq hr hcw H x (lamC K r x) true (1 / 2) hstp f p)
      (fun f => funext fun p => loss_eq hr hcw H x (lamC K r x) false (kE K r x) hstp f p)
      mgn (Real.toNNReal_pos.2 hV0).ne' tvE tvH ν (δ := x / 4) (by positivity) hC hmove hcov'
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
    rw [Real.coe_toNNReal _ hV0.le, show α + x / 4 + x / 4 + x / 4 + x / 4 = α + x by ring]
    have h := final_num hα hα1 hc hx hαx hF hG hn (D := dE) (V := 1 + x ^ 2 + cr K r) (by linarith [q2'.2]) (by linarith)
    have h0 : 0 ≤ 2 * (x / √((K : ℝ) * b)) := by positivity
    linarith
  · intro 𝒰 _ ν _ W hW
    obtain ⟨Q, hQ, tvE, tvH⟩ := hcore b ((K - 1) * b) hb1 le_rfl
    have mgn : Measurable (mn : (Pt K b → ℝ) → ℝ) := by unfold mn; fun_prop
    have key := alike_move (mp_smp (K := K) (b := b) (m := m) (r := r) (d := (K - 1) * b) true (1 / 2))
      (mp_smp (K := K) (b := b) (m := m) (r := r) (d := (K - 1) * b) false (kE K r x))
      (measurable_tblx ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T))
      (measurable_tblx ((specP H x (lamC K r x) m r ((K - 1) * b) K b).toCV T))
      (measurable_tabP true x (lamC K r x) (1 / 2)) (measurable_tabP false x (lamC K r x) (kE K r x))
      (measurable_tgtP (lamC K r x) (1 / 2)) (measurable_sqv H)
      (fun f => funext fun p => loss_eq hr hcw H x (lamC K r x) true (1 / 2) hstp f p)
      (fun f => funext fun p => loss_eq hr hcw H x (lamC K r x) false (kE K r x) hstp f p)
      mgn tvE tvH ν hW
    exact key.trans (by linarith)

end PolyPrice.Train
