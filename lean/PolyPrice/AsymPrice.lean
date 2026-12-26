import PolyPrice.AsymPath
import PolyPrice.Price
/-! # Without symmetry of the training, the price is exactly `√K` -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PolyPrice
open CVNet
open PriceOfTable (zq zq_pos_iff muLim)
universe u v

/-- Mini-batch gradient descent with batches fixed by sample index and step size constantly 1,
one algorithm shared by the `K` folds: one initial value, no momentum, no decay, batches and
sample weights as in `ByIndex γ` (the samples of fold `j` always carry the same weight `ω j ∈ [1,
1+γ]`), and every step uses the gradient of some pointwise training loss. -/
def SteadyByIndex (γ : ℝ) {κ : Const} (I : Inst.{u} κ) : Prop :=
  ((∀ k k', I.S.init k = I.S.init k') ∧ ByIndex γ I.S.wt) ∧
    (∀ t, I.S.lr t = 1 ∧ I.S.keep t = 1 ∧ I.S.mom t = 0 ∧ I.S.ext t = 0) ∧
    ∃ L : I.Z → I.E → ℝ, ∀ z e, @HasGradientAt ℝ I.E _ _ _ (FiniteDimensional.completeSpace ℝ I.E) (L z) (I.S.grad z e) e

/-- The interval `R̂ ± z_{α/2}√(K D̂/n)`, which reads only the last loss table; `D̂` is the
average within-fold sample variance. -/
noncomputable def anyMethod (κ : Const) (α : ℝ) : Method κ where
  𝒰 := fun _ => Unit
  ν := fun _ => Measure.dirac ()
  C := fun _ => Between (fun q => NetPrice.loT (zq (α / 2)) (κ.K : ℝ) (q.1 (Fin.last κ.T), q.2))
    (fun q => NetPrice.hiT (zq (α / 2)) (κ.K : ℝ) (q.1 (Fin.last κ.T), q.2))
  mC := fun _ => measurableSet_between ((NetPrice.measurable_loT (zq (α / 2)) (κ.K : ℝ)).comp measurable_last)
    ((NetPrice.measurable_hiT (zq (α / 2)) (κ.K : ℝ)).comp measurable_last)

lemma any_last (κ : Const) (α : ℝ) : (anyMethod κ α).LastOnly := by
  intro b q q' r h1 h2
  show (NetPrice.loT _ _ (q.1 (Fin.last κ.T), q.2) ≤ r ∧ r ≤ NetPrice.hiT _ _ (q.1 (Fin.last κ.T), q.2)) ↔
    (NetPrice.loT _ _ (q'.1 (Fin.last κ.T), q'.2) ≤ r ∧ r ≤ NetPrice.hiT _ _ (q'.1 (Fin.last κ.T), q'.2))
  rw [h1, h2]

lemma any_interval (κ : Const) (α : ℝ) : (anyMethod κ α).IsInterval := fun _ =>
  ⟨_, _, (NetPrice.measurable_loT (zq (α / 2)) (κ.K : ℝ)).comp measurable_last,
    (NetPrice.measurable_hiT (zq (α / 2)) (κ.K : ℝ)).comp measurable_last, rfl⟩

lemma any_cover {κ : Const} (α : ℝ) (I : Inst.{0} κ) : setCover I ((anyMethod κ α).ν I.b) ((anyMethod κ α).C I.b)
    = NetPrice.tableCover I (Measure.dirac ()) (NetPrice.loT (zq (α / 2)) (κ.K : ℝ) : _ × Unit → ℝ)
      (NetPrice.hiT (zq (α / 2)) (κ.K : ℝ)) := rfl

lemma any_size {κ : Const} (α : ℝ) (I : Inst.{0} κ) : setSize I ((anyMethod κ α).ν I.b) ((anyMethod κ α).C I.b)
    = NetPrice.tableWidth I (Measure.dirac ()) (NetPrice.loT (zq (α / 2)) (κ.K : ℝ) : _ × Unit → ℝ)
      (NetPrice.hiT (zq (α / 2)) (κ.K : ℝ)) :=
  setSize_between I (Measure.dirac () : Measure Unit) (fun q => NetPrice.loT (zq (α / 2)) (κ.K : ℝ) (q.1 (Fin.last κ.T), q.2))
    (fun q => NetPrice.hiT (zq (α / 2)) (κ.K : ℝ) (q.1 (Fin.last κ.T), q.2))

theorem any_facts (κ : Const) {α σ η : ℝ} (h0 : 0 < α) (h1 : α < 1) (hσ : 0 < σ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{0} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
      1 - α - η ≤ setCover I ((anyMethod κ α).ν I.b) ((anyMethod κ α).C I.b) ∧
      setSize I ((anyMethod κ α).ν I.b) ((anyMethod κ α).C I.b) ≤ ENNReal.ofReal ((1 + η) * √(κ.K : ℝ) * usualW α I) := by
  have hz := NetPrice.twoSided_zq h0 h1
  have hmb : (0 : ℝ) ≤ κ.K := Nat.cast_nonneg _
  obtain ⟨r, hr, N₁, H₁⟩ := NetPrice.cover_factor.{0} κ hσ hz hmb hη
  obtain ⟨N₂, H₂⟩ := NetPrice.width_factor.{0, 0} κ hσ hη
  refine ⟨max N₁ N₂, fun I hNb hs2 => ?_⟩
  have hle := (s2_decomp κ.two_le_K (Nat.le_of_succ_le I.two_le_b) I.P I.cv (cond_bdd κ I)).2
  rw [any_cover, any_size]
  refine ⟨?_, ?_⟩
  · rw [NetPrice.cover_rule I (Measure.dirac () : Measure Unit)]
    exact H₁ I ((le_max_left _ _).trans hNb) hs2 _ hmb le_rfl (by linarith)
  · exact H₂ I ((le_max_right _ _).trans hNb) hs2 _ hmb _ hz.1.le Unit (Measure.dirac ())

theorem priceHi_le_any (κ : Const) {α σ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hσ : 0 < σ) (𝒞 : Inst.{0} κ → Prop) :
    priceHi κ 𝒞 σ α (usualW α) ≤ ENNReal.ofReal √(κ.K : ℝ) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hv : (anyMethod κ α).Valid 𝒞 σ α := fun η hη => by
    obtain ⟨N, hN⟩ := any_facts κ h0 h1 hσ hη
    exact ⟨N, fun I hb _ hs => (hN I hb hs).1⟩
  refine (iInf_le_of_le (anyMethod κ α) (iInf_le_of_le (And.intro (any_last κ α) (any_interval κ α)) (iInf_le _ hv))).trans ?_
  refine ENNReal.le_of_forall_pos_le_add fun t ht _ => ?_
  have ht0 : (0 : ℝ) < t := ht
  obtain ⟨p, hp⟩ : ∃ p, p = √(κ.K : ℝ) := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    rw [hp]; exact Real.sqrt_pos.2 (by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K)
  obtain ⟨N, hN⟩ := any_facts κ h0 h1 hσ (η := t / p) (by positivity)
  rw [← hp] at hN ⊢
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hp0.le ht0.le]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop N] with b hbN
  refine iSup₂_le fun I hI => ?_
  obtain ⟨hIb, -, hIs⟩ := hI
  subst hIb
  refine ENNReal.div_le_of_le_mul ?_
  have hu : 0 ≤ usualW α I := by unfold usualW; positivity
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine (hN I hbN hIs).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_of_eq ?_) hu))
  field_simp

namespace BatchDuo

lemma PathPays.true_width {γ : ℝ} {κ : Const} {b : ℕ} {D : BatchDuo γ κ b} {α δ q q' c x : ℝ} (hz : 0 ≤ zq (α / 2)) (near : D.Near c x)
    (h : PathPays.{v} D α δ q) (hq : q' * (1 + x) ≤ q) : PathPaysTrue.{v} D α δ q' := by
  intro 𝒰 _ ν _ C hC hc
  rcases le_or_gt q' 0 with hq0 | hq0
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hq0 (by positivity))]; exact bot_le
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h 𝒰 ν C hC hc)
  have hn := D.easy.n_pos
  have hd1 : 1 ≤ D.dE := near.dE_ge
  have hd : 0 < D.dE := by linarith
  have h3 : √(D.s2E) ≤ √(D.dE) * (1 + x) := by
    refine (sqrt_near hd D.s2E).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have h4 : |D.s2E - D.dE| / (2 * D.dE) ≤ x := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [near.s2E_dE, (abs_nonneg _).trans near.dE]
    linarith
  have hw : 0 ≤ 2 * zq (α / 2) / √(D.easy.n) := by positivity
  rw [Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le]
  have a : q' * √(D.s2E) ≤ q * √(D.dE) :=
    calc q' * √(D.s2E) ≤ q' * (√(D.dE) * (1 + x)) := mul_le_mul_of_nonneg_left h3 hq0.le
      _ = q' * (1 + x) * √(D.dE) := by ring
      _ ≤ q * √(D.dE) := mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)
  calc q' * (2 * zq (α / 2) * (√(D.s2E) / √(D.easy.n))) = 2 * zq (α / 2) / √(D.easy.n) * (q' * √(D.s2E)) := by ring
    _ ≤ 2 * zq (α / 2) / √(D.easy.n) * (q * √(D.dE)) := mul_le_mul_of_nonneg_left a hw
    _ = _ := by ring

theorem widen {γ : ℝ} {κ κ' : Const} (h : NetPrice.Below κ κ') {b : ℕ} {c ε α δ q q' : ℝ} (D : BatchDuo γ κ b)
    (hlr : ∀ t, D.S.lr t = 1) (near : D.Near c ε) (pays : PathPays.{v} D α δ q) (pays' : PathPaysTrue.{v} D α δ q') :
    ∃ D' : BatchDuo γ κ' b, (∀ t, D'.S.lr t = 1) ∧ D'.Near c ε ∧ PathPays.{v} D' α δ q ∧ PathPaysTrue.{v} D' α δ q' := by
  obtain ⟨K, T, cc, A, C₀, C, M, Cp, k1, k2, k3, k4, k5, k6⟩ := κ
  obtain ⟨K', T', cc', A', C₀', C', M', Cp', k1', k2', k3', k4', k5', k6'⟩ := κ'
  obtain ⟨hK, hT, hA, hC₀, hC, hM, hc, hCp⟩ := h
  dsimp only at hK hT hA hC₀ hC hM hc hCp
  subst hK
  subst hT
  refine ⟨{ two_le_b := D.two_le_b, Z := D.Z, Θ := D.Θ, E := D.E, S := D.S, PH := D.PH, PE := D.PE,
            hypH := NetPrice.hyp_mono D.hypH (zero_le_one.trans k4) hA hC₀ hC hM hc hCp
            hypE := NetPrice.hyp_mono D.hypE (zero_le_one.trans k4) hA hC₀ hC hM hc hCp
            trainLoss := D.trainLoss, isGrad := D.isGrad, byIndex := D.byIndex, sameInit := D.sameInit
            noMomentum := D.noMomentum, noDecay := D.noDecay }, hlr, ?_, ?_, ?_⟩
  · exact ⟨near.dH_eq, near.dH, near.dE, near.s2H, near.s2E, near.s2E_dE, near.s2H_ge, near.s2E_ge, near.dE_ge⟩
  · exact fun 𝒰 _ ν _ C hC hc => pays 𝒰 ν C hC hc
  · exact fun 𝒰 _ ν _ C hC hc => pays' 𝒰 ν C hC hc

lemma steady {γ : ℝ} {κ : Const} {b : ℕ} (D : BatchDuo γ κ b) (hlr : ∀ t, D.S.lr t = 1) :
    SteadyByIndex γ D.hard ∧ SteadyByIndex γ D.easy := by
  have h1 : (∀ k k', D.S.init k = D.S.init k') ∧ ByIndex γ D.S.wt := ⟨D.sameInit, D.byIndex⟩
  have h2 : ∀ t, D.S.lr t = 1 ∧ D.S.keep t = 1 ∧ D.S.mom t = 0 ∧ D.S.ext t = 0 :=
    fun t => ⟨hlr t, (D.noDecay t).1, D.noMomentum t, (D.noDecay t).2⟩
  exact ⟨⟨h1, h2, D.trainLoss, D.isGrad⟩, ⟨h1, h2, D.trainLoss, D.isGrad⟩⟩

end BatchDuo

theorem asym_wide (K T : ℕ) (hK : 3 ≤ K) (hT : K - 1 ≤ T) {α ε γ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ κ₀ : Const, κ₀.K = K ∧ κ₀.T = T ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ κ : Const, NetPrice.Below κ₀ κ → ∀ b, 2 ≤ b → ∃ D : BatchDuo γ κ b,
      (∀ t, D.S.lr t = 1) ∧ D.Near ((K : ℝ) - 1) ε ∧ BatchDuo.PathPays.{v} D α δ (√(K : ℝ) - ε) ∧
        BatchDuo.PathPaysTrue.{v} D α δ (√(K : ℝ) - ε) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hp : 1 < √(K : ℝ) := by
    rw [Real.lt_sqrt zero_le_one, one_pow]
    exact_mod_cast (by omega : 1 < K)
  obtain ⟨x, hx, hxε, hx2⟩ := exists_unit hp hε
  obtain ⟨κ₀, h1, h2, δ, hδ, h⟩ := asym_lower.{v} K T hK hT hα hα1 hx hγ
  refine ⟨κ₀, h1, h2, δ, hδ, fun κ hκ b hb => ?_⟩
  obtain ⟨D, hlr, near, pays⟩ := h b hb
  obtain ⟨D', e1, e2, e3, e4⟩ := D.widen hκ hlr near pays (pays.true_width hz.le near hx2)
  exact ⟨D', e1, e2.mono hxε, e3.mono hz.le (by linarith), e4⟩

theorem le_priceLo_asym (K T : ℕ) (hK : 3 ≤ K) (hT : K - 1 ≤ T) {α ε γ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ κ₀ : Const, κ₀.K = K ∧ κ₀.T = T ∧ ∀ κ : Const, NetPrice.Below κ₀ κ → ∀ 𝒞 : Inst.{0} κ → Prop, (∀ I, SteadyByIndex γ I → 𝒞 I) →
      ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
        ENNReal.ofReal (√(K : ℝ) - ε) ≤ priceLo κ 𝒞 σ α (usualW α) ∧
        ENNReal.ofReal (√(K : ℝ) - ε) ≤ priceLo κ 𝒞 σ α (trueW α) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨κ₀, e1, e2, δ, hδ, h⟩ := asym_wide.{0} K T hK hT h0 h1 hε hγ
  refine ⟨κ₀, e1, e2, fun κ hκ 𝒞 h𝒞 σ hσ hσ1 => ?_⟩
  choose D hD using h κ hκ
  have hσ2 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ hσ1
  constructor
  all_goals
    refine le_iInf fun M => le_iInf fun hM => ?_
    obtain ⟨N, hN⟩ := hM δ hδ
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop (max N 2)] with b hb
    have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
    obtain ⟨hlr, near, p1, p2⟩ := hD b hb2
    obtain ⟨st1, st2⟩ := (D b hb2).steady hlr
    have cov := hN (D b hb2).hard ((le_max_left _ _).trans hb) (h𝒞 _ st1) (hσ2.trans near.s2H_ge)
    have hn := (D b hb2).easy.n_pos
    have hmem : (D b hb2).easy ∈ Cls κ 𝒞 σ b := ⟨rfl, h𝒞 _ st2, hσ2.trans near.s2E_ge⟩
    refine le_iSup₂_of_le (D b hb2).easy hmem ?_
  · have hd : 0 < (D b hb2).dE := lt_of_lt_of_le one_pos near.dE_ge
    have hw : 0 < usualW α (D b hb2).easy := by
      have : 0 < √((D b hb2).dE / (D b hb2).easy.n) := Real.sqrt_pos.2 (div_pos hd hn)
      show 0 < 2 * zq (α / 2) * √((D b hb2).dE / (D b hb2).easy.n)
      positivity
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hw).ne') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul' hw.le]
    exact p1 (M.𝒰 b) (M.ν b) (M.C b) (M.mC b) cov
  · have hd : 0 < (D b hb2).s2E := lt_of_lt_of_le one_pos near.s2E_ge
    have hw : 0 < trueW α (D b hb2).easy := by
      have : 0 < √((D b hb2).s2E / (D b hb2).easy.n) := Real.sqrt_pos.2 (div_pos hd hn)
      show 0 < 2 * zq (α / 2) * √((D b hb2).s2E / (D b hb2).easy.n)
      positivity
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hw).ne') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul' hw.le]
    exact p2 (M.𝒰 b) (M.ν b) (M.C b) (M.mC b) cov

theorem asym_exact (K T : ℕ) (hK : 3 ≤ K) (hT : K - 1 ≤ T) {α σ γ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hγ : 0 < γ) (𝒞 : ∀ κ : Const, Inst.{0} κ → Prop) (hlo : ∀ κ I, SteadyByIndex γ I → 𝒞 κ I) :
    (⨆ κ : Tab K T, priceHi κ.1 (𝒞 κ.1) σ α (usualW α)) = ENNReal.ofReal √(K : ℝ) ∧
    (⨆ κ : Tab K T, priceLo κ.1 (𝒞 κ.1) σ α (usualW α)) = ENNReal.ofReal √(K : ℝ) := by
  have up : (⨆ κ : Tab K T, priceHi κ.1 (𝒞 κ.1) σ α (usualW α)) ≤ ENNReal.ofReal √(K : ℝ) := by
    refine iSup_le fun κ => ?_
    obtain ⟨κ, rfl, rfl⟩ := κ
    exact priceHi_le_any κ h0 h1 hσ (𝒞 κ)
  have lo : ENNReal.ofReal √(K : ℝ) ≤ ⨆ κ : Tab K T, priceLo κ.1 (𝒞 κ.1) σ α (usualW α) := by
    refine le_of_sub fun ε hε => ?_
    obtain ⟨κ₀, e1, e2, h⟩ := le_priceLo_asym K T hK hT h0 h1 hε hγ
    exact le_iSup_of_le (⟨κ₀, e1, e2⟩ : Tab K T) (h κ₀ (NetPrice.Below.refl κ₀) (𝒞 κ₀) (hlo κ₀) σ hσ.le hσ1).1
  have mid : (⨆ κ : Tab K T, priceLo κ.1 (𝒞 κ.1) σ α (usualW α)) ≤ ⨆ κ : Tab K T, priceHi κ.1 (𝒞 κ.1) σ α (usualW α) :=
    iSup_mono fun κ => priceLo_le_priceHi _ _ _ _ _
  exact ⟨le_antisymm up (lo.trans mid), le_antisymm (mid.trans up) lo⟩

/-- The price when symmetry of the training is not required, in explicit class notation. The
class `ℳ_b(κ)` consists of the training runs with `GDHyp κ`, true variance `s² ≥ 1` and the
property `𝒞`. For uniformly asymptotically valid measurable confidence sets that read only the
last loss table, `sup_κ inf limsup_b sup_{ℳ_b(κ)} E Leb(C)/(2z_{α/2}√(D/n)) = √K`. The property
`𝒞` may be "all training rules of the table" or only "mini-batch gradient descent with batches
fixed by index, step size 1 and sample weights in `[1, 1+γ]`", for `γ > 0` arbitrarily small; the
number is the same. -/
theorem asym_price (K T : ℕ) (hK : 3 ≤ K) (hT : K - 1 ≤ T) {α γ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hγ : 0 < γ)
    (𝒞 : ∀ κ : Const, Inst.{0} κ → Prop) (hlo : ∀ κ I, SteadyByIndex γ I → 𝒞 κ I) :
    (⨆ κ : Tab K T, price κ.1 (𝒞 κ.1) 1 α (usualW α)) = ENNReal.ofReal √(K : ℝ) := by
  obtain ⟨e1, e2⟩ := asym_exact K T hK hT h0 h1 one_pos le_rfl hγ 𝒞 hlo
  exact le_antisymm ((iSup_mono fun κ => price_le_priceHi _ _ _ _ _).trans_eq e1)
    (e2.symm.trans_le (iSup_mono fun κ => priceLo_le_price _ _ _ _ _))

theorem asym_true_price (K T : ℕ) (hK : 3 ≤ K) (hT : K - 1 ≤ T) {α σ γ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hγ : 0 < γ) (𝒞 : ∀ κ : Const, Inst.{0} κ → Prop) (hlo : ∀ κ I, SteadyByIndex γ I → 𝒞 κ I) :
    ENNReal.ofReal √(K : ℝ) ≤ ⨆ κ : Tab K T, priceLo κ.1 (𝒞 κ.1) σ α (trueW α) := by
  refine le_of_sub fun ε hε => ?_
  obtain ⟨κ₀, e1, e2, h⟩ := le_priceLo_asym K T hK hT h0 h1 hε hγ
  exact le_iSup_of_le (⟨κ₀, e1, e2⟩ : Tab K T) (h κ₀ (NetPrice.Below.refl κ₀) (𝒞 κ₀) (hlo κ₀) σ hσ hσ1).2

theorem asym_price_near (K T : ℕ) (hK : 3 ≤ K) (hT : K - 1 ≤ T) {α ε γ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ κ₀ : Const, κ₀.K = K ∧ κ₀.T = T ∧ ∀ κ : Const, NetPrice.Below κ₀ κ → ∀ 𝒞 : Inst.{0} κ → Prop, (∀ I, SteadyByIndex γ I → 𝒞 I) →
      ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
        ENNReal.ofReal (√(K : ℝ) - ε) ≤ priceLo κ 𝒞 σ α (usualW α) ∧
        priceHi κ 𝒞 σ α (usualW α) ≤ ENNReal.ofReal √(K : ℝ) := by
  obtain ⟨κ₀, e1, e2, h⟩ := le_priceLo_asym K T hK hT h0 h1 hε hγ
  refine ⟨κ₀, e1, e2, fun κ hκ 𝒞 hlo σ hσ hσ1 => ⟨(h κ hκ 𝒞 hlo σ hσ.le hσ1).1, ?_⟩⟩
  have f1 : κ.K = K := hκ.K.symm.trans e1
  have := priceHi_le_any κ h0 h1 hσ 𝒞
  rwa [f1] at this

end PolyPrice
