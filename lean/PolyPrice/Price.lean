import PolyPrice.Widen
/-! # The price of reading only the loss table is exactly `√(1+c)` -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PolyPrice
open CVNet
open PriceOfTable (zq zq_pos_iff mu muLim)
universe u v

/-- Plain gradient descent with step size constantly 1: one initial value for all folds and full
batch (together this is `NetPrice.Sym`), step size 1, no momentum, no decay, and every step uses
the gradient of some pointwise training loss. -/
def Steady {κ : Const} (I : Inst.{u} κ) : Prop :=
  NetPrice.Sym I ∧ (∀ t, I.S.lr t = 1 ∧ I.S.keep t = 1 ∧ I.S.mom t = 0 ∧ I.S.ext t = 0) ∧
    ∃ L : I.Z → I.E → ℝ, ∀ z e, @HasGradientAt ℝ I.E _ _ _ (FiniteDimensional.completeSpace ℝ I.E) (L z) (I.S.grad z e) e

/-- The class `ℳ_b`: instances with constants `κ`, `b` samples per fold, property `𝒞` and true
variance at least `σ²`. -/
def Cls (κ : Const) (𝒞 : Inst.{0} κ → Prop) (σ : ℝ) (b : ℕ) : Set (Inst.{0} κ) :=
  {I | I.b = b ∧ 𝒞 I ∧ σ ^ 2 ≤ I.cv.s2 I.P}

/-- A sequence of methods that read loss tables: for every sample size `b` a seed space, a seed
law and a measurable confidence set `C b`. Given all `T+1` loss tables `t` along the training
path and the seed `u`, the reported set is `{r | ((t, u), r) ∈ C b}`. -/
structure Method (κ : Const) where
  𝒰 : ℕ → Type
  [m𝒰 : ∀ b, MeasurableSpace (𝒰 b)]
  ν : ∀ b, Measure (𝒰 b)
  [hν : ∀ b, IsProbabilityMeasure (ν b)]
  C : ∀ b, Set (((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰 b) × ℝ)
  mC : ∀ b, MeasurableSet (C b)

attribute [instance] Method.m𝒰 Method.hν

namespace Method
variable {κ : Const} (M : Method κ)

/-- Methods that read only the last loss table (and the seed). -/
def LastOnly : Prop :=
  ∀ b (q q' : (Fin (κ.T + 1) → Pt κ.K b → ℝ) × M.𝒰 b) (r : ℝ), q.1 (Fin.last κ.T) = q'.1 (Fin.last κ.T) → q.2 = q'.2 →
    ((q, r) ∈ M.C b ↔ (q', r) ∈ M.C b)

/-- Methods that report an interval with measurable endpoints. -/
def IsInterval : Prop :=
  ∀ b, ∃ A B : (Fin (κ.T + 1) → Pt κ.K b → ℝ) × M.𝒰 b → ℝ, Measurable A ∧ Measurable B ∧ M.C b = Between A B

/-- Uniform asymptotic validity on the class, `liminf_b inf_{ℳ_b} P(R̄ covered) ≥ 1-α`, written
as: for every `η` the coverage is at least `1-α-η` everywhere once `b` is large. -/
def Valid (𝒞 : Inst.{0} κ → Prop) (σ α : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ I : Inst.{0} κ, N ≤ I.b → 𝒞 I → σ ^ 2 ≤ I.cv.s2 I.P →
    1 - α - η ≤ setCover I (M.ν I.b) (M.C I.b)

/-- At sample size `b`, the supremum over the class of expected length divided by the unit width
`unit`. -/
noncomputable def worst (𝒞 : Inst.{0} κ → Prop) (σ : ℝ) (unit : Inst.{0} κ → ℝ) (b : ℕ) : ℝ≥0∞ :=
  ⨆ I ∈ Cls κ 𝒞 σ b, setSize I (M.ν I.b) (M.C I.b) / ENNReal.ofReal (unit I)

end Method

/-- Textbook width `2z_{α/2}√(D/n)`. -/
noncomputable def usualW {κ : Const} (α : ℝ) (I : Inst.{0} κ) : ℝ := 2 * zq (α / 2) * √(I.cv.Dn I.P / I.n)

/-- True width `2z_{α/2}√(s²/n)`. -/
noncomputable def trueW {κ : Const} (α : ℝ) (I : Inst.{0} κ) : ℝ := 2 * zq (α / 2) * √(I.cv.s2 I.P / I.n)

/-- The price, larger definition: among valid methods that read only the last loss table and
report an interval, the infimum of the upper limit of the worst ratio. -/
noncomputable def priceHi (κ : Const) (𝒞 : Inst.{0} κ → Prop) (σ α : ℝ) (unit : Inst.{0} κ → ℝ) : ℝ≥0∞ :=
  ⨅ (M : Method κ) (_ : M.LastOnly ∧ M.IsInterval) (_ : M.Valid 𝒞 σ α), limsup (M.worst 𝒞 σ unit) atTop

/-- The price, smaller definition: among valid methods that read all loss tables along the
training path and report any measurable set, the infimum of the lower limit of the worst ratio. -/
noncomputable def priceLo (κ : Const) (𝒞 : Inst.{0} κ → Prop) (σ α : ℝ) (unit : Inst.{0} κ → ℝ) : ℝ≥0∞ :=
  ⨅ (M : Method κ) (_ : M.Valid 𝒞 σ α), liminf (M.worst 𝒞 σ unit) atTop

/-- The minimax table-only price: among valid methods that read only the last loss table and
report any measurable set, the infimum of the upper limit of the worst ratio. -/
noncomputable def price (κ : Const) (𝒞 : Inst.{0} κ → Prop) (σ α : ℝ) (unit : Inst.{0} κ → ℝ) : ℝ≥0∞ :=
  ⨅ (M : Method κ) (_ : M.LastOnly) (_ : M.Valid 𝒞 σ α), limsup (M.worst 𝒞 σ unit) atTop

lemma priceLo_le_price (κ : Const) (𝒞 : Inst.{0} κ → Prop) (σ α : ℝ) (unit : Inst.{0} κ → ℝ) :
    priceLo κ 𝒞 σ α unit ≤ price κ 𝒞 σ α unit :=
  le_iInf fun M => le_iInf fun _ => le_iInf fun hM => iInf₂_le_of_le M hM liminf_le_limsup

lemma price_le_priceHi (κ : Const) (𝒞 : Inst.{0} κ → Prop) (σ α : ℝ) (unit : Inst.{0} κ → ℝ) :
    price κ 𝒞 σ α unit ≤ priceHi κ 𝒞 σ α unit :=
  le_iInf fun M => le_iInf fun h => le_iInf fun hM => iInf_le_of_le M (iInf_le_of_le h.1 (iInf_le _ hM))

lemma priceLo_le_priceHi (κ : Const) (𝒞 : Inst.{0} κ → Prop) (σ α : ℝ) (unit : Inst.{0} κ → ℝ) :
    priceLo κ 𝒞 σ α unit ≤ priceHi κ 𝒞 σ α unit :=
  le_iInf fun M => le_iInf fun _ => le_iInf fun hM => iInf₂_le_of_le M hM liminf_le_limsup

/-- Variance factor: 2 for one training step, `1 + μ_{K,b}` otherwise. -/
noncomputable def mT (κ : Const) (b : ℕ) : ℝ := if κ.T = 1 then 2 else 1 + mu κ.K b

lemma mT_nonneg (κ : Const) {b : ℕ} (hb : 1 ≤ b) : 0 ≤ mT κ b := by
  unfold mT; split_ifs
  · norm_num
  · have := PriceOfTable.mu_pos κ.two_le_K hb; linarith

lemma mT_tendsto (κ : Const) : Tendsto (fun b => √(mT κ b)) atTop (𝓝 √(1 + cKT κ.K κ.T)) := by
  unfold mT cKT
  split_ifs
  · have : (1 : ℝ) + 1 = 2 := by norm_num
    rw [this]; exact tendsto_const_nhds
  · exact ((PriceOfTable.mu_tendsto κ.two_le_K).const_add 1).sqrt

/-- The interval `R̂ ± z_{α/2}√(m D̂/n)`, which reads only the last loss table; `D̂` is the
average within-fold sample variance and `m = mT κ b`. -/
noncomputable def stdMethod (κ : Const) (α : ℝ) : Method κ where
  𝒰 := fun _ => Unit
  ν := fun _ => Measure.dirac ()
  C := fun b => Between (fun q => NetPrice.loT (zq (α / 2)) (mT κ b) (q.1 (Fin.last κ.T), q.2))
    (fun q => NetPrice.hiT (zq (α / 2)) (mT κ b) (q.1 (Fin.last κ.T), q.2))
  mC := fun b => measurableSet_between ((NetPrice.measurable_loT (zq (α / 2)) (mT κ b)).comp measurable_last)
    ((NetPrice.measurable_hiT (zq (α / 2)) (mT κ b)).comp measurable_last)

lemma std_last (κ : Const) (α : ℝ) : (stdMethod κ α).LastOnly := by
  intro b q q' r h1 h2
  show (NetPrice.loT _ _ (q.1 (Fin.last κ.T), q.2) ≤ r ∧ r ≤ NetPrice.hiT _ _ (q.1 (Fin.last κ.T), q.2)) ↔
    (NetPrice.loT _ _ (q'.1 (Fin.last κ.T), q'.2) ≤ r ∧ r ≤ NetPrice.hiT _ _ (q'.1 (Fin.last κ.T), q'.2))
  rw [h1, h2]

lemma std_interval (κ : Const) (α : ℝ) : (stdMethod κ α).IsInterval := fun b =>
  ⟨_, _, (NetPrice.measurable_loT (zq (α / 2)) (mT κ b)).comp measurable_last,
    (NetPrice.measurable_hiT (zq (α / 2)) (mT κ b)).comp measurable_last, rfl⟩

lemma std_cover {κ : Const} (α : ℝ) (I : Inst.{0} κ) : setCover I ((stdMethod κ α).ν I.b) ((stdMethod κ α).C I.b)
    = NetPrice.tableCover I (Measure.dirac ()) (NetPrice.loT (zq (α / 2)) (mT κ I.b) : _ × Unit → ℝ) (NetPrice.hiT (zq (α / 2)) (mT κ I.b)) :=
  rfl

lemma std_size {κ : Const} (α : ℝ) (I : Inst.{0} κ) : setSize I ((stdMethod κ α).ν I.b) ((stdMethod κ α).C I.b)
    = NetPrice.tableWidth I (Measure.dirac ()) (NetPrice.loT (zq (α / 2)) (mT κ I.b) : _ × Unit → ℝ) (NetPrice.hiT (zq (α / 2)) (mT κ I.b)) :=
  setSize_between I (Measure.dirac () : Measure Unit) (fun q => NetPrice.loT (zq (α / 2)) (mT κ I.b) (q.1 (Fin.last κ.T), q.2))
    (fun q => NetPrice.hiT (zq (α / 2)) (mT κ I.b) (q.1 (Fin.last κ.T), q.2))

theorem std_facts (κ : Const) {α σ η : ℝ} (h0 : 0 < α) (h1 : α < 1) (hσ : 0 < σ) (hη : 0 < η) (𝒞 : Inst.{0} κ → Prop)
    (h𝒞 : κ.T ≠ 1 → ∀ I, 𝒞 I → NetPrice.Sym I) :
    ∃ N : ℕ, ∀ I : Inst.{0} κ, N ≤ I.b → 𝒞 I → σ ^ 2 ≤ I.cv.s2 I.P →
      1 - α - η ≤ setCover I ((stdMethod κ α).ν I.b) ((stdMethod κ α).C I.b) ∧
      setSize I ((stdMethod κ α).ν I.b) ((stdMethod κ α).C I.b) ≤ ENNReal.ofReal ((1 + η) * √(mT κ I.b) * usualW α I) := by
  by_cases hT : κ.T = 1
  · obtain ⟨N, hN⟩ := (NetPrice.one_step_price_upper.{0, 0} κ hT hσ h0 h1).2.1 η hη
    refine ⟨N, fun I hb _ hs => ?_⟩
    have e : mT κ I.b = 2 := ite_eq_left hT
    have key : 1 - α - η ≤ NetPrice.tableCover I (Measure.dirac ()) (NetPrice.loT (zq (α / 2)) (mT κ I.b) : _ × Unit → ℝ)
          (NetPrice.hiT (zq (α / 2)) (mT κ I.b)) ∧
        NetPrice.tableWidth I (Measure.dirac ()) (NetPrice.loT (zq (α / 2)) (mT κ I.b) : _ × Unit → ℝ)
          (NetPrice.hiT (zq (α / 2)) (mT κ I.b)) ≤ ENNReal.ofReal ((1 + η) * √(mT κ I.b) * usualW α I) := by
      rw [e]; exact hN I hb hs Unit (Measure.dirac ())
    rw [std_cover, std_size]; exact key
  · obtain ⟨N, hN⟩ := NetPrice.price_upper_sym.{0, 0} κ hσ h0 h1 hη
    refine ⟨N, fun I hb hc hs => ?_⟩
    have e : mT κ I.b = 1 + mu κ.K I.b := ite_eq_right hT
    have key : 1 - α - η ≤ NetPrice.tableCover I (Measure.dirac ()) (NetPrice.loT (zq (α / 2)) (mT κ I.b) : _ × Unit → ℝ)
          (NetPrice.hiT (zq (α / 2)) (mT κ I.b)) ∧
        NetPrice.tableWidth I (Measure.dirac ()) (NetPrice.loT (zq (α / 2)) (mT κ I.b) : _ × Unit → ℝ)
          (NetPrice.hiT (zq (α / 2)) (mT κ I.b)) ≤ ENNReal.ofReal ((1 + η) * √(mT κ I.b) * usualW α I) := by
      rw [e]; exact (hN I hb (h𝒞 hT I hc) hs Unit (Measure.dirac ())).1
    rw [std_cover, std_size]; exact key

theorem priceHi_le (κ : Const) {α σ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hσ : 0 < σ) (𝒞 : Inst.{0} κ → Prop)
    (h𝒞 : κ.T ≠ 1 → ∀ I, 𝒞 I → NetPrice.Sym I) :
    priceHi κ 𝒞 σ α (usualW α) ≤ ENNReal.ofReal √(1 + cKT κ.K κ.T) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hv : (stdMethod κ α).Valid 𝒞 σ α := fun η hη => by
    obtain ⟨N, hN⟩ := std_facts κ h0 h1 hσ hη 𝒞 h𝒞
    exact ⟨N, fun I hb hc hs => (hN I hb hc hs).1⟩
  refine (iInf_le_of_le (stdMethod κ α) (iInf_le_of_le (And.intro (std_last κ α) (std_interval κ α)) (iInf_le _ hv))).trans ?_
  refine ENNReal.le_of_forall_pos_le_add fun t ht _ => ?_
  have ht0 : (0 : ℝ) < t := ht
  obtain ⟨p, hp⟩ : ∃ p, p = √(1 + cKT κ.K κ.T) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := hp ▸ Real.sqrt_nonneg _
  obtain ⟨η, hη, hη2⟩ : ∃ η : ℝ, 0 < η ∧ (1 + η) * (p + t / 2) ≤ p + t := by
    refine ⟨t / 2 / (p + t / 2), by positivity, ?_⟩
    have : t / 2 / (p + t / 2) * (p + t / 2) = t / 2 := by field_simp
    linarith
  obtain ⟨N₁, hN₁⟩ := std_facts κ h0 h1 hσ hη 𝒞 h𝒞
  have hlim := (mT_tendsto κ).eventually (gt_mem_nhds (show √(1 + cKT κ.K κ.T) < p + t / 2 by rw [← hp]; linarith))
  rw [← hp, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hp0 ht0.le]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hlim, eventually_ge_atTop N₁] with b hb hbN
  refine iSup₂_le fun I hI => ?_
  obtain ⟨hIb, hIc, hIs⟩ := hI
  subst hIb
  refine ENNReal.div_le_of_le_mul ?_
  have hu : 0 ≤ usualW α I := by unfold usualW; positivity
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine (hN₁ I hbN hIc hIs).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hu))
  exact (mul_le_mul_of_nonneg_left hb.le (by linarith)).trans hη2

lemma Duo.steady {κ : Const} {b : ℕ} (D : Duo κ b) (hlr : ∀ t, D.S.lr t = 1) : Steady D.hard ∧ Steady D.easy := by
  have h1 : (∀ k k', D.S.init k = D.S.init k') ∧ ∀ k t s, D.S.wt k t s = 1 := ⟨D.sameInit, D.fullBatch⟩
  have h2 : ∀ t, D.S.lr t = 1 ∧ D.S.keep t = 1 ∧ D.S.mom t = 0 ∧ D.S.ext t = 0 :=
    fun t => ⟨hlr t, (D.noDecay t).1, D.noMomentum t, (D.noDecay t).2⟩
  exact ⟨⟨h1, h2, D.trainLoss, D.isGrad⟩, ⟨h1, h2, D.trainLoss, D.isGrad⟩⟩

theorem le_priceLo (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (h0 : 0 < α) (h1 : α < 1) (hε : 0 < ε) :
    ∃ κ₀ : Const, κ₀.K = K ∧ κ₀.T = T ∧ ∀ κ : Const, NetPrice.Below κ₀ κ → ∀ 𝒞 : Inst.{0} κ → Prop, (∀ I, Steady I → 𝒞 I) →
      ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
        ENNReal.ofReal (√(1 + cKT K T) - ε) ≤ priceLo κ 𝒞 σ α (usualW α) ∧
        ENNReal.ofReal (√(1 + cKT K T) - ε) ≤ priceLo κ 𝒞 σ α (trueW α) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨κ₀, e1, e2, δ, hδ, h⟩ := headline_wide.{0} K T hK hT h0 h1 hε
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

lemma le_of_sub {p : ℝ} {a : ℝ≥0∞} (h : ∀ ε : ℝ, 0 < ε → ENNReal.ofReal (p - ε) ≤ a) : ENNReal.ofReal p ≤ a := by
  refine ENNReal.le_of_forall_pos_le_add fun t ht _ => ?_
  have ht0 : (0 : ℝ) < t := ht
  calc ENNReal.ofReal p = ENNReal.ofReal ((p - t) + t) := by rw [sub_add_cancel]
    _ ≤ ENNReal.ofReal (p - t) + ENNReal.ofReal t := ENNReal.ofReal_add_le
    _ ≤ a + t := by rw [ENNReal.ofReal_coe_nnreal]; exact add_le_add_left (h t ht0) _

/-- Tables of constants with `K` folds and `T` steps. -/
abbrev Tab (K T : ℕ) : Type := {κ : Const // κ.K = K ∧ κ.T = T}

/-- The price of keeping only the loss table, as a supremum over all tables of constants, is
exactly `√(1+c)`, where `c = 1` for `T = 1` and `c = μ_K` for `T ≥ 2`. The class may be any class
between "plain gradient descent with step size 1" and "symmetric training" (one initial value for
all folds, full batch); for one-step training the upper restriction is not needed. The lower
bound `σ²` for the true variance may be any number in `(0, 1]`. The larger definition (only the
last table, intervals, upper limit) and the smaller one (all `T+1` tables, arbitrary measurable
sets, lower limit) give the same number. -/
theorem exact_price (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α σ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (𝒞 : ∀ κ : Const, Inst.{0} κ → Prop) (hlo : ∀ κ I, Steady I → 𝒞 κ I) (hhi : T ≠ 1 → ∀ κ I, 𝒞 κ I → NetPrice.Sym I) :
    (⨆ κ : Tab K T, priceHi κ.1 (𝒞 κ.1) σ α (usualW α)) = ENNReal.ofReal √(1 + cKT K T) ∧
    (⨆ κ : Tab K T, priceLo κ.1 (𝒞 κ.1) σ α (usualW α)) = ENNReal.ofReal √(1 + cKT K T) := by
  have up : (⨆ κ : Tab K T, priceHi κ.1 (𝒞 κ.1) σ α (usualW α)) ≤ ENNReal.ofReal √(1 + cKT K T) := by
    refine iSup_le fun κ => ?_
    obtain ⟨κ, rfl, rfl⟩ := κ
    exact priceHi_le κ h0 h1 hσ (𝒞 κ) fun h I hI => hhi h κ I hI
  have lo : ENNReal.ofReal √(1 + cKT K T) ≤ ⨆ κ : Tab K T, priceLo κ.1 (𝒞 κ.1) σ α (usualW α) := by
    refine le_of_sub fun ε hε => ?_
    obtain ⟨κ₀, e1, e2, h⟩ := le_priceLo K T hK hT h0 h1 hε
    exact le_iSup_of_le (⟨κ₀, e1, e2⟩ : Tab K T) (h κ₀ (NetPrice.Below.refl κ₀) (𝒞 κ₀) (hlo κ₀) σ hσ.le hσ1).1
  have mid : (⨆ κ : Tab K T, priceLo κ.1 (𝒞 κ.1) σ α (usualW α)) ≤ ⨆ κ : Tab K T, priceHi κ.1 (𝒞 κ.1) σ α (usualW α) :=
    iSup_mono fun κ => priceLo_le_priceHi _ _ _ _ _
  exact ⟨le_antisymm up (lo.trans mid), le_antisymm (mid.trans up) lo⟩

/-- The equation for the price in explicit class notation. The class `ℳ_b(κ)` consists of the
training runs with `GDHyp κ`, one initial value for all folds, full batches (hence symmetric in
the training points) and true variance `s² ≥ 1`. For uniformly asymptotically valid measurable
confidence sets that read only the last loss table, `sup_κ inf limsup_b sup_{ℳ_b(κ)} E
Leb(C)/(2z_{α/2}√(D/n)) = √(1+c)`. -/
theorem paper_price (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (⨆ κ : Tab K T, price κ.1 NetPrice.Sym 1 α (usualW α)) = ENNReal.ofReal √(1 + cKT K T) := by
  obtain ⟨e1, e2⟩ := exact_price K T hK hT h0 h1 one_pos le_rfl (fun _ => NetPrice.Sym) (fun _ _ h => h.1) (fun _ _ _ h => h)
  exact le_antisymm ((iSup_mono fun κ => price_le_priceHi _ _ _ _ _).trans_eq e1)
    (e2.symm.trans_le (iSup_mono fun κ => priceLo_le_price _ _ _ _ _))

/-- In units of the true width the price is still at least `√(1+c)`, also when all `T+1` loss
tables are read and the lower limit is taken. -/
theorem true_price (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α σ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (𝒞 : ∀ κ : Const, Inst.{0} κ → Prop) (hlo : ∀ κ I, Steady I → 𝒞 κ I) :
    ENNReal.ofReal √(1 + cKT K T) ≤ ⨆ κ : Tab K T, priceLo κ.1 (𝒞 κ.1) σ α (trueW α) := by
  refine le_of_sub fun ε hε => ?_
  obtain ⟨κ₀, e1, e2, h⟩ := le_priceLo K T hK hT h0 h1 hε
  exact le_iSup_of_le (⟨κ₀, e1, e2⟩ : Tab K T) (h κ₀ (NetPrice.Below.refl κ₀) (𝒞 κ₀) (hlo κ₀) σ hσ hσ1).2

theorem price_near (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (h0 : 0 < α) (h1 : α < 1) (hε : 0 < ε) :
    ∃ κ₀ : Const, κ₀.K = K ∧ κ₀.T = T ∧ ∀ κ : Const, NetPrice.Below κ₀ κ → ∀ 𝒞 : Inst.{0} κ → Prop, (∀ I, Steady I → 𝒞 I) →
      (T ≠ 1 → ∀ I, 𝒞 I → NetPrice.Sym I) → ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
        ENNReal.ofReal (√(1 + cKT K T) - ε) ≤ priceLo κ 𝒞 σ α (usualW α) ∧
        priceHi κ 𝒞 σ α (usualW α) ≤ ENNReal.ofReal √(1 + cKT K T) := by
  obtain ⟨κ₀, e1, e2, h⟩ := le_priceLo K T hK hT h0 h1 hε
  refine ⟨κ₀, e1, e2, fun κ hκ 𝒞 hlo hhi σ hσ hσ1 => ⟨(h κ hκ 𝒞 hlo σ hσ.le hσ1).1, ?_⟩⟩
  have f1 : κ.K = K := hκ.K.symm.trans e1
  have f2 : κ.T = T := hκ.T.symm.trans e2
  have := priceHi_le κ h0 h1 hσ 𝒞 fun hne I hI => hhi (fun h => hne (f2.trans h)) I hI
  rwa [f1, f2] at this

end PolyPrice
