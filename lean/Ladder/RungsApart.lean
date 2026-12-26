import Ladder.CalmParams
import Ladder.CalmInputs
/-! # Keeping the final models is strictly cheaper than keeping the losses

`ladder_strict`: for every number of folds `K ≥ 2`, number of steps `T ≥ 1`, level `α` and accuracy `ε` there are one table of constants
and, for every sample size, two populations for one training procedure on which all four rungs hold and the second is strictly below the
first:

* any confidence set read from the held-out losses of all training steps, valid on the hard population, is on average at least
  `√(1+c) - ε` textbook widths long on the calm one, `c = cKT K T`;
* the interval that also reads the final models at fresh points is valid on both, and on the calm one it is at most `1 + ε` textbook
  widths wide. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false

namespace Ladder.Calm
open PriceOfTable hiding sampleLaw
open NetPrice CVNet PolyPrice
universe u v

/-- The numbers of a pair of populations: within-fold variances near `1` on both sides; true variance near `1 + c` on the hard side and
near `1` on the other. -/
structure Numbers {κ : Const} {b : ℕ} (D : Duo κ b) (c ε : ℝ) : Prop where
  dH : |D.dH - 1| ≤ ε
  dE : |D.dE - 1| ≤ ε
  s2H : |D.s2H - (1 + c)| ≤ ε
  s2E : |D.s2E - 1| ≤ ε
  s2H_ge : 1 ≤ D.s2H
  s2E_ge : 1 ≤ D.s2E
  dE_ge : 1 ≤ D.dE

/-- **From the numbers and the price of the loss tables to the four rungs**, for any pair of populations of one class whose training
treats the observations alike. -/
theorem rungs_of_numbers {κ : Const} {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) {D : ∀ b, 2 ≤ b → Duo κ b}
    {x : ℝ} (hx : 0 < x) (h2x : 2 * x ≤ ε) (hx1 : (1 + x) * (1 + x) ≤ 1 + ε)
    (hx2 : ∀ V d : ℝ, V ≤ 1 + cKT κ.K κ.T + x → 1 - x ≤ d → (1 + x) * √V ≤ (√(1 + cKT κ.K κ.T) + ε) * √d)
    (num : ∀ b (hb : 2 ≤ b), Numbers (D b hb) (cKT κ.K κ.T) (x / 2))
    (pay : ∃ δ : ℝ, 0 < δ ∧ ∀ b (hb : 2 ≤ b), PathPays.{v} (D b hb) α δ (√(1 + cKT κ.K κ.T) - ε)) :
    RungsOnPair.{v} κ α ε (cKT κ.K κ.T) D := by
  have hz := isTwoSided_zq hα hα1
  have hz0 : 0 < zq (α / 2) := hz.1
  have hc : 0 ≤ cKT κ.K κ.T := (cKT_pos κ.two_le_K κ.T).le
  have symH : ∀ b hb, NetPrice.Sym (D b hb).hard := fun b hb => ⟨(D b hb).sameInit, (D b hb).fullBatch⟩
  have symE : ∀ b hb, NetPrice.Sym (D b hb).easy := fun b hb => ⟨(D b hb).sameInit, (D b hb).fullBatch⟩
  have sH : ∀ b hb, (1 : ℝ) ^ 2 ≤ (D b hb).hard.cv.s2 (D b hb).hard.P := fun b hb => by rw [one_pow]; exact (num b hb).s2H_ge
  have sE : ∀ b hb, (1 : ℝ) ^ 2 ≤ (D b hb).easy.cv.s2 (D b hb).easy.P := fun b hb => by rw [one_pow]; exact (num b hb).s2E_ge
  have dd : ∀ b hb, |(D b hb).s2E - (D b hb).dE| ≤ x := fun b hb => by
    have h1 := abs_le.1 (num b hb).s2E
    have h2 := abs_le.1 (num b hb).dE
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨pay, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the loss table alone
    obtain ⟨N, h1⟩ := fixed_cover.{0, 0} κ hα hα1 (one_pos : (0 : ℝ) < 1) hx
    refine ⟨N, fun b hb hN => ?_⟩
    obtain ⟨V, hV⟩ : ∃ V, V = max (D b hb).s2H (D b hb).s2E := ⟨_, rfl⟩
    have v1 : (D b hb).s2H ≤ V := hV ▸ le_max_left _ _
    have v2 : (D b hb).s2E ≤ V := hV ▸ le_max_right _ _
    have v3 : V ≤ 1 + cKT κ.K κ.T + x := by
      rw [hV]; exact max_le (by linarith [(abs_le.1 (num b hb).s2H).2]) (by linarith [(abs_le.1 (num b hb).s2E).2])
    have hn := (D b hb).easy.n_pos
    refine ⟨_, _, measurable_fixLo _, measurable_fixHi _, h1 (D b hb).hard hN (sH b hb) V v1 Unit (Measure.dirac ()),
      h1 (D b hb).easy hN (sE b hb) V v2 Unit (Measure.dirac ()), ?_⟩
    refine (tableWidth_fix (D b hb).easy (Measure.dirac ()) _).le.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 := hx2 V (D b hb).dE v3 (by linarith [(num b hb).dE_ge])
    have en : (D b hb).hard.n = (D b hb).easy.n := rfl
    rw [en, Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le]
    have h3 : 0 ≤ 2 * zq (α / 2) / √((D b hb).easy.n) := by positivity
    calc 2 * ((1 + x) * (zq (α / 2) * (√V / √((D b hb).easy.n)))) = 2 * zq (α / 2) / √((D b hb).easy.n) * ((1 + x) * √V) := by ring
      _ ≤ 2 * zq (α / 2) / √((D b hb).easy.n) * ((√(1 + cKT κ.K κ.T) + ε) * √((D b hb).dE)) := mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by ring
  · -- the final models
    obtain ⟨ρ, hρ, N₁, G⟩ := gapInterval_of.{0} κ one_pos hα hα1 hc hε
    obtain ⟨N₂, h5⟩ := s2_le_cKT.{0} κ hρ
    refine ⟨max N₁ N₂, fun b hb hN m hm => ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
    · exact G (D b hb).hard ((le_max_left _ _).trans hN) (sH b hb) _ hc le_rfl (h5 (D b hb).hard ((le_max_right _ _).trans hN) (symH b hb))
        m ((le_max_left _ _).trans hm) a ha
    · exact G (D b hb).easy ((le_max_left _ _).trans hN) (sE b hb) _ hc le_rfl (h5 (D b hb).easy ((le_max_right _ _).trans hN) (symE b hb))
        m ((le_max_left _ _).trans hm) a ha
  · intro b hb m hm
    have h6 := gapWidth_le (D b hb).easy (m := m) (a := freshGap (D b hb).easy.cv) (z := zq (α / 2)) (c := cKT κ.K κ.T) hz.1.le hc
      (fun x w => freshGap_nonneg _ κ.two_le_K x w) (freshGap_integrable (D b hb).easy hm) (Dn_pos (D b hb).easy one_pos (sE b hb))
    have e := integral_freshGap (m := m) (D b hb).easy.cv (D b hb).easy.P (cond_bdd κ (D b hb).easy) κ.two_le_K hm
    rw [e] at h6
    exact h6
  · intro b hb G _ _ grp
    exact ⟨s2_eq_groups (D b hb).hard.cv grp (D b hb).PH (cond_bdd κ (D b hb).hard) κ.two_le_K (le_trans one_le_two hb),
      s2_eq_groups (D b hb).easy.cv grp (D b hb).PE (cond_bdd κ (D b hb).easy) κ.two_le_K (le_trans one_le_two hb)⟩
  · -- one retraining per observation
    obtain ⟨N₁, k1⟩ := (multistep_network.{0} κ).2.2 1 one_pos _ α hz ε hε
    obtain ⟨N₂, k2⟩ := retrain_err.{0} κ hε
    refine ⟨max N₁ N₂, fun b hb hN => ?_⟩
    have c1 := (abs_le.1 (k1 (D b hb).hard ((le_max_left _ _).trans hN) (sH b hb))).1
    have c2 := (abs_le.1 (k1 (D b hb).easy ((le_max_left _ _).trans hN) (sE b hb))).1
    refine ⟨by linarith, by linarith, ?_⟩
    obtain ⟨i, e⟩ := k2 (D b hb).easy ((le_max_right _ _).trans hN)
    have hd : 0 < (D b hb).dE := lt_of_lt_of_le one_pos (num b hb).dE_ge
    have h6 : (D b hb).easy.cv.s2 (D b hb).easy.P + ∫ x, |(D b hb).easy.cv.Vhat x - (D b hb).easy.cv.s2 (D b hb).easy.P| ∂(D b hb).easy.law
        ≤ (D b hb).dE + 2 * ε := by
      have h7 := (abs_le.1 (dd b hb)).2
      have h8 : (D b hb).easy.cv.s2 (D b hb).easy.P = (D b hb).s2E := rfl
      rw [h8] at e ⊢
      linarith
    refine (retrainWidth_le (D b hb).easy hz.1.le i h6 (zero_le_one.trans (num b hb).s2E_ge)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h9 := sqrt_excess (n := (D b hb).easy.n) (x := 2 * ε) hd (D b hb).easy.n_pos hε.le (by nlinarith [(num b hb).dE_ge])
    have h10 : 0 ≤ 2 * zq (α / 2) := by linarith [hz.1]
    calc 2 * zq (α / 2) * √(((D b hb).dE + 2 * ε) / (D b hb).easy.n)
        ≤ 2 * zq (α / 2) * ((1 + ε) * √((D b hb).dE / (D b hb).easy.n)) := mul_le_mul_of_nonneg_left h9 h10
      _ = _ := by ring
  · -- the training record
    intro ρ hρ
    obtain ⟨N₁, h1⟩ := read_cover.{0} κ hα hα1 (one_pos : (0 : ℝ) < 1) hρ hε
    obtain ⟨N₂, h2⟩ := read_width.{0} κ hz0 (one_pos : (0 : ℝ) < 1) hρ hx
    obtain ⟨N₃, h3⟩ := read_err.{0} κ hρ hx
    refine ⟨max N₁ (max N₂ N₃), fun b hb h w all hN hr => ?_⟩
    have hN₂ : N₂ ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN₃ : N₃ ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have c1 := (abs_le.1 (h1 (D b hb).hard h w all ((le_max_left _ _).trans hN) hr (sH b hb))).1
    have c2 := (abs_le.1 (h1 (D b hb).easy h w all ((le_max_left _ _).trans hN) hr (sE b hb))).1
    refine ⟨by linarith, by linarith,
      (h3 (D b hb).hard h w all hN₃ hr _ ((num b hb).s2H.trans (by linarith))).trans (ENNReal.ofReal_le_ofReal h2x),
      (h3 (D b hb).easy h w all hN₃ hr _ (dd b hb)).trans (ENNReal.ofReal_le_ofReal h2x),
      (h2 (D b hb).easy h w all hN₂ hr (sE b hb)).trans ?_⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hn := (D b hb).easy.n_pos
    have hd : 0 < (D b hb).dE := lt_of_lt_of_le one_pos (num b hb).dE_ge
    have h3 : √((D b hb).s2E) ≤ √((D b hb).dE) * (1 + x) := by
      refine (sqrt_near hd (D b hb).s2E).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      have h4 : |(D b hb).s2E - (D b hb).dE| / (2 * (D b hb).dE) ≤ x := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [dd b hb, (num b hb).dE_ge]
      linarith
    have h5 : √((D b hb).s2E / (D b hb).easy.n) ≤ (1 + x) * √((D b hb).dE / (D b hb).easy.n) := by
      rw [Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le, ← mul_div_assoc, mul_comm (1 + x)]
      exact div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg _)
    show (1 + x) * (2 * zq (α / 2) * √((D b hb).s2E / (D b hb).easy.n)) ≤ _
    calc (1 + x) * (2 * zq (α / 2) * √((D b hb).s2E / (D b hb).easy.n))
        ≤ (1 + x) * (2 * zq (α / 2) * ((1 + x) * √((D b hb).dE / (D b hb).easy.n))) := by gcongr
      _ = ((1 + x) * (1 + x)) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hx1 (by positivity)

/-- When a reading of the disagreement is at most `G`, a function of the training data with mean at most `L/b`, the interval that uses this
reading has nearly the textbook width. -/
theorem width_of_small_reading {κ : Const} {α ε L c : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hc : 0 ≤ c) {D : ∀ b, 2 ≤ b → Duo κ b}
    (hd : ∀ b (hb : 2 ≤ b), 1 ≤ (D b hb).s2E ∧ 1 ≤ (D b hb).dE) {G : ∀ b (hb : 2 ≤ b), (D b hb).easy.Ω → ℝ}
    (G0 : ∀ b hb x, 0 ≤ G b hb x) (Gi : ∀ b hb, Integrable (G b hb) (D b hb).easy.law)
    (Gm : ∀ b (hb : 2 ≤ b), ∫ x, G b hb x ∂(D b hb).easy.law ≤ L / b) :
    ∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∀ m : ℕ, ∀ a : (D b hb).easy.Ω → (Fin m → (D b hb).easy.Z) → ℝ,
      (∀ᵐ q ∂(D b hb).easy.law.prod (Measure.pi fun _ : Fin m => (D b hb).easy.P), a q.1 q.2 ≤ G b hb q.1) →
      gapWidth (D b hb).easy a (zq (α / 2)) c ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n))) := by
  have hz := isTwoSided_zq hα hα1
  have hK2 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  obtain ⟨N, hN⟩ := exists_nat_ge (((κ.K : ℝ) - 1) / 2 * L / ε)
  refine ⟨N, fun b hb hNb m a ha => ?_⟩
  obtain ⟨h1, h2⟩ := hd b hb
  have h5 : gapWidth (D b hb).easy a (zq (α / 2)) c ≤ gapWidth (D b hb).easy (m := m) (fun x _ => G b hb x) (zq (α / 2)) c := by
    refine lintegral_mono_ae (ha.mono fun q hq => ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (gapVar_mono κ.two_le_K hq)
      (D b hb).easy.n_pos.le)) hz.1.le) zero_le_two
  have hp := measurePreserving_fst (μ := (D b hb).easy.law) (ν := Measure.pi fun _ : Fin m => (D b hb).easy.P)
  have h6 := gapWidth_le (D b hb).easy (m := m) (a := fun x _ => G b hb x) (z := zq (α / 2)) (c := c) hz.1.le hc
    (fun x _ => G0 b hb x) (hp.integrable_comp_of_integrable (Gi b hb)) (Dn_pos (D b hb).easy one_pos (by rw [one_pow]; exact h1))
  have e : ∫ q : (D b hb).easy.Ω × (Fin m → (D b hb).easy.Z), G b hb q.1 ∂(D b hb).easy.law.prod (Measure.pi fun _ : Fin m => (D b hb).easy.P)
      = ∫ x, G b hb x ∂(D b hb).easy.law := PolyPrice.mp_int hp (Gi b hb).aestronglyMeasurable
  rw [e] at h6
  refine h5.trans (h6.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by have := hz.1; positivity))))
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ x, G b hb x ∂(D b hb).easy.law := ⟨_, rfl⟩
  have hAL : A ≤ L / b := hA ▸ Gm b hb
  rw [← hA]
  have h7 : ((κ.K : ℝ) - 1) / 2 * A / (D b hb).dE ≤ ε := by
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have h8 : ((κ.K : ℝ) - 1) / 2 * A ≤ ε := by
      have h9 : ((κ.K : ℝ) - 1) / 2 * A ≤ ((κ.K : ℝ) - 1) / 2 * (L / b) := mul_le_mul_of_nonneg_left hAL (by linarith)
      refine h9.trans ?_
      have h10 : ((κ.K : ℝ) - 1) / 2 * L / ε ≤ b := hN.trans (by exact_mod_cast hNb)
      rw [div_le_iff₀ hε] at h10
      rw [← mul_div_assoc, div_le_iff₀ hb0]
      linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h11 : √(1 + min c (((κ.K : ℝ) - 1) / 2 * A / (D b hb).dE)) ≤ 1 + ε := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith [min_le_right c (((κ.K : ℝ) - 1) / 2 * A / (D b hb).dE), sq_nonneg ε]
  exact h11

/-- **Keeping the final models is strictly cheaper than keeping the losses.** For every `K ≥ 2`, `T ≥ 1`, level `α` and accuracy `ε`: one
table of constants, one training procedure (full batches, steps of size one), and for every sample size a hard and a calm population, such
that

* every rung is valid for every network of the class (`RungsOnClass`);
* all four rungs hold on the pair (`RungsOnPair`; its first field is the lower bound `√(1+c) - ε` for everything that reads only loss
  tables, its third the validity of the interval that also reads the final models at fresh points);
* on the calm population the latter interval is at most `1 + ε` textbook widths wide, also when the labels of the fresh points are not
  used: `see` is what is seen of an observation without its labels, it is the same for almost all calm observations, and the width bound
  holds for every reading up to the label-free one. -/
theorem ladder_strict (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ RungsOnClass.{u} κ α ∧ ∃ D : ∀ b, 2 ≤ b → Duo κ b,
      (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S.lr t = 1) ∧ Numbers (D b hb) (cKT K T) ε) ∧
      RungsOnPair.{v} κ α ε (cKT K T) D ∧
      ∃ (𝒳 : ℕ → Type) (see : ∀ b (hb : 2 ≤ b), (D b hb).Z → 𝒳 b),
        (∀ b (hb : 2 ≤ b), ∃ u₀, ∀ᵐ ζ ∂(D b hb).PE, see b hb ζ = u₀) ∧
        ∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∀ m : ℕ, 1 ≤ m → ∀ a : (D b hb).easy.Ω → (Fin m → (D b hb).easy.Z) → ℝ,
          (∀ x w, a x w ≤ labelFreeGap (D b hb).easy.cv (see b hb) x fun i => see b hb (w i)) →
          gapWidth (D b hb).easy a (zq (α / 2)) (cKT K T)
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n))) := by
  have hz := isTwoSided_zq hα hα1
  have hc : 0 ≤ cKT K T := (cKT_pos hK T).le
  obtain ⟨x, hx, h2x, hx1, hx2⟩ := exists_small hc hε
  obtain ⟨m₀, r, i₀, H, hH, tau, lam, κE, hκ, δ, hδ, ⟨hm, hr, hTr, ht0, ht1⟩, hp⟩ :=
    strict_params.{v} K T hK hT hα hα1 (show 0 < x / 2 by positivity)
  have num : ∀ b (hb : 2 ≤ b), Numbers (duoS hK hH tau lam hκ T i₀ hb) (cKT K T) (x / 2) := fun b hb => by
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7⟩, -, -⟩ := hp b hb
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  refine ⟨Train.tabC K T m₀ r hK hH lam, rfl, rfl, ladder_class.{u} _ hα hα1, fun b hb => duoS hK hH tau lam hκ T i₀ hb,
    fun b hb => ⟨fun _ => rfl, ?_⟩, ?_, fun b => (Train.Fs m₀ r ((K - 1) * b) × (Train.Fs m₀ r ((K - 1) * b) × Train.Fs m₀ r ((K - 1) * b)))
      × (Fin m₀ → ℝ), fun b hb => seen (m := m₀) (r := r) (d := (K - 1) * b) (T := T),
    fun b hb => ⟨0, seen_calm tau κE i₀ (j0 hK hb)⟩, ?_⟩
  · have h := num b hb
    have hxε : x / 2 ≤ ε := by linarith
    exact ⟨h.dH.trans hxε, h.dE.trans hxε, h.s2H.trans hxε, h.s2E.trans hxε, h.s2H_ge, h.s2E_ge, h.dE_ge⟩
  · exact rungs_of_numbers (κ := Train.tabC K T m₀ r hK hH lam) hα hα1 hε hx h2x hx1 hx2 num
      ⟨δ, hδ, fun b hb => ((hp b hb).2.2.1).mono hz.1.le (show √(1 + cKT K T) - ε ≤ √(1 + cKT K T) - x / 2 by linarith)⟩
  · have gi := fun b (hb : 2 ≤ b) => mean_labelGap (K := K) (b := b) (T := T) hK (show 1 ≤ b by omega) hm ht0 ht1 hκ lam i₀ (j0 hK hb)
    obtain ⟨N, h⟩ := width_of_small_reading (κ := Train.tabC K T m₀ r hK hH lam) (L := 8 * lam ^ 2) (c := cKT K T) hα hα1 hε hc
      (D := fun b hb => duoS hK hH tau lam hκ T i₀ hb) (fun b hb => ⟨(num b hb).s2E_ge, (num b hb).dE_ge⟩)
      (G := fun b hb (x : CVNet.Pt K b → Train.Zc m₀ r ((K - 1) * b) T) => labelGap lam fun p => (x p).1)
      (fun b hb x => labelGap_nonneg hK lam _) (fun b hb => (gi b hb).1) (fun b hb => (gi b hb).2.trans (by
        have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
        have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
        exact div_le_div_of_nonneg_left (by positivity) hb0 (by nlinarith)))
    refine ⟨N, fun b hb hNb m h1m a ha => h b hb hNb m a ?_⟩
    exact (labelFree_easy hK hH tau lam hκ T i₀ hb hr hTr h1m).mono fun q hq => (ha q.1 q.2).trans hq

end Ladder.Calm
