import Ladder.ModelsPay
import Ladder.OneClassParams
/-! # One class, one training procedure, one hard population

`ladder_one_class`: the two separations of the ladder hold inside one class. For every number `Q` of labelled fresh points there are one
table of constants and, for every sample size, one training procedure, one hard population and two easy ones, such that all four rungs hold
on both pairs, and

* on the first pair the final models and at most `Q` labelled fresh points save nothing: every confidence set that reads them, the loss
  tables of all training steps and a seed is at least `√(1+c) - ε` textbook widths long, while rungs 3 and 4 give `1 + ε`;
* on the second pair they save everything: the interval of rung 2 is at most `1 + ε` textbook widths wide, without labels, while every
  confidence set that reads only the loss tables of all training steps is at least `√(1+c) - ε` textbook widths long. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace Ladder.Fresh
open PriceOfTable NetPrice CVNet PolyPrice Ladder
open PolyPrice.Train (stp)
universe u v

section
variable {K : ℕ} (hK : 2 ≤ K) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) {κE : ℝ} (hκ : κE ^ 2 ≤ 1) (T : ℕ) {m r : ℕ} (i₀ : Sl m r) {b : ℕ} (hb : 2 ≤ b)

/-- The two pairs have the same hard population and the same training procedure. -/
lemma same_hard : (Train.duoC hK hH tau lam hκ T m r hb).hard = (Calm.duoS hK hH tau lam hκ T i₀ hb).hard := by
  unfold Train.duoC Calm.duoS Duo.hard
  rfl

end

set_option maxHeartbeats 1000000 in
/-- **The four rungs are strictly apart inside one class.** The pairs `D` and `D'` have the same hard population and the same training
procedure. -/
theorem ladder_one_class (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) (Q : ℕ) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ RungsOnClass.{u} κ α ∧ ∃ D D' : ∀ b, 2 ≤ b → Duo κ b,
      (∀ b (hb : 2 ≤ b), (D b hb).hard = (D' b hb).hard ∧ (∀ t, (D b hb).S.lr t = 1) ∧ (∀ t, (D' b hb).S.lr t = 1) ∧
        Calm.Numbers (D b hb) (cKT K T) ε ∧ Calm.Numbers (D' b hb) (cKT K T) ε) ∧
      RungsOnPair.{0} κ α ε (cKT K T) D ∧ RungsOnPair.{v} κ α ε (cKT K T) D' ∧
      (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∀ q : ℕ, q ≤ Q → ModelsPay (D b hb) α q (√(1 + cKT K T) - ε)) ∧
      ∃ (𝒳 : ℕ → Type) (see : ∀ b (hb : 2 ≤ b), (D' b hb).Z → 𝒳 b),
        (∀ b (hb : 2 ≤ b), ∃ u₀, ∀ᵐ ζ ∂(D' b hb).PE, see b hb ζ = u₀) ∧
        ∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∀ m : ℕ, 1 ≤ m → ∀ a : (D' b hb).easy.Ω → (Fin m → (D' b hb).easy.Z) → ℝ,
          (∀ x w, a x w ≤ labelFreeGap (D' b hb).easy.cv (see b hb) x fun i => see b hb (w i)) →
          gapWidth (D' b hb).easy a (zq (α / 2)) (cKT K T)
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D' b hb).dE / (D' b hb).easy.n))) := by
  have hz := isTwoSided_zq hα hα1
  have hz0 : 0 < zq (α / 2) := hz.1
  have hc : 0 ≤ cKT K T := (cKT_pos hK T).le
  obtain ⟨x, hx, h2x, hx1, hx2⟩ := exists_small hc (show 0 < min ε 1 by positivity)
  have h2x' : 2 * x ≤ ε := h2x.trans (min_le_left _ _)
  have hx1' : (1 + x) * (1 + x) ≤ 1 + ε := hx1.trans (by linarith [min_le_left ε 1])
  have hx2' : ∀ V d : ℝ, V ≤ 1 + cKT K T + x → 1 - x ≤ d → (1 + x) * √V ≤ (√(1 + cKT K T) + ε) * √d := fun V d h1 h2 =>
    (hx2 V d h1 h2).trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1]) (Real.sqrt_nonneg _))
  have hx3 : x ≤ 1 := by linarith [h2x.trans (min_le_right ε 1)]
  -- the constant of the comparison, for every degree
  have hCr : ∀ r : ℕ, ∃ C : ℝ, 1 ≤ r → (0 ≤ C ∧ ∀ m b : ℕ, 1 ≤ m → 1 ≤ b → ∀ (q : ℕ) (H tau lam : ℝ) (T : ℕ), stp r ≤ T →
      ∃ R : Measure (Fin K → Fin q → ℝ), IsProbabilityMeasure R ∧ ∀ (hd : Bool) (kap : ℝ), kap ^ 2 ≤ 1 →
        TVLe (((CVNet.sampleLaw K b (Train.popP hd kap m r ((K - 1) * b))).prod (Measure.pi fun _ : Fin q => Train.popP hd kap m r ((K - 1) * b))).map
            fun s => (s.1, fun k j => ((Train.specP H tau lam m r ((K - 1) * b) K b).toCV T).φ s.1 k ∅ (s.2 j)))
          ((CVNet.sampleLaw K b (Train.popP hd kap m r ((K - 1) * b))).prod R)
          (√(q * C / m) + q * ((√(wLow K r))⁻¹ * (K * √(2 * lam ^ 2 / ((K : ℝ) * b)))))) := fun r => by
    by_cases hr : 1 ≤ r
    · obtain ⟨C, h1, h2⟩ := fresh_near hK hr
      exact ⟨C, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose Cr hCr using hCr
  -- the accuracy that is needed
  obtain ⟨e0, he0⟩ : ∃ e0 : ℝ → ℝ, e0 = fun tau => min (tau / 8) (ε / 2 * (2 * zq (α / 2)) / √(8 * (2 + cKT K T) / (tau / 4))) := ⟨_, rfl⟩
  have e0pos : ∀ tau : ℝ, 0 < tau → 0 < e0 tau := fun tau ht => by
    rw [he0]
    have : 0 < √(8 * (2 + cKT K T) / (tau / 4)) := Real.sqrt_pos.2 (by positivity)
    exact lt_min (by positivity) (by positivity)
  have hneed : ∀ (r : ℕ) (tau : ℝ), ∃ M : ℕ, 0 < tau → ∀ m : ℕ, M ≤ m → √(Q * Cr r / m) ≤ e0 tau / 2 := fun r tau => by
    by_cases ht : 0 < tau
    · obtain ⟨M, hM⟩ := small_of_large 1 (Q * Cr r) (half_pos (e0pos tau ht))
      exact ⟨M, fun _ m hm => by simpa only [one_mul] using hM m hm⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose need hneed using hneed
  obtain ⟨m, r, i₀, H, hH, tau, κE, hκ, ⟨hm, hr, hTr, ht0, ht1, hnm⟩, hp⟩ := both_params.{0, v} need K T hK hT hα hα1 (show 0 < x / 2 by positivity)
  obtain ⟨hC0, near⟩ := hCr r hr
  have hw := wLow_pos (K := K) (r := r) hK
  have num : ∀ b (hb : 2 ≤ b), Calm.Numbers (Train.duoC hK hH tau (lamC K r tau) hκ T m r hb) (cKT K T) (x / 2) := fun b hb => by
    obtain ⟨⟨d1, d2, d3, d4⟩, ⟨d5, d6, d7, d8⟩, hD, d9⟩ := (hp b hb).1
    have h := Train.near_C hK hH tau (lamC K r tau) hκ T m r hb ⟨d9, d1, d2, d3, d4, d8, d5, d6, d7⟩
    exact ⟨h.dH, h.dE, h.s2H, h.s2E, h.s2H_ge, h.s2E_ge, h.dE_ge⟩
  have pays : ∀ b (hb : 2 ≤ b), PathPays.{0} (Train.duoC hK hH tau (lamC K r tau) hκ T m r hb) α (tau / 4) (√(1 + cKT K T) - x / 2) :=
    fun b hb => Train.path_of_table hK hH tau (lamC K r tau) hκ T m r hb (hp b hb).1.2.2.1
  have num' : ∀ b (hb : 2 ≤ b), Calm.Numbers (Calm.duoS hK hH tau (lamC K r tau) hκ T i₀ hb) (cKT K T) (x / 2) := fun b hb => by
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7⟩, -, -⟩ := (hp b hb).2
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  have hxε : x / 2 ≤ ε := by linarith
  have wide : ∀ {b : ℕ} {E : Duo (Train.tabC K T m r hK hH (lamC K r tau)) b}, Calm.Numbers E (cKT K T) (x / 2) → Calm.Numbers E (cKT K T) ε :=
    fun h => ⟨h.dH.trans hxε, h.dE.trans hxε, h.s2H.trans hxε, h.s2E.trans hxε, h.s2H_ge, h.s2E_ge, h.dE_ge⟩
  have R1 : RungsOnPair.{0} (Train.tabC K T m r hK hH (lamC K r tau)) α ε (cKT K T) (fun b hb => Train.duoC hK hH tau (lamC K r tau) hκ T m r hb) := by
    exact Calm.rungs_of_numbers (κ := Train.tabC K T m r hK hH (lamC K r tau)) hα hα1 hε hx h2x' hx1' hx2' num
      ⟨tau / 4, by positivity, fun b hb => (pays b hb).mono hz.1.le (show √(1 + cKT K T) - ε ≤ √(1 + cKT K T) - x / 2 by linarith)⟩
  have R2 : RungsOnPair.{v} (Train.tabC K T m r hK hH (lamC K r tau)) α ε (cKT K T) (fun b hb => Calm.duoS hK hH tau (lamC K r tau) hκ T i₀ hb) := by
    exact Calm.rungs_of_numbers (κ := Train.tabC K T m r hK hH (lamC K r tau)) hα hα1 hε hx h2x' hx1' hx2' num'
      ⟨tau / 4, by positivity, fun b hb => ((hp b hb).2.2.2.1).mono hz.1.le (show √(1 + cKT K T) - ε ≤ √(1 + cKT K T) - x / 2 by linarith)⟩
  have R3 : ∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∀ q : ℕ, q ≤ Q → ModelsPay (Train.duoC hK hH tau (lamC K r tau) hκ T m r hb) α q (√(1 + cKT K T) - ε) := by
    obtain ⟨N, hN⟩ := small_of_large (Q * ((√(wLow K r))⁻¹ * K)) (2 * lamC K r tau ^ 2 / K) (half_pos (e0pos tau ht0))
    refine ⟨N, fun b hb hNb q hq 𝒰 _ ν _ C hC hcov => ?_⟩
    have hb1 : 1 ≤ b := by omega
    have hq' : (q : ℝ) ≤ Q := by exact_mod_cast hq
    obtain ⟨R, pR, hR⟩ := near m b hm hb1 q H tau (lamC K r tau) T hTr
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have small : √(q * Cr r / m) + q * ((√(wLow K r))⁻¹ * (K * √(2 * lamC K r tau ^ 2 / ((K : ℝ) * b)))) ≤ e0 tau := by
      have h1 : √(q * Cr r / m) ≤ √(Q * Cr r / m) := Real.sqrt_le_sqrt (by gcongr)
      have h2 := hneed r tau ht0 m hnm
      have h3 := hN b hNb
      have h4 : q * ((√(wLow K r))⁻¹ * (K * √(2 * lamC K r tau ^ 2 / ((K : ℝ) * b))))
          ≤ Q * ((√(wLow K r))⁻¹ * K) * √(2 * lamC K r tau ^ 2 / K / b) := by
        rw [div_div, mul_assoc (Q : ℝ), mul_assoc (√(wLow K r))⁻¹]
        exact mul_le_mul_of_nonneg_right hq' (by positivity)
      linarith
    have nn := num b hb
    have h0 : 0 ≤ e0 tau := (e0pos tau ht0).le
    have e1 : e0 tau ≤ tau / 4 / 2 := by rw [he0]; exact (min_le_left _ _).trans (by linarith)
    have e2 : e0 tau ≤ ε / 2 * (2 * zq (α / 2)) / √(8 * (2 + cKT K T) / (tau / 4)) := by rw [he0]; exact min_le_right _ _
    have nH := fresh_chain (T := T) hK hb1 H tau (lamC K r tau) true (1 / 2) ((hR true (1 / 2) (by norm_num)).mono small)
    have nE := fresh_chain (T := T) hK hb1 H tau (lamC K r tau) false κE ((hR false κE hκ).mono small)
    have key := @models_pay _ b (Train.duoC hK hH tau (lamC K r tau) hκ T m r hb) α (tau / 4) _ _ hα hα1 (by positivity)
      (lt_of_lt_of_le one_pos nn.s2H_ge) (lt_of_lt_of_le one_pos nn.dE_ge) (pays b hb) e1 q R pR nH nE 𝒰 _ ν _ C hC hcov
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
    exact width_num hz0 hc (show 0 < tau / 4 by positivity) (by linarith) le_rfl e2 h0
      (by linarith [(abs_le.1 nn.s2H).2]) nn.dE_ge (by positivity)
  have R4 : ∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∀ m' : ℕ, 1 ≤ m' →
      ∀ a : (Calm.duoS hK hH tau (lamC K r tau) hκ T i₀ hb).easy.Ω → (Fin m' → (Calm.duoS hK hH tau (lamC K r tau) hκ T i₀ hb).easy.Z) → ℝ,
        (∀ x w, a x w ≤ labelFreeGap (Calm.duoS hK hH tau (lamC K r tau) hκ T i₀ hb).easy.cv (Calm.seen (m := m) (r := r) (d := (K - 1) * b) (T := T)) x
          fun i => Calm.seen (w i)) →
        gapWidth (Calm.duoS hK hH tau (lamC K r tau) hκ T i₀ hb).easy a (zq (α / 2)) (cKT K T)
          ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((Calm.duoS hK hH tau (lamC K r tau) hκ T i₀ hb).dE / (Calm.duoS hK hH tau (lamC K r tau) hκ T i₀ hb).easy.n))) := by
    have gi := fun b (hb : 2 ≤ b) => Calm.mean_labelGap (K := K) (b := b) (T := T) hK (show 1 ≤ b by omega) hm ht0.ne' ht1 hκ (lamC K r tau) i₀ (Calm.j0 hK hb)
    obtain ⟨N, h⟩ := Calm.width_of_small_reading (κ := Train.tabC K T m r hK hH (lamC K r tau)) (L := 8 * lamC K r tau ^ 2) (c := cKT K T) hα hα1 hε hc
      (D := fun b hb => Calm.duoS hK hH tau (lamC K r tau) hκ T i₀ hb) (fun b hb => ⟨(num' b hb).s2E_ge, (num' b hb).dE_ge⟩)
      (G := fun b hb (x : CVNet.Pt K b → Train.Zc m r ((K - 1) * b) T) => Calm.labelGap (lamC K r tau) fun p => (x p).1)
      (fun b hb x => Calm.labelGap_nonneg hK (lamC K r tau) _) (fun b hb => (gi b hb).1) (fun b hb => (gi b hb).2.trans (by
        have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
        have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
        exact div_le_div_of_nonneg_left (by positivity) hb0 (by nlinarith)))
    refine ⟨N, fun b hb hNb m' h1m a ha => h b hb hNb m' a ?_⟩
    exact (Calm.labelFree_easy hK hH tau (lamC K r tau) hκ T i₀ hb hr hTr h1m).mono fun q hq => (ha q.1 q.2).trans hq
  have R0 : ∀ b (hb : 2 ≤ b), (Train.duoC hK hH tau (lamC K r tau) hκ T m r hb).hard = (Calm.duoS hK hH tau (lamC K r tau) hκ T i₀ hb).hard ∧
      (∀ t, (Train.duoC hK hH tau (lamC K r tau) hκ T m r hb).S.lr t = 1) ∧ (∀ t, (Calm.duoS hK hH tau (lamC K r tau) hκ T i₀ hb).S.lr t = 1) ∧
      Calm.Numbers (Train.duoC hK hH tau (lamC K r tau) hκ T m r hb) (cKT K T) ε ∧ Calm.Numbers (Calm.duoS hK hH tau (lamC K r tau) hκ T i₀ hb) (cKT K T) ε :=
    fun b hb => ⟨same_hard hK hH tau (lamC K r tau) hκ T i₀ hb, fun _ => rfl, fun _ => rfl, wide (num b hb), wide (num' b hb)⟩
  exact ⟨Train.tabC K T m r hK hH (lamC K r tau), rfl, rfl, ladder_class.{u} _ hα hα1,
    fun b hb => Train.duoC hK hH tau (lamC K r tau) hκ T m r hb, fun b hb => Calm.duoS hK hH tau (lamC K r tau) hκ T i₀ hb, R0, R1, R2, R3,
    fun b => (Train.Fs m r ((K - 1) * b) × (Train.Fs m r ((K - 1) * b) × Train.Fs m r ((K - 1) * b))) × (Fin m → ℝ),
    fun b hb => Calm.seen (m := m) (r := r) (d := (K - 1) * b) (T := T), fun b hb => ⟨0, Calm.seen_calm tau κE i₀ (Calm.j0 hK hb)⟩, R4⟩

end Ladder.Fresh
