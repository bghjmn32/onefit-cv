import PolyPrice.PathLower
import PolyPrice.Attain
/-! # One table of constants for the lower and the upper bound -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PolyPrice
open PriceOfTable CVNet
universe u v

/-- The surcharge constant: `c = 1` for one training step, and `c = μ_K =
(K-1)((K-2)/(K-1))^{K-2}` for two or more steps. -/
noncomputable def cKT (K T : ℕ) : ℝ := if T = 1 then 1 else muLim K

lemma cKT_nonneg {K : ℕ} (hK : 2 ≤ K) (T : ℕ) : 0 ≤ cKT K T := by
  unfold cKT; rw [← Train.cr_rT hK T]; exact Train.cr_nonneg hK _

theorem lower_of (core : CoreStmt) (var : VarStmt) (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ b, 2 ≤ b → ∃ D : Duo κ b,
      (∀ t, D.S.lr t = 1) ∧ D.Near (cKT K T) ε ∧ PathPays.{v} D α δ (√(1 + cKT K T) - ε) ∧ PathAlike.{v} D ε := by
  obtain ⟨m, r, H, hH, tau, lam, κE, hκ, δ, hδ, h⟩ := Train.lower_params.{v} core var K T hK hT hα hα1 hε
  refine ⟨Train.tabC K T m r hK hH lam, rfl, rfl, δ, hδ, fun b hb => ?_⟩
  obtain ⟨⟨d1, d2, d3, d4⟩, ⟨d5, d6, d7, d8⟩, hD, hA, d9⟩ := h b hb
  refine ⟨Train.duoC hK hH tau lam hκ T m r hb, fun _ => rfl,
    Train.near_C hK hH tau lam hκ T m r hb ⟨d9, d1, d2, d3, d4, d8, d5, d6, d7⟩, ?_, Train.alike_of_table hK hH tau lam hκ T m r hb hA⟩
  refine Train.path_of_table hK hH tau lam hκ T m r hb fun 𝒰 _ ν _ C hC hc => ?_
  exact hD 𝒰 ν C hC hc

lemma exists_small {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ x, 0 < x ∧ 2 * x ≤ ε ∧ (1 + x) * (1 + x) ≤ 1 + ε ∧
      ∀ V d : ℝ, V ≤ 1 + c + x → 1 - x ≤ d → (1 + x) * √V ≤ (√(1 + c) + ε) * √d := by
  have hq0 : 0 < √(1 + c) := Real.sqrt_pos.2 (by linarith)
  have hF : ContinuousAt (fun x : ℝ => (√(1 + c) + ε) * √(1 - x) - (1 + x) * √(1 + c + x)) 0 := by fun_prop
  have t1 : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < (√(1 + c) + ε) * √(1 - x) - (1 + x) * √(1 + c + x) := by
    refine hF.eventually (lt_mem_nhds ?_)
    simp only [sub_zero, Real.sqrt_one, mul_one, add_zero, one_mul]
    linarith
  have hG : ContinuousAt (fun x : ℝ => 1 + ε - (1 + x) * (1 + x)) 0 := by fun_prop
  have t2 : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < 1 + ε - (1 + x) * (1 + x) := by
    refine hG.eventually (lt_mem_nhds ?_)
    simp only [add_zero, mul_one]; linarith
  have t3 : ∀ᶠ x in 𝓝 (0 : ℝ), x < ε / 2 := gt_mem_nhds (half_pos hε)
  obtain ⟨x, ⟨⟨a1, a2⟩, a3⟩, a4⟩ :=
    ((((t1.and t2).and t3).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  have hx : 0 < x := a4
  refine ⟨x, hx, by linarith, by linarith, fun V d hV hd => ?_⟩
  have h1 : (1 + x) * √V ≤ (1 + x) * √(1 + c + x) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV) (by linarith)
  have h2 : (√(1 + c) + ε) * √(1 - x) ≤ (√(1 + c) + ε) * √d := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (by positivity)
  linarith

theorem headline_of (core : CoreStmt) (var : VarStmt) (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧
      (∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool),
        N ≤ I.b → ReadOK ρ I.b h w → σ ^ 2 ≤ I.cv.s2 I.P →
          |readCover I h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
          readWidth I h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n)))) ∧
      ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Duo κ b), 0 < δ ∧
        (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S.lr t = 1) ∧ (D b hb).Near (cKT K T) ε ∧
          PathPays.{v} (D b hb) α δ (√(1 + cKT K T) - ε)) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
          1 - α - ε ≤ readCover (D b hb).hard h w all (zq (α / 2)) ∧
          1 - α - ε ≤ readCover (D b hb).easy h w all (zq (α / 2)) ∧
          readErr (D b hb).hard h w all (1 + cKT K T) ≤ ENNReal.ofReal ε ∧
          readErr (D b hb).easy h w all (D b hb).dE ≤ ENNReal.ofReal ε ∧
          readWidth (D b hb).easy h w all (zq (α / 2))
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) ∧
        (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∃ A B : (Pt κ.K b → ℝ) × Unit → ℝ, Measurable A ∧ Measurable B ∧
          1 - α ≤ tableCover (D b hb).hard (Measure.dirac ()) A B ∧
          1 - α ≤ tableCover (D b hb).easy (Measure.dirac ()) A B ∧
          tableWidth (D b hb).easy (Measure.dirac ()) A B
            ≤ ENNReal.ofReal ((√(1 + cKT K T) + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hc := cKT_nonneg hK T
  obtain ⟨x, hx, h2x, hx1, hx2⟩ := exists_small hc hε
  have hxε : x ≤ ε := by linarith
  obtain ⟨κ, hκK, hκT, δ, hδ, h⟩ := lower_of.{v} core var K T hK hT hα hα1 hx
  choose D hD using h
  refine ⟨κ, hκK, hκT, fun σ hσ ρ hρ η hη => ?_, δ, D, hδ, fun b hb => ?_, fun ρ hρ => ?_, ?_⟩
  · obtain ⟨N₁, h1⟩ := read_cover.{u} κ hα hα1 hσ hρ hη
    obtain ⟨N₂, h2⟩ := read_width.{u} κ hz hσ hρ hη
    exact ⟨max N₁ N₂, fun I h w all hb hr hs => ⟨h1 I h w all ((le_max_left _ _).trans hb) hr hs,
      h2 I h w all ((le_max_right _ _).trans hb) hr hs⟩⟩
  · exact ⟨(hD b hb).1, (hD b hb).2.1.mono hxε, (hD b hb).2.2.1.mono hz.le (by linarith)⟩
  · obtain ⟨N₁, h1⟩ := read_cover.{0} κ hα hα1 (show (0 : ℝ) < 1 / 2 by norm_num) hρ hε
    obtain ⟨N₂, h2⟩ := read_width.{0} κ hz (show (0 : ℝ) < 1 / 2 by norm_num) hρ hx
    obtain ⟨N₃, h3⟩ := read_err.{0} κ hρ hx
    refine ⟨max N₁ (max N₂ N₃), fun b hb h w all hN hr => ?_⟩
    have near := (hD b hb).2.1
    have hN₂ : N₂ ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN₃ : N₃ ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have sH : ((1 : ℝ) / 2) ^ 2 ≤ (D b hb).hard.cv.s2 (D b hb).hard.P := le_trans (by norm_num) near.s2H_ge
    have sE : ((1 : ℝ) / 2) ^ 2 ≤ (D b hb).easy.cv.s2 (D b hb).easy.P := le_trans (by norm_num) near.s2E_ge
    have c1 := (abs_le.1 (h1 (D b hb).hard h w all ((le_max_left _ _).trans hN) hr sH)).1
    have c2 := (abs_le.1 (h1 (D b hb).easy h w all ((le_max_left _ _).trans hN) hr sE)).1
    refine ⟨by linarith, by linarith, (h3 (D b hb).hard h w all hN₃ hr _ near.s2H).trans (ENNReal.ofReal_le_ofReal h2x),
      (h3 (D b hb).easy h w all hN₃ hr _ near.s2E_dE).trans (ENNReal.ofReal_le_ofReal h2x),
      (h2 (D b hb).easy h w all hN₂ hr sE).trans ?_⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hn := (D b hb).easy.n_pos
    have hd : 0 < (D b hb).dE := lt_of_lt_of_le (by norm_num) near.dE_ge
    have h3 : √((D b hb).s2E) ≤ √((D b hb).dE) * (1 + x) := by
      refine (sqrt_near hd (D b hb).s2E).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      have h4 : |(D b hb).s2E - (D b hb).dE| / (2 * (D b hb).dE) ≤ x := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [near.s2E_dE, near.dE_ge]
      linarith
    have h5 : √((D b hb).s2E / (D b hb).easy.n) ≤ (1 + x) * √((D b hb).dE / (D b hb).easy.n) := by
      rw [Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le, ← mul_div_assoc, mul_comm (1 + x)]
      exact div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg _)
    show (1 + x) * (2 * zq (α / 2) * √((D b hb).s2E / (D b hb).easy.n)) ≤ _
    calc (1 + x) * (2 * zq (α / 2) * √((D b hb).s2E / (D b hb).easy.n))
        ≤ (1 + x) * (2 * zq (α / 2) * ((1 + x) * √((D b hb).dE / (D b hb).easy.n))) := by gcongr
      _ = ((1 + x) * (1 + x)) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hx1 (by positivity)
  · obtain ⟨N, h1⟩ := fixed_cover.{0, 0} κ hα hα1 (show (0 : ℝ) < 1 / 2 by norm_num) hx
    refine ⟨N, fun b hb hN => ?_⟩
    have near := (hD b hb).2.1
    have sH : ((1 : ℝ) / 2) ^ 2 ≤ (D b hb).hard.cv.s2 (D b hb).hard.P := le_trans (by norm_num) near.s2H_ge
    have sE : ((1 : ℝ) / 2) ^ 2 ≤ (D b hb).easy.cv.s2 (D b hb).easy.P := le_trans (by norm_num) near.s2E_ge
    obtain ⟨V, hV⟩ : ∃ V, V = max (D b hb).s2H (D b hb).s2E := ⟨_, rfl⟩
    have v1 : (D b hb).s2H ≤ V := hV ▸ le_max_left _ _
    have v2 : (D b hb).s2E ≤ V := hV ▸ le_max_right _ _
    have v3 : V ≤ 1 + cKT K T + x := by
      rw [hV]; exact max_le (by linarith [(abs_le.1 near.s2H).2]) (by linarith [(abs_le.1 near.s2E).2])
    have hn := (D b hb).easy.n_pos
    refine ⟨_, _, measurable_fixLo _, measurable_fixHi _, h1 (D b hb).hard hN sH V v1 Unit (Measure.dirac ()),
      h1 (D b hb).easy hN sE V v2 Unit (Measure.dirac ()), ?_⟩
    refine (tableWidth_fix (D b hb).easy (Measure.dirac ()) _).le.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 := hx2 V (D b hb).dE v3 (by linarith [(abs_le.1 near.dE).1])
    have en : (D b hb).hard.n = (D b hb).easy.n := rfl
    rw [en, Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le]
    have h3 : 0 ≤ 2 * zq (α / 2) / √((D b hb).easy.n) := by positivity
    calc 2 * ((1 + x) * (zq (α / 2) * (√V / √((D b hb).easy.n)))) = 2 * zq (α / 2) / √((D b hb).easy.n) * ((1 + x) * √V) := by ring
      _ ≤ 2 * zq (α / 2) / √((D b hb).easy.n) * ((√(1 + cKT K T) + ε) * √((D b hb).dE)) := mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by ring

theorem lower_liminf_of (core : CoreStmt) (var : VarStmt) (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ D : ∀ i : ℕ, Duo κ (i + 2),
      (∀ i, (∀ t, (D i).S.lr t = 1) ∧ (D i).Near (cKT K T) ε) ∧
      ∀ (𝒰 : ℕ → Type v) [∀ i, MeasurableSpace (𝒰 i)] (ν : ∀ i, Measure (𝒰 i)) [∀ i, IsProbabilityMeasure (ν i)]
        (C : ∀ i, Set (((Fin (κ.T + 1) → Pt κ.K (i + 2) → ℝ) × 𝒰 i) × ℝ)), (∀ i, MeasurableSet (C i)) →
        1 - α ≤ liminf (fun i => setCover (D i).hard (ν i) (C i)) atTop →
          ENNReal.ofReal (√(1 + cKT K T) - ε) ≤ liminf (fun i => setSize (D i).easy (ν i) (C i)
            / ENNReal.ofReal (2 * zq (α / 2) * √((D i).dE / (D i).easy.n))) atTop := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨κ, hκK, hκT, δ, hδ, h⟩ := lower_of.{v} core var K T hK hT hα hα1 hε
  choose D hD using fun i : ℕ => h (i + 2) (by omega)
  refine ⟨κ, hκK, hκT, D, fun i => ⟨(hD i).1, (hD i).2.1⟩, fun 𝒰 _ ν _ C hC hc => ?_⟩
  have hbd : IsBoundedUnder (· ≥ ·) atTop fun i => setCover (D i).hard (ν i) (C i) :=
    isBoundedUnder_of ⟨0, fun i => measureReal_nonneg⟩
  have h1 : ∀ᶠ i in atTop, 1 - α - δ < setCover (D i).hard (ν i) (C i) :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le (by linarith) hc) hbd
  refine le_liminf_of_le (by isBoundedDefault) (h1.mono fun i hi => ?_)
  have hd : 0 < (D i).dE := lt_of_lt_of_le (by norm_num) (hD i).2.1.dE_ge
  have hn := (D i).easy.n_pos
  have hw : 0 < 2 * zq (α / 2) * √((D i).dE / (D i).easy.n) := by positivity
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hw).ne') (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul' hw.le]
  exact (hD i).2.2.1 (𝒰 i) (ν i) (C i) (hC i) hi.le

end PolyPrice
