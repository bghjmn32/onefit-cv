import PubRecord.Publish
import PubRecord.Board
/-! # Publishing a standard error against publishing the record -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

/-- One public draw: a design `a` with `h` sources per fold and a sign `e` for every point. -/
def Draw (K b : ℕ) : Type := (Fin K → Finset (Fin b)) × (Pt K b → Bool)

instance (K b : ℕ) : MeasurableSpace (Draw K b) := ⊤
instance (K b : ℕ) : DiscreteMeasurableSpace (Draw K b) := ⟨fun _ => trivial⟩
instance (K b : ℕ) : Finite (Draw K b) := by unfold Draw; infer_instance

/-- Law of the public draw: the design is uniform among all designs with `h` points per fold, the
signs are uniform, and the two are independent. -/
noncomputable def drawLaw (K b h : ℕ) : Measure (Draw K b) :=
  (((srcs K b h).card : ℝ≥0∞) * 2 ^ (K * b))⁻¹ • ∑ a ∈ srcs K b h, ∑ e : Pt K b → Bool, @Measure.dirac (Draw K b) _ (a, e)

lemma lintegral_drawLaw {K b h : ℕ} (f : Draw K b → ℝ≥0∞) :
    ∫⁻ w, f w ∂drawLaw K b h = (∑ a ∈ srcs K b h, ∑ e : Pt K b → Bool, f ((a, e) : Draw K b)) / ((srcs K b h).card * 2 ^ (K * b)) := by
  unfold drawLaw
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  rw [smul_eq_mul, ENNReal.div_eq_inv_mul]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  rw [lintegral_finsetSum_measure]
  exact sum_congr rfl fun e _ => lintegral_dirac _ _

lemma isProb_drawLaw {K b h : ℕ} (hb : h ≤ b) : IsProbabilityMeasure (drawLaw K b h) := by
  refine ⟨?_⟩
  have h1 := lintegral_drawLaw (K := K) (b := b) (h := h) (fun _ => 1)
  rw [lintegral_one] at h1
  rw [h1]
  have e : ((Finset.univ : Finset (Pt K b → Bool)).card : ℝ≥0∞) = 2 ^ (K * b) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast; rfl
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [e]
  have hc : ((srcs K b h).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 (Pooled.srcs_nonempty hb)).ne'
  exact ENNReal.div_self (mul_ne_zero hc (pow_ne_zero _ two_ne_zero)) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (by norm_num)))

lemma accurate_one (κ : Const) {ρ : ℝ} (hρ : 0 < ρ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool), N ≤ I.b → ReadOK ρ I.b h w →
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
        (I.law.prod ((drawLaw κ.K I.b h).prod ν)).real
          {q : (Pt κ.K I.b → I.Z) × (Draw κ.K I.b × 𝒰) | ζ < |I.Vtr h w all q.2.1.1 q.2.1.2 q.1 - I.cv.s2 I.P|} ≤ ζ := by
  obtain ⟨N, H⟩ := read_err.{u} κ hρ (t := ζ ^ 2 / 2) (by positivity)
  refine ⟨N, fun I h w all hN hr 𝒰 _ ν _ => ?_⟩
  obtain ⟨hh, hhb⟩ := hr.range hρ (le_trans one_le_two I.two_le_b)
  have := isProb_drawLaw (K := κ.K) hhb
  have h0 := H I h w all hN hr (I.cv.s2 I.P) (by rw [sub_self, abs_zero]; positivity)
  have e : 2 * (ζ ^ 2 / 2) = ζ * ζ := by ring
  rw [e] at h0
  obtain ⟨F, hF⟩ : ∃ F : (Pt κ.K I.b → I.Z) × Draw κ.K I.b → ℝ≥0∞,
    F = fun r => ENNReal.ofReal |I.Vtr h w all r.2.1 r.2.2 r.1 - I.cv.s2 I.P| := ⟨_, rfl⟩
  have mF : Measurable F := by
    rw [hF]
    exact measurable_from_prod_countable_left fun w' => ((measurable_Vtr I h w all w'.1 w'.2).sub_const _).abs.ennreal_ofReal
  have mp : MeasurePreserving (fun q : (Pt κ.K I.b → I.Z) × (Draw κ.K I.b × 𝒰) => (q.1, q.2.1))
      (I.law.prod ((drawLaw κ.K I.b h).prod ν)) (I.law.prod (drawLaw κ.K I.b h)) :=
    (MeasurePreserving.id I.law).prod measurePreserving_fst
  have i1 : ∫⁻ q, F (q.1, q.2.1) ∂(I.law.prod ((drawLaw κ.K I.b h).prod ν)) = readErr I h w all (I.cv.s2 I.P) := by
    rw [mp.lintegral_comp mF, lintegral_prod_symm _ mF.aemeasurable, lintegral_drawLaw, hF]
    rfl
  have mk := mul_meas_ge_le_lintegral₀ (μ := I.law.prod ((drawLaw κ.K I.b h).prod ν)) (f := fun q => F (q.1, q.2.1))
    (mF.comp mp.measurable).aemeasurable (ENNReal.ofReal ζ)
  have sub : {q : (Pt κ.K I.b → I.Z) × (Draw κ.K I.b × 𝒰) | ζ < |I.Vtr h w all q.2.1.1 q.2.1.2 q.1 - I.cv.s2 I.P|}
      ⊆ {q | ENNReal.ofReal ζ ≤ F (q.1, q.2.1)} := fun q hq => by
    rw [hF]; exact ENNReal.ofReal_le_ofReal (le_of_lt hq)
  have k1 := mk.trans (i1.le.trans h0)
  have k2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top k1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hζ.le, ENNReal.toReal_ofReal (by positivity)] at k2
  exact (measureReal_mono sub (measure_ne_top _ _)).trans (le_of_mul_le_mul_left k2 hζ)

namespace Pair
variable {κ : Const} {b : ℕ} (D : Pair κ b) {𝒰 : Type v}

/-- Each learner computes the estimate `V̂` of its `s²` from its own training record (standard
error `√(V̂/n)`) and publishes it in the format `φ`; `q.2.1` is the public draw. `V̂` depends on
the data, the learner's own trajectories and the draw, not on the population. -/
noncomputable def ownSE (φ : ℝ → ℝ) (h : ℕ) (w : ℝ) (all : Bool) (q : (Pt κ.K b → D.Z) × (Draw κ.K b × 𝒰)) : ℝ × ℝ :=
  (φ (D.i₁H.Vtr h w all q.2.1.1 q.2.1.2 q.1), φ (D.i₂H.Vtr h w all q.2.1.1 q.2.1.2 q.1))
end Pair

/-- The price when both learners publish standard errors computed from their own training records
in a format that is coarse at level `r`: every measurable confidence set that reads the loss
columns of both learners at every step, the two published numbers (`Pair.ownSE`), the whole
public draw and an independent seed, and covers `R̄¹ - R̄²` with probability at least `1-α-δ` on
the hard population, has expected length at least `q` times the textbook width of the difference
on the easy one. -/
def OwnPays {κ : Const} {b : ℕ} (D : Pair κ b) (α δ q r : ℝ) (h : ℕ) (w : ℝ) (all : Bool) : Prop :=
  ∀ φ : ℝ → ℝ, Coarse φ r → ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (C : Set ((PubIn κ.K b κ.T κ.T × (Draw κ.K b × 𝒰)) × ℝ)), MeasurableSet C →
      1 - α - δ ≤ toldCover D.hard ((drawLaw κ.K b h).prod ν) (D.ownSE φ h w all) C →
      ENNReal.ofReal (q * D.ref α) ≤ toldSize D.easy ((drawLaw κ.K b h).prod ν) (D.ownSE φ h w all) C

lemma measurable_draw {A : Type u} [MeasurableSpace A] {𝒰 : Type v} [MeasurableSpace 𝒰] {K b : ℕ} (F : Draw K b → A → ℝ)
    (hF : ∀ r, Measurable (F r)) : Measurable fun q : A × (Draw K b × 𝒰) => F q.2.1 q.1 := by
  have m1 : Measurable fun r : A × Draw K b => F r.2 r.1 := measurable_from_prod_countable_left hF
  have m2 : Measurable fun q : A × (Draw K b × 𝒰) => (q.1, q.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have m3 := m1.comp m2
  exact m3

lemma measurable_est {κ : Const} (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool) (𝒰 : Type v) [MeasurableSpace 𝒰] :
    Measurable fun q : (Pt κ.K I.b → I.Z) × (Draw κ.K I.b × 𝒰) => I.Vtr h w all q.2.1.1 q.2.1.2 q.1 :=
  measurable_draw (fun r x => I.Vtr h w all r.1 r.2 x) fun r => measurable_Vtr I h w all r.1 r.2

lemma EstPays.own (κ : Const) {ρ ζ : ℝ} (hρ : 0 < ρ) (hζ : 0 < ζ) :
    ∃ N : ℕ, ∀ (b : ℕ) (D : Pair κ b) (α δ q r : ℝ) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
      EstPays.{v} D α δ ζ q r → OwnPays.{v} D α δ q r h w all := by
  obtain ⟨N, H⟩ := accurate_one.{0, v} κ hρ hζ
  refine ⟨N, fun b D α δ q r h w all hN hr pays φ hφ 𝒰 _ ν _ C hC hc => ?_⟩
  have := isProb_drawLaw (K := κ.K) (hr.range hρ (le_trans one_le_two D.two_le_b)).2
  have a1 := H D.i₁H h w all hN hr 𝒰 ν
  have a2 := H D.i₂H h w all hN hr 𝒰 ν
  have a3 := H D.i₁E h w all hN hr 𝒰 ν
  have a4 := H D.i₂E h w all hN hr 𝒰 ν
  exact pays (Draw κ.K b × 𝒰) ((drawLaw κ.K b h).prod ν) _ _ (measurable_est D.i₁H h w all 𝒰) (measurable_est D.i₂H h w all 𝒰)
    ⟨a1, a2⟩ ⟨a3, a4⟩ φ hφ C hC hc

lemma own_records {α ε ϖ c : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hc : 0 < c) (hcϖ : 1 + c ≤ 2 / (1 - ϖ)) (hϖ1 : ϖ < 1) :
    ∃ y : ℝ, 0 < y ∧ y ≤ ε ∧ ∀ (κ : Const) (ρ : ℝ), 0 < ρ → ∃ N : ℕ, ∀ (b : ℕ) (D : Pair κ b) (h : ℕ) (w : ℝ) (all : Bool),
      D.Own c ϖ y → N ≤ b → ReadOK ρ b h w →
        1 - α - ε ≤ recCover D.hard h w all (zq (α / 2)) ∧ 1 - α - ε ≤ recCover D.easy h w all (zq (α / 2)) ∧
        recWidth D.easy h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + ε) * D.ref α) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hϖ : (c - 1) / (c + 1) ≤ ϖ := by
    rw [le_div_iff₀ (by linarith)] at hcϖ
    rw [div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨g, hgd⟩ : ∃ g, g = 2 * (1 - ϖ) := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hgd]; linarith
  have hg4 : g ≤ 4 := by
    have h1 : -1 ≤ (c - 1) / (c + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [hgd]; linarith
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = √(g / 4) := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσd]; positivity
  have hσ2 : σ ^ 2 = g / 4 := by rw [hσd]; exact Real.sq_sqrt (by positivity)
  obtain ⟨x, hx, -, hx1, -⟩ := exists_small hc.le (lt_min hε one_pos)
  have hxε : x ≤ ε := by
    have h1 := min_le_left ε 1
    nlinarith
  obtain ⟨y, hyd⟩ : ∃ y, y = min ε (min x (g / (4 * (6 + c)))) := ⟨_, rfl⟩
  have h6c : 0 < 6 + c := by linarith
  have hy0 : 0 < y := by rw [hyd]; positivity
  have hyε : y ≤ ε := hyd ▸ min_le_left _ _
  have hyx : y ≤ x := hyd ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hyg : (6 + c) * y ≤ g / 4 := by
    have h : y ≤ g / (4 * (6 + c)) := hyd ▸ (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hyc := mul_nonneg hc.le hy0.le
  have hyg4 : y ≤ g / 4 := by nlinarith
  have hy5 : 5 * y ≤ g / 4 := by nlinarith
  have hgp : 0 < 2 * (1 - ϖ) := by rw [← hgd]; exact hg0
  have hgp4 : 2 * (1 - ϖ) ≤ 4 := by rw [← hgd]; exact hg4
  have hygp : y ≤ 2 * (1 - ϖ) / 4 := by rw [← hgd]; exact hyg4
  refine ⟨y, hy0, hyε, fun κ ρ hρ => ?_⟩
  obtain ⟨N, H⟩ := (record_reading.{0} κ κ).2 α hα hα1 σ hσ ρ hρ x hx
  refine ⟨N, fun b D h w all own hN hr => ?_⟩
  have sH := abs_le.1 (own.hardNums hc.le hgp hgp4 hygp).2.2
  obtain ⟨hd, e1, e2⟩ := own.easyNums hgp hgp4 hygp
  have sE := abs_le.1 e2
  have dE := abs_le.1 own.dE
  rw [← hgd] at sH dE
  have hcg := mul_pos hc hg0
  have oneH : σ ^ 2 ≤ D.hard.diff.s2 D.hard.P := by
    show σ ^ 2 ≤ D.hard.diff.s2 D.PH
    rw [hσ2]; linarith [sH.1]
  have oneE : σ ^ 2 ≤ D.easy.diff.s2 D.easy.P := by
    show σ ^ 2 ≤ D.easy.diff.s2 D.PE
    rw [hσ2]; linarith [sE.1, dE.1]
  obtain ⟨a1, -⟩ := H D.hard h w all hN hr oneH
  obtain ⟨a2, a3⟩ := H D.easy h w all hN hr oneE
  refine ⟨by linarith [(abs_le.1 a1).1], by linarith [(abs_le.1 a2).1], a3.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hn : 0 < D.easy.n := D.easy.n_pos
  obtain ⟨d, hdd⟩ : ∃ d, d = D.easy.diff.Dn D.PE := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = D.easy.diff.s2 D.PE := ⟨_, rfl⟩
  rw [← hdd] at hd e1; rw [← hsd] at e1
  have h3 : √s ≤ √d * (1 + x) := by
    refine (sqrt_near hd s).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have h4 : |s - d| / (2 * d) ≤ x := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have h5 : √(s / D.easy.n) ≤ (1 + x) * √(d / D.easy.n) := by
    rw [Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le, ← mul_div_assoc, mul_comm (1 + x)]
    exact div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg _)
  show (1 + x) * (2 * zq (α / 2) * √(D.easy.diff.s2 D.PE / D.easy.n)) ≤ (1 + ε) * (2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n))
  rw [← hdd, ← hsd]
  calc (1 + x) * (2 * zq (α / 2) * √(s / D.easy.n))
      ≤ (1 + x) * (2 * zq (α / 2) * ((1 + x) * √(d / D.easy.n))) := by gcongr
    _ = ((1 + x) * (1 + x)) * (2 * zq (α / 2) * √(d / D.easy.n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hx1.trans (by linarith [min_le_left ε 1])) (by positivity)

theorem public_record_numbers_not_errors (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε ϖ c : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hc0 : 0 < c) (hcc : c ≤ cKT K T) (hcϖ : 1 + c ≤ 2 / (1 - ϖ)) (hϖ1 : ϖ < 1) {r : ℝ} (hr0 : 0 < r) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Pair κ b), 0 < δ ∧
      (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S₁.lr t = 1) ∧ (D b hb).Own c ϖ ε) ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
        OwnPays.{v} (D b hb) α δ (√(1 + c) - ε) r h w all ∧
        1 - α - ε ≤ recCover (D b hb).hard h w all (zq (α / 2)) ∧
        1 - α - ε ≤ recCover (D b hb).easy h w all (zq (α / 2)) ∧
        recWidth (D b hb).easy h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + ε) * (D b hb).ref α) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨y, hy0, hyε, R⟩ := own_records hα hα1 hε hc0 hcϖ hϖ1
  obtain ⟨κ, hκK, hκT, δ, ζ, hδ, hζ, H⟩ := public_record_published.{v} K T hK hT hα hα1 hy0 hc0 hcc hcϖ hϖ1 hr0
  choose D hD using H
  refine ⟨κ, hκK, hκT, δ, D, hδ, fun b hb => ⟨(hD b hb).1, (hD b hb).2.1.mono hyε⟩, fun ρ hρ => ?_⟩
  obtain ⟨N₁, h1⟩ := R κ ρ hρ
  obtain ⟨N₂, h2⟩ := EstPays.own.{v} κ hρ hζ
  refine ⟨max N₁ N₂, fun b hb h w all hN hr => ⟨?_, h1 b (D b hb) h w all (hD b hb).2.1 ((le_max_left _ _).trans hN) hr⟩⟩
  have key := h2 b (D b hb) α δ _ r h w all ((le_max_right _ _).trans hN) hr (hD b hb).2.2
  intro φ hφ 𝒰 _ ν _ C hC hc
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) ?_)) (key φ hφ 𝒰 ν C hC hc)
  unfold Pair.ref; positivity

end PubRecord
