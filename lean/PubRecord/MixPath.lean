import PubRecord.MixPay
import PubRecord.Reduce2
/-! # Lower bound after mixing in a flat block: all steps of both runs -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train
universe v

section
variable {κ : Const} {b : ℕ} (D F : Duo κ b)

/-- The first block mixed with a flat one: score `x·ℓ_D(z₁) + w·ℓ_F(z₂)`; the hard population is
hard ⊗ flat, the easy one easy ⊗ flat. -/
noncomputable def mixFlat {x w : ℝ} (hx : |x| ≤ 1) (hw : |w| ≤ 1) : Duo κ.dbl b where
  two_le_b := D.two_le_b
  Z := D.Z × F.Z
  Θ := WithLp 2 (D.Θ × F.Θ)
  E := WithLp 2 (D.E × F.E)
  S := bi D.S F.S x w
  PH := D.PH.prod F.PH
  PE := D.PE.prod F.PH
  hypH := bi_hyp D.hypH F.hypH hx hw
  hypE := bi_hyp D.hypE F.hypH hx hw
  trainLoss z e := D.trainLoss z.1 e.fst + F.trainLoss z.2 e.snd
  isGrad := bi_isGrad D F x w
  fullBatch := D.fullBatch
  sameInit k k' := by
    show WithLp.toLp 2 (D.S.init k, F.S.init k) = WithLp.toLp 2 (D.S.init k', F.S.init k')
    rw [D.sameInit k k', F.sameInit k k']
  noMomentum := D.noMomentum
  noDecay := D.noDecay

variable {D F} (hO : SameOpt D.S F.S) {x w : ℝ} (hx : |x| ≤ 1) (hw : |w| ≤ 1)
include hO

lemma mixFlat_s2H : (mixFlat D F hx hw).s2H = x ^ 2 * D.s2H + w ^ 2 * F.s2H := s2_bi hO x w D.PH F.PH
lemma mixFlat_s2E : (mixFlat D F hx hw).s2E = x ^ 2 * D.s2E + w ^ 2 * F.s2H := s2_bi hO x w D.PE F.PH
lemma mixFlat_dH : (mixFlat D F hx hw).dH = x ^ 2 * D.dH + w ^ 2 * F.dH := Dn_bi hO x w D.PH F.PH
lemma mixFlat_dE : (mixFlat D F hx hw).dE = x ^ 2 * D.dE + w ^ 2 * F.dH := Dn_bi hO x w D.PE F.PH

theorem mixFlat_near {c γ e : ℝ} (h : D.Near c e) (f1 : |F.s2H - 1| ≤ e) (f2 : |F.dH - 1| ≤ e) (g1 : 1 ≤ F.s2H) (g2 : 1 ≤ F.dH)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hx2 : x ^ 2 = γ) (hw2 : w ^ 2 = 1 - γ) : (mixFlat D F hx hw).Near (γ * c) (2 * e) := by
  have a1 := abs_le.1 h.dH
  have a2 := abs_le.1 h.dE
  have a3 := abs_le.1 h.s2H
  have a4 := abs_le.1 h.s2E
  have a6 := abs_le.1 f1
  have a7 := abs_le.1 f2
  have he : 0 ≤ e := (abs_nonneg _).trans h.dH
  have h2 : 0 ≤ 1 - γ := by linarith
  have q1 := h.s2H_ge
  have q2 := h.s2E_ge
  have q3 := h.dE_ge
  have q4 := h.dH_eq
  constructor
  · rw [mixFlat_dH hO, mixFlat_dE hO, q4]
  · rw [mixFlat_dH hO, hx2, hw2, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left a1.1 h0, mul_le_mul_of_nonneg_left a1.2 h0,
      mul_le_mul_of_nonneg_left a7.1 h2, mul_le_mul_of_nonneg_left a7.2 h2]
  · rw [mixFlat_dE hO, hx2, hw2, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left a2.1 h0, mul_le_mul_of_nonneg_left a2.2 h0,
      mul_le_mul_of_nonneg_left a7.1 h2, mul_le_mul_of_nonneg_left a7.2 h2]
  · rw [mixFlat_s2H hO, hx2, hw2, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left a3.1 h0, mul_le_mul_of_nonneg_left a3.2 h0,
      mul_le_mul_of_nonneg_left a6.1 h2, mul_le_mul_of_nonneg_left a6.2 h2]
  · rw [mixFlat_s2E hO, hx2, hw2, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left a4.1 h0, mul_le_mul_of_nonneg_left a4.2 h0,
      mul_le_mul_of_nonneg_left a6.1 h2, mul_le_mul_of_nonneg_left a6.2 h2]
  · rw [mixFlat_s2E hO, mixFlat_dE hO, hx2, hw2, abs_le]
    have a5 := abs_le.1 h.s2E_dE
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left a5.1 h0, mul_le_mul_of_nonneg_left a5.2 h0,
      mul_le_mul_of_nonneg_left a6.1 h2, mul_le_mul_of_nonneg_left a6.2 h2, mul_le_mul_of_nonneg_left a7.1 h2,
      mul_le_mul_of_nonneg_left a7.2 h2]
  · rw [mixFlat_s2H hO, hx2, hw2]
    nlinarith [mul_le_mul_of_nonneg_left q1 h0, mul_le_mul_of_nonneg_left g1 h2]
  · rw [mixFlat_s2E hO, hx2, hw2]
    nlinarith [mul_le_mul_of_nonneg_left q2 h0, mul_le_mul_of_nonneg_left g1 h2]
  · rw [mixFlat_dE hO, hx2, hw2]
    nlinarith [mul_le_mul_of_nonneg_left q3 h0, mul_le_mul_of_nonneg_left g2 h2]

omit hO in
lemma measurable_rbar_duo (D : Duo κ b) : Measurable (D.hard.cv.Rbar D.PH) := by
  unfold CVArray.Rbar
  exact (Finset.measurable_fun_sum _ fun k _ => D.hard.cv.measurable_risk D.PH k ∅).div_const _

theorem pathPays_mix {α δ q : ℝ}
    (h : ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (C : Set ((((Fin (κ.T + 1) → Pt κ.K b → ℝ) × (Fin (κ.T + 1) → Pt κ.K b → ℝ)) × 𝒰) × ℝ)), MeasurableSet C →
      1 - α - δ ≤ (((sampleLaw κ.K b D.PH).prod (sampleLaw κ.K b F.PH)).prod ν).real
        {q | (((ell D q.1.1, ell F q.1.2), q.2), x * D.hard.cv.Rbar D.PH q.1.1 + w * F.hard.cv.Rbar F.PH q.1.2) ∈ C} →
      ENNReal.ofReal (q * (2 * zq (α / 2) * √((mixFlat D F hx hw).dE / (mixFlat D F hx hw).easy.n)))
        ≤ ∫⁻ q, volume {s : ℝ | (((ell D q.1.1, ell F q.1.2), q.2), s) ∈ C} ∂((sampleLaw κ.K b D.PE).prod (sampleLaw κ.K b F.PH)).prod ν) :
    PathPays.{v} (mixFlat D F hx hw) α δ q := by
  intro 𝒰 _ ν _ C hC hc
  have mE := measurable_ell D
  have mF := measurable_ell F
  obtain ⟨G, hG⟩ : ∃ G : ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × (Fin (κ.T + 1) → Pt κ.K b → ℝ)) × 𝒰 → (Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰,
    G = fun q => (fun t p => x * q.1.1 t p + w * q.1.2 t p, q.2) := ⟨_, rfl⟩
  have mG : Measurable G := by rw [hG]; fun_prop
  have mC' : MeasurableSet {q : (((Fin (κ.T + 1) → Pt κ.K b → ℝ) × (Fin (κ.T + 1) → Pt κ.K b → ℝ)) × 𝒰) × ℝ | (G q.1, q.2) ∈ C} :=
    ((mG.comp measurable_fst).prodMk measurable_snd) hC
  have e1 : ∀ (P : Measure D.Z) [IsProbabilityMeasure P] (z : Pt κ.K b → D.Z × F.Z) (u : 𝒰),
      ((fun (t : Fin (κ.T + 1)) p => ((bi D.S F.S x w).toCV t).loss z p ∅), u) = G ((ell D (fsB z), ell F (snB z)), u) := by
    intro P _ z u
    rw [hG]
    exact Prod.ext (funext fun t => funext fun p => bi_loss hO x w t z p) rfl
  have e2 : ∀ z : Pt κ.K b → D.Z × F.Z, ((bi D.S F.S x w).toCV κ.dbl.T).Rbar (D.PH.prod F.PH) z
      = x * D.hard.cv.Rbar D.PH (fsB z) + w * F.hard.cv.Rbar F.PH (snB z) := fun z => by
    rw [cvA2_eq hO, mix2_Rbar _ _ _ _ (base_bdd D) (base_bdd F) D.PH F.PH]
    rfl
  have mL : Measurable fun q : ((Pt κ.K b → D.Z) × (Pt κ.K b → F.Z)) × 𝒰 => ((ell D q.1.1, ell F q.1.2), q.2) :=
    ((mE.comp (measurable_fst.comp measurable_fst)).prodMk (mF.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  have mR : Measurable fun q : ((Pt κ.K b → D.Z) × (Pt κ.K b → F.Z)) × 𝒰 =>
      x * D.hard.cv.Rbar D.PH q.1.1 + w * F.hard.cv.Rbar F.PH q.1.2 :=
    (((measurable_rbar_duo D).comp (measurable_fst.comp measurable_fst)).const_mul x).add
      (((measurable_rbar_duo F).comp (measurable_snd.comp measurable_fst)).const_mul w)
  have pH := (mp_splitB (K := κ.K) (b := b) D.PH F.PH).prod (MeasurePreserving.id ν)
  have pE := (mp_splitB (K := κ.K) (b := b) D.PE F.PH).prod (MeasurePreserving.id ν)
  have mS := (mL.prodMk mR) mC'
  have c1 : setCover (mixFlat D F hx hw).hard ν C = (((sampleLaw κ.K b D.PH).prod (sampleLaw κ.K b F.PH)).prod ν).real
      {q | (((ell D q.1.1, ell F q.1.2), q.2), x * D.hard.cv.Rbar D.PH q.1.1 + w * F.hard.cv.Rbar F.PH q.1.2)
        ∈ {q : (((Fin (κ.T + 1) → Pt κ.K b → ℝ) × (Fin (κ.T + 1) → Pt κ.K b → ℝ)) × 𝒰) × ℝ | (G q.1, q.2) ∈ C}} := by
    refine Eq.trans ?_ (pH.measureReal_preimage mS.nullMeasurableSet)
    unfold setCover
    refine congrArg (Measure.real _) (Set.ext fun q => ?_)
    have e3 : ((pathTbl (mixFlat D F hx hw).hard q.1, q.2), (mixFlat D F hx hw).hard.cv.Rbar (mixFlat D F hx hw).hard.P q.1)
        = (G ((ell D (fsB q.1), ell F (snB q.1)), q.2), x * D.hard.cv.Rbar D.PH (fsB q.1) + w * F.hard.cv.Rbar F.PH (snB q.1)) :=
      Prod.ext (e1 D.PH q.1 q.2) (e2 q.1)
    exact iff_of_eq (congrArg (· ∈ C) e3)
  have key := h 𝒰 ν _ mC' (hc.trans_eq c1)
  have mW : Measurable fun q : ((Pt κ.K b → D.Z) × (Pt κ.K b → F.Z)) × 𝒰 =>
      volume {s : ℝ | (((ell D q.1.1, ell F q.1.2), q.2), s)
        ∈ {q : (((Fin (κ.T + 1) → Pt κ.K b → ℝ) × (Fin (κ.T + 1) → Pt κ.K b → ℝ)) × 𝒰) × ℝ | (G q.1, q.2) ∈ C}} :=
    (measurable_measure_prodMk_left mC').comp mL
  refine key.trans (le_of_eq ?_)
  refine (pE.lintegral_comp mW).symm.trans (lintegral_congr fun q => ?_)
  show volume {s : ℝ | (G ((ell D (fsB q.1), ell F (snB q.1)), q.2), s) ∈ C} = volume {s : ℝ | ((pathTbl (mixFlat D F hx hw).easy q.1, q.2), s) ∈ C}
  have e4 : (pathTbl (mixFlat D F hx hw).easy q.1, q.2) = G ((ell D (fsB q.1), ell F (snB q.1)), q.2) := e1 D.PH q.1 q.2
  rw [e4]
  rfl

end

end PubRecord
