import PubRecord.Reduce2
import PubRecord.MirDuo
/-! # Mixing the mirrored block with a flat one -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable CVNet PolyPrice

/-- The four numbers of the second block: `s² ≈ 1 - β` on the hard side, `s² ≈ 1` on the easy
side, `D ≈ 1` on both. -/
structure MirrB {κ : Const} {b : ℕ} (D : Duo κ b) (β e : ℝ) : Prop where
  s2H : |D.s2H - (1 - β)| ≤ e
  s2E : |D.s2E - 1| ≤ e
  dH : |D.dH - 1| ≤ e
  dE : |D.dE - 1| ≤ e

section
variable {κ : Const} {b : ℕ} (D : Duo κ b)

/-- Mixes in a flat block: score `y·ℓ'(z₁) + w·ℓ'(z₂)`; the hard population is mirror ⊗ flat, the
easy one flat ⊗ flat. -/
noncomputable def addFlat {y w : ℝ} (hy : |y| ≤ 1) (hw : |w| ≤ 1) : Duo κ.dbl b where
  two_le_b := D.two_le_b
  Z := D.Z × D.Z
  Θ := WithLp 2 (D.Θ × D.Θ)
  E := WithLp 2 (D.E × D.E)
  S := bi D.S D.S y w
  PH := D.PH.prod D.PE
  PE := D.PE.prod D.PE
  hypH := bi_hyp D.hypH D.hypE hy hw
  hypE := bi_hyp D.hypE D.hypE hy hw
  trainLoss z e := D.trainLoss z.1 e.fst + D.trainLoss z.2 e.snd
  isGrad := bi_isGrad D D y w
  fullBatch := D.fullBatch
  sameInit k k' := by
    show WithLp.toLp 2 (D.S.init k, D.S.init k) = WithLp.toLp 2 (D.S.init k', D.S.init k')
    rw [D.sameInit k k']
  noMomentum := D.noMomentum
  noDecay := D.noDecay

variable {y w : ℝ} (hy : |y| ≤ 1) (hw : |w| ≤ 1)

lemma addFlat_s2H : (addFlat D hy hw).s2H = y ^ 2 * D.s2H + w ^ 2 * D.s2E := s2_bi (sameOpt D D rfl) y w D.PH D.PE
lemma addFlat_s2E : (addFlat D hy hw).s2E = y ^ 2 * D.s2E + w ^ 2 * D.s2E := s2_bi (sameOpt D D rfl) y w D.PE D.PE
lemma addFlat_dH : (addFlat D hy hw).dH = y ^ 2 * D.dH + w ^ 2 * D.dE := Dn_bi (sameOpt D D rfl) y w D.PH D.PE
lemma addFlat_dE : (addFlat D hy hw).dE = y ^ 2 * D.dE + w ^ 2 * D.dE := Dn_bi (sameOpt D D rfl) y w D.PE D.PE

theorem addFlat_mirr {β e : ℝ} (h : Mirr D e) (h0 : 0 ≤ β) (h1 : β ≤ 1) (hy2 : y ^ 2 = β) (hw2 : w ^ 2 = 1 - β) :
    MirrB (addFlat D hy hw) β e := by
  have a1 := abs_le.1 h.s2H
  have a2 := abs_le.1 h.s2E
  have a3 := abs_le.1 h.dH
  have a4 := abs_le.1 h.dE
  have h2 : 0 ≤ 1 - β := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [addFlat_s2H, hy2, hw2, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left a1.1 h0, mul_le_mul_of_nonneg_left a1.2 h0,
      mul_le_mul_of_nonneg_left a2.1 h2, mul_le_mul_of_nonneg_left a2.2 h2]
  · rw [addFlat_s2E, hy2, hw2, abs_le]
    constructor <;> linarith
  · rw [addFlat_dH, hy2, hw2, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left a3.1 h0, mul_le_mul_of_nonneg_left a3.2 h0,
      mul_le_mul_of_nonneg_left a4.1 h2, mul_le_mul_of_nonneg_left a4.2 h2]
  · rw [addFlat_dE, hy2, hw2, abs_le]
    constructor <;> linarith

lemma addFlat_law (P₁ P₂ : Measure D.Z) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    (sampleLaw κ.K b (P₁.prod P₂)).map (ell (addFlat D hy hw))
      = (((sampleLaw κ.K b P₁).map (ell D)).prod ((sampleLaw κ.K b P₂).map (ell D))).map
        fun q : (Fin (κ.T + 1) → Pt κ.K b → ℝ) × (Fin (κ.T + 1) → Pt κ.K b → ℝ) => fun t p => y * q.1 t p + w * q.2 t p := by
  have mE := measurable_ell D
  have p1 : IsProbabilityMeasure ((sampleLaw κ.K b P₁).map (ell D)) := (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure ((sampleLaw κ.K b P₂).map (ell D)) := (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).2 inferInstance
  have mF : Measurable fun q : (Fin (κ.T + 1) → Pt κ.K b → ℝ) × (Fin (κ.T + 1) → Pt κ.K b → ℝ) => fun t p => y * q.1 t p + w * q.2 t p := by
    fun_prop
  have h1 := mp_splitB (K := κ.K) (b := b) P₁ P₂
  have h2 := (⟨mE, rfl⟩ : MeasurePreserving (ell D) (sampleLaw κ.K b P₁) _).prod
    (⟨mE, rfl⟩ : MeasurePreserving (ell D) (sampleLaw κ.K b P₂) _)
  have h3 := h2.comp h1
  rw [← h3.map_eq, Measure.map_map mF h3.measurable]
  refine congrArg (fun g => Measure.map g _) (funext fun z => funext fun t => funext fun p => ?_)
  exact bi_loss (sameOpt D D rfl) y w t z p

theorem addFlat_tv {η : ℝ} (tv : TVLe (D.hard.law.map (pathTbl D.hard)) (D.easy.law.map (pathTbl D.easy)) η) :
    TVLe ((addFlat D hy hw).hard.law.map (pathTbl (addFlat D hy hw).hard))
      ((addFlat D hy hw).easy.law.map (pathTbl (addFlat D hy hw).easy)) η := by
  have mE := measurable_ell D
  have p1 : IsProbabilityMeasure ((sampleLaw κ.K b D.PH).map (ell D)) := (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure ((sampleLaw κ.K b D.PE).map (ell D)) := (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).2 inferInstance
  have mF : Measurable fun q : (Fin (κ.T + 1) → Pt κ.K b → ℝ) × (Fin (κ.T + 1) → Pt κ.K b → ℝ) => fun t p => y * q.1 t p + w * q.2 t p := by
    fun_prop
  have tv' : TVLe ((sampleLaw κ.K b D.PH).map (ell D)) ((sampleLaw κ.K b D.PE).map (ell D)) η := tv
  have h := (tv_prod_left ((sampleLaw κ.K b D.PE).map (ell D)) tv').map mF
  rw [← addFlat_law D hy hw D.PH D.PE, ← addFlat_law D hy hw D.PE D.PE] at h
  exact h

end
end PubRecord
