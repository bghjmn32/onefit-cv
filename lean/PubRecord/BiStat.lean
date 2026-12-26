import PubRecord.Bi
import PubRecord.Stat
/-! # Variances for two different rules side by side -/
open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace PubRecord
open CVNet
universe u

section
variable {Z Z' : Type u} [MeasurableSpace Z] [MeasurableSpace Z'] {K b : ℕ}

/-- The samples of the first and of the second block. -/
def fsB (x : Pt K b → Z × Z') (p : Pt K b) : Z := (x p).1
def snB (x : Pt K b → Z × Z') (p : Pt K b) : Z' := (x p).2

lemma measurable_fsB : Measurable (fsB : (Pt K b → Z × Z') → Pt K b → Z) := Measurable.of_eval fun p =>
  measurable_fst.comp (measurable_pi_apply p)
lemma measurable_snB : Measurable (snB : (Pt K b → Z × Z') → Pt K b → Z') := Measurable.of_eval fun p =>
  measurable_snd.comp (measurable_pi_apply p)

lemma mp_splitB (P₁ : Measure Z) (P₂ : Measure Z') [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    MeasurePreserving (fun x : Pt K b → Z × Z' => (fsB x, snB x)) (sampleLaw K b (P₁.prod P₂))
      ((sampleLaw K b P₁).prod (sampleLaw K b P₂)) := PolyPrice.Train.mp_unzip P₁ P₂

/-- Linear combination of the procedures on the two blocks. -/
def mix2 (A : CVArray Z K b) (A' : CVArray Z' K b) (c d : ℝ) : CVArray (Z × Z') K b where
  φ x k B ζ := c * A.φ (fsB x) k B ζ.1 + d * A'.φ (snB x) k B ζ.2
  reads k B B' x x' h h' := by
    funext ζ
    rw [A.reads k B B' (fsB x) (fsB x') h fun p hp hB => congrArg Prod.fst (h' p hp hB),
      A'.reads k B B' (snB x) (snB x') h fun p hp hB => congrArg Prod.snd (h' p hp hB)]
  meas k B := (((A.meas k B).comp ((measurable_fsB.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).const_mul c).add
    (((A'.meas k B).comp ((measurable_snB.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))).const_mul d)

variable (A : CVArray Z K b) (A' : CVArray Z' K b) (c d : ℝ)

lemma mix2_loss (x : Pt K b → Z × Z') (p : Pt K b) (B : Finset (Pt K b)) :
    (mix2 A A' c d).loss x p B = c * A.loss (fsB x) p B + d * A'.loss (snB x) p B := rfl

lemma mix2_Rhat (x : Pt K b → Z × Z') : (mix2 A A' c d).Rhat x = c * A.Rhat (fsB x) + d * A'.Rhat (snB x) := by
  unfold CVArray.Rhat
  simp only [mix2_loss, sum_add_distrib, ← mul_sum]
  ring

variable {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hM' : ∀ x k B ζ, |A'.φ x k B ζ| ≤ M) (P₁ : Measure Z) (P₂ : Measure Z')
  [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
include hM hM'

lemma mix2_risk (x : Pt K b → Z × Z') (k : Fin K) (B : Finset (Pt K b)) :
    (mix2 A A' c d).risk (P₁.prod P₂) x k B = c * A.risk P₁ (fsB x) k B + d * A'.risk P₂ (snB x) k B := by
  have h1 : BM fun ζ : Z × Z' => c * A.φ (fsB x) k B ζ.1 := ((A.bm_phi hM (fsB x) k B).comp measurable_fst).const_mul c
  have h2 : BM fun ζ : Z × Z' => d * A'.φ (snB x) k B ζ.2 := ((A'.bm_phi hM' (snB x) k B).comp measurable_snd).const_mul d
  show ∫ ζ : Z × Z', (c * A.φ (fsB x) k B ζ.1 + d * A'.φ (snB x) k B ζ.2) ∂P₁.prod P₂ = _
  rw [integral_add h1.integrable h2.integrable, integral_const_mul, integral_const_mul,
    integral_fun_fst (fun z => A.φ (fsB x) k B z), integral_fun_snd (fun z => A'.φ (snB x) k B z)]
  simp [CVArray.risk]

lemma mix2_Rbar (x : Pt K b → Z × Z') :
    (mix2 A A' c d).Rbar (P₁.prod P₂) x = c * A.Rbar P₁ (fsB x) + d * A'.Rbar P₂ (snB x) := by
  unfold CVArray.Rbar
  simp only [mix2_risk A A' c d hM hM' P₁ P₂, sum_add_distrib, ← mul_sum]
  ring

lemma mix2_condVar (x : Pt K b → Z × Z') (k : Fin K) (B : Finset (Pt K b)) :
    (mix2 A A' c d).condVar (P₁.prod P₂) x k B = c ^ 2 * A.condVar P₁ (fsB x) k B + d ^ 2 * A'.condVar P₂ (snB x) k B := by
  have h1 : BM fun z : Z => A.φ (fsB x) k B z - A.risk P₁ (fsB x) k B := (A.bm_phi hM (fsB x) k B).sub (BM.const _)
  have h2 : BM fun z : Z' => A'.φ (snB x) k B z - A'.risk P₂ (snB x) k B := (A'.bm_phi hM' (snB x) k B).sub (BM.const _)
  have h0 : ∫ z, (A.φ (fsB x) k B z - A.risk P₁ (fsB x) k B) ∂P₁ = 0 := by
    rw [integral_sub (A.bm_phi hM (fsB x) k B).integrable (integrable_const _)]
    simp [CVArray.risk]
  have h := int_mix_sq (μ := P₁) (ν := P₂) h1 h2 h0 c d
  unfold CVArray.condVar
  rw [← h, mix2_risk A A' c d hM hM' P₁ P₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  show (c * A.φ (fsB x) k B ζ.1 + d * A'.φ (snB x) k B ζ.2 - _) ^ 2 = _
  ring

theorem mix2_Dn : (mix2 A A' c d).Dn (P₁.prod P₂) = c ^ 2 * A.Dn P₁ + d ^ 2 * A'.Dn P₂ := by
  have h : ∀ k : Fin K, ∫ x, (mix2 A A' c d).condVar (P₁.prod P₂) x k ∅ ∂sampleLaw K b (P₁.prod P₂)
      = c ^ 2 * (∫ x, A.condVar P₁ x k ∅ ∂sampleLaw K b P₁) + d ^ 2 * ∫ x, A'.condVar P₂ x k ∅ ∂sampleLaw K b P₂ := by
    intro k
    have b1 : BM fun q : (Pt K b → Z) × (Pt K b → Z') => c ^ 2 * A.condVar P₁ q.1 k ∅ :=
      ((A.bm_condVar P₁ hM k ∅).comp measurable_fst).const_mul _
    have b2 : BM fun q : (Pt K b → Z) × (Pt K b → Z') => d ^ 2 * A'.condVar P₂ q.2 k ∅ :=
      ((A'.bm_condVar P₂ hM' k ∅).comp measurable_snd).const_mul _
    simp_rw [mix2_condVar A A' c d hM hM' P₁ P₂]
    rw [mp_integral (mp_splitB (K := K) (b := b) P₁ P₂) (b1.add b2).1, integral_add b1.integrable b2.integrable, integral_const_mul,
      integral_const_mul, integral_fun_fst (fun x => A.condVar P₁ x k ∅), integral_fun_snd (fun x => A'.condVar P₂ x k ∅)]
    simp
  unfold CVArray.Dn
  simp only [h, sum_add_distrib, ← mul_sum]
  ring

theorem mix2_s2 (hK : 2 ≤ K) (hb : 2 ≤ b) : (mix2 A A' c d).s2 (P₁.prod P₂) = c ^ 2 * A.s2 P₁ + d ^ 2 * A'.s2 P₂ := by
  obtain ⟨b1, m1⟩ := err_mean A hM P₁ hK hb
  obtain ⟨b2, -⟩ := err_mean A' hM' P₂ hK hb
  have h := int_mix_sq (μ := sampleLaw K b P₁) (ν := sampleLaw K b P₂) b1 b2 m1 c d
  have hm : BM fun q : (Pt K b → Z) × (Pt K b → Z') => (c * (A.Rhat q.1 - A.Rbar P₁ q.1) + d * (A'.Rhat q.2 - A'.Rbar P₂ q.2)) ^ 2 :=
    (((b1.comp measurable_fst).const_mul c).add ((b2.comp measurable_snd).const_mul d)).pow 2
  unfold CVArray.s2
  have e : ∀ x : Pt K b → Z × Z', ((mix2 A A' c d).Rhat x - (mix2 A A' c d).Rbar (P₁.prod P₂) x) ^ 2
      = (c * (A.Rhat (fsB x) - A.Rbar P₁ (fsB x)) + d * (A'.Rhat (snB x) - A'.Rbar P₂ (snB x))) ^ 2 := fun x => by
    rw [mix2_Rhat, mix2_Rbar A A' c d hM hM' P₁ P₂]; ring
  simp_rw [e]
  rw [mp_integral (mp_splitB (K := K) (b := b) P₁ P₂) hm.1, h]
  ring

end

section
variable {Z Z' Θ E Θ' E' : Type u} [MeasurableSpace Z] [MeasurableSpace Z']
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup Θ'] [InnerProductSpace ℝ Θ'] [FiniteDimensional ℝ Θ'] [MeasurableSpace Θ'] [BorelSpace Θ']
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {K b : ℕ}

theorem bi_toCV {S : GDSpec Z Θ E K b} {S' : GDSpec Z' Θ' E' K b} (hO : SameOpt S S') (c d : ℝ) (T : ℕ) :
    (bi S S' c d).toCV T = mix2 (S.toCV T) (S'.toCV T) c d :=
  CVArray.ext_phi fun x k B ζ => bi_phi hO c d T x k B ζ

lemma mix2_sub (A : CVArray Z K b) (A' : CVArray Z' K b) (c c' d : ℝ) :
    (mix2 A A' c d).sub (mix2 A A' c' d) = mix2 A A' (c - c') 0 :=
  CVArray.ext_phi fun x k B ζ => by
    show (c * A.φ (fsB x) k B ζ.1 + d * A'.φ (snB x) k B ζ.2) - (c' * A.φ (fsB x) k B ζ.1 + d * A'.φ (snB x) k B ζ.2)
      = (c - c') * A.φ (fsB x) k B ζ.1 + 0 * A'.φ (snB x) k B ζ.2
    ring

end
end PubRecord
