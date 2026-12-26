import PubRecord.DblHyp
import CVNet.NormalApprox.Defs
import PolyPrice.TrainLaw
/-! # Variances for two independent samples side by side -/
open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace PubRecord
open CVNet
universe u

lemma int_mix_sq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : X → ℝ} {g : Y → ℝ} (hf : BM f) (hg : BM g) (h0 : ∫ x, f x ∂μ = 0) (c d : ℝ) :
    ∫ q : X × Y, (c * f q.1 + d * g q.2) ^ 2 ∂μ.prod ν = c ^ 2 * ∫ x, f x ^ 2 ∂μ + d ^ 2 * ∫ y, g y ^ 2 ∂ν := by
  have e : ∀ q : X × Y, (c * f q.1 + d * g q.2) ^ 2
      = (c ^ 2 * f q.1 ^ 2 + 2 * c * d * (f q.1 * g q.2)) + d ^ 2 * g q.2 ^ 2 := fun q => by ring
  have hf1 : BM fun q : X × Y => f q.1 := hf.comp measurable_fst
  have hg1 : BM fun q : X × Y => g q.2 := hg.comp measurable_snd
  have i1 : Integrable (fun q : X × Y => c ^ 2 * f q.1 ^ 2) (μ.prod ν) := ((hf1.pow 2).const_mul _).integrable
  have i2 : Integrable (fun q : X × Y => 2 * c * d * (f q.1 * g q.2)) (μ.prod ν) := ((hf1.mul hg1).const_mul _).integrable
  have i3 : Integrable (fun q : X × Y => d ^ 2 * g q.2 ^ 2) (μ.prod ν) := ((hg1.pow 2).const_mul _).integrable
  have i12 : Integrable (fun q : X × Y => c ^ 2 * f q.1 ^ 2 + 2 * c * d * (f q.1 * g q.2)) (μ.prod ν) := i1.add i2
  simp_rw [e]
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_mul f g, h0, integral_fun_fst (fun x => f x ^ 2), integral_fun_snd (fun y => g y ^ 2)]
  simp

lemma mp_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (h : MeasurePreserving f μ ν) {g : Y → ℝ} (hg : Measurable g) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- The samples of the first and of the second block. -/
def fs (x : Pt K b → Z × Z) (p : Pt K b) : Z := (x p).1
def sn (x : Pt K b → Z × Z) (p : Pt K b) : Z := (x p).2

lemma measurable_fs : Measurable (fs : (Pt K b → Z × Z) → Pt K b → Z) := Measurable.of_eval fun p =>
  measurable_fst.comp (measurable_pi_apply p)
lemma measurable_sn : Measurable (sn : (Pt K b → Z × Z) → Pt K b → Z) := Measurable.of_eval fun p =>
  measurable_snd.comp (measurable_pi_apply p)

lemma mp_split (P₁ P₂ : Measure Z) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    MeasurePreserving (fun x : Pt K b → Z × Z => (fs x, sn x)) (sampleLaw K b (P₁.prod P₂))
      ((sampleLaw K b P₁).prod (sampleLaw K b P₂)) := PolyPrice.Train.mp_unzip P₁ P₂

/-- Linear combination of the procedures on the two blocks. -/
def mix (A : CVArray Z K b) (c d : ℝ) : CVArray (Z × Z) K b where
  φ x k B ζ := c * A.φ (fs x) k B ζ.1 + d * A.φ (sn x) k B ζ.2
  reads k B B' x x' h h' := by
    funext ζ
    rw [A.reads k B B' (fs x) (fs x') h fun p hp hB => congrArg Prod.fst (h' p hp hB),
      A.reads k B B' (sn x) (sn x') h fun p hp hB => congrArg Prod.snd (h' p hp hB)]
  meas k B := (((A.meas k B).comp ((measurable_fs.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).const_mul c).add
    (((A.meas k B).comp ((measurable_sn.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))).const_mul d)

variable (A : CVArray Z K b) (c d : ℝ)

lemma mix_loss (x : Pt K b → Z × Z) (p : Pt K b) (B : Finset (Pt K b)) :
    (mix A c d).loss x p B = c * A.loss (fs x) p B + d * A.loss (sn x) p B := rfl

lemma mix_Rhat (x : Pt K b → Z × Z) : (mix A c d).Rhat x = c * A.Rhat (fs x) + d * A.Rhat (sn x) := by
  unfold CVArray.Rhat
  simp only [mix_loss, sum_add_distrib, ← mul_sum]
  ring

variable {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (P₁ P₂ : Measure Z) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
include hM

lemma mix_risk (x : Pt K b → Z × Z) (k : Fin K) (B : Finset (Pt K b)) :
    (mix A c d).risk (P₁.prod P₂) x k B = c * A.risk P₁ (fs x) k B + d * A.risk P₂ (sn x) k B := by
  have h1 : BM fun ζ : Z × Z => c * A.φ (fs x) k B ζ.1 := ((A.bm_phi hM (fs x) k B).comp measurable_fst).const_mul c
  have h2 : BM fun ζ : Z × Z => d * A.φ (sn x) k B ζ.2 := ((A.bm_phi hM (sn x) k B).comp measurable_snd).const_mul d
  show ∫ ζ : Z × Z, (c * A.φ (fs x) k B ζ.1 + d * A.φ (sn x) k B ζ.2) ∂P₁.prod P₂ = _
  rw [integral_add h1.integrable h2.integrable, integral_const_mul, integral_const_mul,
    integral_fun_fst (fun z => A.φ (fs x) k B z), integral_fun_snd (fun z => A.φ (sn x) k B z)]
  simp [CVArray.risk]

lemma mix_Rbar (x : Pt K b → Z × Z) :
    (mix A c d).Rbar (P₁.prod P₂) x = c * A.Rbar P₁ (fs x) + d * A.Rbar P₂ (sn x) := by
  unfold CVArray.Rbar
  simp only [mix_risk A c d hM P₁ P₂, sum_add_distrib, ← mul_sum]
  ring

lemma mix_condVar (x : Pt K b → Z × Z) (k : Fin K) (B : Finset (Pt K b)) :
    (mix A c d).condVar (P₁.prod P₂) x k B = c ^ 2 * A.condVar P₁ (fs x) k B + d ^ 2 * A.condVar P₂ (sn x) k B := by
  have h1 : BM fun z : Z => A.φ (fs x) k B z - A.risk P₁ (fs x) k B := (A.bm_phi hM (fs x) k B).sub (BM.const _)
  have h2 : BM fun z : Z => A.φ (sn x) k B z - A.risk P₂ (sn x) k B := (A.bm_phi hM (sn x) k B).sub (BM.const _)
  have h0 : ∫ z, (A.φ (fs x) k B z - A.risk P₁ (fs x) k B) ∂P₁ = 0 := by
    rw [integral_sub (A.bm_phi hM (fs x) k B).integrable (integrable_const _)]
    simp [CVArray.risk]
  have h := int_mix_sq (μ := P₁) (ν := P₂) h1 h2 h0 c d
  unfold CVArray.condVar
  rw [← h, mix_risk A c d hM P₁ P₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  show (c * A.φ (fs x) k B ζ.1 + d * A.φ (sn x) k B ζ.2 - _) ^ 2 = _
  ring

theorem mix_Dn : (mix A c d).Dn (P₁.prod P₂) = c ^ 2 * A.Dn P₁ + d ^ 2 * A.Dn P₂ := by
  have h : ∀ k : Fin K, ∫ x, (mix A c d).condVar (P₁.prod P₂) x k ∅ ∂sampleLaw K b (P₁.prod P₂)
      = c ^ 2 * (∫ x, A.condVar P₁ x k ∅ ∂sampleLaw K b P₁) + d ^ 2 * ∫ x, A.condVar P₂ x k ∅ ∂sampleLaw K b P₂ := by
    intro k
    have b1 : BM fun q : (Pt K b → Z) × (Pt K b → Z) => c ^ 2 * A.condVar P₁ q.1 k ∅ :=
      ((A.bm_condVar P₁ hM k ∅).comp measurable_fst).const_mul _
    have b2 : BM fun q : (Pt K b → Z) × (Pt K b → Z) => d ^ 2 * A.condVar P₂ q.2 k ∅ :=
      ((A.bm_condVar P₂ hM k ∅).comp measurable_snd).const_mul _
    simp_rw [mix_condVar A c d hM P₁ P₂]
    rw [mp_integral (mp_split (K := K) (b := b) P₁ P₂) (b1.add b2).1, integral_add b1.integrable b2.integrable, integral_const_mul,
      integral_const_mul, integral_fun_fst (fun x => A.condVar P₁ x k ∅), integral_fun_snd (fun x => A.condVar P₂ x k ∅)]
    simp
  unfold CVArray.Dn
  simp only [h, sum_add_distrib, ← mul_sum]
  ring

omit P₂ [IsProbabilityMeasure P₂] c d in
lemma err_mean (hK : 2 ≤ K) (hb : 2 ≤ b) : BM (fun x => A.Rhat x - A.Rbar P₁ x) ∧
    ∫ x, (A.Rhat x - A.Rbar P₁ x) ∂sampleLaw K b P₁ = 0 := by
  have hn := NormalApprox.npos hK hb
  have hs : √((K : ℝ) * b) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  have e : ∀ x, A.Rhat x - A.Rbar P₁ x = ((√((K : ℝ) * b))⁻¹ * (√((K : ℝ) * b))⁻¹) * ∑ p, A.J P₁ x p ∅ := fun x => by
    rw [mul_assoc, ← NormalApprox.W_eq A P₁ hK hb x, NormalApprox.W, inv_mul_cancel_left₀ hs]
  have hJ : BM fun x => ∑ p, A.J P₁ x p ∅ := BM.sum _ fun p _ => A.bm_J P₁ hM p ∅
  constructor
  · simp_rw [e]; exact hJ.const_mul _
  · simp_rw [e]
    rw [integral_const_mul, integral_finsetSum _ fun p _ => (A.bm_J P₁ hM p ∅).integrable, sum_eq_zero, mul_zero]
    intro p _
    have h := A.integral_J_mul P₁ hM p ∅ (g := fun _ => 1) measurable_const (G := 1) (fun _ => by simp) fun _ _ => rfl
    simpa using h

theorem mix_s2 (hK : 2 ≤ K) (hb : 2 ≤ b) : (mix A c d).s2 (P₁.prod P₂) = c ^ 2 * A.s2 P₁ + d ^ 2 * A.s2 P₂ := by
  obtain ⟨b1, m1⟩ := err_mean A hM P₁ hK hb
  obtain ⟨b2, -⟩ := err_mean A hM P₂ hK hb
  have h := int_mix_sq (μ := sampleLaw K b P₁) (ν := sampleLaw K b P₂) b1 b2 m1 c d
  have hm : BM fun q : (Pt K b → Z) × (Pt K b → Z) => (c * (A.Rhat q.1 - A.Rbar P₁ q.1) + d * (A.Rhat q.2 - A.Rbar P₂ q.2)) ^ 2 :=
    (((b1.comp measurable_fst).const_mul c).add ((b2.comp measurable_snd).const_mul d)).pow 2
  unfold CVArray.s2
  have e : ∀ x : Pt K b → Z × Z, ((mix A c d).Rhat x - (mix A c d).Rbar (P₁.prod P₂) x) ^ 2
      = (c * (A.Rhat (fs x) - A.Rbar P₁ (fs x)) + d * (A.Rhat (sn x) - A.Rbar P₂ (sn x))) ^ 2 := fun x => by
    rw [mix_Rhat, mix_Rbar A c d hM P₁ P₂]; ring
  simp_rw [e]
  rw [mp_integral (mp_split (K := K) (b := b) P₁ P₂) hm.1, h]
  ring

end

section
variable {Z Θ E : Type u} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {K b : ℕ}

theorem dbl_toCV (S : GDSpec Z Θ E K b) (c d : ℝ) (T : ℕ) : (dbl S c d).toCV T = mix (S.toCV T) c d :=
  CVArray.ext_phi fun x k B ζ => dbl_phi S c d T x k B ζ

end
end PubRecord
