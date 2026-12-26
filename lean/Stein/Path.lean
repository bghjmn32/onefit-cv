import Stein.Replace

/-! # Replacing coordinates along an order: the covariance formula -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace Chatterjee
variable {n : ℕ} {E : Type*} [MeasurableSpace E]
variable {μ : I n → Measure E} [∀ i, IsProbabilityMeasure (μ i)]
variable {f g : (I n → E) → ℝ}

abbrev Order (n : ℕ) := Equiv.Perm (I n)
def past (σ : Order n) (k : ℕ) := univ.filter fun i => (σ.symm i).val < k
lemma fresh (σ : Order n) (i : I n) : σ i ∉ past σ i := by simp [past]
lemma next_set (σ : Order n) (i : I n) :
    insert (σ i) (past σ i) = past σ (i.val + 1) := by
  ext j
  simp only [past, mem_insert, mem_filter, mem_univ, true_and, ← σ.symm_apply_eq,
    Fin.ext_iff]
  omega

def edge (g f : (I n → E) → ℝ) (σ : Order n) (i : I n) (z : Pair n E) :=
  D g ∅ (σ i) z * D f (past σ i) (σ i) z

lemma path_integral (hf : MemLp f 2 (Measure.pi μ)) (hg : MemLp g 2 (Measure.pi μ))
    (h0 : (∫ x, f x ∂Measure.pi μ) = 0) (σ : Order n) :
    (∑ i, ∫ z, edge g f σ i z ∂P μ) = 2 * ∫ x, g x * f x ∂Measure.pi μ := by
  let a := fun k : ℕ => ∫ z, g (mix ∅ z) * f (mix (past σ k) z) ∂P μ
  have ha (k : ℕ) : Integrable (fun z => g (mix ∅ z) * f (mix (past σ k) z)) (P μ) :=
    (hg.comp_measurePreserving (mix_pres μ ∅)).integrable_mul
      (hf.comp_measurePreserving (mix_pres μ _))
  have hs (i : I n) : (∫ z, edge g f σ i z ∂P μ) = 2 * (a i - a (i.val + 1)) := by
    unfold edge
    rw [symm_step hf hg (fresh σ i)]
    simp only [D, next_set, mul_sub, integral_sub (ha i) (ha (i.val + 1)), a]
  have hleft : a 0 = ∫ x, g x * f x ∂Measure.pi μ := by
    have hm := mix_pres μ ∅
    have hm' : AEStronglyMeasurable (fun x => g x * f x) ((P μ).map (mix ∅)) := by
      rw [hm.map_eq]; exact (hg.integrable_mul hf).aestronglyMeasurable
    unfold a
    rw [show past σ 0 = ∅ by simp [past], ← integral_map hm.measurable.aemeasurable hm', hm.map_eq]
  have hright : a n = 0 := by
    have hm := pair_pres μ
    have hm' : AEStronglyMeasurable (fun x : (I n → E) × (I n → E) => g x.1 * f x.2)
        ((P μ).map (fun z => (mix ∅ z, mix univ z))) := by
      rw [hm.map_eq]
      exact ((hg.comp_measurePreserving measurePreserving_fst).integrable_mul
        (hf.comp_measurePreserving measurePreserving_snd)).aestronglyMeasurable
    unfold a
    rw [show past σ n = univ by ext i; simp [past]]
    erw [← integral_map hm.measurable.aemeasurable hm', hm.map_eq,
      integral_prod_mul, h0, mul_zero]
  simp_rw [hs]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => a j - a (j+1)),
    sum_range_sub', hleft, hright, sub_zero]

def scale (n : ℕ) : ℝ := (2 * (Fintype.card (Order n) : ℝ))⁻¹
lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
def B (g f : (I n → E) → ℝ) (z : Pair n E) :=
  scale n * ∑ σ : Order n, ∑ i, edge g f σ i z
def T (f : (I n → E) → ℝ) := B f f

lemma edge_int (hg : MemLp g 2 (Measure.pi μ)) (hf : MemLp f 2 (Measure.pi μ))
    (σ : Order n) (i : I n) : Integrable (edge g f σ i) (P μ) :=
  (D_lp hg ∅ (σ i)).integrable_mul (D_lp hf (past σ i) (σ i))

lemma B_int (hg : MemLp g 2 (Measure.pi μ)) (hf : MemLp f 2 (Measure.pi μ)) :
    Integrable (B g f) (P μ) :=
  (integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun i _ =>
    edge_int hg hf σ i).const_mul _

lemma integrate_edges {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {e : Order n → I n → Ω → ℝ} (h : ∀ σ i, Integrable (e σ i) ν) :
    (∫ z, scale n * ∑ σ, ∑ i, e σ i z ∂ν) =
    scale n * ∑ σ, ∑ i, ∫ z, e σ i z ∂ν := by
  rw [integral_const_mul, integral_finsetSum _ (fun σ _ =>
    integrable_finsetSum _ fun i _ => h σ i)]
  simp_rw [integral_finsetSum _ (fun i _ => h _ i)]

theorem covariance (hg : MemLp g 2 (Measure.pi μ)) (hf : MemLp f 2 (Measure.pi μ))
    (h0 : (∫ x, f x ∂Measure.pi μ) = 0) :
    (∫ z, B g f z ∂P μ) = ∫ x, g x * f x ∂Measure.pi μ := by
  unfold B
  rw [integrate_edges (edge_int hg hf)]
  simp_rw [path_integral hf hg h0]
  rw [sum_const, card_univ, nsmul_eq_mul, scale]
  have hp : (Fintype.card (Order n) : ℝ) ≠ 0 := by positivity
  field_simp

theorem T_mean (hf : MemLp f 2 (Measure.pi μ)) (h0 : (∫ x, f x ∂Measure.pi μ) = 0)
    (h1 : variance f (Measure.pi μ) = 1) : (∫ z, T f z ∂P μ) = 1 := by
  rw [T, covariance hf hf h0]
  simpa only [variance_eq_integral hf.aemeasurable, h0, sub_zero, sq] using h1

end Chatterjee
