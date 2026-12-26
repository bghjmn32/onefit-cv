import Stein.Path

/-! # The remainder of the replacement argument -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace Chatterjee
variable {n : ℕ} {E : Type*} [MeasurableSpace E]
variable {μ : I n → Measure E} [∀ i, IsProbabilityMeasure (μ i)]
variable {f g : (I n → E) → ℝ}

/-- The sum of the third absolute moments of the differences. -/
def third (μ : I n → Measure E) (f : (I n → E) → ℝ) :=
  ∑ i, ∫ z, |D f ∅ i z|^3 ∂P μ

lemma cube_int (hf : MemLp f 3 (Measure.pi μ)) (s : Finset (I n)) (i : I n) :
    Integrable (fun z => |D f s i z|^3) (P μ) := by
  have hh : MemLp (D f s i) (↑(3 : ℕ)) (P μ) := by simpa using D_lp hf s i
  simpa only [Real.norm_eq_abs] using hh.integrable_norm_pow (by decide)

lemma young3 (a b : ℝ) :
    a^2 * |b| ≤ (2 * |a|^3 + |b|^3) / 3 := by
  rw [← sq_abs a]
  nlinarith only [mul_nonneg (sq_nonneg (|a| - |b|))
    (show 0 ≤ 2 * |a| + |b| by positivity)]

lemma cube_cost (hf : MemLp f 3 (Measure.pi μ)) {s : Finset (I n)}
    {i : I n} (hi : i ∉ s) {e : Pair n E → ℝ} (he : Integrable e (P μ))
    {M : ℝ} (hm : 0 ≤ M) (h : ∀ z, |e z| ≤ M * (D f ∅ i z)^2 * |D f s i z|) :
    |∫ z, e z ∂P μ| ≤ M * ∫ z, |D f ∅ i z|^3 ∂P μ := by
  have heq := (swap_pres μ s).integral_comp' (fun z => |D f ∅ i z|^3)
  simp only [fun z => (D_swap f hi z).2] at heq
  have ha := (cube_int hf ∅ i).const_mul 2
  have hb := cube_int hf s i
  refine abs_integral_le_integral_abs.trans ((integral_mono he.abs
    (((ha.add hb).div_const 3).const_mul M) ?_).trans ?_)
  · intro z
    apply (h z).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (young3 _ _) hm
  · erw [integral_const_mul, integral_div, integral_add ha hb, integral_const_mul, heq]
    exact le_of_eq (by ring)

def W (f : (I n → E) → ℝ) (z : Pair n E) := f (mix ∅ z)

theorem replacement (hf : MemLp f 3 (Measure.pi μ)) (h0 : (∫ x, f x ∂Measure.pi μ) = 0)
    {φ ψ : ℝ → ℝ} (hg : MemLp (φ ∘ f) 2 (Measure.pi μ))
    (hd : MemLp (ψ ∘ f) 2 (Measure.pi μ))
    {L M : ℝ} (hl : ∀ x, |ψ x| ≤ L) (hm : 0 ≤ M)
    (ht : ∀ x y, |φ x - φ y - ψ x * (x - y)| ≤ M * (x-y)^2) :
    |(∫ x, φ (f x) * f x ∂Measure.pi μ) - ∫ z, ψ (W f z) * T f z ∂P μ| ≤
      M / 2 * third μ f := by
  have hf2 := hf.mono_exponent (show (2 : ENNReal) ≤ 3 by norm_num)
  let e := fun (σ : Order n) (i : I n) (z : Pair n E) =>
    edge (φ ∘ f) f σ i z - ψ (W f z) * edge f f σ i z
  have hψ : AEStronglyMeasurable (fun z => ψ (W f z)) (P μ) :=
    (hd.comp_measurePreserving (mix_pres μ ∅)).aestronglyMeasurable
  have hψb : ∀ᵐ z ∂P μ, ‖ψ (W f z)‖ ≤ L :=
    Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hl _
  have ei (σ : Order n) (i : I n) : Integrable (e σ i) (P μ) :=
    (edge_int hg hf2 σ i).sub ((edge_int hf2 hf2 σ i).bdd_mul hψ hψb)
  have ec (σ : Order n) (i : I n) :
      |∫ z, e σ i z ∂P μ| ≤ M * ∫ z, |D f ∅ (σ i) z|^3 ∂P μ := by
    refine cube_cost hf (fresh σ i) (ei σ i) hm fun z => ?_
    unfold e edge W
    rw [← mul_assoc, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (ht _ _) (abs_nonneg _)
  have es (σ : Order n) : |∑ i, ∫ z, e σ i z ∂P μ| ≤ M * third μ f := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => ec σ i)).trans ?_)
    rw [← mul_sum, third, Equiv.sum_comp σ (fun i => ∫ z, |D f ∅ i z|^3 ∂P μ)]
  have heq : ∀ z, B (φ ∘ f) f z - ψ (W f z) * T f z =
      scale n * ∑ σ, ∑ i, e σ i z := by
    intro z
    unfold B T e
    unfold B
    simp only [sum_sub_distrib, ← mul_sum]
    ring
  change |(∫ x, (φ ∘ f) x * f x ∂Measure.pi μ) - _| ≤ _
  erw [← covariance hg hf2 h0, ← integral_sub (B_int hg hf2) ((B_int hf2 hf2).bdd_mul hψ hψb)]
  simp_rw [show B f f = T f from rfl, heq]
  rw [integrate_edges ei, abs_mul, abs_of_pos (scale_pos n)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun σ _ => es σ)) (scale_pos n).le).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, scale]
  have hp : (Fintype.card (Order n) : ℝ) ≠ 0 := by positivity
  field_simp
end Chatterjee
