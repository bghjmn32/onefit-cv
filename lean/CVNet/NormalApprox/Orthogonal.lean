import CVNet.StatBase
/-! # Bounded measurable functions and the orthogonality identity -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet.NormalApprox

/-- Bounded and measurable. -/
def BM {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop := Measurable f ∧ ∃ G : ℝ, ∀ x, |f x| ≤ G

namespace BM
variable {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}

lemma const (c : ℝ) : BM (fun _ : Ω => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma add (hf : BM f) (hg : BM g) : BM (fun x => f x + g x) := by
  obtain ⟨hf, F, hF⟩ := hf; obtain ⟨hg, G, hG⟩ := hg
  exact ⟨hf.add hg, F + G, fun x => (abs_add_le _ _).trans (add_le_add (hF x) (hG x))⟩

lemma neg (hf : BM f) : BM (fun x => -f x) := by
  obtain ⟨hf, F, hF⟩ := hf
  exact ⟨hf.neg, F, fun x => by rw [abs_neg]; exact hF x⟩

lemma sub (hf : BM f) (hg : BM g) : BM (fun x => f x - g x) := by
  have h := hf.add hg.neg
  simpa only [sub_eq_add_neg] using h

lemma mul (hf : BM f) (hg : BM g) : BM (fun x => f x * g x) := by
  obtain ⟨hf, F, hF⟩ := hf; obtain ⟨hg, G, hG⟩ := hg
  refine ⟨hf.mul hg, F * G, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hF x) (hG x) (abs_nonneg _) ((abs_nonneg _).trans (hF x))

lemma pow (hf : BM f) (n : ℕ) : BM (fun x => f x ^ n) := by
  obtain ⟨hf, F, hF⟩ := hf
  refine ⟨hf.pow_const n, F ^ n, fun x => ?_⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hF x) n

lemma abs (hf : BM f) : BM (fun x => |f x|) := by
  obtain ⟨hf, F, hF⟩ := hf
  exact ⟨hf.abs, F, fun x => by rw [abs_abs]; exact hF x⟩

lemma div_const (hf : BM f) (c : ℝ) : BM (fun x => f x / c) := by
  have h := hf.mul (const (Ω := Ω) c⁻¹)
  simpa only [div_eq_mul_inv] using h

lemma sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (h : ∀ i ∈ s, BM (f i)) :
    BM (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (Ω := Ω) 0
  | insert a s ha ih =>
    have h1 : BM (fun x => f a x + ∑ i ∈ s, f i x) :=
      (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h1

lemma comp {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hb : ∀ x, |φ x| ≤ C) (hf : BM f) :
    BM (fun x => φ (f x)) := ⟨hφ.comp hf.1, C, fun _x => hb _⟩

lemma integrable (hf : BM f) (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨hf, F, hF⟩ := hf
  exact Integrable.of_bound hf.aestronglyMeasurable F (ae_of_all _ hF)

end BM

/-- Automation for `BM` (bounded and measurable). -/
macro "bm" : tactic => `(tactic| repeat' (first
  | assumption
  | exact BM.const _
  | apply BM.add
  | apply BM.sub
  | apply BM.mul
  | apply BM.pow
  | apply BM.neg
  | apply BM.abs
  | apply BM.div_const
  | (refine BM.sum _ ?_; intro _ _)))

lemma int_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : BM f) {c : ℝ} (hc : 0 < c) : ∫ x, |f x| ∂μ ≤ (c * ∫ x, f x ^ 2 ∂μ + 1 / c) / 2 := by
  have h1 : ∫ x, |f x| ∂μ ≤ ∫ x, (c * f x ^ 2 + 1 / c) / 2 ∂μ := by
    refine integral_mono (hf.abs.integrable μ) (BM.integrable (by bm) μ) fun x => ?_
    simp only
    have h2 : 0 ≤ (c * |f x| - 1) ^ 2 / c := by positivity
    have h3 : (c * |f x| - 1) ^ 2 / c = c * f x ^ 2 - 2 * |f x| + 1 / c := by
      field_simp
      rw [← sq_abs (f x)]; ring
    linarith
  refine h1.trans (le_of_eq ?_)
  rw [integral_div, integral_add (BM.integrable (by bm) μ) (integrable_const _), integral_const_mul]
  simp

lemma int_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : BM f) {c : ℝ} (hc : 0 < c) : ∫ x, f x ^ 2 ∂μ ≤ (c * ∫ x, f x ^ 4 ∂μ + 1 / c) / 2 := by
  have h := int_abs_le μ (hf.pow 2) hc
  have e1 : ∀ x, |f x ^ 2| = f x ^ 2 := fun x => abs_of_nonneg (sq_nonneg _)
  have e2 : ∀ x, (f x ^ 2) ^ 2 = f x ^ 4 := fun x => by ring
  simp_rw [e1, e2] at h
  exact h

theorem ortho {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : Type*} [MeasurableSpace Z]
    (μ : Measure (ι → Z)) [IsFiniteMeasure μ]
    (m : ι → (ι → Z) → ℝ) (m' : ι → ι → (ι → Z) → ℝ)
    (hm : ∀ j, BM (m j)) (hm' : ∀ j j', BM (m' j j'))
    (h1 : ∀ j j', j ≠ j' → ∀ x z, m' j j' (Function.update x j' z) = m' j j' x)
    (h2 : ∀ j (g : (ι → Z) → ℝ), BM g → (∀ x z, g (Function.update x j z) = g x) →
      ∫ x, m j x * g x ∂μ = 0)
    (h3 : ∀ j j', j ≠ j' → ∀ g : (ι → Z) → ℝ, BM g → (∀ x z, g (Function.update x j z) = g x) →
      ∫ x, m' j j' x * g x ∂μ = 0) :
    ∫ x, (∑ j, m j x) ^ 2 ∂μ ≤ ∑ j, ∫ x, m j x ^ 2 ∂μ
      + ∑ j, ∑ j' ∈ univ.erase j, ∫ x, (m j x - m' j j' x) ^ 2 ∂μ := by
  have hpair : ∀ j j', j ≠ j' → ∫ x, m j x * m j' x ∂μ
      ≤ (1 / 2) * ∫ x, (m j x - m' j j' x) ^ 2 ∂μ + (1 / 2) * ∫ x, (m j' x - m' j' j x) ^ 2 ∂μ := by
    intro j j' hjj
    have b1 := hm j
    have b2 := hm j'
    have b3 := hm' j j'
    have b4 := hm' j' j
    have a1 : ∫ x, m' j j' x * m j' x ∂μ = 0 := by
      rw [← h2 j' (m' j j') b3 (h1 j j' hjj)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only; ring
    have a2 : ∫ x, m j x * m' j' j x ∂μ = 0 := h2 j (m' j' j) b4 (h1 j' j hjj.symm)
    have a3 : ∫ x, m' j j' x * m' j' j x ∂μ = 0 := h3 j j' hjj (m' j' j) b4 (h1 j' j hjj.symm)
    have a4 : ∫ x, m j x * m j' x ∂μ = ∫ x, (m j x - m' j j' x) * (m j' x - m' j' j x) ∂μ := by
      have e : ∀ x, (m j x - m' j j' x) * (m j' x - m' j' j x)
          = m j x * m j' x - m j x * m' j' j x - m' j j' x * m j' x + m' j j' x * m' j' j x := by
        intro x; ring
      simp_rw [e]
      rw [integral_add (BM.integrable (by bm) μ) (BM.integrable (by bm) μ),
        integral_sub (BM.integrable (by bm) μ) (BM.integrable (by bm) μ),
        integral_sub (BM.integrable (by bm) μ) (BM.integrable (by bm) μ), a1, a2, a3]
      ring
    rw [a4, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (BM.integrable (by bm) μ) (BM.integrable (by bm) μ)]
    refine integral_mono (BM.integrable (by bm) μ) (BM.integrable (by bm) μ) fun x => ?_
    simp only
    nlinarith [sq_nonneg ((m j x - m' j j' x) - (m j' x - m' j' j x))]
  have e1 : ∀ x, (∑ j, m j x) ^ 2 = ∑ j, (m j x ^ 2 + ∑ j' ∈ univ.erase j, m j x * m j' x) := by
    intro x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ j), mul_add, Finset.mul_sum, sq]
  have hswap : ∑ j, ∑ j' ∈ univ.erase j, ∫ x, (m j' x - m' j' j x) ^ 2 ∂μ
      = ∑ j, ∑ j' ∈ univ.erase j, ∫ x, (m j x - m' j j' x) ^ 2 ∂μ := by
    refine Finset.sum_comm' fun a c => ?_
    simp [eq_comm]
  calc ∫ x, (∑ j, m j x) ^ 2 ∂μ
      = ∑ j, (∫ x, m j x ^ 2 ∂μ + ∑ j' ∈ univ.erase j, ∫ x, m j x * m j' x ∂μ) := by
        simp_rw [e1]
        rw [integral_finsetSum _ fun j _ => BM.integrable (by
          have b := hm; refine ((b j).pow 2).add (BM.sum _ fun i _ => (b j).mul (b i))) μ]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_add (((hm j).pow 2).integrable μ)
          ((BM.sum _ fun i _ => (hm j).mul (hm i)).integrable μ),
          integral_finsetSum _ fun i _ => ((hm j).mul (hm i)).integrable μ]
    _ ≤ ∑ j, (∫ x, m j x ^ 2 ∂μ + ∑ j' ∈ univ.erase j,
          ((1 / 2) * ∫ x, (m j x - m' j j' x) ^ 2 ∂μ + (1 / 2) * ∫ x, (m j' x - m' j' j x) ^ 2 ∂μ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine add_le_add le_rfl (Finset.sum_le_sum fun j' hj' => ?_)
        exact hpair j j' (Finset.ne_of_mem_erase hj').symm
    _ = _ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hswap]; ring

end CVNet.NormalApprox
