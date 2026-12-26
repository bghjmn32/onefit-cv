import LengthBound.Placement
/-! # The cumulants of a weighted sum of squares of independent normal variables

The log density of one centred normal law with respect to another has, in suitable coordinates, the form
`∑ i, (h i ξ i² + log (1 - h i)) / 2` with independent standard normal `ξ i`. Its mean is `-∑ i, (-h i - log (1 - h i)) / 2`, its variance
`∑ i, h i² / 2`, its third cumulant `∑ i, h i³` and its fourth cumulant `3 ∑ i, h i⁴` (`cumulants_of_spectrum`). -/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace LengthBound

lemma integrable_gauss_pow (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := id) (by simp) n

/-- Integration by parts against the normal density. -/
lemma gauss_moment_succ (n : ℕ) : ∫ x, x ^ (n + 2) ∂gaussianReal 0 1 = (n + 1) * ∫ x, x ^ n ∂gaussianReal 0 1 := by
  have i : ∀ k : ℕ, Integrable fun x : ℝ => gaussianPDFReal 0 1 x * x ^ k := fun k => by
    have h := integrable_gauss_pow k
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF 0 1).aemeasurable
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
    simpa only [toReal_gaussianPDF, smul_eq_mul] using h
  have d : ∀ x, HasDerivAt (fun x => gaussianPDFReal 0 1 x * x ^ (n + 1))
      ((n + 1) * (gaussianPDFReal 0 1 x * x ^ n) - gaussianPDFReal 0 1 x * x ^ (n + 2)) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
      convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1
      push_cast; ring
    have h2 : HasDerivAt (gaussianPDFReal 0 1) (gaussianPDFReal 0 1 x * -x) x := by
      simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
      rw [mul_assoc]
      exact h1.exp.const_mul _
    convert h2.mul (hasDerivAt_pow (n + 1) x) using 1
    push_cast; ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable d (((i n).const_mul _).sub (i (n + 2))) (i (n + 1))
  rw [integral_sub ((i n).const_mul _) (i (n + 2)), integral_const_mul] at h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  linarith

lemma gauss_even_moments : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 ∧ ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 ∧
    ∫ x, x ^ 6 ∂gaussianReal 0 1 = 15 ∧ ∫ x, x ^ 8 ∂gaussianReal 0 1 = 105 := by
  have h0 : ∫ x : ℝ, x ^ 0 ∂gaussianReal 0 1 = 1 := by simp
  have h2 := gauss_moment_succ 0
  have h4 := gauss_moment_succ 2
  have h6 := gauss_moment_succ 4
  have h8 := gauss_moment_succ 6
  rw [h0] at h2; norm_num at h2
  rw [h2] at h4; norm_num at h4
  rw [h4] at h6; norm_num at h6
  rw [h6] at h8; norm_num at h8
  exact ⟨h2, h4, h6, h8⟩

section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- `U` has mean zero and a finite fourth moment; its variance is `v`, its third moment `c` and its fourth cumulant `q`. -/
structure Cumulants (μ : Measure Ω) (U : Ω → ℝ) (v c q : ℝ) : Prop where
  meas : Measurable U
  int : Integrable (fun o => U o ^ 4) μ
  one : ∫ o, U o ∂μ = 0
  two : ∫ o, U o ^ 2 ∂μ = v
  three : ∫ o, U o ^ 3 ∂μ = c
  four : ∫ o, U o ^ 4 ∂μ = q + 3 * v ^ 2

variable {μ : Measure Ω} {v c q v' c' q' : ℝ}

lemma cumulants_map {E : Type*} [MeasurableSpace E] {X : Ω → E} (hX : Measurable X) {f : E → ℝ} (hf : Measurable f) :
    Cumulants (μ.map X) f v c q ↔ Cumulants μ (fun o => f (X o)) v c q := by
  have e : ∀ n : ℕ, ∫ x, f x ^ n ∂μ.map X = ∫ o, f (X o) ^ n ∂μ := fun n =>
    integral_map hX.aemeasurable (hf.pow_const n).aestronglyMeasurable
  have e1 : ∫ x, f x ∂μ.map X = ∫ o, f (X o) ∂μ := integral_map hX.aemeasurable hf.aestronglyMeasurable
  have i : Integrable (fun x => f x ^ 4) (μ.map X) ↔ Integrable (fun o => f (X o) ^ 4) μ :=
    integrable_map_measure (hf.pow_const 4).aestronglyMeasurable hX.aemeasurable
  exact ⟨fun h => ⟨hf.comp hX, i.1 h.int, e1.symm.trans h.one, (e 2).symm.trans h.two, (e 3).symm.trans h.three, (e 4).symm.trans h.four⟩,
    fun h => ⟨hf, i.2 h.int, e1.trans h.one, (e 2).trans h.two, (e 3).trans h.three, (e 4).trans h.four⟩⟩

/-- The first four moments of the sum of two independent variables, by the binomial formula. -/
lemma moment_add [IsProbabilityMeasure μ] {U W : Ω → ℝ} (hU : Measurable U) (hW : Measurable W) (h : IndepFun U W μ)
    (u : Integrable (fun o => U o ^ 4) μ) (w : Integrable (fun o => W o ^ 4) μ) {n : ℕ} (hn : n ≤ 4) :
    Integrable (fun o => (U o + W o) ^ n) μ ∧
    ∫ o, (U o + W o) ^ n ∂μ = ∑ k ∈ range (n + 1), (∫ o, U o ^ k ∂μ) * (∫ o, W o ^ (n - k) ∂μ) * n.choose k := by
  have i : ∀ k ∈ range (n + 1), Integrable (fun o => U o ^ k * W o ^ (n - k) * (n.choose k : ℝ)) μ := fun k hk => by
    have h1 := (h.comp (measurable_id.pow_const k) (measurable_id.pow_const (n - k))).integrable_mul
      (integrable_pow_of_four hU u (n := k) (by rw [mem_range] at hk; omega)) (integrable_pow_of_four hW w (n := n - k) (by omega))
    exact h1.mul_const _
  simp_rw [add_pow]
  refine ⟨integrable_finsetSum _ i, ?_⟩
  rw [integral_finsetSum _ i]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_mul_const]
  congr 1
  exact h.integral_fun_comp_mul_comp (f := fun x => x ^ k) (g := fun x => x ^ (n - k)) hU.aemeasurable hW.aemeasurable
    (by fun_prop) (by fun_prop)

/-- Cumulants of independent variables add up. -/
lemma Cumulants.add [IsProbabilityMeasure μ] {U W : Ω → ℝ} (a : Cumulants μ U v c q) (b : Cumulants μ W v' c' q') (h : IndepFun U W μ) :
    Cumulants μ (fun o => U o + W o) (v + v') (c + c') (q + q') := by
  have m := fun n hn => moment_add a.meas b.meas h a.int b.int (n := n) hn
  have u0 : ∫ o, U o ^ 0 ∂μ = 1 := by simp
  have w0 : ∫ o, W o ^ 0 ∂μ = 1 := by simp
  have u1 : ∫ o, U o ^ 1 ∂μ = 0 := by simpa using a.one
  have w1 : ∫ o, W o ^ 1 ∂μ = 0 := by simpa using b.one
  refine ⟨a.meas.add b.meas, (m 4 le_rfl).1, ?_, ?_, ?_, ?_⟩
  · have h1 := (m 1 (by norm_num)).2
    simp only [sum_range_succ, range_zero, sum_empty] at h1
    norm_num [u1, w1, a.one, b.one] at h1
    exact h1
  · rw [(m 2 (by norm_num)).2]
    simp only [sum_range_succ, range_zero, sum_empty]
    norm_num [Nat.choose, u1, w1, a.one, b.one, a.two, b.two]; ring
  · rw [(m 3 (by norm_num)).2]
    simp only [sum_range_succ, range_zero, sum_empty]
    norm_num [Nat.choose, u1, w1, a.one, b.one, a.two, b.two, a.three, b.three]; ring
  · rw [(m 4 le_rfl).2]
    simp only [sum_range_succ, range_zero, sum_empty]
    norm_num [Nat.choose, u1, w1, a.one, b.one, a.two, b.two, a.three, b.three, a.four, b.four]; ring

lemma cumulants_sum [IsProbabilityMeasure μ] {ι : Type*} {Y : ι → Ω → ℝ} {v c q : ι → ℝ} (a : ∀ i, Cumulants μ (Y i) (v i) (c i) (q i))
    (h : iIndepFun Y μ) (s : Finset ι) :
    Cumulants μ (fun o => ∑ i ∈ s, Y i o) (∑ i ∈ s, v i) (∑ i ∈ s, c i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  | insert i s hi ih =>
    simp only [sum_insert hi]
    refine (a i).add ih ?_
    have h1 := (h.indepFun_finsetSum_of_notMem (fun j => (a j).meas) hi).symm
    rwa [show ∑ j ∈ s, Y j = fun o => ∑ j ∈ s, Y j o from funext fun o => Finset.sum_apply o s Y] at h1

/-- The mean, the central moments and the fourth cumulant of `T`, from the centred variable `T + k`. -/
lemma Cumulants.of_add_const [IsProbabilityMeasure μ] {T : Ω → ℝ} (hT : Measurable T) {k : ℝ} (a : Cumulants μ (fun o => T o + k) v c q) :
    Integrable (fun o => T o ^ 4) μ ∧ -k = ∫ o, T o ∂μ ∧ v = ∫ o, (T o - -k) ^ 2 ∂μ ∧ c = ∫ o, (T o - -k) ^ 3 ∂μ ∧
    q = ∫ o, (T o - -k) ^ 4 ∂μ - 3 * v ^ 2 := by
  have i4 : Integrable (fun o => T o ^ 4) μ :=
    ((integral_quartic a.meas a.int (k ^ 4) (-4 * k ^ 3) (6 * k ^ 2) (-4 * k) 1).1).congr (ae_of_all _ fun o => by ring)
  have i1 : Integrable T μ := by simpa using integrable_pow_of_four hT i4 (n := 1) (by norm_num)
  have h1 := a.one
  rw [integral_add i1 (integrable_const k), integral_const, probReal_univ, one_smul] at h1
  simp only [sub_neg_eq_add]
  exact ⟨i4, by linarith, a.two.symm, a.three.symm, by rw [a.four]; ring⟩

end

/-- One square: variance `g² / 2`, third cumulant `g³`, fourth cumulant `3 g⁴`. -/
lemma cumulants_square (g : ℝ) :
    Cumulants (gaussianReal 0 1) (fun x => g * (x ^ 2 - 1) / 2) (g ^ 2 / 2) (g ^ 3) (3 * g ^ 4) := by
  obtain ⟨m2, m4, m6, m8⟩ := gauss_even_moments
  have p := integral_quartic (P := gaussianReal 0 1) (T := fun x : ℝ => x ^ 2) (by fun_prop)
    (by simpa only [← pow_mul] using integrable_gauss_pow 8)
  have e : ∀ a b c d e : ℝ, ∫ x, (a + b * x ^ 2 + c * (x ^ 2) ^ 2 + d * (x ^ 2) ^ 3 + e * (x ^ 2) ^ 4) ∂gaussianReal 0 1
      = a + b + 3 * c + 15 * d + 105 * e := fun a b c d e => by
    rw [(p a b c d e).2]
    simp only [← pow_mul]
    norm_num only [m2, m4, m6, m8]
    ring
  refine ⟨by fun_prop, (p (g ^ 4 / 16) (-g ^ 4 / 4) (3 * g ^ 4 / 8) (-g ^ 4 / 4) (g ^ 4 / 16)).1.congr (ae_of_all _ fun x => by ring), ?_, ?_, ?_, ?_⟩
  · exact (integral_congr_ae (ae_of_all _ fun x => by ring)).trans ((e (-g / 2) (g / 2) 0 0 0).trans (by ring))
  · exact (integral_congr_ae (ae_of_all _ fun x => by ring)).trans ((e (g ^ 2 / 4) (-g ^ 2 / 2) (g ^ 2 / 4) 0 0).trans (by ring))
  · exact (integral_congr_ae (ae_of_all _ fun x => by ring)).trans
      ((e (-g ^ 3 / 8) (3 * g ^ 3 / 8) (-3 * g ^ 3 / 8) (g ^ 3 / 8) 0).trans (by ring))
  · exact (integral_congr_ae (ae_of_all _ fun x => by ring)).trans
      ((e (g ^ 4 / 16) (-g ^ 4 / 4) (3 * g ^ 4 / 8) (-g ^ 4 / 4) (g ^ 4 / 16)).trans (by ring))

/-- Mean, variance, third cumulant and fourth cumulant of `∑ i, (h i ξ i² + log (1 - h i)) / 2`. -/
lemma cumulants_of_spectrum {𝒪 ι : Type*} [MeasurableSpace 𝒪] [Fintype ι] {P : Measure 𝒪} {T : 𝒪 → ℝ} (hT : Measurable T) (h : ι → ℝ)
    (hlaw : P.map T = (Measure.pi fun _ : ι => gaussianReal 0 1).map fun ξ => ∑ i, (h i * ξ i ^ 2 + Real.log (1 - h i)) / 2) :
    Cumulants P (fun o => T o + ∑ i, (-h i - Real.log (1 - h i)) / 2) (∑ i, h i ^ 2 / 2) (∑ i, h i ^ 3) (∑ i, 3 * h i ^ 4) := by
  have hf : Measurable fun t : ℝ => t + ∑ i, (-h i - Real.log (1 - h i)) / 2 := measurable_id.add_const _
  rw [← cumulants_map (f := fun t : ℝ => t + ∑ i, (-h i - Real.log (1 - h i)) / 2) hT hf, hlaw, cumulants_map (by fun_prop) hf]
  have a : ∀ i, Cumulants (Measure.pi fun _ : ι => gaussianReal 0 1) (fun ξ => h i * (ξ i ^ 2 - 1) / 2) (h i ^ 2 / 2) (h i ^ 3) (3 * h i ^ 4) :=
    fun i => by
      rw [← cumulants_map (X := fun ξ : ι → ℝ => ξ i) (f := fun x => h i * (x ^ 2 - 1) / 2) (measurable_pi_apply i) (by fun_prop),
        (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq]
      exact cumulants_square (h i)
  have b := cumulants_sum a (iIndepFun_pi (X := fun i x => h i * (x ^ 2 - 1) / 2) fun i => by fun_prop) univ
  convert b using 2 with ξ
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

end LengthBound
