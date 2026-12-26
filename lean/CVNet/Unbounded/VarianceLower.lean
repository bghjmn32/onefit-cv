import CVNet.Unbounded.Decomposition
/-! # First-order lower bound for the true variance, for unbounded scores -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

theorem integral_resample_int (P : Measure Z) [IsProbabilityMeasure P] (p : Pt K b) {F : (Pt K b → Z) → ℝ}
    (hF : Integrable F (sampleLaw K b P)) :
    ∫ x, F x ∂sampleLaw K b P = ∫ x, (∫ z, F (Function.update x p z) ∂P) ∂sampleLaw K b P := by
  have hm : Measurable fun q : (Pt K b → Z) × Z => Function.update q.1 p q.2 := measurable_update'
  have h0 : (((sampleLaw K b P).prod P).map fun q : (Pt K b → Z) × Z => Function.update q.1 p q.2) = sampleLaw K b P :=
    map_update_pi P p
  have hF' : AEStronglyMeasurable F (((sampleLaw K b P).prod P).map fun q : (Pt K b → Z) × Z => Function.update q.1 p q.2) := by
    rw [h0]; exact hF.1
  have h1 : Integrable (fun q : (Pt K b → Z) × Z => F (Function.update q.1 p q.2)) ((sampleLaw K b P).prod P) :=
    (integrable_map_measure hF' hm.aemeasurable).mp (by rw [h0]; exact hF)
  conv_lhs => rw [← h0]
  rw [integral_map hm.aemeasurable hF', integral_prod _ h1]

variable {A : CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P] {g : Z → ℝ}

theorem int_J_g_ne (hφ : ∀ x k, Integrable (fun ζ => A.φ x k ∅ ζ) P) {p q : Pt K b} (hpq : q ≠ p)
    (hi : Integrable (fun x : Pt K b → Z => A.J P x p ∅ * g (x q)) (sampleLaw K b P)) :
    ∫ x : Pt K b → Z, A.J P x p ∅ * g (x q) ∂sampleLaw K b P = 0 := by
  rw [integral_resample_int P p hi]
  have h1 : ∀ x : Pt K b → Z, ∫ z, A.J P (Function.update x p z) p ∅ * g (Function.update x p z q) ∂P = 0 := fun x => by
    have h2 : ∀ z, A.J P (Function.update x p z) p ∅ * g (Function.update x p z q) = (A.φ x p.1 ∅ z - A.risk P x p.1 ∅) * g (x q) := fun z => by
      rw [A.J_update_self, Function.update_of_ne hpq]
    simp only [h2]
    rw [integral_mul_const, integral_sub (hφ x p.1) (integrable_const _), integral_const, probReal_univ, one_smul]
    show (A.risk P x p.1 ∅ - A.risk P x p.1 ∅) * _ = 0
    rw [sub_self, zero_mul]
  simp only [h1, integral_zero]

theorem int_J_g_self (hφg : ∀ x k, Integrable (fun ζ => A.φ x k ∅ ζ * g ζ) P) (hg1 : Integrable g P) (hg0 : ∫ z, g z ∂P = 0) (p : Pt K b)
    (hi : Integrable (fun x : Pt K b → Z => A.J P x p ∅ * g (x p)) (sampleLaw K b P)) :
    ∫ x : Pt K b → Z, A.J P x p ∅ * g (x p) ∂sampleLaw K b P = ∫ x, ∫ ζ, A.φ x p.1 ∅ ζ * g ζ ∂P ∂sampleLaw K b P := by
  rw [integral_resample_int P p hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show ∫ z, A.J P (Function.update x p z) p ∅ * g (Function.update x p z p) ∂P = ∫ ζ, A.φ x p.1 ∅ ζ * g ζ ∂P
  have h2 : ∀ z, A.J P (Function.update x p z) p ∅ * g (Function.update x p z p) = A.φ x p.1 ∅ z * g z - A.risk P x p.1 ∅ * g z := fun z => by
    rw [A.J_update_self, Function.update_self, sub_mul]
  simp only [h2]
  rw [integral_sub (hφg x p.1) (hg1.const_mul _), integral_const_mul, hg0, mul_zero, sub_zero]

theorem int_g_g_ne (hg0 : ∫ z, g z ∂P = 0) {p q : Pt K b} (hpq : q ≠ p)
    (hi : Integrable (fun x : Pt K b → Z => g (x p) * g (x q)) (sampleLaw K b P)) :
    ∫ x : Pt K b → Z, g (x p) * g (x q) ∂sampleLaw K b P = 0 := by
  rw [integral_resample_int P p hi]
  have h1 : ∀ x : Pt K b → Z, ∫ z, g (Function.update x p z p) * g (Function.update x p z q) ∂P = 0 := fun x => by
    have h2 : ∀ z, g (Function.update x p z p) * g (Function.update x p z q) = g z * g (x q) := fun z => by
      rw [Function.update_self, Function.update_of_ne hpq]
    simp only [h2]
    rw [integral_mul_const, hg0, zero_mul]
  simp only [h1, integral_zero]

namespace Env
variable {N J : ℕ} {R : ℝ} {Y : (Pt K b → Z) → ℝ}

omit [IsProbabilityMeasure P] in
theorem int_phi_mul (E : Env A P N J R Y) (hN : 2 ≤ N) [IsProbabilityMeasure P] (hg : Measurable g) (hg2 : Integrable (fun z => g z ^ 2) P)
    (x : Pt K b → Z) (k : Fin K) : Integrable (fun ζ => A.φ x k ∅ ζ * g ζ) P := by
  have h1 := (E.int_pow hN x k (B := ∅) (by simp)).1
  refine (h1.add hg2).mono' ((meas_phi A x k ∅).mul hg).aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
  show ‖A.φ x k ∅ ζ * g ζ‖ ≤ |A.φ x k ∅ ζ| ^ 2 + g ζ ^ 2
  rw [Real.norm_eq_abs, abs_mul, ← sq_abs (g ζ)]
  nlinarith [sq_nonneg (|A.φ x k ∅ ζ| - |g ζ|), abs_nonneg (A.φ x k ∅ ζ), abs_nonneg (g ζ)]

theorem s2_ge_test (E : Env A P N J R Y) (hN : 2 ≤ N) (hJ : 2 ≤ J) (hK : 2 ≤ K) (hb : 2 ≤ b) (hg : Measurable g)
    (hg2 : Integrable (fun z => g z ^ 2) P) (hg0 : ∫ z, g z ∂P = 0) :
    2 * ((∑ k, ∫ x, ∫ ζ, A.φ x k ∅ ζ * g ζ ∂P ∂sampleLaw K b P) / K) - ∫ z, g z ^ 2 ∂P ≤ A.s2 P := by
  have hn := NormalApprox.npos hK hb
  have hφ : ∀ x k, Integrable (fun ζ => A.φ x k ∅ ζ) P := fun x k => E.int_phi (by omega) x k (by simp)
  have hφg := fun x k => E.int_phi_mul hN hg hg2 x k
  have hg1 : Integrable g P := by
    refine ((integrable_const (1 : ℝ)).add hg2).mono' hg.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    show ‖g z‖ ≤ 1 + g z ^ 2
    rw [Real.norm_eq_abs, ← sq_abs (g z)]
    nlinarith [sq_nonneg (|g z| - 1), abs_nonneg (g z)]
  have mJ : ∀ p, Measurable fun x => A.J P x p ∅ := fun p => A.measurable_J P p ∅
  have mG : ∀ q : Pt K b, Measurable fun x : Pt K b → Z => g (x q) := fun q => hg.comp (measurable_pi_apply q)
  have iJ2 : ∀ p, Integrable (fun x => A.J P x p ∅ ^ 2) (sampleLaw K b P) := fun p =>
    (E.int_le (f := fun x => A.J P x p ∅ ^ 2) ((mJ p).pow_const 2) (c := 9) (by norm_num) hJ fun x => by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (E.abs_J_le (by omega) x p (by simp)) 2).trans (le_of_eq (by ring))).1
  have iG2 : ∀ q : Pt K b, Integrable (fun x : Pt K b → Z => g (x q) ^ 2) (sampleLaw K b P) := fun q =>
    integrable_comp_eval (μ := fun _ : Pt K b => P) (i := q) (f := fun z => g z ^ 2) hg2
  have prod : ∀ {u v : (Pt K b → Z) → ℝ}, Measurable u → Measurable v → Integrable (fun x => u x ^ 2) (sampleLaw K b P) →
      Integrable (fun x => v x ^ 2) (sampleLaw K b P) → Integrable (fun x => u x * v x) (sampleLaw K b P) := fun {u v} hu hv iu iv => by
    refine (iu.add iv).mono' (hu.mul hv).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    show ‖u x * v x‖ ≤ u x ^ 2 + v x ^ 2
    rw [Real.norm_eq_abs, abs_mul, ← sq_abs (u x), ← sq_abs (v x)]
    nlinarith [sq_nonneg (|u x| - |v x|), abs_nonneg (u x), abs_nonneg (v x)]
  have iJG : ∀ p q : Pt K b, Integrable (fun x : Pt K b → Z => A.J P x p ∅ * g (x q)) (sampleLaw K b P) := fun p q =>
    prod (mJ p) (mG q) (iJ2 p) (iG2 q)
  have iGG : ∀ p q : Pt K b, Integrable (fun x : Pt K b → Z => g (x p) * g (x q)) (sampleLaw K b P) := fun p q =>
    prod (mG p) (mG q) (iG2 p) (iG2 q)
  set c : ℝ := (√((K : ℝ) * b))⁻¹ with hc
  have hc2 : c * c = ((K : ℝ) * b)⁻¹ := by rw [hc, ← mul_inv, Real.mul_self_sqrt hn.le]
  have hWe : ∀ x, NormalApprox.W A P x = c * ∑ p, A.J P x p ∅ := fun x => NormalApprox.W_eq A P hK hb x
  have iW2 : Integrable (fun x => NormalApprox.W A P x ^ 2) (sampleLaw K b P) :=
    (E.int_le (f := fun x => NormalApprox.W A P x ^ 2) ((measurable_W A P).pow_const 2) (c := 9 * ((K : ℝ) * b) ^ 2) (by positivity) hJ fun x => by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (E.abs_W_le hK hb (by omega) x) 2).trans (le_of_eq (by ring))).1
  have eWH : ∀ x : Pt K b → Z, NormalApprox.W A P x * (c * ∑ q, g (x q)) = ((K : ℝ) * b)⁻¹ * ∑ p, ∑ q, A.J P x p ∅ * g (x q) := fun x => by
    rw [hWe, ← hc2, ← sum_mul_sum]; ring
  have eHH : ∀ x : Pt K b → Z, (c * ∑ q, g (x q)) ^ 2 = ((K : ℝ) * b)⁻¹ * ∑ p, ∑ q, g (x p) * g (x q) := fun x => by
    rw [← hc2, ← sum_mul_sum]; ring
  have iWH : Integrable (fun x : Pt K b → Z => NormalApprox.W A P x * (c * ∑ q, g (x q))) (sampleLaw K b P) := by
    simp only [eWH]
    exact (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => iJG p q).const_mul _
  have iHH : Integrable (fun x : Pt K b → Z => (c * ∑ q, g (x q)) ^ 2) (sampleLaw K b P) := by
    simp only [eHH]
    exact (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => iGG p q).const_mul _
  have hbr : (b : ℝ) ≠ 0 := by have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
                               linarith
  have hKr : (K : ℝ) ≠ 0 := by have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
                               linarith
  have vWH : ∫ x : Pt K b → Z, NormalApprox.W A P x * (c * ∑ q, g (x q)) ∂sampleLaw K b P
      = (∑ k, ∫ x, ∫ ζ, A.φ x k ∅ ζ * g ζ ∂P ∂sampleLaw K b P) / K := by
    simp only [eWH]
    rw [integral_const_mul, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => iJG p q]
    have h1 : ∀ p : Pt K b, ∫ x : Pt K b → Z, ∑ q, A.J P x p ∅ * g (x q) ∂sampleLaw K b P
        = ∫ x, ∫ ζ, A.φ x p.1 ∅ ζ * g ζ ∂P ∂sampleLaw K b P := fun p => by
      rw [integral_finsetSum _ fun q _ => iJG p q, sum_eq_single p (fun q _ hq => int_J_g_ne hφ hq (iJG p q))
        fun h => absurd (mem_univ p) h]
      exact int_J_g_self hφg hg1 hg0 p (iJG p p)
    simp only [h1]
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum]
    field_simp
  have vHH : ∫ x : Pt K b → Z, (c * ∑ q, g (x q)) ^ 2 ∂sampleLaw K b P = ∫ z, g z ^ 2 ∂P := by
    simp only [eHH]
    rw [integral_const_mul, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => iGG p q]
    have h1 : ∀ p : Pt K b, ∫ x : Pt K b → Z, ∑ q, g (x p) * g (x q) ∂sampleLaw K b P = ∫ z, g z ^ 2 ∂P := fun p => by
      rw [integral_finsetSum _ fun q _ => iGG p q, sum_eq_single p (fun q _ hq => int_g_g_ne hg0 hq (iGG p q))
        fun h => absurd (mem_univ p) h]
      have h2 : ∀ x : Pt K b → Z, g (x p) * g (x p) = g (x p) ^ 2 := fun x => (sq _).symm
      simp only [h2]
      exact integral_comp_eval (μ := fun _ : Pt K b => P) (i := p) (f := fun z => g z ^ 2) hg2.aestronglyMeasurable
    simp only [h1]
    rw [sum_const, nsmul_eq_mul, card_pt', ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
  have h0 : 0 ≤ ∫ x : Pt K b → Z, (NormalApprox.W A P x - c * ∑ q, g (x q)) ^ 2 ∂sampleLaw K b P := integral_nonneg fun _ => sq_nonneg _
  have h1 : ∀ x : Pt K b → Z, (NormalApprox.W A P x - c * ∑ q, g (x q)) ^ 2
      = NormalApprox.W A P x ^ 2 - 2 * (NormalApprox.W A P x * (c * ∑ q, g (x q))) + (c * ∑ q, g (x q)) ^ 2 := fun x => by ring
  simp only [h1] at h0
  have iD : Integrable (fun x : Pt K b → Z => NormalApprox.W A P x ^ 2 - 2 * (NormalApprox.W A P x * (c * ∑ q, g (x q)))) (sampleLaw K b P) :=
    iW2.sub (iWH.const_mul 2)
  rw [integral_add iD iHH, integral_sub iW2 (iWH.const_mul 2), integral_const_mul, vWH, vHH, ← s2_eq_W A P hn] at h0
  linarith

end Env
end

theorem MInstP.s2_ge_test {κ : ConstP} (I : MInstP.{u} κ) {g : I.Z → ℝ} (hg : Measurable g) (hg2 : Integrable (fun z => g z ^ 2) I.P)
    (hg0 : ∫ z, g z ∂I.P = 0) :
    2 * ((∑ k, ∫ x, ∫ ζ, I.cv.φ x k ∅ ζ * g ζ ∂I.P ∂I.law) / κ.K) - ∫ z, g z ^ 2 ∂I.P ≤ I.cv.s2 I.P := by
  obtain ⟨R, -, hR⟩ := MInstP.env.{u} κ 2 2 (by norm_num) one_pos
  exact (hR I).s2_ge_test le_rfl le_rfl κ.two_le_K I.two_le_b hg hg2 hg0

end CVNet
