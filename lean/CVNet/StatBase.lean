import CVNet.Variance.EfronStein
import CVNet.Variance.QuadraticForm
/-! # Basic facts about `K`-fold procedures -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

/-- Characterises the upper `α` quantile of the standard normal: `P(|N| ≤ z) = 1 - α`. -/
def IsTwoSided (z α : ℝ) : Prop := 0 < z ∧ (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)

/-- Coverage: `P(|√n (R̂ - R̄)| ≤ z √V̂)`; the half-width is zero when `V̂ ≤ 0`. -/
noncomputable def cover (z : ℝ) : ℝ :=
  (sampleLaw K b P).real {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(A.Vhat x)}

/-- `D = E` of the average conditional within-fold variance. -/
noncomputable def Dn : ℝ := (∑ k : Fin K, ∫ x, A.condVar P x k ∅ ∂sampleLaw K b P) / K

/-- `C = E Q(Δ)`. -/
noncomputable def Cn : ℝ :=
  ∫ x, Qform (fun p q => if p.1 = q.1 then 0 else A.dJ P x p q ∅) ∂sampleLaw K b P

/-- The cross-fold table `Δ` of deletion differences. -/
noncomputable def Delta (x : Pt K b → Z) (p q : Pt K b) : ℝ := if p.1 = q.1 then 0 else A.dJ P x p q ∅

section Basic
variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem measurable_loss (p : Pt K b) (B : Finset (Pt K b)) : Measurable fun x => A.loss x p B :=
  (A.meas p.1 B).comp (measurable_id.prodMk (measurable_pi_apply p))
theorem measurable_risk (k : Fin K) (B : Finset (Pt K b)) : Measurable fun x => A.risk P x k B :=
  ((A.meas k B).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
theorem measurable_J (p : Pt K b) (B : Finset (Pt K b)) : Measurable fun x => A.J P x p B :=
  (A.measurable_loss p B).sub (A.measurable_risk P p.1 B)
theorem measurable_condVar (k : Fin K) (B : Finset (Pt K b)) : Measurable fun x => A.condVar P x k B := by
  have h : Measurable fun q : (Pt K b → Z) × Z => (A.φ q.1 k B q.2 - A.risk P q.1 k B) ^ 2 :=
    ((A.meas k B).sub ((A.measurable_risk P k B).comp measurable_fst)).pow_const 2
  exact (h.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

omit [IsProbabilityMeasure P] in
theorem phi_update (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (j : Pt K b) (z : Z)
    (h : j.1 = k ∨ j ∈ B) : A.φ (Function.update x j z) k B = A.φ x k B := by
  refine A.reads k B B _ _ (fun _ _ => Iff.rfl) fun p hp hpB => ?_
  refine Function.update_of_ne ?_ _ _
  rintro rfl
  exact h.elim hp hpB

theorem risk_update (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (j : Pt K b) (z : Z)
    (h : j.1 = k ∨ j ∈ B) : A.risk P (Function.update x j z) k B = A.risk P x k B := by
  unfold risk
  rw [A.phi_update x k B j z h]
theorem condVar_update (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (j : Pt K b) (z : Z)
    (h : j.1 = k ∨ j ∈ B) : A.condVar P (Function.update x j z) k B = A.condVar P x k B := by
  unfold condVar
  rw [A.phi_update x k B j z h, A.risk_update P x k B j z h]
theorem J_update (x : Pt K b → Z) (p : Pt K b) (B : Finset (Pt K b)) (j : Pt K b) (z : Z) (hjp : j ≠ p)
    (h : j.1 = p.1 ∨ j ∈ B) : A.J P (Function.update x j z) p B = A.J P x p B := by
  unfold J loss
  rw [A.phi_update x p.1 B j z h, A.risk_update P x p.1 B j z h, Function.update_of_ne (Ne.symm hjp)]
theorem J_insert_same (x : Pt K b → Z) (p : Pt K b) (B : Finset (Pt K b)) (j : Pt K b) (h : j.1 = p.1) :
    A.J P x p (insert j B) = A.J P x p B := by
  have hφ : A.φ x p.1 (insert j B) = A.φ x p.1 B := by
    refine A.reads p.1 _ _ _ _ (fun q hq => ?_) fun _ _ _ => rfl
    rw [Finset.mem_insert]
    constructor
    · rintro (rfl | hqB)
      · exact absurd h hq
      · exact hqB
    · exact Or.inr
  unfold J loss risk
  rw [hφ]

theorem J_update_self (x : Pt K b → Z) (p : Pt K b) (B : Finset (Pt K b)) (z : Z) :
    A.J P (Function.update x p z) p B = A.φ x p.1 B z - A.risk P x p.1 B := by
  unfold J loss
  rw [A.phi_update x p.1 B p z (Or.inl rfl), A.risk_update P x p.1 B p z (Or.inl rfl), Function.update_self]

variable {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
include hM

theorem abs_risk_le (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) : |A.risk P x k B| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ζ => A.φ x k B ζ) (C := M)
    (Filter.Eventually.of_forall fun ζ => by rw [Real.norm_eq_abs]; exact hM x k B ζ)
  simpa [risk] using this

omit [IsProbabilityMeasure P] in
theorem bm_phi (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) : BM fun ζ => A.φ x k B ζ :=
  ⟨(A.meas k B).comp (measurable_const.prodMk measurable_id), M, hM x k B⟩

omit [IsProbabilityMeasure P] in
theorem bm_loss (p : Pt K b) (B : Finset (Pt K b)) : BM fun x => A.loss x p B :=
  ⟨A.measurable_loss p B, M, fun x => hM x p.1 B (x p)⟩

theorem bm_risk (k : Fin K) (B : Finset (Pt K b)) : BM fun x => A.risk P x k B :=
  ⟨A.measurable_risk P k B, M, fun x => A.abs_risk_le P hM x k B⟩

theorem bm_J (p : Pt K b) (B : Finset (Pt K b)) : BM fun x => A.J P x p B :=
  (A.bm_loss hM p B).sub (A.bm_risk P hM p.1 B)

theorem bm_dJ (p j : Pt K b) (B : Finset (Pt K b)) : BM fun x => A.dJ P x p j B :=
  (A.bm_J P hM p B).sub (A.bm_J P hM p (insert j B))

theorem bm_ddJ (p r j : Pt K b) (B : Finset (Pt K b)) : BM fun x => A.ddJ P x p r j B :=
  (((A.bm_J P hM p B).sub (A.bm_J P hM p (insert r B))).sub (A.bm_J P hM p (insert j B))).add
    (A.bm_J P hM p (insert r (insert j B)))
theorem abs_J_le (x : Pt K b → Z) (p : Pt K b) (B : Finset (Pt K b)) : |A.J P x p B| ≤ 2 * M := by
  have h1 : |A.loss x p B| ≤ M := hM x p.1 B (x p)
  have h2 := A.abs_risk_le P hM x p.1 B
  unfold J
  calc |A.loss x p B - A.risk P x p.1 B| ≤ |A.loss x p B| + |A.risk P x p.1 B| := abs_sub _ _
    _ ≤ 2 * M := by linarith
theorem condVar_le (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) :
    0 ≤ A.condVar P x k B ∧ A.condVar P x k B ≤ M ^ 2 := by
  constructor
  · exact integral_nonneg fun ζ => sq_nonneg _
  · unfold condVar risk
    refine (integral_sq_sub_mean_le P (A.bm_phi hM x k B) 0).trans ?_
    have h : ∫ ζ, (A.φ x k B ζ - 0) ^ 2 ∂P ≤ ∫ _ζ, M ^ 2 ∂P := by
      refine integral_mono (((A.bm_phi hM x k B).sub (BM.const 0)).pow 2).integrable
        (BM.const _).integrable fun ζ => ?_
      simp only [sub_zero]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM x k B ζ) 2
    simpa using h

theorem bm_condVar (k : Fin K) (B : Finset (Pt K b)) : BM fun x => A.condVar P x k B :=
  ⟨A.measurable_condVar P k B, M ^ 2, fun x => by
    rw [abs_of_nonneg (A.condVar_le P hM x k B).1]; exact (A.condVar_le P hM x k B).2⟩

theorem integral_J_mul (p : Pt K b) (B : Finset (Pt K b)) {g : (Pt K b → Z) → ℝ} (hg : Measurable g) {G : ℝ}
    (hG : ∀ x, |g x| ≤ G) (hup : ∀ x z, g (Function.update x p z) = g x) :
    ∫ x, A.J P x p B * g x ∂sampleLaw K b P = 0 := by
  have hgb : BM g := ⟨hg, G, hG⟩
  unfold sampleLaw
  rw [integral_resample P p ((A.bm_J P hM p B).mul hgb)]
  have h : ∀ x : Pt K b → Z,
      ∫ z, A.J P (Function.update x p z) p B * g (Function.update x p z) ∂P = 0 := by
    intro x
    simp only [A.J_update_self, hup]
    rw [integral_mul_const, integral_sub (A.bm_phi hM x p.1 B).integrable (BM.const _).integrable]
    simp [risk]
  simp only [h, integral_zero]

theorem integral_J_sq_mul (p : Pt K b) (B : Finset (Pt K b)) {g : (Pt K b → Z) → ℝ} (hg : Measurable g) {G : ℝ}
    (hG : ∀ x, |g x| ≤ G) (hup : ∀ x z, g (Function.update x p z) = g x) :
    ∫ x, A.J P x p B ^ 2 * g x ∂sampleLaw K b P = ∫ x, A.condVar P x p.1 B * g x ∂sampleLaw K b P := by
  have hgb : BM g := ⟨hg, G, hG⟩
  unfold sampleLaw
  rw [integral_resample P p (((A.bm_J P hM p B).pow 2).mul hgb)]
  have h : ∀ x : Pt K b → Z,
      ∫ z, A.J P (Function.update x p z) p B ^ 2 * g (Function.update x p z) ∂P
        = A.condVar P x p.1 B * g x := by
    intro x
    simp only [A.J_update_self, hup]
    rw [integral_mul_const]
    rfl
  simp only [h]

theorem integral_J_sq (p : Pt K b) (B : Finset (Pt K b)) :
    ∫ x, A.J P x p B ^ 2 ∂sampleLaw K b P = ∫ x, A.condVar P x p.1 B ∂sampleLaw K b P := by
  have h := A.integral_J_sq_mul P hM p B (g := fun _ => 1) measurable_const (G := 1) (fun _ => by simp)
    (fun _ _ => rfl)
  simpa using h

theorem integral_J_mul_same {p q : Pt K b} (hpq : p ≠ q) (h : p.1 = q.1) (B B' : Finset (Pt K b)) :
    ∫ x, A.J P x p B * A.J P x q B' ∂sampleLaw K b P = 0 :=
  A.integral_J_mul P hM p B (A.measurable_J P q B') (fun x => A.abs_J_le P hM x q B')
    (fun x z => A.J_update P x q B' p z hpq (Or.inl h))

theorem integral_J_mul_diff {p q : Pt K b} (h : p.1 ≠ q.1) :
    ∫ x, A.J P x p ∅ * A.J P x q ∅ ∂sampleLaw K b P
      = ∫ x, A.dJ P x p q ∅ * A.dJ P x q p ∅ ∂sampleLaw K b P := by
  have hpq : p ≠ q := fun e => h (congrArg Prod.fst e)
  have z1 : ∫ x, A.J P x p ∅ * A.J P x q (insert p ∅) ∂sampleLaw K b P = 0 :=
    A.integral_J_mul P hM p ∅ (A.measurable_J P q _) (fun x => A.abs_J_le P hM x q _)
      (fun x z => A.J_update P x q _ p z hpq (Or.inr (Finset.mem_insert_self _ _)))
  have z2 : ∫ x, A.J P x q ∅ * A.J P x p (insert q ∅) ∂sampleLaw K b P = 0 :=
    A.integral_J_mul P hM q ∅ (A.measurable_J P p _) (fun x => A.abs_J_le P hM x p _)
      (fun x z => A.J_update P x p _ q z hpq.symm (Or.inr (Finset.mem_insert_self _ _)))
  have z3 : ∫ x, A.J P x p (insert q ∅) * A.J P x q (insert p ∅) ∂sampleLaw K b P = 0 :=
    A.integral_J_mul P hM p _ (A.measurable_J P q _) (fun x => A.abs_J_le P hM x q _)
      (fun x z => A.J_update P x q _ p z hpq (Or.inr (Finset.mem_insert_self _ _)))
  have hx : ∀ x, A.dJ P x p q ∅ * A.dJ P x q p ∅
      = A.J P x p ∅ * A.J P x q ∅ - A.J P x p ∅ * A.J P x q (insert p ∅)
        - A.J P x q ∅ * A.J P x p (insert q ∅) + A.J P x p (insert q ∅) * A.J P x q (insert p ∅) := by
    intro x; unfold dJ; ring
  have b0 := (A.bm_J P hM p ∅).mul (A.bm_J P hM q ∅)
  have b1 := (A.bm_J P hM p ∅).mul (A.bm_J P hM q (insert p ∅))
  have b2 := (A.bm_J P hM q ∅).mul (A.bm_J P hM p (insert q ∅))
  have b3 := (A.bm_J P hM p (insert q ∅)).mul (A.bm_J P hM q (insert p ∅))
  simp only [hx]
  rw [integral_add ((b0.sub b1).sub b2).integrable b3.integrable,
    integral_sub (b0.sub b1).integrable b2.integrable, integral_sub b0.integrable b1.integrable, z1, z2, z3]
  ring

omit [IsProbabilityMeasure P] hM in
theorem Rhat_sub_Rbar (hb : b ≠ 0) (x : Pt K b → Z) :
    A.Rhat x - A.Rbar P x = (∑ p, A.J P x p ∅) / ((K : ℝ) * b) := by
  have h : ∑ p : Pt K b, A.risk P x p.1 ∅ = b * ∑ k, A.risk P x k ∅ := by
    rw [Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  unfold Rhat Rbar J
  rw [Finset.sum_sub_distrib, h, sub_div, mul_comm (K : ℝ) b, mul_div_mul_left _ _ hb']

omit [IsProbabilityMeasure P] hM in
theorem s2_eq (hK : K ≠ 0) (hb : b ≠ 0) :
    A.s2 P = (∫ x, (∑ p, A.J P x p ∅) ^ 2 ∂sampleLaw K b P) / ((K : ℝ) * b) := by
  have hn : (K : ℝ) * b ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hK) (Nat.cast_ne_zero.mpr hb)
  unfold s2
  simp only [A.Rhat_sub_Rbar P hb, div_pow]
  rw [integral_div]
  field_simp

omit [IsProbabilityMeasure P] hM in
theorem Delta_same (x : Pt K b → Z) {p q : Pt K b} (h : p.1 = q.1) : A.Delta P x p q = 0 := ite_eq_left h

omit [IsProbabilityMeasure P] hM in
theorem Delta_diff (x : Pt K b → Z) {p q : Pt K b} (h : p.1 ≠ q.1) : A.Delta P x p q = A.dJ P x p q ∅ :=
  ite_eq_right h

omit [IsProbabilityMeasure P] hM in
theorem Cn_eq_Delta : A.Cn P = ∫ x, Qform (A.Delta P x) ∂sampleLaw K b P := rfl

theorem bm_Delta (p q : Pt K b) : BM fun x => A.Delta P x p q :=
  BM.ite _ (fun _ => A.bm_dJ P hM p q ∅) fun _ => BM.const 0

omit [IsProbabilityMeasure P] hM in
theorem Qform_Delta (x : Pt K b → Z) : Qform (A.Delta P x)
    = (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else A.dJ P x p q ∅ * A.dJ P x q p ∅) / ((K : ℝ) * b) := by
  unfold Qform
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases h : p.1 = q.1
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h, A.Delta_diff P x h, A.Delta_diff P x (Ne.symm h)]

theorem Cn_eq : A.Cn P = (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else
    ∫ x, A.dJ P x p q ∅ * A.dJ P x q p ∅ ∂sampleLaw K b P) / ((K : ℝ) * b) := by
  have hbm : ∀ p q : Pt K b, BM fun x => if p.1 = q.1 then 0 else A.dJ P x p q ∅ * A.dJ P x q p ∅ := fun p q =>
    BM.ite _ (fun _ => (A.bm_dJ P hM p q ∅).mul (A.bm_dJ P hM q p ∅)) fun _ => BM.const 0
  rw [A.Cn_eq_Delta]
  simp only [A.Qform_Delta P]
  rw [integral_div, integral_finsetSum _ fun p _ => (BM.sum _ fun q _ => hbm p q).integrable]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => (hbm p q).integrable]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : p.1 = q.1
  · simp [h]
  · simp [h]

theorem integral_foldSum_sq (k : Fin K) :
    ∫ x, (∑ i : Fin b, A.J P x (k, i) ∅) ^ 2 ∂sampleLaw K b P
      = b * ∫ x, A.condVar P x k ∅ ∂sampleLaw K b P := by
  rw [integral_sq_sum_orth univ (fun i _ => A.bm_J P hM (k, i) ∅) fun i _ j _ hij =>
    A.integral_J_mul_same P hM (p := (k, i)) (q := (k, j)) (fun e => hij (congrArg Prod.snd e)) rfl ∅ ∅]
  simp only [A.integral_J_sq P hM]
  simp

end Basic
end CVArray

theorem efronStein_del {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (P : Measure Z) [IsProbabilityMeasure P]
    {f : (Pt K b → Z) → ℝ} (hf : Measurable f) {G : ℝ} (hG : ∀ x, |f x| ≤ G)
    (g : Pt K b → (Pt K b → Z) → ℝ) (hg : ∀ r, Measurable (g r)) (hgG : ∀ r x, |g r x| ≤ G)
    (hup : ∀ r x z, g r (Function.update x r z) = g r x) :
    ∫ x, (f x - ∫ y, f y ∂sampleLaw K b P) ^ 2 ∂sampleLaw K b P
      ≤ ∑ r, ∫ x, (f x - g r x) ^ 2 ∂sampleLaw K b P :=
  efronStein_fintype' P ⟨hf, G, hG⟩ (fun r => ⟨hg r, G, hgG r⟩) hup

theorem s2_decomp {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b)
    (P : Measure Z) [IsProbabilityMeasure P] (A : CVArray Z K b) {M : ℝ}
    (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) :
    A.s2 P = A.Dn P + A.Cn P ∧ A.s2 P ≤ K * A.Dn P := by
  have hK0 : K ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK0
  have hbr : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb0
  rw [A.s2_eq P hK0 hb0]
  constructor
  · rw [integral_sq_sum univ fun p _ => A.bm_J P hM p ∅, A.Cn_eq P hM]
    have hT : ∀ p q : Pt K b, ∫ x, A.J P x p ∅ * A.J P x q ∅ ∂sampleLaw K b P
        = (if p = q then ∫ x, A.condVar P x p.1 ∅ ∂sampleLaw K b P else 0)
          + (if p.1 = q.1 then 0 else ∫ x, A.dJ P x p q ∅ * A.dJ P x q p ∅ ∂sampleLaw K b P) := by
      intro p q
      by_cases h1 : p = q
      · subst h1
        simp only [ite_true, add_zero, ← sq]
        exact A.integral_J_sq P hM p ∅
      · by_cases h2 : p.1 = q.1
        · rw [ite_eq_right h1, ite_eq_left h2, A.integral_J_mul_same P hM h1 h2, add_zero]
        · rw [ite_eq_right h1, ite_eq_right h2, A.integral_J_mul_diff P hM h2, zero_add]
    simp only [hT, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_div]
    congr 1
    unfold CVArray.Dn
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, mul_comm (K : ℝ) b, mul_div_mul_left _ _ hbr.ne']
  · have h1 : ∫ x, (∑ p, A.J P x p ∅) ^ 2 ∂sampleLaw K b P
        ≤ K * ∑ k : Fin K, (b * ∫ x, A.condVar P x k ∅ ∂sampleLaw K b P) := by
      simp only [Fintype.sum_prod_type]
      have h2 := integral_sq_sum_le (μ := sampleLaw K b P) (univ : Finset (Fin K))
        (f := fun k x => ∑ i : Fin b, A.J P x (k, i) ∅) fun k _ => BM.sum _ fun i _ => A.bm_J P hM (k, i) ∅
      simp only [A.integral_foldSum_sq P hM, Finset.card_univ, Fintype.card_fin] at h2
      exact h2
    rw [div_le_iff₀ (mul_pos hKr hbr)]
    refine h1.trans (le_of_eq ?_)
    unfold CVArray.Dn
    rw [← Finset.mul_sum]
    field_simp

theorem condVar_L2 (K : ℕ) (_hK : 2 ≤ K) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : ℕ) (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVArray Z K b) (Λ : ℝ), 2 ≤ b → A.Stab P M Λ → ∀ k : Fin K,
        ∫ x, (A.condVar P x k ∅ - ∫ y, A.condVar P y k ∅ ∂sampleLaw K b P) ^ 2 ∂sampleLaw K b P
          ≤ C * Λ / ((K : ℝ) * b) := by
  refine ⟨1, zero_le_one, fun b Z _ P _ A Λ _ hS k => ?_⟩
  have hM := hS.bdd
  have h := efronStein_del P (f := fun x => A.condVar P x k ∅) (A.measurable_condVar P k ∅) (G := M ^ 2)
    (fun x => by rw [abs_of_nonneg (A.condVar_le P hM x k ∅).1]; exact (A.condVar_le P hM x k ∅).2)
    (fun r x => A.condVar P x k {r}) (fun r => A.measurable_condVar P k {r})
    (fun r x => by rw [abs_of_nonneg (A.condVar_le P hM x k {r}).1]; exact (A.condVar_le P hM x k {r}).2)
    (fun r x z => A.condVar_update P x k {r} r z (Or.inr (Finset.mem_singleton_self r)))
  refine h.trans ?_
  rw [one_mul]
  refine le_trans (le_of_eq ?_) (hS.var k)
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
  have hrk : r.1 = k := by simpa using hr
  have hφ : ∀ x, A.φ x k ∅ = A.φ x k {r} := fun x => by
    refine A.reads k _ _ _ _ (fun q hq => ?_) fun _ _ _ => rfl
    simp only [Finset.notMem_empty, Finset.mem_singleton, false_iff]
    rintro rfl
    exact hq hrk
  have hc : ∀ x, A.condVar P x k ∅ = A.condVar P x k {r} := fun x => by
    unfold CVArray.condVar CVArray.risk
    rw [hφ x]
  simp [hc]

theorem Qdelta_L2 (K : ℕ) (hK : 2 ≤ K) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : ℕ) (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVArray Z K b) (Λ : ℝ), 2 ≤ b → A.Stab P M Λ →
        ∫ x, (Qform (A.Delta P x) - A.Cn P) ^ 2 ∂sampleLaw K b P ≤ C * Λ / ((K : ℝ) * b) := by
  refine ⟨15 + 12 * (K : ℝ) ^ 2, by positivity, fun b Z _ P _ A Λ hb hS => ?_⟩
  have hM := hS.bdd
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hbr : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  set n : ℝ := (K : ℝ) * b with hn
  have hn0 : 0 < n := mul_pos hKr hbr
  have hΛ : 0 ≤ Λ := zero_le_one.trans hS.one_le
  have hcard : ((univ : Finset (Pt K b)).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  have bD : ∀ p q : Pt K b, BM fun x => A.dJ P x p q ∅ := fun p q => A.bm_dJ P hM p q ∅
  have bE : ∀ p r q : Pt K b, BM fun x => A.ddJ P x p r q ∅ := fun p r q => A.bm_ddJ P hM p r q ∅
  have bqa : ∀ r, BM fun x => A.qa P x r := fun r =>
    BM.sum _ fun q _ => BM.ite _ (fun _ => (bD r q).mul (bD q r)) fun _ => BM.const 0
  have bqb : ∀ r, BM fun x => A.qb P x r := fun r =>
    BM.sum _ fun p _ => BM.sum _ fun q _ => BM.ite _ (fun _ => (bE p r q).mul (bD q p)) fun _ => BM.const 0
  have bqc : ∀ r, BM fun x => A.qc P x r := fun r =>
    BM.sum _ fun p _ => BM.sum _ fun q _ => BM.ite _ (fun _ => (bE p r q).mul (bE q r p)) fun _ => BM.const 0
  have bqs : ∀ k r, BM fun x => A.qs P x k r := fun k r =>
    BM.sum _ fun i _ => BM.sum _ fun j _ => (bE (k, i) r j).mul (bD j (k, i))
  have bqdel : ∀ r, BM fun x => A.qdel P x r := fun r =>
    BM.sum _ fun p _ => BM.sum _ fun q _ => BM.ite _
      (fun _ => (A.bm_dJ P hM p q {r}).mul (A.bm_dJ P hM q p {r})) fun _ => BM.const 0
  have bQ : BM fun x => Qform (A.Delta P x) := by
    simp only [A.Qform_Delta P]
    exact (BM.sum _ fun p _ => BM.sum _ fun q _ => BM.ite _ (fun _ => (bD p q).mul (bD q p))
      fun _ => BM.const 0).div_const _
  have hES := efronStein_fintype' P bQ (g := fun r x => A.qdel P x r / n) (fun r => (bqdel r).div_const n) (by
    intro r x z
    show A.qdel P (Function.update x r z) r / n = A.qdel P x r / n
    congr 1
    unfold CVArray.qdel
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p.1 = q.1 ∨ p = r ∨ q = r
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      push Not at h
      obtain ⟨_, hp, hq⟩ := h
      unfold CVArray.dJ
      rw [A.J_update P x p {r} r z (Ne.symm hp) (Or.inr (Finset.mem_singleton_self r)),
        A.J_update P x p (insert q {r}) r z (Ne.symm hp)
          (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self r))),
        A.J_update P x q {r} r z (Ne.symm hq) (Or.inr (Finset.mem_singleton_self r)),
        A.J_update P x q (insert p {r}) r z (Ne.symm hq)
          (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self r)))])
  have ha : ∀ r, ∫ x, A.qa P x r ^ 2 ∂sampleLaw K b P ≤ Λ := by
    intro r
    refine (integral_sq_sum_le (μ := sampleLaw K b P) univ fun q _ => BM.ite _
      (fun _ => (bD r q).mul (bD q r)) fun _ => BM.const 0).trans ?_
    have hq : ∀ q ∈ (univ : Finset (Pt K b)), ∫ x, (if q.1 = r.1 then 0 else
        A.dJ P x r q ∅ * A.dJ P x q r ∅) ^ 2 ∂sampleLaw K b P ≤ Λ / n ^ 2 := by
      intro q _
      by_cases h : q.1 = r.1
      · simp only [h, ite_true]
        simpa using by positivity
      · simp only [h, ite_false]
        exact integral_mul_sq_le (bD r q) (bD q r) (hS.one r q ∅ (Ne.symm h) (by simp)) (hS.one q r ∅ h (by simp))
    calc _ ≤ ((univ : Finset (Pt K b)).card : ℝ) * ∑ _q : Pt K b, Λ / n ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hq) (Nat.cast_nonneg _)
      _ = Λ := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          field_simp
  have hc : ∀ r, ∫ x, A.qc P x r ^ 2 ∂sampleLaw K b P ≤ Λ := by
    intro r
    have bt : ∀ s : Pt K b × Pt K b, BM fun x => if s.1.1 = s.2.1 ∨ s.1 = r ∨ s.2 = r then 0 else
        A.ddJ P x s.1 r s.2 ∅ * A.ddJ P x s.2 r s.1 ∅ := fun s =>
      BM.ite _ (fun _ => (bE s.1 r s.2).mul (bE s.2 r s.1)) fun _ => BM.const 0
    have hq : ∀ s ∈ (univ : Finset (Pt K b × Pt K b)), ∫ x, (if s.1.1 = s.2.1 ∨ s.1 = r ∨ s.2 = r then 0 else
        A.ddJ P x s.1 r s.2 ∅ * A.ddJ P x s.2 r s.1 ∅) ^ 2 ∂sampleLaw K b P ≤ Λ / n ^ 4 := by
      rintro ⟨p, q⟩ _
      by_cases h : p.1 = q.1 ∨ p = r ∨ q = r
      · simp only [h, ite_true]
        simpa using by positivity
      · simp only [h, ite_false]
        push Not at h
        obtain ⟨h1, h2, h3⟩ := h
        by_cases h4 : r.1 = p.1
        · simp only [A.ddJ_same P _ q h4, zero_mul]
          simpa using by positivity
        by_cases h5 : r.1 = q.1
        · simp only [A.ddJ_same P _ p h5, mul_zero]
          simpa using by positivity
        exact integral_mul_sq_le (bE p r q) (bE q r p) (hS.two p r q (Ne.symm h4) h1 (Ne.symm h3))
          (hS.two q r p (Ne.symm h5) (Ne.symm h1) (Ne.symm h2))
    have h := integral_sq_sum_le (μ := sampleLaw K b P) univ fun s _ => bt s
    simp only [Fintype.sum_prod_type (γ := ℝ) (α₁ := Pt K b) (α₂ := Pt K b)] at h
    refine h.trans ?_
    rw [← Fintype.sum_prod_type (γ := ℝ) (α₁ := Pt K b) (α₂ := Pt K b) (f := fun s =>
      ∫ x, (if s.1.1 = s.2.1 ∨ s.1 = r ∨ s.2 = r then 0 else
        A.ddJ P x s.1 r s.2 ∅ * A.ddJ P x s.2 r s.1 ∅) ^ 2 ∂sampleLaw K b P)]
    have hcard2 : ((univ : Finset (Pt K b × Pt K b)).card : ℝ) = n * n := by
      rw [← Finset.univ_product_univ, Finset.card_product, Nat.cast_mul, hcard]
    calc _ ≤ ((univ : Finset (Pt K b × Pt K b)).card : ℝ) * ∑ _s : Pt K b × Pt K b, Λ / n ^ 4 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hq) (Nat.cast_nonneg _)
      _ = Λ := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard2]
          field_simp
  have hbsum : ∑ r, ∫ x, A.qb P x r ^ 2 ∂sampleLaw K b P ≤ (K : ℝ) * (K * (Λ * n)) := by
    have h1 : ∀ r, ∫ x, A.qb P x r ^ 2 ∂sampleLaw K b P
        ≤ K * ∑ k : Fin K, if r.1 ≠ k then ∫ x, A.qs P x k r ^ 2 ∂sampleLaw K b P else 0 := by
      intro r
      simp only [A.qb_eq P]
      refine (integral_sq_sum_le (μ := sampleLaw K b P) _ fun k _ => bqs k r).trans ?_
      rw [← Finset.sum_filter]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun k _ => integral_nonneg fun x => sq_nonneg _)
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    refine (Finset.sum_le_sum fun r _ => h1 r).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ hKr.le
    calc _ ≤ ∑ _k : Fin K, Λ * n := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← Finset.sum_filter]
          exact hS.grpQ k
      _ = K * (Λ * n) := by simp
  have hr : ∀ r, ∫ x, (Qform (A.Delta P x) - A.qdel P x r / n) ^ 2 ∂sampleLaw K b P
      ≤ (12 * Λ + 12 * ∫ x, A.qb P x r ^ 2 ∂sampleLaw K b P + 3 * Λ) / n ^ 2 := by
    intro r
    have hpt : ∀ x, (Qform (A.Delta P x) - A.qdel P x r / n) ^ 2
        ≤ (12 * A.qa P x r ^ 2 + 12 * A.qb P x r ^ 2 + 3 * A.qc P x r ^ 2) / n ^ 2 := by
      intro x
      rw [A.Qform_Delta P x, ← hn, ← sub_div, A.qdel_identity P x r, div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [sq_nonneg (2 * A.qa P x r - 2 * A.qb P x r), sq_nonneg (2 * A.qa P x r + A.qc P x r),
        sq_nonneg (2 * A.qb P x r + A.qc P x r)]
    have b1 := ((bqa r).pow 2).const_mul 12
    have b2 := ((bqb r).pow 2).const_mul 12
    have b3 := ((bqc r).pow 2).const_mul 3
    refine (integral_mono ((bQ.sub ((bqdel r).div_const n)).pow 2).integrable
      (((b1.add b2).add b3).div_const (n ^ 2)).integrable hpt).trans ?_
    rw [integral_div, integral_add (b1.add b2).integrable b3.integrable, integral_add b1.integrable b2.integrable,
      integral_const_mul, integral_const_mul, integral_const_mul]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := ha r
    have := hc r
    linarith
  refine hES.trans ((Finset.sum_le_sum fun r _ => hr r).trans ?_)
  have hsum : ∑ r : Pt K b, (12 * Λ + 12 * ∫ x, A.qb P x r ^ 2 ∂sampleLaw K b P + 3 * Λ)
      = n * (12 * Λ) + 12 * ∑ r, ∫ x, A.qb P x r ^ 2 ∂sampleLaw K b P + n * (3 * Λ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hcard]
  rw [← Finset.sum_div, hsum, div_le_div_iff₀ (by positivity) hn0]
  have h2 : (n * (12 * Λ) + 12 * ∑ r, ∫ x, A.qb P x r ^ 2 ∂sampleLaw K b P + n * (3 * Λ))
      ≤ (15 + 12 * (K : ℝ) ^ 2) * Λ * n := by nlinarith [hbsum]
  calc _ ≤ (15 + 12 * (K : ℝ) ^ 2) * Λ * n * n := mul_le_mul_of_nonneg_right h2 hn0.le
    _ = (15 + 12 * (K : ℝ) ^ 2) * Λ * n ^ 2 := by ring

end CVNet
