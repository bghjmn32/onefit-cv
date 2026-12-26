import PubRecord.Attain
/-! # Any number of runs: the attainable pairs of matrices -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable CVNet
universe u

section
variable {Z : Type u} [MeasurableSpace Z] {K b m : ℕ}

/-- Linear combination of finitely many procedures. -/
def fam (t : Fin m → ℝ) (A : Fin m → CVArray Z K b) : CVArray Z K b where
  φ x k B ζ := ∑ a, t a * (A a).φ x k B ζ
  reads k B B' x x' h h' := by
    funext ζ
    exact sum_congr rfl fun a _ => by rw [(A a).reads k B B' x x' h h']
  meas k B := Finset.measurable_fun_sum _ fun a _ => ((A a).meas k B).const_mul _

variable (t : Fin m → ℝ) (A : Fin m → CVArray Z K b) (P : Measure Z)

lemma fam_sym (h : ∀ a, SymArr (A a)) : SymArr (fam t A) := by
  choose ℓ hℓ using h
  refine ⟨fun M z => ∑ a, t a * ℓ a M z, fun x k ζ => ?_⟩
  show ∑ a, t a * (A a).φ x k ∅ ζ = ∑ a, t a * ℓ a (PriceOfTable.trainSet x k) ζ
  exact sum_congr rfl fun a _ => by rw [hℓ]

lemma fam_bdd (h : ∀ a, Bdd (A a)) : Bdd (fam t A) := by
  choose M hM using h
  refine ⟨∑ a, |t a| * M a, fun x k B ζ => ?_⟩
  show |∑ a, t a * (A a).φ x k B ζ| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM a _ _ _ _) (abs_nonneg _)

lemma fam_Rhat (x : CVNet.Pt K b → Z) : (fam t A).Rhat x = ∑ a, t a * (A a).Rhat x := by
  have h : ∀ p, (fam t A).loss x p ∅ = ∑ a, t a * (A a).loss x p ∅ := fun p => rfl
  unfold CVArray.Rhat
  simp only [h]
  rw [sum_comm, sum_div]
  exact sum_congr rfl fun a _ => by rw [← mul_sum, mul_div_assoc]

variable [IsProbabilityMeasure P] (hB : ∀ a, Bdd (A a))
include hB

lemma fam_risk (x : CVNet.Pt K b → Z) (k : Fin K) : (fam t A).risk P x k ∅ = ∑ a, t a * (A a).risk P x k ∅ := by
  choose M hM using hB
  show ∫ ζ, ∑ a, t a * (A a).φ x k ∅ ζ ∂P = _
  rw [integral_finsetSum _ fun a _ => (((A a).bm_phi (hM a) x k ∅).const_mul (t a)).integrable]
  exact sum_congr rfl fun a _ => integral_const_mul _ _

lemma fam_Rbar (x : CVNet.Pt K b → Z) : (fam t A).Rbar P x = ∑ a, t a * (A a).Rbar P x := by
  unfold CVArray.Rbar
  simp only [fam_risk t A P hB]
  rw [sum_comm, sum_div]
  exact sum_congr rfl fun a _ => by rw [← mul_sum, mul_div_assoc]

omit t in
lemma bm_cross (a c : Fin m) (k : Fin K) : CVNet.BM fun x : CVNet.Pt K b → Z =>
    ∫ ζ, ((A a).φ x k ∅ ζ - (A a).risk P x k ∅) * ((A c).φ x k ∅ ζ - (A c).risk P x k ∅) ∂P := by
  choose M hM using hB
  have hs : ∀ x k B ζ, |((A a).sub (A c)).φ x k B ζ| ≤ M a + M c := fun x k B ζ =>
    (abs_sub _ _).trans (add_le_add (hM a x k B ζ) (hM c x k B ζ))
  have e : (fun x : CVNet.Pt K b → Z =>
      ∫ ζ, ((A a).φ x k ∅ ζ - (A a).risk P x k ∅) * ((A c).φ x k ∅ ζ - (A c).risk P x k ∅) ∂P)
      = fun x => 2⁻¹ * (((A a).condVar P x k ∅ + (A c).condVar P x k ∅) - ((A a).sub (A c)).condVar P x k ∅) := by
    funext x
    have := condVar_sub (A a) (A c) (hM a) (hM c) P x k
    linarith
  rw [e]
  exact ((((A a).bm_condVar P (hM a) k ∅).add ((A c).bm_condVar P (hM c) k ∅)).sub
    (((A a).sub (A c)).bm_condVar P hs k ∅)).const_mul _

theorem fam_Dn : (fam t A).Dn P = ∑ a, ∑ c, t a * t c * Dxy (A a) (A c) P := by
  have hB' := hB
  choose M hM using hB
  have h1 : ∀ (x : CVNet.Pt K b → Z) (k : Fin K), (fam t A).condVar P x k ∅ = ∑ a, ∑ c, t a * t c
      * ∫ ζ, ((A a).φ x k ∅ ζ - (A a).risk P x k ∅) * ((A c).φ x k ∅ ζ - (A c).risk P x k ∅) ∂P := fun x k => by
    have bj : ∀ a, CVNet.BM fun ζ : Z => (A a).φ x k ∅ ζ - (A a).risk P x k ∅ := fun a =>
      ((A a).bm_phi (hM a) x k ∅).sub (CVNet.BM.const _)
    have e : ∀ ζ : Z, ((fam t A).φ x k ∅ ζ - (fam t A).risk P x k ∅) ^ 2 = ∑ a, ∑ c, t a * t c
        * (((A a).φ x k ∅ ζ - (A a).risk P x k ∅) * ((A c).φ x k ∅ ζ - (A c).risk P x k ∅)) := fun ζ => by
      rw [fam_risk t A P hB']
      show (∑ a, t a * (A a).φ x k ∅ ζ - ∑ a, t a * (A a).risk P x k ∅) ^ 2 = _
      rw [← sum_sub_distrib, sq, sum_mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
    unfold CVArray.condVar
    simp_rw [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun c _ => (((bj a).mul (bj c)).const_mul _).integrable]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun c _ => (((bj a).mul (bj c)).const_mul _).integrable]
    exact sum_congr rfl fun c _ => integral_const_mul _ _
  have h2 : ∀ k : Fin K, ∫ x, (fam t A).condVar P x k ∅ ∂CVNet.sampleLaw K b P = ∑ a, ∑ c, t a * t c
      * ∫ x, (∫ ζ, ((A a).φ x k ∅ ζ - (A a).risk P x k ∅) * ((A c).φ x k ∅ ζ - (A c).risk P x k ∅) ∂P)
        ∂CVNet.sampleLaw K b P := fun k => by
    simp_rw [h1]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun c _ => ((bm_cross A P hB' a c k).const_mul _).integrable]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun c _ => ((bm_cross A P hB' a c k).const_mul _).integrable]
    exact sum_congr rfl fun c _ => integral_const_mul _ _
  unfold CVArray.Dn Dxy
  simp only [h2]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun c _ => ?_
  rw [← mul_sum, mul_div_assoc]

theorem fam_s2 (hK : 2 ≤ K) (hb : 2 ≤ b) : (fam t A).s2 P = ∑ a, ∑ c, t a * t c * Sxy (A a) (A c) P := by
  have hB' := hB
  choose M hM using hB
  have bj : ∀ a, CVNet.BM fun x : CVNet.Pt K b → Z => (A a).Rhat x - (A a).Rbar P x := fun a => (err_mean (A a) (hM a) P hK hb).1
  have e : ∀ x : CVNet.Pt K b → Z, ((fam t A).Rhat x - (fam t A).Rbar P x) ^ 2 = ∑ a, ∑ c, t a * t c
      * (((A a).Rhat x - (A a).Rbar P x) * ((A c).Rhat x - (A c).Rbar P x)) := fun x => by
    rw [fam_Rhat, fam_Rbar t A P hB', ← sum_sub_distrib, sq, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
  unfold CVArray.s2 Sxy
  simp_rw [e]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun c _ => (((bj a).mul (bj c)).const_mul _).integrable, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun c _ => (((bj a).mul (bj c)).const_mul _).integrable, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [integral_const_mul]; ring

omit t hB [IsProbabilityMeasure P] in
lemma Dxy_comm (B B' : CVArray Z K b) : Dxy B B' P = Dxy B' B P := by unfold Dxy; simp only [mul_comm]

omit t hB [IsProbabilityMeasure P] in
lemma Sxy_comm (B B' : CVArray Z K b) : Sxy B B' P = Sxy B' B P := by unfold Sxy; simp only [mul_comm]

omit t in
theorem fam_matrix (hK : 2 ≤ K) (hb : 2 ≤ b) (hs : ∀ a, SymArr (A a)) {D C : Matrix (Fin m) (Fin m) ℝ}
    (hD : ∀ a c, Dxy (A a) (A c) P = D a c) (hC : ∀ a c, Sxy (A a) (A c) P = D a c + C a c) :
    (D + C).PosSemidef ∧ (mu K b • D - C).PosSemidef := by
  have qD : ∀ t : Fin m → ℝ, (fam t A).Dn P = ∑ a, ∑ c, t a * t c * D a c := fun t => by simp only [fam_Dn t A P hB, hD]
  have qS : ∀ t : Fin m → ℝ, (fam t A).s2 P = ∑ a, ∑ c, t a * t c * (D a c + C a c) := fun t => by
    simp only [fam_s2 t A P hB hK hb, hC]
  have dv : ∀ (N : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ), star t ⬝ᵥ N.mulVec t = ∑ a, ∑ c, t a * t c * N a c := fun N t => by
    simp only [dotProduct, Matrix.mulVec, star_trivial, mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
  have hDs : ∀ a c, D a c = D c a := fun a c => by rw [← hD, ← hD, Dxy_comm]
  have hCs : ∀ a c, C a c = C c a := fun a c => by
    have h1 := hC a c
    have h2 := hC c a
    rw [Sxy_comm, h2, hDs a c] at h1
    linarith
  constructor
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
    · ext a c; simp [hDs a c, hCs a c]
    · rw [dv]
      have h0 : 0 ≤ (fam t A).s2 P := mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
      rw [qS] at h0
      simpa only [Matrix.add_apply] using h0
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
    · ext a c; simp [hDs a c, hCs a c]
    · rw [dv]
      obtain ⟨ℓ, hℓ⟩ := fam_sym t A hs
      obtain ⟨M, hM⟩ := fam_bdd t A hB
      have h1 := NetPrice.Cn_le_mu_mul (fam t A) P hM hℓ hK (by omega : 1 ≤ b)
      have h2 := (s2_decomp hK (by omega : 1 ≤ b) P (fam t A) hM).1
      have h3 : ∑ a, ∑ c, t a * t c * (mu K b • D - C) a c = mu K b * (fam t A).Dn P - ((fam t A).s2 P - (fam t A).Dn P) := by
        rw [qD, qS, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun c _ => ?_
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [h3]; linarith
end

theorem matrix_iff {K b m : ℕ} (hK : 2 ≤ K) (hb : 2 ≤ b) (D C : Matrix (Fin m) (Fin m) ℝ) :
    ((D + C).PosSemidef ∧ (mu K b • D - C).PosSemidef) ↔
      ∃ (Z : Type) (_ : MeasurableSpace Z) (P : Measure Z) (_ : IsProbabilityMeasure P) (A : Fin m → CVArray Z K b),
        (∀ a, SymArr (A a)) ∧ (∀ a, Bdd (A a)) ∧ ∀ a c, Dxy (A a) (A c) P = D a c ∧ Sxy (A a) (A c) P = D a c + C a c := by
  refine ⟨fun h => matrix_attained hK hb h.1 h.2, ?_⟩
  rintro ⟨Z, _, P, _, A, h1, h2, h3⟩
  exact fam_matrix A P h2 hK hb h1 (fun a c => (h3 a c).1) fun a c => (h3 a c).2
end PubRecord
