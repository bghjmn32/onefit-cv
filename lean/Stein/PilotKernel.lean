import Mathlib
import Stein.PilotLattice
import Stein.PilotRidge

/-! # The product formula with the conditional kernel -/

open MeasureTheory ProbabilityTheory Finset Matrix

namespace CVBasics.Kernel
open CVBasics.Lattice

variable {k b d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The all-ones vector. -/
def ones (b : ℕ) : Fin b → ℝ := fun _ => 1

lemma star_eq_transpose' (A : Matrix (Fin b) (Fin b) ℝ) : star A = Aᵀ := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

instance secondCountable_matrix : SecondCountableTopology (Matrix (Fin b) (Fin b) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin b → Fin b → ℝ))

instance continuousInv_unitary : ContinuousInv (unitaryGroup (Fin b) ℝ) where
  continuous_inv := by
    apply continuous_induced_rng.2
    have h : ((↑) ∘ fun A : unitaryGroup (Fin b) ℝ => A⁻¹) =
        fun A : unitaryGroup (Fin b) ℝ => star (A : Matrix (Fin b) (Fin b) ℝ) := by
      funext A; exact UnitaryGroup.inv_val A
    rw [h]
    exact continuous_star.comp continuous_subtypeVal

instance isTopologicalGroup_unitary : IsTopologicalGroup (unitaryGroup (Fin b) ℝ) := {}

lemma abs_entry_le_one (A : unitaryGroup (Fin b) ℝ) (i j : Fin b) :
    |(A : Matrix (Fin b) (Fin b) ℝ) i j| ≤ 1 := by
  have h : ((A : Matrix (Fin b) (Fin b) ℝ)ᵀ * (A : Matrix (Fin b) (Fin b) ℝ)) j j =
      (1 : Matrix (Fin b) (Fin b) ℝ) j j := by
    rw [← star_eq_transpose', UnitaryGroup.star_mul_self]
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [transpose_apply] at h
  have h2 : (A : Matrix (Fin b) (Fin b) ℝ) i j ^ 2 ≤ 1 := by
    rw [← h, sq]
    exact Finset.single_le_sum (f := fun l => (A : Matrix (Fin b) (Fin b) ℝ) l j *
      (A : Matrix (Fin b) (Fin b) ℝ) l j) (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact (sq_le_one_iff_abs_le_one _).mp h2

lemma isCompact_unitaryGroup :
    IsCompact (unitaryGroup (Fin b) ℝ : Set (Matrix (Fin b) (Fin b) ℝ)) := by
  have hcl : IsClosed (unitaryGroup (Fin b) ℝ : Set (Matrix (Fin b) (Fin b) ℝ)) := by
    have : (unitaryGroup (Fin b) ℝ : Set (Matrix (Fin b) (Fin b) ℝ)) = {A | star A * A = 1} := by
      ext A; exact mem_unitaryGroup_iff'
    rw [this]
    exact isClosed_eq (continuous_star.mul continuous_id) continuous_const
  have hK : IsCompact ((fun x : Fin b → Fin b → ℝ => (Matrix.of x : Matrix (Fin b) (Fin b) ℝ)) ''
      (Set.univ.pi fun _ : Fin b => Set.univ.pi fun _ : Fin b => Set.Icc (-1 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).image
      (by exact continuous_id)
  refine hK.of_isClosed_subset hcl ?_
  intro A hA
  refine ⟨fun i j => A i j, ?_, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i j
  exact abs_le.mp (abs_entry_le_one ⟨A, hA⟩ i j)

instance compactSpace_unitary : CompactSpace (unitaryGroup (Fin b) ℝ) :=
  isCompact_iff_compactSpace.mp isCompact_unitaryGroup

/-- The subgroup of orthogonal `b × b` matrices that fix the all-ones vector. -/
def G1 (b : ℕ) : Subgroup (unitaryGroup (Fin b) ℝ) where
  carrier := {A | (A : Matrix (Fin b) (Fin b) ℝ) *ᵥ ones b = ones b}
  mul_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq] at *
    rw [UnitaryGroup.mul_val, ← mulVec_mulVec, hB, hA]
  one_mem' := by simp
  inv_mem' {A} hA := by
    simp only [Set.mem_ofPred_eq] at *
    rw [UnitaryGroup.inv_val]
    conv_lhs => rw [← hA]
    rw [mulVec_mulVec, UnitaryGroup.star_mul_self, one_mulVec]

/-- The matrix that belongs to a group element. -/
abbrev mat (A : G1 b) : Matrix (Fin b) (Fin b) ℝ := ((A : unitaryGroup (Fin b) ℝ) : Matrix (Fin b) (Fin b) ℝ)

lemma mat_mul (A B : G1 b) : mat (A * B) = mat A * mat B := rfl

lemma mat_one : mat (1 : G1 b) = 1 := rfl

lemma mat_ones (A : G1 b) : mat A *ᵥ ones b = ones b := A.2

lemma mat_transpose_mul (A : G1 b) : (mat A)ᵀ * mat A = 1 := by
  rw [← star_eq_transpose']; exact UnitaryGroup.star_mul_self _

lemma mat_transpose_ones (A : G1 b) : (mat A)ᵀ *ᵥ ones b = ones b := by
  conv_lhs => rw [← mat_ones A]
  rw [mulVec_mulVec, mat_transpose_mul, one_mulVec]

lemma isClosed_G1 : IsClosed (G1 b : Set (unitaryGroup (Fin b) ℝ)) := by
  have : (G1 b : Set (unitaryGroup (Fin b) ℝ)) =
      (fun A : unitaryGroup (Fin b) ℝ => (A : Matrix (Fin b) (Fin b) ℝ) *ᵥ ones b) ⁻¹' {ones b} := by
    ext A; rfl
  rw [this]
  exact isClosed_singleton.preimage (Continuous.matrix_mulVec continuous_subtypeVal continuous_const)

instance compactSpace_G1 : CompactSpace (G1 b) := isCompact_iff_compactSpace.mp isClosed_G1.isCompact

instance secondCountable_unitary : SecondCountableTopology (unitaryGroup (Fin b) ℝ) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance secondCountable_G1 : SecondCountableTopology (G1 b) := TopologicalSpace.Subtype.secondCountableTopology _

/-- The Haar probability measure on `G1 b`. -/
noncomputable def haarG (b : ℕ) : Measure (G1 b) := Measure.haarMeasure ⊤

instance isProbabilityMeasure_haarG : IsProbabilityMeasure (haarG b) := by
  constructor
  show Measure.haarMeasure ⊤ Set.univ = 1
  have := Measure.haarMeasure_self (G := G1 b) (K₀ := ⊤)
  simpa [TopologicalSpace.PositiveCompacts.coe_top] using this

instance isHaarMeasure_haarG : (haarG b).IsHaarMeasure := by unfold haarG; infer_instance

lemma haarG_map_mul_right (g : G1 b) : (haarG b).map (· * g) = haarG b := by
  have : ((haarG b).map (· * g)).IsHaarMeasure := Measure.isHaarMeasure_map_mul_right _ g
  have hu := Measure.haarMeasure_unique ((haarG b).map (· * g)) ⊤
  have h1 : (haarG b).map (· * g) ((⊤ : TopologicalSpace.PositiveCompacts (G1 b)) : Set (G1 b)) = 1 := by
    rw [TopologicalSpace.PositiveCompacts.coe_top,
      Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [hu, h1, one_smul]
  rfl

/-- The reflection `I − (2/‖w‖²)·wwᵀ`. -/
noncomputable def refl (w : Fin b → ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  1 - (2 / (w ⬝ᵥ w)) • vecMulVec w w

lemma refl_mulVec (w x : Fin b → ℝ) :
    refl w *ᵥ x = x - ((2 / (w ⬝ᵥ w)) * (w ⬝ᵥ x)) • w := by
  rw [refl, sub_mulVec, one_mulVec, smul_mulVec, CVBasics.Ridge.vecMulVec_self_mulVec, smul_smul]

lemma eq_one_of_mulVec {M : Matrix (Fin b) (Fin b) ℝ} (h : ∀ x, M *ᵥ x = x) : M = 1 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  rw [mulVec_single_one] at this
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this

lemma refl_transpose_mul (w : Fin b → ℝ) (hw : w ⬝ᵥ w ≠ 0) : (refl w)ᵀ * refl w = 1 := by
  have hT : (refl w)ᵀ = refl w := by
    rw [refl, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  rw [hT]
  apply eq_one_of_mulVec
  intro x
  rw [← mulVec_mulVec, refl_mulVec, refl_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

lemma exists_G1_mulVec {u v : Fin b → ℝ} (hu1 : u ⬝ᵥ ones b = 0) (hv1 : v ⬝ᵥ ones b = 0)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) : ∃ A : G1 b, mat A *ᵥ u = v := by
  by_cases huv : u = v
  · exact ⟨1, by rw [mat_one, one_mulVec, huv]⟩
  set w := u - v with hwdef
  have hw0 : w ≠ 0 := sub_ne_zero.mpr huv
  have hw : w ⬝ᵥ w ≠ 0 := fun h => hw0 (dotProduct_self_eq_zero.mp h)
  have hww : w ⬝ᵥ w = 2 - 2 * (u ⬝ᵥ v) := by
    rw [hwdef, dotProduct_sub, sub_dotProduct, sub_dotProduct, hu, hv, dotProduct_comm v u]; ring
  have hwu : w ⬝ᵥ u = 1 - u ⬝ᵥ v := by
    rw [hwdef, sub_dotProduct, hu, dotProduct_comm v u]
  have hw1 : w ⬝ᵥ ones b = 0 := by rw [hwdef, sub_dotProduct, hu1, hv1, sub_zero]
  have hmem : refl w ∈ unitaryGroup (Fin b) ℝ := by
    rw [mem_unitaryGroup_iff', star_eq_transpose']; exact refl_transpose_mul w hw
  refine ⟨⟨⟨refl w, hmem⟩, ?_⟩, ?_⟩
  · show refl w *ᵥ ones b = ones b
    rw [refl_mulVec, hw1, mul_zero, zero_smul, sub_zero]
  · show refl w *ᵥ u = v
    rw [refl_mulVec, hwu, hww]
    have h2 : (2 : ℝ) - 2 * (u ⬝ᵥ v) ≠ 0 := by rw [← hww]; exact hw
    have h4 : (1 : ℝ) - u ⬝ᵥ v ≠ 0 := fun h => h2 (by linarith)
    have h3 : 2 / (2 - 2 * (u ⬝ᵥ v)) * (1 - u ⬝ᵥ v) = 1 := by
      rw [show (2 : ℝ) - 2 * (u ⬝ᵥ v) = 2 * (1 - u ⬝ᵥ v) by ring]
      field_simp
    rw [h3, one_smul, hwdef]; abel

lemma mat_dot_mat (A : G1 b) (x y : Fin b → ℝ) : (mat A *ᵥ x) ⬝ᵥ (mat A *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mat_transpose_mul, one_mulVec]

/-- A group element as a linear isometry of Euclidean space. -/
noncomputable def toLIE (A : G1 b) : EuclideanSpace ℝ (Fin b) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin b) where
  toFun x := WithLp.toLp 2 (mat A *ᵥ WithLp.ofLp x)
  invFun x := WithLp.toLp 2 (mat A⁻¹ *ᵥ WithLp.ofLp x)
  map_add' x y := by simp [mulVec_add]
  map_smul' c x := by simp [mulVec_smul]
  left_inv x := by
    simp only [mulVec_mulVec, ← mat_mul, inv_mul_cancel, mat_one, one_mulVec,
      WithLp.toLp_ofLp]
  right_inv x := by
    simp only [mulVec_mulVec, ← mat_mul, mul_inv_cancel, mat_one, one_mulVec,
      WithLp.toLp_ofLp]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have h := mat_dot_mat A (WithLp.ofLp x) (WithLp.ofLp x)
    simp only [dotProduct] at h
    simpa [Real.norm_eq_abs, sq_abs, sq] using h

/-- Law of a standard normal vector. -/
noncomputable abbrev gaussVec (b : ℕ) : Measure (Fin b → ℝ) := Measure.pi fun _ : Fin b => gaussianReal 0 1

lemma gauss_invariant (A : G1 b) : (gaussVec b).map (fun y => mat A *ᵥ y) = gaussVec b := by
  have h1 : gaussVec b = (stdGaussian (EuclideanSpace ℝ (Fin b))).map WithLp.ofLp := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    have : (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin b → ℝ) → Fin b → ℝ) = id := by funext y; rfl
    rw [this, Measure.map_id]
  have hf : (fun y : Fin b → ℝ => mat A *ᵥ y) ∘ WithLp.ofLp = WithLp.ofLp ∘ (toLIE A) := by
    funext y; rfl
  rw [h1, Measure.map_map (by fun_prop) (by fun_prop), hf,
    ← Measure.map_map (by fun_prop) (toLIE A).continuous.measurable, stdGaussian_map]

lemma sum_mat_mulVec (A : G1 b) (y : Fin b → ℝ) : ∑ i, (mat A *ᵥ y) i = ∑ i, y i := by
  have h1 : ∀ z : Fin b → ℝ, ∑ i, z i = ones b ⬝ᵥ z := fun z => by simp [ones, dotProduct]
  rw [h1, h1, dotProduct_mulVec, ← mulVec_transpose, mat_transpose_ones]

lemma sphereVec_eq (y : Fin b → ℝ) : sphereVec b y =
    (√(∑ i', (y i' - (∑ i'', y i'') / b) ^ 2))⁻¹ • (fun i => y i - (∑ i'', y i'') / b) := by
  funext i; simp only [sphereVec, Pi.smul_apply, smul_eq_mul]; rw [div_eq_inv_mul]

lemma sphereVec_mat (A : G1 b) (y : Fin b → ℝ) :
    sphereVec b (mat A *ᵥ y) = mat A *ᵥ sphereVec b y := by
  have hc : (fun i => (mat A *ᵥ y) i - (∑ i', (mat A *ᵥ y) i') / b) =
      mat A *ᵥ (fun i => y i - (∑ i', y i') / b) := by
    rw [sum_mat_mulVec]
    have : (fun i => y i - (∑ i', y i') / b) = y - ((∑ i', y i') / b) • ones b := by
      funext i; simp [ones]
    rw [this, mulVec_sub, mulVec_smul, mat_ones]
    funext i; simp [ones]
  have hn : ∑ i', ((mat A *ᵥ y) i' - (∑ i'', (mat A *ᵥ y) i'') / b) ^ 2 =
      ∑ i', (y i' - (∑ i'', y i'') / b) ^ 2 := by
    have h1 : ∀ i', ((mat A *ᵥ y) i' - (∑ i'', (mat A *ᵥ y) i'') / b) =
        (mat A *ᵥ (fun i => y i - (∑ i', y i') / b)) i' := fun i' => congrFun hc i'
    simp_rw [h1]
    have := mat_dot_mat A (fun i => y i - (∑ i', y i') / b) (fun i => y i - (∑ i', y i') / b)
    simpa [dotProduct, sq] using this
  rw [sphereVec_eq, sphereVec_eq, hn, hc, mulVec_smul]

/-- Law on the unit sphere of `1^⊥`: the image measure under `sphereVec`. -/
noncomputable abbrev sigmaS (b : ℕ) : Measure (Fin b → ℝ) := (gaussVec b).map (sphereVec b)

lemma measurable_sphereVec : Measurable (sphereVec b) := by
  unfold sphereVec; fun_prop

lemma measurable_mulVec_left (A : G1 b) : Measurable fun v : Fin b → ℝ => mat A *ᵥ v :=
  (continuous_const.matrix_mulVec continuous_id).measurable

lemma sigmaS_invariant (A : G1 b) : (sigmaS b).map (fun v => mat A *ᵥ v) = sigmaS b := by
  rw [sigmaS, Measure.map_map (measurable_mulVec_left A) measurable_sphereVec]
  have : ((fun v => mat A *ᵥ v) ∘ sphereVec b) = sphereVec b ∘ (fun y => mat A *ᵥ y) := by
    funext y; simp [Function.comp, sphereVec_mat]
  rw [this, ← Measure.map_map measurable_sphereVec (measurable_mulVec_left A), gauss_invariant]

/-- The length after removing the mean. -/
noncomputable def cnorm (p : Fin b → ℝ) : ℝ := √(∑ i', (p i' - (∑ i'', p i'') / b) ^ 2)

lemma sphereVec_eq' (p : Fin b → ℝ) (i : Fin b) :
    sphereVec b p i = (p i - (∑ i', p i') / b) / cnorm p := rfl

lemma eq_mean_of_cnorm_eq_zero {p : Fin b → ℝ} (h : cnorm p = 0) (i : Fin b) :
    p i = (∑ i', p i') / b := by
  have h1 : ∑ i', (p i' - (∑ i'', p i'') / b) ^ 2 = 0 :=
    le_antisymm (Real.sqrt_eq_zero'.mp h) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1 i (Finset.mem_univ i)
  have h3 := (pow_eq_zero_iff two_ne_zero).mp h2
  linarith

lemma decomp (p : Fin b → ℝ) : p = ((∑ i', p i') / b) • ones b + cnorm p • sphereVec b p := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one]
  by_cases h : cnorm p = 0
  · rw [h, zero_mul, add_zero]; exact eq_mean_of_cnorm_eq_zero h i
  · rw [sphereVec_eq']; field_simp; ring

lemma mat_mulVec_decomp (g : G1 b) (p : Fin b → ℝ) (i : Fin b) :
    (mat g *ᵥ p) i = (∑ i', p i') / b + cnorm p * (mat g *ᵥ sphereVec b p) i := by
  conv_lhs => rw [decomp p]
  rw [mulVec_add, mulVec_smul, mulVec_smul, mat_ones]
  simp [ones]

lemma sphereVec_dot_ones (p : Fin b → ℝ) : sphereVec b p ⬝ᵥ ones b = 0 := by
  simp only [dotProduct, ones, mul_one, sphereVec_eq']
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  · have hb' : (b : ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm, div_mul_cancel₀ _ hb', sub_self, zero_div]

lemma sphereVec_unit {p : Fin b → ℝ} (hc : cnorm p ≠ 0) : sphereVec b p ⬝ᵥ sphereVec b p = 1 := by
  have hS : 0 ≤ ∑ i', (p i' - (∑ i'', p i'') / b) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : cnorm p ^ 2 = ∑ i', (p i' - (∑ i'', p i'') / b) ^ 2 := Real.sq_sqrt hS
  have hsum : ∑ i, (p i - (∑ i', p i') / b) / cnorm p * ((p i - (∑ i', p i') / b) / cnorm p) =
      ∑ i, (p i - (∑ i', p i') / b) ^ 2 / cnorm p ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [div_mul_div_comm, sq, sq]
  simp only [dotProduct, sphereVec_eq']
  rw [hsum, ← Finset.sum_div, ← hsq]; exact div_self (pow_ne_zero 2 hc)

lemma cnorm_eq (p : Fin b → ℝ) : √(b + (∑ i, p i ^ 2 - b) - (∑ i, p i) ^ 2 / b) = cnorm p := by
  unfold cnorm
  congr 1
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  · have hb' : (b : ℝ) ≠ 0 := by positivity
    have h : ∀ i, (p i - (∑ i'', p i'') / b) ^ 2 =
        p i ^ 2 - 2 * ((∑ i'', p i'') / b) * p i + ((∑ i'', p i'') / b) ^ 2 := fun i => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

lemma ae_cnorm_ne_zero (hb : 2 ≤ b) : ∀ᵐ y ∂(gaussVec b), cnorm y ≠ 0 := by
  obtain ⟨i0, i1, h01⟩ : ∃ i0 i1 : Fin b, i0 ≠ i1 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  set u : Fin b → ℝ := (√2)⁻¹ • (Pi.single i0 1 - Pi.single i1 1) with hu
  have hdu : ∀ y : Fin b → ℝ, dot y u = (√2)⁻¹ * (y i0 - y i1) := by
    intro y
    show y ⬝ᵥ u = _
    rw [hu, dotProduct_smul, dotProduct_sub, dotProduct_single, dotProduct_single, smul_eq_mul,
      mul_one, mul_one]
  have hu0 : u i0 = (√2)⁻¹ := by simp [hu, Pi.single_eq_of_ne h01]
  have hu1 : u i1 = -(√2)⁻¹ := by simp [hu, Pi.single_eq_of_ne h01.symm]
  have huu : dot u u = 1 := by
    rw [hdu, hu0, hu1]
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2' : (√2 : ℝ) ≠ 0 := by positivity
    field_simp
    nlinarith [h2]
  have h0 : gaussVec b {y | dot y u = 0} = 0 := by
    have hm : gaussVec b {y | dot y u = 0} = ((rowLaw b).map (fun x => dot x u)) {0} := by
      rw [Measure.map_apply (measurable_dot_right u) (measurableSet_singleton 0)]; rfl
    rw [hm, map_dot_rowLaw huu]
    exact gaussianReal_absolutelyContinuous 0 (one_ne_zero) Real.volume_singleton
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) h0
  simp only [Set.mem_ofPred_eq, not_not] at hy
  show dot y u = 0
  rw [hdu, eq_mean_of_cnorm_eq_zero hy i0, eq_mean_of_cnorm_eq_zero hy i1, sub_self, mul_zero]

lemma measurable_mat_mulVec (v : Fin b → ℝ) : Measurable fun g : G1 b => mat g *ᵥ v :=
  (((continuous_subtypeVal.comp continuous_subtypeVal)).matrix_mulVec continuous_const).measurable

lemma haar_orbit_eq {e v : Fin b → ℝ} (he1 : e ⬝ᵥ ones b = 0) (he : e ⬝ᵥ e = 1)
    (hv1 : v ⬝ᵥ ones b = 0) (hv : v ⬝ᵥ v = 1) :
    (haarG b).map (fun g => mat g *ᵥ v) = (haarG b).map (fun g => mat g *ᵥ e) := by
  obtain ⟨B, hB⟩ := exists_G1_mulVec he1 hv1 he hv
  have h : (fun g : G1 b => mat g *ᵥ v) = (fun g => mat g *ᵥ e) ∘ (· * B) := by
    funext g
    show mat g *ᵥ v = mat (g * B) *ᵥ e
    rw [mat_mul, ← mulVec_mulVec, hB]
  rw [h, ← Measure.map_map (measurable_mat_mulVec e) (measurable_mul_const B), haarG_map_mul_right]

lemma haar_orbit {e : Fin b → ℝ} (he1 : e ⬝ᵥ ones b = 0) (he : e ⬝ᵥ e = 1) :
    (haarG b).map (fun g => mat g *ᵥ e) = sigmaS b := by
  have hb : 2 ≤ b := by
    by_contra h
    interval_cases b
    · simp [dotProduct] at he
    · simp [dotProduct, ones] at he1 he
      rw [he1] at he; norm_num at he
  ext S hS
  have hmeas : MeasurableSet {q : G1 b × (Fin b → ℝ) | mat q.1 *ᵥ q.2 ∈ S} := by
    have : Measurable fun q : G1 b × (Fin b → ℝ) => mat q.1 *ᵥ q.2 :=
      (((continuous_subtypeVal.comp continuous_subtypeVal).comp continuous_fst).matrix_mulVec
        continuous_snd).measurable
    exact this hS
  have h1 : sigmaS b S = ((haarG b).prod (sigmaS b)) {q | mat q.1 *ᵥ q.2 ∈ S} := by
    rw [Measure.prod_apply hmeas]
    have : ∀ g : G1 b, sigmaS b (Prod.mk g ⁻¹' {q : G1 b × (Fin b → ℝ) | mat q.1 *ᵥ q.2 ∈ S}) =
        sigmaS b S := by
      intro g
      rw [show Prod.mk g ⁻¹' {q : G1 b × (Fin b → ℝ) | mat q.1 *ᵥ q.2 ∈ S} =
          (fun v => mat g *ᵥ v) ⁻¹' S from rfl,
        ← Measure.map_apply (measurable_mulVec_left g) hS, sigmaS_invariant]
    simp only [this, lintegral_const, measure_univ, mul_one]
  have hset : MeasurableSet {v : Fin b → ℝ | v ⬝ᵥ ones b = 0 ∧ v ⬝ᵥ v = 1} :=
    (measurableSet_eq_fun (continuous_id.dotProduct continuous_const).measurable measurable_const).inter
      (measurableSet_eq_fun (continuous_id.dotProduct continuous_id).measurable measurable_const)
  have hae : ∀ᵐ v ∂(sigmaS b), v ⬝ᵥ ones b = 0 ∧ v ⬝ᵥ v = 1 := by
    show ∀ᵐ v ∂((gaussVec b).map (sphereVec b)), v ⬝ᵥ ones b = 0 ∧ v ⬝ᵥ v = 1
    rw [ae_map_iff measurable_sphereVec.aemeasurable hset]
    filter_upwards [ae_cnorm_ne_zero hb] with y hy
    exact ⟨sphereVec_dot_ones y, sphereVec_unit hy⟩
  rw [h1, Measure.prod_apply_symm hmeas, Measure.map_apply (measurable_mat_mulVec e) hS]
  symm
  calc ∫⁻ v, haarG b ((fun g => (g, v)) ⁻¹' {q : G1 b × (Fin b → ℝ) | mat q.1 *ᵥ q.2 ∈ S}) ∂(sigmaS b)
      = ∫⁻ _v, haarG b ((fun g => mat g *ᵥ e) ⁻¹' S) ∂(sigmaS b) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with v hv
        rw [show (fun g => (g, v)) ⁻¹' {q : G1 b × (Fin b → ℝ) | mat q.1 *ᵥ q.2 ∈ S} =
            (fun g => mat g *ᵥ v) ⁻¹' S from rfl,
          ← Measure.map_apply (measurable_mat_mulVec v) hS,
          ← Measure.map_apply (measurable_mat_mulVec e) hS, haar_orbit_eq he1 he hv.1 hv.2]
    _ = haarG b ((fun g => mat g *ᵥ e) ⁻¹' S) := by
        rw [lintegral_const, measure_univ, mul_one]

lemma measurable_card_filter {α : Type*} [MeasurableSpace α] {f : α → Fin b → ℝ}
    (hf : ∀ i, Measurable fun x => f x i) :
    Measurable fun x => (univ.filter fun i => f x i < 0).card := by
  have h1 : Measurable fun x => fun i => decide (f x i < 0) := by
    refine measurable_pi_iff.mpr fun i => measurable_to_bool ?_
    have : (fun x => decide (f x i < 0)) ⁻¹' {true} = {x | f x i < 0} := by ext x; simp
    rw [this]; exact measurableSet_lt (hf i) measurable_const
  have h2 : (fun x => (univ.filter fun i => f x i < 0).card) =
      (fun v : Fin b → Bool => (univ.filter fun i => v i = true).card) ∘
        fun x i => decide (f x i < 0) := by
    funext x; simp
  rw [h2]; exact (measurable_of_countable _).comp h1

lemma haar_count (p : Fin b → ℝ) (n : ℕ) :
    haarG b {g | (univ.filter fun i => (mat g *ᵥ p) i < 0).card = n} =
      ENNReal.ofReal (sphereKernel b n (∑ i, p i) (∑ i, p i ^ 2 - b)) := by
  set S : Set (Fin b → ℝ) :=
    {v | (univ.filter fun i => (∑ i', p i') / b + cnorm p * v i < 0).card = n} with hSdef
  have hS : MeasurableSet S := by
    have hm : Measurable fun v : Fin b → ℝ =>
        (univ.filter fun i => (∑ i', p i') / b + cnorm p * v i < 0).card :=
      measurable_card_filter fun i => by fun_prop
    exact hm (measurableSet_singleton n)
  have h1 : {g : G1 b | (univ.filter fun i => (mat g *ᵥ p) i < 0).card = n} =
      (fun g => mat g *ᵥ sphereVec b p) ⁻¹' S := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hSdef, mat_mulVec_decomp g p]
  have h2 : sphereKernel b n (∑ i, p i) (∑ i, p i ^ 2 - b) =
      (gaussVec b).real (sphereVec b ⁻¹' S) := by
    unfold sphereKernel; rw [cnorm_eq]; rfl
  rw [h1, h2, ofReal_measureReal (measure_ne_top _ _), ← Measure.map_apply measurable_sphereVec hS,
    ← Measure.map_apply (measurable_mat_mulVec _) hS]
  by_cases hc : cnorm p = 0
  · have hconst : ∀ v : Fin b → ℝ,
        v ∈ S ↔ (univ.filter fun _ : Fin b => (∑ i', p i') / b < 0).card = n := by
      intro v; simp [hSdef, hc]
    by_cases hn : (univ.filter fun _ : Fin b => (∑ i', p i') / b < 0).card = n
    · have : S = Set.univ := by
        ext v; simp only [Set.mem_univ, iff_true]; exact (hconst v).mpr hn
      rw [this, Measure.map_apply (measurable_mat_mulVec _) MeasurableSet.univ,
        Measure.map_apply measurable_sphereVec MeasurableSet.univ, Set.preimage_univ,
        Set.preimage_univ, measure_univ, measure_univ]
    · have : S = ∅ := by
        ext v; simp only [Set.mem_empty_iff_false, iff_false]; exact fun hv => hn ((hconst v).mp hv)
      rw [this, measure_empty, measure_empty]
  · rw [haar_orbit (sphereVec_dot_ones p) (sphereVec_unit hc)]

lemma swap_pi {ι κ : Type*} [Fintype ι] [Fintype κ] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ).map (fun z j i => z i j) =
      Measure.pi fun _ : κ => Measure.pi fun _ : ι => μ := by
  have hf : (fun (z : ι → κ → ℝ) (j : κ) (i : ι) => z i j) =
      (MeasurableEquiv.curry κ ι ℝ) ∘
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.prodComm ι κ)) ∘
          (MeasurableEquiv.curry ι κ ℝ).symm := by
    funext z j i
    simp only [Function.comp_apply, MeasurableEquiv.coe_curry, MeasurableEquiv.coe_curry_symm,
      Function.curry_apply]
    exact (MeasurableEquiv.piCongrLeft_apply_apply (Equiv.prodComm ι κ) (β := fun _ => ℝ)
      (Function.uncurry z) (i, j)).symm
  have h1 : (Measure.infinitePi fun _ : ι => Measure.infinitePi fun _ : κ => μ).map
      (MeasurableEquiv.curry ι κ ℝ).symm = Measure.infinitePi fun _ : ι × κ => μ :=
    Measure.infinitePi_map_curry_symm (fun _ _ => μ)
  have h2 : (Measure.infinitePi fun _ : ι × κ => μ).map
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.prodComm ι κ)) =
        Measure.infinitePi fun _ : κ × ι => μ :=
    Measure.infinitePi_map_piCongrLeft (fun _ => μ) (Equiv.prodComm ι κ)
  have h3 : (Measure.infinitePi fun _ : κ × ι => μ).map (MeasurableEquiv.curry κ ι ℝ) =
      Measure.infinitePi fun _ : κ => Measure.infinitePi fun _ : ι => μ :=
    Measure.infinitePi_map_curry (fun _ _ => μ)
  simp only [← Measure.infinitePi_eq_pi]
  rw [hf, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop),
    ← Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _), h1, h2, h3]

/-- Rotates one fold by a group element: multiplies every column by `mat g` from the left. -/
def rot (g : G1 b) (Z : Fin b → Row d) : Fin b → Row d := fun i j => (mat g *ᵥ fun i' => Z i' j) i

lemma measurable_rot (g : G1 b) : Measurable (rot (d := d) g) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  simp only [rot, mulVec, dotProduct]
  exact Finset.measurable_sum _ fun i' _ =>
    measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i'))

lemma foldLaw_invariant (g : G1 b) :
    (Measure.pi fun _ : Fin b => rowLaw d).map (rot g) = Measure.pi fun _ : Fin b => rowLaw d := by
  have hsw := swap_pi (ι := Fin b) (κ := Fin d) (gaussianReal 0 1)
  have hsw' := swap_pi (ι := Fin d) (κ := Fin b) (gaussianReal 0 1)
  have hcol : MeasurePreserving (fun (W : Fin d → Fin b → ℝ) j => mat g *ᵥ W j)
      (Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin b => gaussianReal 0 1)
      (Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin b => gaussianReal 0 1) :=
    measurePreserving_pi (f := fun _ y => mat g *ᵥ y) _ _ fun _ =>
      ⟨measurable_mulVec_left g, gauss_invariant g⟩
  have hrot : rot (d := d) g = (fun W j i => W i j) ∘ (fun (W : Fin d → Fin b → ℝ) j => mat g *ᵥ W j) ∘
      (fun Z j i => Z i j) := by
    funext Z i j; rfl
  unfold rowLaw
  rw [hrot, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map hcol.measurable (by fun_prop), hsw, hcol.map_eq, hsw']

/-- Rotates the data fold by fold. -/
def rotData (g : Fin k → G1 b) (z : Data k b d) : Data k b d := fun a => rot (g a) (z a)

lemma measurePreserving_rotData (g : Fin k → G1 b) :
    MeasurePreserving (rotData (d := d) g) (dataLaw k b d) (dataLaw k b d) := by
  unfold dataLaw
  exact measurePreserving_pi (f := fun a => rot (g a)) _ _ fun a =>
    ⟨measurable_rot (g a), foldLaw_invariant (g a)⟩

lemma colsum_rot (g : G1 b) (Z : Fin b → Row d) (j : Fin d) : ∑ i, rot g Z i j = ∑ i, Z i j :=
  sum_mat_mulVec g _

lemma gram_rot (g : G1 b) (Z : Fin b → Row d) (j l : Fin d) :
    ∑ i, rot g Z i j * rot g Z i l = ∑ i, Z i j * Z i l :=
  mat_dot_mat g _ _

lemma trainMean_rot (g : Fin k → G1 b) (z : Data k b d) (a : Fin k) :
    trainMean (rotData g z) a = trainMean z a := by
  funext j; simp only [trainMean, rotData, colsum_rot]

lemma trainCov_rot (g : Fin k → G1 b) (z : Data k b d) (a : Fin k) :
    trainCov (rotData g z) a = trainCov z a := by
  funext j l
  simp only [trainCov, trainMean_rot]
  simp only [rotData, gram_rot]

/-- The rotation on the whole observation (the seeds do not move). -/
def rotFull (g : Fin k → G1 b) (ω : Data k b d × (Fin k → Ξ)) : Data k b d × (Fin k → Ξ) :=
  (rotData g ω.1, ω.2)

lemma proj_rot (r : MomentRule d Ξ) (g : Fin k → G1 b) (ω : Data k b d × (Fin k → Ξ)) (a : Fin k)
    (i : Fin b) : proj r (rotFull g ω) a i = (mat (g a) *ᵥ fun i' => proj r ω a i') i := by
  have hdir : direction r (rotData g ω.1) ω.2 a = direction r ω.1 ω.2 a := by
    simp only [direction, trainMean_rot, trainCov_rot]
  simp only [proj, rotFull, hdir]
  simp only [rotData, rot, dot, mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma counts_rot (r : MomentRule d Ξ) (g : Fin k → G1 b) (ω : Data k b d × (Fin k → Ξ)) (a : Fin k) :
    counts r (rotFull g ω) a =
      (univ.filter fun i => (mat (g a) *ᵥ fun i' => proj r ω a i') i < 0).card := by
  simp only [counts, proj_rot]

lemma measurePreserving_rotFull (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ] (g : Fin k → G1 b) :
    MeasurePreserving (rotFull (d := d) g) (fullLaw k b d μΞ) (fullLaw k b d μΞ) :=
  (measurePreserving_rotData g).prod (MeasurePreserving.id _)

lemma measurable_counts (r : MomentRule d Ξ) :
    Measurable fun ω : Data k b d × (Fin k → Ξ) => counts r ω :=
  measurable_pi_iff.mpr fun a =>
    measurable_card_filter (f := fun ω i => proj r ω a i) fun i => measurable_proj r a i

lemma measurable_rotFull_joint :
    Measurable fun q : (Fin k → G1 b) × (Data k b d × (Fin k → Ξ)) => rotFull q.1 q.2 := by
  show Measurable fun q : (Fin k → G1 b) × (Data k b d × (Fin k → Ξ)) => (rotData q.1 q.2.1, q.2.2)
  refine Measurable.prodMk ?_ (measurable_snd.comp measurable_snd)
  refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun i =>
    measurable_pi_iff.mpr fun j => ?_
  simp only [rotData, rot, mulVec, dotProduct]
  have he : ∀ i' : Fin b, Measurable fun h : G1 b => mat h i i' := fun i' =>
    ((continuous_subtypeVal.comp continuous_subtypeVal).matrix_elem i i').measurable
  exact Finset.measurable_sum _ fun i' _ =>
    ((he i').comp ((measurable_pi_apply a).comp measurable_fst)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply i').comp
        ((measurable_pi_apply a).comp (measurable_fst.comp measurable_snd))))

theorem kernelProductFormula (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ] (r : MomentRule d Ξ) :
    KernelProductFormula k b d μΞ r := by
  intro s
  set P := fullLaw k b d μΞ with hP
  set H : Measure (Fin k → G1 b) := Measure.pi fun _ => haarG b with hH
  have hT : MeasurableSet
      {q : (Fin k → G1 b) × (Data k b d × (Fin k → Ξ)) | counts r (rotFull q.1 q.2) = s} :=
    ((measurable_counts r).comp measurable_rotFull_joint) (measurableSet_singleton s)
  have hA : MeasurableSet {ω : Data k b d × (Fin k → Ξ) | counts r ω = s} :=
    (measurable_counts r) (measurableSet_singleton s)
  calc P {ω | counts r ω = s}
      = ∫⁻ _g, P {ω | counts r ω = s} ∂H := by rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ g, P (Prod.mk g ⁻¹'
          {q : (Fin k → G1 b) × (Data k b d × (Fin k → Ξ)) | counts r (rotFull q.1 q.2) = s}) ∂H := by
        refine lintegral_congr fun g => ?_
        exact ((measurePreserving_rotFull μΞ g).measure_preimage hA.nullMeasurableSet).symm
    _ = (H.prod P) {q | counts r (rotFull q.1 q.2) = s} := (Measure.prod_apply hT).symm
    _ = ∫⁻ ω, H ((fun g => (g, ω)) ⁻¹'
          {q : (Fin k → G1 b) × (Data k b d × (Fin k → Ξ)) | counts r (rotFull q.1 q.2) = s}) ∂P :=
        Measure.prod_apply_symm hT
    _ = ∫⁻ ω, ∏ a, ENNReal.ofReal (sphereKernel b (s a) (recΛ r ω a) (recJ r ω a)) ∂P := by
        refine lintegral_congr fun ω => ?_
        have hset : (fun g => (g, ω)) ⁻¹'
            {q : (Fin k → G1 b) × (Data k b d × (Fin k → Ξ)) | counts r (rotFull q.1 q.2) = s} =
              Set.univ.pi fun a => {h : G1 b |
                (univ.filter fun i => (mat h *ᵥ fun i' => proj r ω a i') i < 0).card = s a} := by
          ext g
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
            funext_iff, counts_rot]
        rw [hset, hH, Measure.pi_pi]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [haar_count]
        rfl

theorem theorem1_item1_of_latticeLowerBound (hk : 2 ≤ k) {C : ℝ} (hC : 0 < C)
    (hlat : LatticeLowerBound) : Theorem1Item1 k C :=
  theorem1_item1_of_lemmas hk hC hlat fun _ _ _ _ μΞ _ r => kernelProductFormula μΞ r

end CVBasics.Kernel
