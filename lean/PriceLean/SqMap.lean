import PriceLean.Tame
/-! # Ridge regression with the squared loss tends to the affine model -/
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PriceOfTable
variable {K b : ℕ}

lemma sq_sum_trainSet {Z : Type*} (x : Pt K b → Z) (k : Fin K) (f : Z → ℝ) :
    ((trainSet x k).map f).sum = ∑ a ∈ outFold K b k, f (x a) := by
  rw [trainSet, Multiset.map_map]; rfl

lemma trainSet_comp {Z Z' : Type*} (g : Z → Z') (x : Pt K b → Z) (k : Fin K) :
    trainSet (fun p => g (x p)) k = (trainSet x k).map g := by
  rw [trainSet, trainSet, Multiset.map_map]; rfl

section Exp
variable {ι : Type*} [Fintype ι] {P : Measure (ℝ × (ι → ℝ))} [IsProbabilityMeasure P]

lemma sq_memLp (h : RidgeSq P) (v : ι → ℝ) : MemLp (fun z : ℝ × (ι → ℝ) => z.1 - ∑ i, z.2 i * v i) 2 P :=
  h.y.sub (memLp_finsetSum _ fun i _ => (h.x i).mul_const (v i))

lemma sq_int1 (h : RidgeSq P) (v : ι → ℝ) :
    ∫ z, (z.1 - ∑ i, z.2 i * v i) ∂P = ∫ z, z.1 ∂P - ∑ i, v i * ∫ z, z.2 i ∂P := by
  have i1 : Integrable (fun z : ℝ × (ι → ℝ) => z.1) P := h.y.integrable one_le_two
  have i2 : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun z : ℝ × (ι → ℝ) => z.2 i * v i) P := fun i _ =>
    ((h.x i).integrable one_le_two).mul_const _
  have i3 : Integrable (fun z : ℝ × (ι → ℝ) => ∑ i, z.2 i * v i) P := integrable_finsetSum _ i2
  rw [integral_sub i1 i3, integral_finsetSum _ i2]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [integral_mul_const, mul_comm]

lemma sq_int2 (h : RidgeSq P) (v : ι → ℝ) :
    ∫ z, (z.1 - ∑ i, z.2 i * v i) ^ 2 ∂P = ∫ z, z.1 * z.1 ∂P - 2 * ∑ i, v i * ∫ z, z.1 * z.2 i ∂P
      + ∑ i, ∑ j, v i * v j * ∫ z, z.2 i * z.2 j ∂P := by
  have e : ∀ z : ℝ × (ι → ℝ), (z.1 - ∑ i, z.2 i * v i) ^ 2
      = z.1 * z.1 + ∑ i, (-2 * v i) * (z.1 * z.2 i) + ∑ i, ∑ j, v i * v j * (z.2 i * z.2 j) := by
    intro z
    have e1 : ∑ i, (-2 * v i) * (z.1 * z.2 i) = -2 * z.1 * ∑ i, z.2 i * v i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, ∑ j, v i * v j * (z.2 i * z.2 j) = (∑ i, z.2 i * v i) * ∑ i, z.2 i * v i := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2]; ring
  have i1 : Integrable (fun z : ℝ × (ι → ℝ) => z.1 * z.1) P := h.y.integrable_mul h.y
  have i2 : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun z : ℝ × (ι → ℝ) => (-2 * v i) * (z.1 * z.2 i)) P :=
    fun i _ => (h.y.integrable_mul (h.x i)).const_mul _
  have i3 : ∀ i j, Integrable (fun z : ℝ × (ι → ℝ) => v i * v j * (z.2 i * z.2 j)) P := fun i j =>
    ((h.x i).integrable_mul (h.x j)).const_mul _
  have i4 : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun z : ℝ × (ι → ℝ) => ∑ j, v i * v j * (z.2 i * z.2 j)) P :=
    fun i _ => integrable_finsetSum _ fun j _ => i3 i j
  have i5 : Integrable (fun z : ℝ × (ι → ℝ) => ∑ i, (-2 * v i) * (z.1 * z.2 i)) P := integrable_finsetSum _ i2
  have i6 : Integrable (fun z : ℝ × (ι → ℝ) => ∑ i, ∑ j, v i * v j * (z.2 i * z.2 j)) P := integrable_finsetSum _ i4
  have i7 : Integrable (fun z : ℝ × (ι → ℝ) => z.1 * z.1 + ∑ i, (-2 * v i) * (z.1 * z.2 i)) P := i1.add i5
  simp only [e]
  rw [integral_add i7 i6, integral_add i1 i5, integral_finsetSum _ i2, integral_finsetSum _ i4]
  have e3 : ∑ i, ∫ z, (-2 * v i) * (z.1 * z.2 i) ∂P = -(2 * ∑ i, v i * ∫ z, z.1 * z.2 i ∂P) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; ring
  have e4 : ∑ i, ∫ z, ∑ j, v i * v j * (z.2 i * z.2 j) ∂P = ∑ i, ∑ j, v i * v j * ∫ z, z.2 i * z.2 j ∂P := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => i3 i j]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  rw [e3, e4]; ring

end Exp

section Map
variable (π : RPar) (m : ℕ)

/-- The residual. -/
noncomputable def sqRes (ε : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (p : Pt K b) : ℝ :=
  rS ε (trainSet (fun q => rpoint π m (ω q)) p.1) (rpoint π m (ω p))

/-- The loss table minus `1/(2ε²)`. -/
noncomputable def sqTab (ε : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (p : Pt K b) : ℝ :=
  sqRes π m ε ω p + ε ^ 2 * sqRes π m ε ω p ^ 2 / 2

/-- The fold risk minus `1/(2ε²)`. -/
noncomputable def sqRk (ε : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (k : Fin K) : ℝ :=
  ∫ z, (rS ε (trainSet (fun q => rpoint π m (ω q)) k) z + ε ^ 2 * rS ε (trainSet (fun q => rpoint π m (ω q)) k) z ^ 2 / 2)
    ∂rpop π m

/-- The target minus `1/(2ε²)`. -/
noncomputable def sqTar (ε : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) : ℝ := (∑ k, sqRk π m ε ω k) / K

lemma tame_y (p : Pt K b) :
    Tame fun (_ : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) => (rpoint π m (ω p)).1 :=
  ((Tame.const (π.θ + (π.κ / π.τ) ^ 2)).add ((Tame.coord p (some none)).const_mul π.r0)).add
    ((Tame.coord p none).const_mul (π.a + π.κ))

lemma tame_x (p : Pt K b) (i : Option (Fin m)) :
    Tame fun (_ : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) => (rpoint π m (ω p)).2 i := by
  cases i with
  | none => exact (Tame.const (π.κ / π.τ)).add ((Tame.coord p none).const_mul π.τ)
  | some j => exact (Tame.coord p (some (some j))).const_mul (√(π.lam / √m))

lemma tame_v (k : Fin K) (i : Option (Fin m)) :
    Tame fun ε (ω : Pt K b → Option (Option (Fin m)) → ℝ) => vS ε (trainSet (fun q => rpoint π m (ω q)) k) i := by
  refine Tame.solve (G := fun ε (ω : Pt K b → Option (Option (Fin m)) → ℝ) =>
      ε ^ 2 • gramS (trainSet (fun q => rpoint π m (ω q)) k))
    (m := fun ε (ω : Pt K b → Option (Option (Fin m)) → ℝ) => mS ε (trainSet (fun q => rpoint π m (ω q)) k))
    (fun i j => ?_) (fun ε ω => smul_gram_nonneg _ _) (fun i => ?_) i
  · refine Tame.congr ((Tame.eps.sq).mul ((Tame.sum (outFold K b k) fun a =>
      (tame_x π m a i).mul (tame_x π m a j)).div_const (((K - 1) * b : ℕ) : ℝ))) fun ε ω => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, gramS, Matrix.of_apply, sq_sum_trainSet, card_trainSet']
  · refine Tame.congr ((Tame.sum (outFold K b k) fun a =>
      ((Tame.const 1).add (Tame.eps.sq.mul (tame_y π m a))).mul (tame_x π m a i)).div_const (((K - 1) * b : ℕ) : ℝ))
      fun ε ω => ?_
    simp only [mS, sq_sum_trainSet, card_trainSet']

lemma tame_res (p : Pt K b) : Tame fun ε (ω : Pt K b → Option (Option (Fin m)) → ℝ) => sqRes π m ε ω p :=
  (tame_y π m p).sub (Tame.sum Finset.univ fun i => (tame_x π m p i).mul (tame_v π m p.1 i))

lemma tame_tab (p : Pt K b) : Tame fun ε (ω : Pt K b → Option (Option (Fin m)) → ℝ) => sqTab π m ε ω p :=
  (tame_res π m p).add ((Tame.eps.sq.mul (tame_res π m p).sq).div_const 2)

lemma sqRk_eq (ε : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (k : Fin K) : sqRk π m ε ω k
    = (∫ z, z.1 ∂rpop π m - ∑ i, vS ε (trainSet (fun q => rpoint π m (ω q)) k) i * ∫ z, z.2 i ∂rpop π m)
      + ε ^ 2 * (∫ z, z.1 * z.1 ∂rpop π m
        - 2 * ∑ i, vS ε (trainSet (fun q => rpoint π m (ω q)) k) i * ∫ z, z.1 * z.2 i ∂rpop π m
        + ∑ i, ∑ j, vS ε (trainSet (fun q => rpoint π m (ω q)) k) i * vS ε (trainSet (fun q => rpoint π m (ω q)) k) j
          * ∫ z, z.2 i * z.2 j ∂rpop π m) / 2 := by
  have h := rpop_ridgeSq π m
  have m1 := sq_memLp h (vS ε (trainSet (fun q => rpoint π m (ω q)) k))
  have i1 := m1.integrable one_le_two
  have i2 : Integrable (fun z : ℝ × (Option (Fin m) → ℝ) =>
      ε ^ 2 * (z.1 - ∑ i, z.2 i * vS ε (trainSet (fun q => rpoint π m (ω q)) k) i) ^ 2 / 2) (rpop π m) :=
    (m1.integrable_sq.const_mul _).div_const 2
  unfold sqRk rS
  rw [integral_add i1 i2, integral_div, integral_const_mul, sq_int1 h, sq_int2 h]

lemma tame_rk (k : Fin K) : Tame fun ε (ω : Pt K b → Option (Option (Fin m)) → ℝ) => sqRk π m ε ω k := by
  have tv := tame_v (K := K) (b := b) π m k
  refine Tame.congr (((Tame.const (∫ z, z.1 ∂rpop π m)).sub (Tame.sum Finset.univ fun i =>
      (tv i).mul (Tame.const (∫ z, z.2 i ∂rpop π m)))).add ((Tame.eps.sq.mul (((Tame.const (∫ z, z.1 * z.1 ∂rpop π m)).sub
        ((Tame.sum Finset.univ fun i => (tv i).mul (Tame.const (∫ z, z.1 * z.2 i ∂rpop π m))).const_mul 2)).add
        (Tame.sum Finset.univ fun i => Tame.sum Finset.univ fun j =>
          ((tv i).mul (tv j)).mul (Tame.const (∫ z, z.2 i * z.2 j ∂rpop π m))))).div_const 2)) fun ε ω => ?_
  exact sqRk_eq π m ε ω k

lemma tame_tar : Tame fun ε (ω : Pt K b → Option (Option (Fin m)) → ℝ) => sqTar π m ε ω :=
  (Tame.sum Finset.univ fun k => tame_rk π m k).div_const (K : ℝ)

lemma sqTab_zero (ω : Pt K b → Option (Option (Fin m)) → ℝ) (p : Pt K b) :
    sqTab π m 0 ω p = lossTable (ridge _) (fun q => rpoint π m (ω q)) p := by
  unfold sqTab sqRes lossTable
  rw [rS_zero]; ring

lemma sqRk_zero (ω : Pt K b → Option (Option (Fin m)) → ℝ) (k : Fin K) :
    sqRk π m 0 ω k = foldRisk (ridge _) (rpop π m) (fun q => rpoint π m (ω q)) k := by
  unfold sqRk foldRisk
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [rS_zero]; ring

lemma sqTar_zero (ω : Pt K b → Option (Option (Fin m)) → ℝ) :
    sqTar π m 0 ω = Rbar (ridge _) (rpop π m) (fun q => rpoint π m (ω q)) := by
  unfold sqTar Rbar
  simp only [sqRk_zero]

end Map

end PriceOfTable
