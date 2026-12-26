import Mathlib
/-! # i.i.d. Gaussian rows are invariant under foldwise rotations

Rows of fold `k`: `b` independent draws from `N(μ, Γ)` on `ℝ^m` (`multivariateGaussian μ Γ`).
`toCols` stores fold `k` by columns, each column a vector of `ℝ^b`.  If `μ = 0`, any isometry of
`ℝ^b` applied to all columns of a fold leaves the law unchanged; for general `μ`, any isometry
that fixes the constant vector does. -/

open MeasureTheory ProbabilityTheory

noncomputable section
namespace CVTable

/-- Swapping the order of two finite products of one law. -/
lemma pi_pi_swap {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ).map (fun x l i => x i l)
      = Measure.pi fun _ : κ => Measure.pi fun _ : ι => μ := by
  have hc1 : (Measure.pi fun _ : ι × κ => μ).map (MeasurableEquiv.curry ι κ X)
      = Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ := by
    have h := Measure.infinitePi_map_curry (fun (_ : ι) (_ : κ) => μ)
    simpa only [Measure.infinitePi_eq_pi] using h
  have hc2 : (Measure.pi fun _ : κ × ι => μ).map (MeasurableEquiv.curry κ ι X)
      = Measure.pi fun _ : κ => Measure.pi fun _ : ι => μ := by
    have h := Measure.infinitePi_map_curry (fun (_ : κ) (_ : ι) => μ)
    simpa only [Measure.infinitePi_eq_pi] using h
  have hswm : Measurable fun (x : ι × κ → X) (p : κ × ι) => x p.swap :=
    Measurable.of_eval fun p => measurable_pi_apply p.swap
  have hsw : (Measure.pi fun _ : ι × κ => μ).map (fun x (p : κ × ι) => x p.swap)
      = Measure.pi fun _ : κ × ι => μ := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hswm (.univ_pi hs)]
    have hpre : (fun (x : ι × κ → X) (p : κ × ι) => x p.swap) ⁻¹' (Set.univ.pi s)
        = Set.univ.pi fun q : ι × κ => s q.swap := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun h q => by simpa using h q.swap, fun h p => by simpa using h p.swap⟩
    rw [hpre, Measure.pi_pi]
    exact Fintype.prod_equiv (Equiv.prodComm ι κ) _ _ (fun q => rfl)
  have hT : Measurable fun (x : ι → κ → X) l i => x i l :=
    Measurable.of_eval fun l => Measurable.of_eval fun i =>
      (measurable_pi_apply l).comp (measurable_pi_apply i)
  rw [← hc1, Measure.map_map hT (MeasurableEquiv.measurable _), ← hc2, ← hsw,
    Measure.map_map (MeasurableEquiv.measurable _) hswm]
  rfl

variable {K b m : ℕ}

/-- The constant vector. -/
def ones (b : ℕ) : EuclideanSpace ℝ (Fin b) := WithLp.toLp 2 fun _ => 1

/-- Store the rows of each fold by columns. -/
def toCols (z : Fin K → Fin b → EuclideanSpace ℝ (Fin m)) :
    Fin K → Fin m → EuclideanSpace ℝ (Fin b) := fun k j => WithLp.toLp 2 fun i => z k i j

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- One fold: `b` i.i.d. rows `N(μ,Γ)`, stored by columns, are `μ_j · 1` plus a fixed linear map
applied to independent standard Gaussian columns. -/
lemma fold_law (μ : EuclideanSpace ℝ (Fin m)) (Γ : Matrix (Fin m) (Fin m) ℝ) :
    ∃ S : Matrix (Fin m) (Fin m) ℝ, (Measure.pi fun _ : Fin b => multivariateGaussian μ Γ).map
        (fun z (j : Fin m) => (WithLp.toLp 2 fun i => z i j : EuclideanSpace ℝ (Fin b)))
      = (Measure.pi fun _ : Fin m => stdGaussian (EuclideanSpace ℝ (Fin b))).map
          (fun G j => μ j • ones b + ∑ l, S j l • G l) := by
  refine ⟨CFC.sqrt Γ, ?_⟩
  have e1 : multivariateGaussian μ Γ = (Measure.pi fun _ : Fin m => gaussianReal 0 1).map
      (fun x => μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Γ) (WithLp.toLp 2 x)) := by
    unfold multivariateGaussian
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have e2 : (Measure.pi fun _ : Fin b => multivariateGaussian μ Γ)
      = (Measure.pi fun _ : Fin b => Measure.pi fun _ : Fin m => gaussianReal 0 1).map
        (fun x i => μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Γ) (WithLp.toLp 2 (x i))) := by
    rw [e1]
    exact (Measure.pi_map_pi (μ := fun _ : Fin b => Measure.pi fun _ : Fin m => gaussianReal 0 1)
      (f := fun _ x => μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Γ) (WithLp.toLp 2 x))
      (fun _ => by fun_prop)).symm
  have e3 : (Measure.pi fun _ : Fin m => stdGaussian (EuclideanSpace ℝ (Fin b)))
      = (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin b => gaussianReal 0 1).map
        (fun y l => (WithLp.toLp 2 (y l) : EuclideanSpace ℝ (Fin b))) := by
    rw [← map_pi_eq_stdGaussian]
    exact (Measure.pi_map_pi (μ := fun _ : Fin m => Measure.pi fun _ : Fin b => gaussianReal 0 1)
      (f := fun _ x => (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin b)))
      (fun _ => by fun_prop)).symm
  rw [e2, e3, ← pi_pi_swap (ι := Fin b) (κ := Fin m) (gaussianReal 0 1),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x j
  ext i
  simp [ones, Matrix.mulVec, dotProduct]

/-- **Invariance of i.i.d. Gaussian rows.** -/
theorem iid_rows_invariant (μ : EuclideanSpace ℝ (Fin m)) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (O : Fin K → EuclideanSpace ℝ (Fin b) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin b))
    (hO : μ = 0 ∨ ∀ k, O k (ones b) = ones b) :
    ((Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => multivariateGaussian μ Γ).map
        toCols).map (fun Z k j => O k (Z k j))
      = (Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => multivariateGaussian μ Γ).map
        toCols := by
  set fc : (Fin b → EuclideanSpace ℝ (Fin m)) → Fin m → EuclideanSpace ℝ (Fin b) :=
    fun z j => WithLp.toLp 2 fun i => z i j with hfc
  have hfcm : Measurable fc := by rw [hfc]; fun_prop
  have hcols : (Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b =>
        multivariateGaussian μ Γ).map toCols
      = Measure.pi fun _ : Fin K => (Measure.pi fun _ : Fin b => multivariateGaussian μ Γ).map fc :=
    Measure.pi_map_pi (μ := fun _ : Fin K => Measure.pi fun _ : Fin b => multivariateGaussian μ Γ)
      (f := fun _ => fc) (fun _ => hfcm.aemeasurable)
  have hOm : ∀ k, Measurable fun (Z : Fin m → EuclideanSpace ℝ (Fin b)) j => O k (Z j) :=
    fun k => Measurable.of_eval fun j => (O k).continuous.measurable.comp (measurable_pi_apply j)
  have hone : ∀ k, ((Measure.pi fun _ : Fin b => multivariateGaussian μ Γ).map fc).map
      (fun Z j => O k (Z j)) = (Measure.pi fun _ : Fin b => multivariateGaussian μ Γ).map fc := by
    intro k
    obtain ⟨S, hS⟩ := fold_law (b := b) μ Γ
    rw [hfc, hS]
    set lin : (Fin m → EuclideanSpace ℝ (Fin b)) → Fin m → EuclideanSpace ℝ (Fin b) :=
      fun G j => μ j • ones b + ∑ l, S j l • G l with hlin
    have hlinm : Measurable lin := by
      rw [hlin]
      refine Measurable.of_eval fun j => measurable_const.add ?_
      exact Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).const_smul (S j l)
    have hstd : (Measure.pi fun _ : Fin m => stdGaussian (EuclideanSpace ℝ (Fin b))).map
        (fun Z j => O k (Z j)) = Measure.pi fun _ : Fin m => stdGaussian (EuclideanSpace ℝ (Fin b)) := by
      have h := Measure.pi_map_pi (μ := fun _ : Fin m => stdGaussian (EuclideanSpace ℝ (Fin b)))
        (f := fun _ => O k) (fun _ => (O k).continuous.measurable.aemeasurable)
      rw [h, stdGaussian_map]
    have hcomm : (fun (Z : Fin m → EuclideanSpace ℝ (Fin b)) j => O k (Z j)) ∘ lin
        = lin ∘ fun Z j => O k (Z j) := by
      funext G j
      simp only [hlin, Function.comp_apply, map_add, map_smul, map_sum]
      rcases hO with h0 | h1
      · simp [h0]
      · rw [h1 k]
    rw [Measure.map_map (hOm k) hlinm, hcomm, ← Measure.map_map hlinm (hOm k), hstd]
  rw [hcols]
  have h := Measure.pi_map_pi
    (μ := fun _ : Fin K => (Measure.pi fun _ : Fin b => multivariateGaussian μ Γ).map fc)
    (f := fun k (Z : Fin m → EuclideanSpace ℝ (Fin b)) j => O k (Z j))
    (fun k => (hOm k).aemeasurable)
  rw [h]
  congr 1
  funext k
  exact hone k

end CVTable
