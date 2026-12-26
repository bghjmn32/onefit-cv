import PriceLean.Gauss
import PriceLean.Mix
/-! # Independent standard normals over an arbitrary finite index set -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace NetPrice
open PriceOfTable

section
variable {ι ι' τ : Type*} [Fintype ι] [Fintype ι'] [Fintype τ]

/-- Independent standard normals indexed by `ι`. -/
noncomputable def gs (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (gs ι) := by unfold gs; infer_instance

/-- Inner product. -/
def dot (u x : ι → ℝ) : ℝ := ∑ i, u i * x i

lemma dot_comm (u v : ι → ℝ) : dot u v = dot v u := by simp only [dot, mul_comm]
lemma dot_add_left (u v w : ι → ℝ) : dot (fun i => u i + v i) w = dot u w + dot v w := by
  simp only [dot, add_mul, Finset.sum_add_distrib]
lemma dot_add_right (u v w : ι → ℝ) : dot u (fun i => v i + w i) = dot u v + dot u w := by
  simp only [dot, mul_add, Finset.sum_add_distrib]
lemma dot_smul_left (t : ℝ) (u v : ι → ℝ) : dot (fun i => t * u i) v = t * dot u v := by
  simp only [dot, Finset.mul_sum, mul_assoc]
lemma dot_smul_right (t : ℝ) (u v : ι → ℝ) : dot u (fun i => t * v i) = t * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]
lemma dot_sum_left {σ : Type*} (s : Finset σ) (u : σ → ι → ℝ) (v : ι → ℝ) :
    dot (fun i => ∑ t ∈ s, u t i) v = ∑ t ∈ s, dot (u t) v := by
  simp only [dot, Finset.sum_mul]; rw [Finset.sum_comm]
lemma dot_sum_right {σ : Type*} (s : Finset σ) (u : ι → ℝ) (v : σ → ι → ℝ) :
    dot u (fun i => ∑ t ∈ s, v t i) = ∑ t ∈ s, dot u (v t) := by
  rw [dot_comm, dot_sum_left]; simp only [dot_comm]
lemma dot_self_nonneg (u : ι → ℝ) : 0 ≤ dot u u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

@[fun_prop] lemma measurable_dot (u : ι → ℝ) : Measurable (dot u) := by unfold dot; fun_prop

lemma measurable_dot₂ {α : Type*} [MeasurableSpace α] {f g : α → ι → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => dot (f a) (g a) := by
  unfold dot
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

lemma gs_eq : gs ι = (gaussCoord Unit ι).map (fun γ => γ ()) :=
  ((measurePreserving_eval (fun _ : Unit => Measure.pi fun _ : ι => gaussianReal 0 1) ()).map_eq).symm

lemma lin_unit (u : ι → ℝ) (γ : Unit → ι → ℝ) : lin (fun _ => u) γ = dot u (γ ()) := by
  simp [lin, dot]

lemma ip_unit (u v : ι → ℝ) : ip (fun _ : Unit => u) (fun _ => v) = dot u v := by simp [ip, dot]

theorem map_dot_eq (u : τ → ι → ℝ) (u' : τ → ι' → ℝ) (h : ∀ s t, dot (u s) (u t) = dot (u' s) (u' t)) :
    (gs ι).map (fun x t => dot (u t) x) = (gs ι').map (fun x t => dot (u' t) x) := by
  have m1 : Measurable (fun x : ι → ℝ => fun t => dot (u t) x) := Measurable.of_eval fun t => measurable_dot _
  have m2 : Measurable (fun x : ι' → ℝ => fun t => dot (u' t) x) := Measurable.of_eval fun t => measurable_dot _
  rw [gs_eq, gs_eq, Measure.map_map m1 (measurable_pi_apply ()), Measure.map_map m2 (measurable_pi_apply ())]
  have := map_lin_eq_of_ip_eq (fun t (_ : Unit) => u t) (fun t (_ : Unit) => u' t) (fun s t => by
    rw [ip_unit, ip_unit, h])
  simp only [lin_unit] at this
  exact this

theorem map_dot_prod_eq (u : τ → ι → ℝ) (w : ι → ℝ) (h : ∀ t, dot (u t) w = 0) :
    (gs ι).map (fun x => ((fun t => dot (u t) x), dot w x))
      = ((gs ι).map (fun x t => dot (u t) x)).prod (gaussianReal 0 (Real.toNNReal (dot w w))) := by
  have m1 : Measurable (fun x : ι → ℝ => fun t => dot (u t) x) := Measurable.of_eval fun t => measurable_dot _
  have m2 : Measurable (fun x : ι → ℝ => ((fun t => dot (u t) x), dot w x)) := m1.prodMk (measurable_dot w)
  rw [gs_eq, Measure.map_map m1 (measurable_pi_apply ()), Measure.map_map m2 (measurable_pi_apply ())]
  have := map_lin_prod_eq (fun t (_ : Unit) => u t) (fun (_ : Unit) => w) (fun t => by rw [ip_unit, h])
  simp only [lin_unit, ip_unit] at this
  exact this

lemma dot_single [DecidableEq ι] (i : ι) (x : ι → ℝ) : dot (fun j => if j = i then 1 else 0) x = x i := by
  simp [dot]

theorem map_dot_one (w : ι → ℝ) : (gs ι).map (fun x => dot w x) = gaussianReal 0 (Real.toNNReal (dot w w)) := by
  have h := map_dot_prod_eq (τ := Empty) (fun t => t.elim) w (fun t => t.elim)
  have h2 := congrArg (fun μ : Measure ((Empty → ℝ) × ℝ) => μ.map Prod.snd) h
  have m1 : Measurable (fun x : ι → ℝ => fun t : Empty => dot (t.elim : ι → ℝ) x) :=
    Measurable.of_eval fun t => t.elim
  have : IsProbabilityMeasure ((gs ι).map (fun x : ι → ℝ => fun t : Empty => dot (t.elim : ι → ℝ) x)) :=
    (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 inferInstance
  rw [Measure.map_map measurable_snd (m1.prodMk (measurable_dot w)), Measure.map_snd_prod, measure_univ, one_smul] at h2
  exact h2

theorem gs_sum : (gs (ι ⊕ ι')).map (fun x => ((fun i => x (Sum.inl i)), fun j => x (Sum.inr j)))
    = (gs ι).prod (gs ι') :=
  (measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι' => gaussianReal 0 1)).map_eq

lemma integral_dot_sq (u : ι → ℝ) : ∫ x, dot u x ^ 2 ∂gs ι = dot u u := by
  have h := integral_lin_sq (fun _ : Unit => u)
  simp only [lin_unit, ip_unit] at h
  rw [gs_eq, integral_map (measurable_pi_apply ()).aemeasurable
    ((measurable_dot u).pow_const 2).aestronglyMeasurable]
  exact h

end

lemma tvLe_one {α : Type*} [MeasurableSpace α] (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    TVLe P Q 1 := fun S _ => by
  rw [abs_le]
  constructor <;> linarith [measureReal_nonneg (μ := P) (s := S), measureReal_nonneg (μ := Q) (s := S),
    measureReal_le_one (μ := P) (s := S), measureReal_le_one (μ := Q) (s := S)]

theorem tvLe_kernel {A B B' C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace B'] [MeasurableSpace C]
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure B) [IsProbabilityMeasure ρ]
    (ρ' : Measure B') [IsProbabilityMeasure ρ'] {F : A × B → C} {F' : A × B' → C} (hF : Measurable F)
    (hF' : Measurable F') {e : A → ℝ} (he : Integrable e μ)
    (h : ∀ a, TVLe (ρ.map fun b => F (a, b)) (ρ'.map fun b => F' (a, b)) (e a)) :
    TVLe ((μ.prod ρ).map F) ((μ.prod ρ').map F') (∫ a, e a ∂μ) := by
  have h0 : ∀ a, 0 ≤ e a := fun a => (h a).nonneg
  have i1 : IsProbabilityMeasure ((μ.prod ρ).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have i2 : IsProbabilityMeasure ((μ.prod ρ').map F') :=
    (Measure.isProbabilityMeasure_map_iff hF'.aemeasurable).2 inferInstance
  refine tvLe_of_one_sided fun S hS => ?_
  have key : ((μ.prod ρ).map F) S ≤ ((μ.prod ρ').map F') S + ENNReal.ofReal (∫ a, e a ∂μ) := by
    rw [Measure.map_apply hF hS, Measure.map_apply hF' hS, Measure.prod_apply (hF hS), Measure.prod_apply (hF' hS),
      ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ h0),
      ← lintegral_add_left (measurable_measure_prodMk_left (hF' hS))]
    refine lintegral_mono fun a => ?_
    have m1 : Measurable fun b => F (a, b) := hF.comp measurable_prodMk_left
    have m2 : Measurable fun b => F' (a, b) := hF'.comp measurable_prodMk_left
    have h1 := (abs_le.1 (h a S hS)).2
    rw [map_measureReal_apply m1 hS, map_measureReal_apply m2 hS] at h1
    have h2 : ρ (Prod.mk a ⁻¹' (F ⁻¹' S)) = ENNReal.ofReal (ρ.real ((fun b => F (a, b)) ⁻¹' S)) :=
      (ofReal_measureReal).symm
    have h3 : ρ' (Prod.mk a ⁻¹' (F' ⁻¹' S)) = ENNReal.ofReal (ρ'.real ((fun b => F' (a, b)) ⁻¹' S)) :=
      (ofReal_measureReal).symm
    simp only
    rw [h2, h3, ← ENNReal.ofReal_add measureReal_nonneg (h0 a)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hi : 0 ≤ ∫ a, e a ∂μ := integral_nonneg h0
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal hi,
    ← ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top]
  exact ENNReal.toReal_mono (by simp) key

theorem TVLe.prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ} (h : TVLe P Q ε) (γ : Measure β)
    [IsProbabilityMeasure γ] : TVLe (γ.prod P) (γ.prod Q) ε := by
  have h1 := (h.prod_right γ).map (f := Prod.swap) measurable_swap
  rwa [Measure.prod_swap, Measure.prod_swap] at h1

end NetPrice
