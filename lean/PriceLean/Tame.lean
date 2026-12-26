import PriceLean.Sq
/-! # Smooth families with uniform control -/
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal NNReal

namespace PriceOfTable

lemma AllLp.abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (hf : AllLp f μ) :
    AllLp (fun x => |f x|) μ := fun p => (hf p).abs

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma allLp_gauss (i : ι) (c : κ) : AllLp (fun ω : ι → κ → ℝ => ω i c) (gaussCoord ι κ) :=
  AllLp.comp (g := fun ω : ι → κ → ℝ => ω i) (allLp_coord c) (measurePreserving_eval (fun _ : ι => stdG κ) i)

structure Tame (F : ℝ → (ι → κ → ℝ) → ℝ) : Prop where
  smooth : ContDiff ℝ 1 fun q : ℝ × (ι → κ → ℝ) => F q.1 q.2
  dom : ∃ H : (ι → κ → ℝ) → ℝ, AllLp H (gaussCoord ι κ) ∧ ∀ ε, |ε| ≤ 1 → ∀ ω, |F ε ω| ≤ H ω

namespace Tame
variable {F G : ℝ → (ι → κ → ℝ) → ℝ}

lemma congr (hF : Tame F) (h : ∀ ε ω, G ε ω = F ε ω) : Tame G := by
  have : G = F := by funext ε ω; exact h ε ω
  rw [this]; exact hF

lemma const (c : ℝ) : Tame fun (_ : ℝ) (_ : ι → κ → ℝ) => c :=
  ⟨contDiff_const, fun _ => |c|, AllLp.const _, fun _ _ _ => le_rfl⟩

lemma eps : Tame fun (ε : ℝ) (_ : ι → κ → ℝ) => ε :=
  ⟨contDiff_fst, fun _ => 1, AllLp.const _, fun _ h _ => h⟩

lemma coord (i : ι) (c : κ) : Tame fun (_ : ℝ) (ω : ι → κ → ℝ) => ω i c :=
  ⟨by fun_prop, fun ω => |ω i c|, (allLp_gauss i c).abs, fun _ _ _ => le_rfl⟩

lemma add (hF : Tame F) (hG : Tame G) : Tame fun ε ω => F ε ω + G ε ω := by
  obtain ⟨H, h1, h2⟩ := hF.dom
  obtain ⟨H', h1', h2'⟩ := hG.dom
  exact ⟨hF.smooth.add hG.smooth, fun ω => H ω + H' ω, h1.add h1', fun ε h ω =>
    (abs_add_le _ _).trans (add_le_add (h2 ε h ω) (h2' ε h ω))⟩

lemma mul (hF : Tame F) (hG : Tame G) : Tame fun ε ω => F ε ω * G ε ω := by
  obtain ⟨H, h1, h2⟩ := hF.dom
  obtain ⟨H', h1', h2'⟩ := hG.dom
  refine ⟨hF.smooth.mul hG.smooth, fun ω => H ω * H' ω, h1.mul h1', fun ε h ω => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h2 ε h ω) (h2' ε h ω) (abs_nonneg _) ((abs_nonneg _).trans (h2 ε h ω))

lemma const_mul (c : ℝ) (hF : Tame F) : Tame fun ε ω => c * F ε ω := (const c).mul hF

lemma div_const (hF : Tame F) (c : ℝ) : Tame fun ε ω => F ε ω / c :=
  (hF.mul (const c⁻¹)).congr fun _ _ => div_eq_mul_inv _ _

lemma sub (hF : Tame F) (hG : Tame G) : Tame fun ε ω => F ε ω - G ε ω :=
  (hF.add (hG.const_mul (-1))).congr fun _ _ => by ring

lemma sq (hF : Tame F) : Tame fun ε ω => F ε ω ^ 2 := (hF.mul hF).congr fun _ _ => pow_two _

lemma sum {α : Type*} (s : Finset α) {F : α → ℝ → (ι → κ → ℝ) → ℝ} (h : ∀ a, Tame (F a)) :
    Tame fun ε ω => ∑ a ∈ s, F a ε ω := by
  choose H h1 h2 using fun a => (h a).dom
  exact ⟨ContDiff.sum fun a _ => (h a).smooth, fun ω => ∑ a ∈ s, H a ω, AllLp.sum s fun a _ => h1 a, fun ε hε ω =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => h2 a ε hε ω)⟩

lemma continuous (hF : Tame F) (ε : ℝ) : Continuous (F ε) :=
  hF.smooth.continuous.comp (by fun_prop : Continuous fun ω : ι → κ → ℝ => (ε, ω))

lemma integrable (hF : Tame F) {ε : ℝ} (hε : |ε| ≤ 1) : Integrable (F ε) (gaussCoord ι κ) := by
  obtain ⟨H, h1, h2⟩ := hF.dom
  exact h1.integrable.mono' (hF.continuous ε).measurable.aestronglyMeasurable (ae_of_all _ fun ω => h2 ε hε ω)

lemma tendsto (hF : Tame F) :
    Tendsto (fun ε => ∫ ω, F ε ω ∂gaussCoord ι κ) (𝓝 0) (𝓝 (∫ ω, F 0 ω ∂gaussCoord ι κ)) := by
  obtain ⟨H, h1, h2⟩ := hF.dom
  have ev : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| ≤ 1 := by
    have : ContinuousAt (fun ε : ℝ => |ε|) 0 := continuous_abs.continuousAt
    filter_upwards [this.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))] with ε h using h.le
  refine tendsto_integral_filter_of_dominated_convergence H
    (Eventually.of_forall fun ε => (hF.continuous ε).measurable.aestronglyMeasurable) ?_ h1.integrable ?_
  · filter_upwards [ev] with ε hε using ae_of_all _ fun ω => h2 ε hε ω
  · refine ae_of_all _ fun ω => ?_
    have : Continuous fun ε : ℝ => F ε ω := hF.smooth.continuous.comp (by fun_prop : Continuous fun ε : ℝ => (ε, ω))
    exact this.tendsto 0

end Tame

section Mat
variable {J : Type*} [Fintype J] [DecidableEq J] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma contDiff_det {M : E → Matrix J J ℝ} (h : ∀ i j, ContDiff ℝ 1 fun q => M q i j) :
    ContDiff ℝ 1 fun q => (M q).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

lemma contDiff_adj {M : E → Matrix J J ℝ} (h : ∀ i j, ContDiff ℝ 1 fun q => M q i j) (i j : J) :
    ContDiff ℝ 1 fun q => (M q).adjugate i j := by
  simp only [Matrix.adjugate_apply]
  refine contDiff_det fun i' j' => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiff_const
  · exact h _ _

lemma contDiff_solve {M : E → Matrix J J ℝ} {m : E → J → ℝ} (h : ∀ i j, ContDiff ℝ 1 fun q => M q i j)
    (hd : ∀ q, (M q).det ≠ 0) (hm : ∀ j, ContDiff ℝ 1 fun q => m q j) (i : J) :
    ContDiff ℝ 1 fun q => ((M q)⁻¹ *ᵥ m q) i := by
  have e : (fun q => ((M q)⁻¹ *ᵥ m q) i) = fun q => ((M q).det)⁻¹ * ∑ j, (M q).adjugate i j * m q j := by
    funext q
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [e]
  exact ((contDiff_det h).inv hd).mul (ContDiff.sum fun j _ => (contDiff_adj h i j).mul (hm j))

lemma Tame.solve {G : ℝ → (ι → κ → ℝ) → Matrix J J ℝ} {m : ℝ → (ι → κ → ℝ) → J → ℝ}
    (hG : ∀ i j, Tame fun ε ω => G ε ω i j) (hQ : ∀ ε ω, QNonneg (G ε ω)) (hm : ∀ j, Tame fun ε ω => m ε ω j) (i : J) :
    Tame fun ε ω => (((1 : ℝ) • (1 : Matrix J J ℝ) + G ε ω)⁻¹ *ᵥ m ε ω) i := by
  obtain ⟨H, h1, h2⟩ := ((const (ι := ι) (κ := κ) 1).add (Tame.sum Finset.univ fun j => (hm j).sq)).dom
  refine ⟨?_, H, h1, fun ε hε ω => ((solve_bound (hQ ε ω) (m ε ω) i).trans (le_abs_self _)).trans (h2 ε hε ω)⟩
  refine contDiff_solve (E := ℝ × (ι → κ → ℝ)) (M := fun q => (1 : ℝ) • (1 : Matrix J J ℝ) + G q.1 q.2)
    (m := fun q => m q.1 q.2) (fun i j => ?_) (fun q => det_ne (hQ q.1 q.2) one_pos) (fun j => (hm j).smooth) i
  simp only [Matrix.add_apply]
  exact contDiff_const.add (hG i j).smooth

end Mat

end PriceOfTable
