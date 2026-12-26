import CVNet.Base
/-! # The training trajectory reads only the points that are kept, and is measurable -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace CVNet

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

theorem run_congr {x x' : Pt K b → Z} {k : Fin K} {B B' : Finset (Pt K b)}
    (hB : ∀ p : Pt K b, p.1 ≠ k → (p ∈ B ↔ p ∈ B'))
    (hx : ∀ p : Pt K b, p.1 ≠ k → p ∉ B → x p = x' p) (t : ℕ) :
    S.run x k B t = S.run x' k B' t := by
  have hT : trainPts k B = trainPts k B' := by
    ext p
    simp only [trainPts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ((hB p h1).2 h)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ((hB p h1).1 h)⟩
  have hg : ∀ (t : ℕ) (θ : Θ), S.gsum x k B t θ = S.gsum x' k B' t θ := by
    intro t θ
    unfold gsum
    rw [← hT]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [trainPts, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hx p hp.1 hp.2]
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, ih, hg]

theorem measurable_read_uncurry : Measurable fun q : Z × Θ => S.read q.1 q.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (ϑ : Θ) (z : Z) => S.read z ϑ)
    (fun z => (S.read z).continuous) (fun ϑ => S.meas_read ϑ)
  exact h.comp measurable_swap

theorem measurable_adjoint_uncurry :
    Measurable fun q : Z × E => (ContinuousLinearMap.adjoint (S.read q.1)) q.2 := by
  have hexp : (fun q : Z × E => (ContinuousLinearMap.adjoint (S.read q.1)) q.2) =
      fun q : Z × E => ∑ i, (inner ℝ (S.read q.1 (stdOrthonormalBasis ℝ Θ i)) q.2 : ℝ)
        • (stdOrthonormalBasis ℝ Θ i) := by
    funext q
    conv_lhs => rw [← (stdOrthonormalBasis ℝ Θ).sum_repr ((ContinuousLinearMap.adjoint (S.read q.1)) q.2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [hexp]
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.smul_const ?_ _
  exact ((S.meas_read _).comp measurable_fst).inner measurable_snd

theorem measurable_term (s : Pt K b) (G : (Pt K b → Z) → E) (hG : Measurable G) :
    Measurable fun x : Pt K b → Z => (ContinuousLinearMap.adjoint (S.read (x s))) (G x) := by
  have hq : Measurable fun x : Pt K b → Z => (x s, G x) := (measurable_pi_apply s).prodMk hG
  have h := S.measurable_adjoint_uncurry.comp hq
  exact h

theorem measurable_readG (s : Pt K b) (θ : (Pt K b → Z) → Θ) (hθ : Measurable θ) :
    Measurable fun x : Pt K b → Z => S.grad (x s) (S.read (x s) (θ x)) := by
  have hq : Measurable fun x : Pt K b → Z => (x s, θ x) := (measurable_pi_apply s).prodMk hθ
  have h1 := S.measurable_read_uncurry.comp hq
  have hq' : Measurable fun x : Pt K b → Z => (x s, S.read (x s) (θ x)) :=
    (measurable_pi_apply s).prodMk h1
  have h2 := S.meas_grad.comp hq'
  exact h2

theorem measurable_wsum {α : Type*} [MeasurableSpace α] (s : Finset (Pt K b)) (c : ℝ) (w : Pt K b → ℝ)
    (H : Pt K b → α → Θ) (hH : ∀ p, Measurable (H p)) :
    Measurable fun x => c • ∑ p ∈ s, w p • H p x := by
  have h1 : ∀ p, Measurable fun x => w p • H p x := fun p => (hH p).const_smul (w p)
  have h2 : Measurable fun x => ∑ p ∈ s, w p • H p x := Finset.measurable_fun_sum s fun p _ => h1 p
  exact h2.const_smul c

theorem measurable_gsum (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) {θ : (Pt K b → Z) → Θ}
    (hθ : Measurable θ) : Measurable fun x : Pt K b → Z => S.gsum x k B t (θ x) := by
  have h1 : ∀ s : Pt K b, Measurable fun x : Pt K b → Z =>
      (ContinuousLinearMap.adjoint (S.read (x s))) (S.grad (x s) (S.read (x s) (θ x))) := by
    intro s
    have h := S.measurable_term s _ (S.measurable_readG s θ hθ)
    exact h
  have h := measurable_wsum (trainPts k B) ((((K : ℝ) - 1) * b)⁻¹) (S.wt k t) _ h1
  exact h

theorem measurable_run (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    Measurable fun x : Pt K b → Z => S.run x k B t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have key : ∀ θ m : (Pt K b → Z) → Θ, Measurable θ → Measurable m →
        Measurable fun x : Pt K b → Z =>
          ((S.keep t • θ x - S.lr t • (S.mom t • m x + S.gsum x k B t (θ x))
            - S.ext t • S.gsum x k B t (θ x), S.mom t • m x + S.gsum x k B t (θ x)) : Θ × Θ) := by
      intro θ m hθ hm
      have hg := S.measurable_gsum k B t hθ
      have hm' : Measurable fun x : Pt K b → Z => S.mom t • m x + S.gsum x k B t (θ x) :=
        (hm.const_smul (S.mom t)).add hg
      exact (((hθ.const_smul (S.keep t)).sub (hm'.const_smul (S.lr t))).sub
        (hg.const_smul (S.ext t))).prodMk hm'
    exact key (fun x => (S.run x k B t).1) (fun x => (S.run x k B t).2) ih.fst ih.snd

end GDSpec

end

end CVNet
