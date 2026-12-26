import PolyPrice.TrainKap
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
/-! # Gate functions and a clock coordinate -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet

/-- Smooth bump, equal to 1 for `|x| ≤ 1/8` and to 0 for `|x| ≥ 1/3`. -/
noncomputable def bmp : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 3, by norm_num, by norm_num⟩

/-- The gate of step `t`. -/
noncomputable def gate (t : ℕ) (c : ℝ) : ℝ := bmp (c - t)

lemma gate_nonneg (t : ℕ) (c : ℝ) : 0 ≤ gate t c := bmp.nonneg
lemma gate_le_one (t : ℕ) (c : ℝ) : gate t c ≤ 1 := bmp.le_one

lemma gate_near (t s : ℕ) : ∀ᶠ c : ℝ in 𝓝 (s : ℝ), gate t c = if s = t then 1 else 0 := by
  have h : ∀ᶠ c : ℝ in 𝓝 (s : ℝ), |c - s| < 1 / 8 := by
    have : ContinuousAt (fun c : ℝ => |c - s|) s := by fun_prop
    exact this.eventually (gt_mem_nhds (by simp))
  refine h.mono fun c hc => ?_
  unfold gate
  split_ifs with hs
  · subst hs
    refine bmp.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact hc.le
  · refine bmp.zero_of_le_dist ?_
    rw [dist_zero_right, Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ |(s : ℝ) - t| := by
      have : (1 : ℤ) ≤ |(s : ℤ) - t| := Int.one_le_abs (by omega)
      exact_mod_cast this
    have h2 : |(s : ℝ) - t| ≤ |c - s| + |c - t| := by
      have := abs_sub_abs_le_abs_sub ((s : ℝ) - t) (s - c)
      have e : (s : ℝ) - t - (s - c) = c - t := by ring
      rw [e, abs_sub_comm (s : ℝ) c] at this
      linarith
    show (1 / 3 : ℝ) ≤ _
    linarith

lemma gate_nat (t s : ℕ) : gate t (s : ℝ) = if s = t then 1 else 0 := (gate_near t s).self_of_nhds

lemma temperate_bmp : (fun x : ℝ => bmp x).HasTemperateGrowth :=
  (bmp.hasCompactSupport.toSchwartzMap bmp.contDiff).hasTemperateGrowth

lemma temperate_gate (t : ℕ) : (gate t).HasTemperateGrowth := by
  have h : (fun c : ℝ => c - (t : ℝ)).HasTemperateGrowth :=
    Function.HasTemperateGrowth.fun_sub Function.HasTemperateGrowth.id' (Function.HasTemperateGrowth.const _)
  exact temperate_bmp.comp h

lemma gate_deriv_bdd (t : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i (gate t) x‖ ≤ C := by
  have hc : HasCompactSupport (gate t) := by
    have h := bmp.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (t : ℝ))
    exact h
  have hs : ContDiff ℝ 3 (gate t) := (temperate_gate t).1.of_le three_le
  have h : ∀ i : ℕ, i ≤ 3 → ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i (gate t) x‖ ≤ C := fun i hi =>
    (hc.iteratedFDeriv i).exists_bound_of_continuous (hs.continuous_iteratedFDeriv (by exact_mod_cast hi))
  choose C hC using h
  refine ⟨∑ i : Fin 4, |C i (by omega)|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i hi x => ?_⟩
  refine ((hC i hi x).trans (le_abs_self _)).trans ?_
  exact Finset.single_le_sum (f := fun j : Fin 4 => |C j (by omega)|) (fun j _ => abs_nonneg _) (Finset.mem_univ (⟨i, by omega⟩ : Fin 4))

/-- Open during the first `n` steps, closed afterwards. -/
noncomputable def open' (n : ℕ) (c : ℝ) : ℝ := ∑ t ∈ range n, gate t c

lemma open_near (n s : ℕ) : ∀ᶠ c : ℝ in 𝓝 (s : ℝ), open' n c = if s < n then 1 else 0 := by
  have h : ∀ᶠ c : ℝ in 𝓝 (s : ℝ), ∀ t ∈ range n, gate t c = if s = t then 1 else 0 :=
    (Filter.eventually_all_finset _).2 fun t _ => gate_near t s
  refine h.mono fun c hc => ?_
  unfold open'
  rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq]
  simp only [Finset.mem_range]

lemma temperate_open (n : ℕ) : (open' n).HasTemperateGrowth := by
  unfold open'
  exact Function.HasTemperateGrowth.sum fun t _ => temperate_gate t

section
variable {ι : Type*} [Fintype ι]

/-- Adds one coordinate. -/
abbrev Xl (ι : Type*) := EuclideanSpace ℝ (ι ⊕ Unit)

/-- Drops the clock. -/
noncomputable def drp : Xl ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => WithLp.toLp 2 fun i => e.ofLp (.inl i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The clock coordinate. -/
noncomputable def clk : Xl ι →L[ℝ] ℝ := EuclideanSpace.proj (.inr ())

/-- Appends the clock. -/
noncomputable def app (e : EuclideanSpace ℝ ι) (c : ℝ) : Xl ι := WithLp.toLp 2 (Sum.elim e.ofLp fun _ => c)

@[simp] lemma drp_app (e : EuclideanSpace ℝ ι) (c : ℝ) : drp (app e c) = e := rfl
omit [Fintype ι] in
@[simp] lemma clk_app (e : EuclideanSpace ℝ ι) (c : ℝ) : clk (app e c) = c := rfl

lemma drp_ofLp (x : Xl ι) (i : ι) : (drp x).ofLp i = x.ofLp (.inl i) := rfl
omit [Fintype ι] in
lemma clk_ofLp (x : Xl ι) : clk x = x.ofLp (.inr ()) := rfl

lemma ext_xl {x y : Xl ι} (h1 : drp x = drp y) (h2 : clk x = clk y) : x = y := by
  refine PiLp.ext fun i => ?_
  rcases i with i | u
  · exact congrArg (fun e : EuclideanSpace ℝ ι => e.ofLp i) h1
  · exact h2

lemma inner_xl (x y : Xl ι) : (inner ℝ x y : ℝ) = inner ℝ (drp x) (drp y) + clk x * clk y := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, PiLp.inner_apply]
  simp only [drp_ofLp, clk_ofLp, Finset.univ_unique, Finset.sum_singleton]
  simp [mul_comm]

lemma normsq_xl (x : Xl ι) : ‖x‖ ^ 2 = ‖drp x‖ ^ 2 + clk x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_xl, real_inner_self_eq_norm_sq, _root_.sq (clk x)]

lemma norm_drp_le (x : Xl ι) : ‖drp x‖ ≤ ‖x‖ := by
  have h := normsq_xl x
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg (clk x)]) (norm_nonneg _)

end
end PolyPrice.Train
