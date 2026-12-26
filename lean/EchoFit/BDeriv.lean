import EchoFit.Facts
/-! # Derivative of the average over a random subset along a segment of selection probabilities -/

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit.BlkB

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of the other coordinates does not look at `j`. -/
theorem wtOff_insert (q : ι → ℝ) (j : ι) (G : Finset ι) : wtOff q j (insert j G) = wtOff q j G := by
  unfold wtOff
  exact Finset.prod_congr rfl fun i hi => by simp [Finset.mem_insert, Finset.ne_of_mem_erase hi]

/-- Averages of the change of `F` when `j` is added, as a signed sum over all subsets. -/
theorem Ex_diff_eq (q : ι → ℝ) (j : ι) (F : Finset ι → ℝ) :
    Ex q (fun G => F (insert j G) - F (G.erase j))
      = ∑ G : Finset ι, wtOff q j G * (if j ∈ G then 1 else -1) * F G := by
  have h : (univ : Finset (Finset ι)) = (insert j (univ.erase j)).powerset := by
    rw [Finset.insert_erase (Finset.mem_univ j), Finset.powerset_univ]
  rw [Ex_eq_off q j]
  conv_rhs => rw [h, Finset.sum_powerset_insert (Finset.notMem_erase j univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun G hG => ?_
  have hj : j ∉ G := fun hj => Finset.notMem_erase j univ (Finset.mem_powerset.mp hG hj)
  rw [wtOff_insert, Finset.insert_idem, Finset.erase_insert hj, Finset.erase_eq_of_notMem hj]
  simp only [hj, Finset.mem_insert_self, ite_true, ite_false]
  ring

theorem hasDerivAt_wt (p δ : ι → ℝ) (G : Finset ι) (s : ℝ) :
    HasDerivAt (fun s => wt (fun j => p j + s * δ j) G)
      (∑ j, δ j * (wtOff (fun j => p j + s * δ j) j G * (if j ∈ G then 1 else -1))) s := by
  have h1 : ∀ j ∈ (univ : Finset ι), HasDerivAt
      (fun s : ℝ => if j ∈ G then p j + s * δ j else 1 - (p j + s * δ j)) (if j ∈ G then δ j else -δ j) s := by
    intro j _
    have h2 : HasDerivAt (fun s : ℝ => p j + s * δ j) (δ j) s := by
      simpa using ((hasDerivAt_id s).mul_const (δ j)).const_add (p j)
    by_cases hj : j ∈ G
    · simpa only [hj, ite_true] using h2
    · simpa only [hj, ite_false] using h2.const_sub 1
  have h3 := HasDerivAt.fun_finsetProd h1
  unfold wt
  refine h3.congr_deriv ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold wtOff
  by_cases hj : j ∈ G <;> simp [hj, mul_comm]

/-- **Derivative along a segment.** `Ex` is affine in every selection probability. -/
theorem hasDerivAt_Ex {b : ℕ} (p δ : Fin b → ℝ) (F : Finset (Fin b) → ℝ) (s : ℝ) :
    HasDerivAt (fun s => Ex (fun j => p j + s * δ j) F)
      (∑ j, δ j * Ex (fun j => p j + s * δ j) (fun G => F (insert j G) - F (G.erase j))) s := by
  have h1 : HasDerivAt (fun s => ∑ G : Finset (Fin b), wt (fun j => p j + s * δ j) G * F G)
      (∑ G : Finset (Fin b), (∑ j, δ j * (wtOff (fun j => p j + s * δ j) j G * (if j ∈ G then 1 else -1))) * F G) s :=
    HasDerivAt.fun_sum fun G _ => (hasDerivAt_wt p δ G s).mul_const (F G)
  unfold Ex at *
  refine h1.congr_deriv ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := Ex_diff_eq (fun j => p j + s * δ j) j F
  unfold Ex at h2
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun G _ => by ring

end EchoFit.BlkB
