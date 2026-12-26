import BlindFit.CVar
/-! # Block C, part 5: the mean square error of one average for the random table -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable

namespace BlindFit.BlkC
variable {N K b : ℕ}

/-- The sample points among all points. -/
abbrev smp (y : Ix K b → Fin N) (p : CVNet.Pt K b) : Fin N := y (.inl p)

/-- The mean of one term when all points are different. -/
theorem mean_term {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hK : 1 ≤ K) (hb : 1 ≤ b) {k l : Fin K} {u w : Ix K b}
    (hu : ∀ p : CVNet.Pt K b, p.1 ≠ k → u ≠ .inl p) (hw : ∀ p : CVNet.Pt K b, p.1 ≠ l → w ≠ .inl p) {c : ℝ}
    {y : Ix K b → Fin N} (hy : Function.Injective y) (hc : ip (row ρ (smp y) k (y u)) (row ρ (smp y) l (y w)) = c) :
    ∫ γ, Real.sin (lin (row ρ (smp y) k (y u)) γ) * Real.sin (lin (row ρ (smp y) l (y w)) γ)
      ∂gaussCoord (Fin N) (Fin N ⊕ Fin N) = Real.exp (-share K) * Real.sinh c := by
  have hs : Function.Injective (smp y) := hy.comp Sum.inl_injective
  rw [integral_sin_mul_sin _ _ (ip_row_self h0 h1 hK hb hs fun p hp e => hu p hp (hy e))
    (ip_row_self h0 h1 hK hb hs fun p hp e => hw p hp (hy e)), hc]

/-- The centred terms of two copies of the points are uncorrelated when all points are different. -/
theorem pair_term {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hK : 1 ≤ K) (hb : 1 ≤ b) {k l : Fin K} {u w : Ix K b}
    (hu : ∀ p : CVNet.Pt K b, p.1 ≠ k → u ≠ .inl p) (hw : ∀ p : CVNet.Pt K b, p.1 ≠ l → w ≠ .inl p) {c : ℝ}
    {y y' : Ix K b → Fin N} (hy : Function.Injective (Sum.elim y y'))
    (hc : ip (row ρ (smp y) k (y u)) (row ρ (smp y) l (y w)) = c) :
    ∫ γ, (val (tab ρ γ) (smp y) k (y u) * val (tab ρ γ) (smp y) l (y w) - Real.exp (-share K) * Real.sinh c)
      * (val (tab ρ γ) (smp y') k (y' u) * val (tab ρ γ) (smp y') l (y' w) - Real.exp (-share K) * Real.sinh c)
      ∂gaussCoord (Fin N) (Fin N ⊕ Fin N) = 0 := by
  have hy1 : Function.Injective y := fun i j e => Sum.inl_injective (hy (a₁ := .inl i) (a₂ := .inl j) e)
  have hne : ∀ i j, y i ≠ y' j := fun i j e => Sum.inl_ne_inr (hy (a₁ := .inl i) (a₂ := .inr j) e)
  have hz : ∀ (k' l' : Fin K) (i j : Ix K b), ip (row ρ (smp y) k' (y i)) (row ρ (smp y') l' (y' j)) = 0 :=
    fun k' l' i j => ip_row_zero h0 h1 (hne i j) fun p q _ _ e => hne _ _ e.1
  simp only [val_tab]
  exact integral_pair_eq_zero _ _ _ _ _ (hz _ _ _ _) (hz _ _ _ _) (hz _ _ _ _) (hz _ _ _ _)
    (mean_term h0 h1 hK hb hu hw hy1 hc)

theorem measurable_term_tab (ρ : ℝ) (k l : Fin K) (u w : Ix K b) :
    Measurable fun q : (Fin N → (Fin N ⊕ Fin N) → ℝ) × (Ix K b → Fin N) =>
      val (tab ρ q.1) (smp q.2) k (q.2 u) * val (tab ρ q.1) (smp q.2) l (q.2 w) :=
  measurable_from_prod_countable_left fun _ =>
    ((measurable_val _ _ _).comp (measurable_tab ρ)).mul ((measurable_val _ _ _).comp (measurable_tab ρ))

/-- The mean square error over the table law in terms of the standard normal numbers. -/
theorem integral_avg_tab [NeZero N] (ρ t : ℝ) (k l : Fin K) (u w : Ix K b) :
    ∫ G, (avg b G k l u w - t) ^ 2 ∂tabLaw N ρ
      = ∫ γ, (avg b (tab ρ γ) k l u w - t) ^ 2 ∂gaussCoord (Fin N) (Fin N ⊕ Fin N) := by
  have hm : Measurable fun G : Tab N => (avg b G k l u w - t) ^ 2 := ((bm_avg k l u w).1.sub_const t).pow_const 2
  rw [tabLaw, integral_map (measurable_tab ρ).aemeasurable hm.aestronglyMeasurable]

/-- The set of pairs of copies of the points in which two points coincide. -/
def meet (N K b : ℕ) : Set ((Ix K b → Fin N) × (Ix K b → Fin N)) := {q | ¬ Function.Injective (Sum.elim q.1 q.2)}

theorem measurableSet_meet : MeasurableSet (meet N K b) := (Set.toFinite _).measurableSet

theorem injective_of_notMem_meet {q : (Ix K b → Fin N) × (Ix K b → Fin N)} (hq : q ∉ meet N K b) :
    Function.Injective (Sum.elim q.1 q.2) := not_not.1 hq

theorem avg_tab (ρ : ℝ) (γ : Fin N → (Fin N ⊕ Fin N) → ℝ) (k l : Fin K) (u w : Ix K b) :
    avg b (tab ρ γ) k l u w
      = ∫ y, val (tab ρ γ) (smp y) k (y u) * val (tab ρ γ) (smp y) l (y w) ∂ptsLaw N K b := rfl

/-- **The mean square error of one average.** The points `u` and `w` are outside the training sets of the folds `k` and `l`,
and `c` is the covariance of the two scores when all points are different. -/
theorem avg_sq_le [NeZero N] {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hK : 1 ≤ K) (hb : 1 ≤ b) {k l : Fin K} {u w : Ix K b}
    (hu : ∀ p : CVNet.Pt K b, p.1 ≠ k → u ≠ .inl p) (hw : ∀ p : CVNet.Pt K b, p.1 ≠ l → w ≠ .inl p) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ share K) (hc : ∀ y : Ix K b → Fin N, Function.Injective y →
      ip (row ρ (smp y) k (y u)) (row ρ (smp y) l (y w)) = c) :
    ∫ G, (avg b G k l u w - Real.exp (-share K) * Real.sinh c) ^ 2 ∂tabLaw N ρ
      ≤ 4 * ((2 * ((K : ℝ) * b + 2)) ^ 2 / N) := by
  rw [integral_avg_tab]
  simp only [avg_tab]
  generalize ht : Real.exp (-share K) * Real.sinh c = t
  have ht1 : |t| ≤ 1 := ht ▸ abs_mean_le hc0 hc1
  have hz : ∀ q : (Ix K b → Fin N) × (Ix K b → Fin N), q ∉ meet N K b →
      ∫ γ, (val (tab ρ γ) (smp q.1) k (q.1 u) * val (tab ρ γ) (smp q.1) l (q.1 w) - t)
        * (val (tab ρ γ) (smp q.2) k (q.2 u) * val (tab ρ γ) (smp q.2) l (q.2 w) - t)
        ∂gaussCoord (Fin N) (Fin N ⊕ Fin N) = 0 := by
    intro q hq
    have hi := injective_of_notMem_meet hq
    rw [← ht]
    exact pair_term h0 h1 hK hb hu hw hi (hc q.1 fun i j e => Sum.inl_injective (hi (a₁ := .inl i) (a₂ := .inl j) e))
  have hp : ((ptsLaw N K b).prod (ptsLaw N K b)).real (meet N K b) ≤ (2 * ((K : ℝ) * b + 2)) ^ 2 / N := prob_pair
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by norm_num))
  exact sq_avg_le (gaussCoord (Fin N) (Fin N ⊕ Fin N)) (ptsLaw N K b) (measurable_term_tab ρ k l u w)
    (fun γ y => abs_sin_mul_sin_le _ _) ht1 measurableSet_meet hz

#print axioms avg_sq_le

end BlindFit.BlkC
