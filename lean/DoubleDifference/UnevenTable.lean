import DoubleDifference.Uneven
/-! # Readings for a plan that need not be balanced

For two rounds the differences of the two losses of each row are laid out in the table of the two folds. The sample variances within the cells and the
interactions of the cell means, with weights, read the covariance of the two rounds. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (svar svar_shift svar_mean)

namespace DoubleDifference

section Table
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K R b n : ℕ} {f : Fin R → Fin n → Fin K} {J : Fin R → Fin n → Ω → ℝ} {X : ℝ} {Y γ : ℕ → ℝ}
  {r s : Fin R}

/-- The mean products of the differences of two rounds. -/
lemma PlanProducts.diff (h : PlanProducts μ f J X Y γ) (hrs : r ≠ s) (i j : Fin n) :
    ∫ ω, (J r i ω - J s i ω) * (J r j ω - J s j ω) ∂μ
      = (if i = j then 2 * (X - Y (cell f r s (f r i) (f s i)).card) else 0) + γ 0 * (apart f i j r + apart f i j s)
        - apart f i j r * apart f i j s * (γ (cell f r s (f r i) (f s j)).card + γ (cell f r s (f r j) (f s i)).card) := by
  have i1 := fun r s => Ladder.int_mul (h.memLp r i) (h.memLp s j)
  have e : ∀ ω, (J r i ω - J s i ω) * (J r j ω - J s j ω)
      = J r i ω * J r j ω - J r i ω * J s j ω - J s i ω * J r j ω + J s i ω * J s j ω := fun ω => by ring
  simp only [e]
  rw [Ladder.integral_comb4 (i1 r r) (i1 r s) (i1 s r) (i1 s s)]
  by_cases hij : i = j
  · subst hij
    have a0 : ∀ r, apart f i i r = 0 := fun r => by unfold apart; rw [ite_eq_left rfl]
    rw [h.own, h.own, h.row r s i hrs, h.row s r i hrs.symm, cell_symm f s r, ite_eq_left rfl, a0, a0]; ring
  · rw [h.same r i j hij, h.same s i j hij, h.cross r s i j hrs hij, h.cross s r i j hrs.symm hij, cell_symm f s r, ite_eq_right hij]; ring

/-- The mean of the differences of two rounds over a cell. -/
noncomputable def cm (f : Fin R → Fin n → Fin K) (J : Fin R → Fin n → Ω → ℝ) (r s : Fin R) (k l : Fin K) (ω : Ω) : ℝ :=
  (∑ i ∈ cell f r s k l, (J r i ω - J s i ω)) / (cell f r s k l).card

lemma PlanProducts.cm_memLp (h : PlanProducts μ f J X Y γ) (k l : Fin K) : MemLp (cm f J r s k l) 2 μ := by
  have := (memLp_finsetSum (cell f r s k l) fun i _ => (h.memLp r i).sub (h.memLp s i)).mul_const (((cell f r s k l).card : ℝ)⁻¹)
  refine this.congr_norm ?_ ?_
  · exact (this.aestronglyMeasurable.congr (ae_of_all _ fun ω => by simp only [cm, div_eq_mul_inv]; rfl))
  · exact ae_of_all _ fun ω => by simp only [cm, div_eq_mul_inv]; rfl

/-- The mean products of the cell means. -/
lemma PlanProducts.cm_prod (h : PlanProducts μ f J X Y γ) (hrs : r ≠ s) (hc : ∀ k l, (cell f r s k l).card ≠ 0) (k l k' l' : Fin K) :
    ∫ ω, cm f J r s k l ω * cm f J r s k' l' ω ∂μ
      = (if k = k' ∧ l = l' then 2 * (X - Y (cell f r s k l).card) / (cell f r s k l).card else 0) + γ 0 * (off k k' + off l l')
        - off k k' * off l l' * (γ (cell f r s k l').card + γ (cell f r s k' l).card) := by
  have d2 : ∀ i, MemLp (fun ω => J r i ω - J s i ω) 2 μ := fun i => (h.memLp r i).sub (h.memLp s i)
  have a0 : ((cell f r s k l).card : ℝ) ≠ 0 := by exact_mod_cast hc k l
  have a1 : ((cell f r s k' l').card : ℝ) ≠ 0 := by exact_mod_cast hc k' l'
  obtain ⟨V, hV⟩ : ∃ V, V = 2 * (X - Y (cell f r s k l).card) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = γ 0 * (off k k' + off l l') - off k k' * off l l' * (γ (cell f r s k l').card + γ (cell f r s k' l).card) := ⟨_, rfl⟩
  have e : ∀ i ∈ cell f r s k l, ∀ j ∈ cell f r s k' l', ∫ ω, (J r i ω - J s i ω) * (J r j ω - J s j ω) ∂μ = (if i = j then V else 0) + B :=
    fun i hi j hj => by
      obtain ⟨i1, i2⟩ := mem_cell.1 hi
      obtain ⟨j1, j2⟩ := mem_cell.1 hj
      rw [h.diff hrs, hV, hB]
      simp only [apart, off, i1, i2, j1, j2]
      ring
  have s0 : ∑ i ∈ cell f r s k l, (if i ∈ cell f r s k' l' then V else 0) = if k = k' ∧ l = l' then ((cell f r s k l).card : ℝ) * V else 0 := by
    by_cases hx : k = k' ∧ l = l'
    · obtain ⟨rfl, rfl⟩ := hx
      rw [ite_eq_left ⟨rfl, rfl⟩, Finset.sum_congr rfl fun i hi => ite_eq_left hi, Finset.sum_const, nsmul_eq_mul]
    · rw [ite_eq_right hx]
      exact Finset.sum_eq_zero fun i hi => ite_eq_right fun hi' =>
        hx ⟨(mem_cell.1 hi).1.symm.trans (mem_cell.1 hi').1, (mem_cell.1 hi).2.symm.trans (mem_cell.1 hi').2⟩
  have e2 : ∫ ω, cm f J r s k l ω * cm f J r s k' l' ω ∂μ
      = (∑ i ∈ cell f r s k l, ∑ j ∈ cell f r s k' l', ((if i = j then V else 0) + B)) / ((cell f r s k l).card * (cell f r s k' l').card) := by
    unfold cm
    simp only [div_mul_div_comm]
    rw [integral_div, Ladder.integral_sum_mul_sum _ _ (fun i _ => d2 i) fun j _ => d2 j]
    congr 1
    exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => e i hi j hj
  rw [e2, add_sub_assoc, ← hB, ← hV]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul, s0]
  by_cases hx : k = k' ∧ l = l'
  · obtain ⟨rfl, rfl⟩ := hx
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]; field_simp
  · rw [ite_eq_right hx, ite_eq_right hx]; field_simp; ring

/-- The mean square of an interaction. -/
lemma PlanProducts.inter (h : PlanProducts μ f J X Y γ) (hrs : r ≠ s) (hc : ∀ k l, (cell f r s k l).card ≠ 0) (hK : (K : ℝ) ≠ 0) (k₀ l₀ : Fin K) :
    Integrable (fun ω => (∑ k, ∑ l, pr k₀ k * pr l₀ l * cm f J r s k l ω) ^ 2) μ ∧
    ∫ ω, (∑ k, ∑ l, pr k₀ k * pr l₀ l * cm f J r s k l ω) ^ 2 ∂μ
      = ∑ k, ∑ l, pr k₀ k ^ 2 * pr l₀ l ^ 2 * (2 * (X - Y (cell f r s k l).card) / (cell f r s k l).card - 2 * γ (cell f r s k l).card) := by
  have m0 : ∀ k l, MemLp (fun ω => pr k₀ k * pr l₀ l * cm f J r s k l ω) 2 μ := fun k l => (h.cm_memLp k l).const_mul _
  have m1 : ∀ k ∈ (univ : Finset (Fin K)), MemLp (fun ω => ∑ l, pr k₀ k * pr l₀ l * cm f J r s k l ω) 2 μ := fun k _ =>
    memLp_finsetSum _ fun l _ => m0 k l
  refine ⟨(memLp_finsetSum _ m1).integrable_sq, ?_⟩
  simp only [sq (∑ k, ∑ l, pr k₀ k * pr l₀ l * cm f J r s k l _)]
  rw [Ladder.integral_sum_mul_sum univ univ m1 m1]
  have e : ∀ k k', ∫ ω, (∑ l, pr k₀ k * pr l₀ l * cm f J r s k l ω) * (∑ l', pr k₀ k' * pr l₀ l' * cm f J r s k' l' ω) ∂μ
      = ∑ l, ∑ l', pr k₀ k * pr l₀ l * (pr k₀ k' * pr l₀ l' * ∫ ω, cm f J r s k l ω * cm f J r s k' l' ω ∂μ) := fun k k' => by
    rw [Ladder.integral_sum_mul_sum univ univ (fun l _ => m0 k l) fun l' _ => m0 k' l']
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  simp only [e, h.cm_prod hrs hc]
  rw [← outer_sum (pr_sum hK k₀) (pr_sum hK l₀) (fun k l => 2 * (X - Y (cell f r s k l).card) / (cell f r s k l).card)
    (fun k l => γ (cell f r s k l).card) (γ 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k' _ => (Finset.mul_sum _ _ _).symm

variable {e : Fin R → Fin n → Ω → ℝ} {ρ : Fin R → Fin K → Ω → ℝ}

/-- The sample variance within a cell. -/
lemma PlanProducts.within (h : PlanProducts μ f J X Y γ) (he : ∀ r i ω, e r i ω = J r i ω + ρ r (f r i) ω) (hrs : r ≠ s) {k l : Fin K}
    (hc : 2 ≤ (cell f r s k l).card) : Integrable (fun ω => svar (cell f r s k l) fun p => e r p ω - e s p ω) μ ∧
    ∫ ω, svar (cell f r s k l) (fun p => e r p ω - e s p ω) ∂μ = 2 * (X - Y (cell f r s k l).card) := by
  have a0 : ∀ p r, apart f p p r = 0 := fun p r => by unfold apart; rw [ite_eq_left rfl]
  have q := svar_mean (μ := μ) (B := cell f r s k l) hc (D := fun p ω => J r p ω - J s p ω) (fun p _ => (h.memLp r p).sub (h.memLp s p))
    (V := 2 * (X - Y (cell f r s k l).card)) (fun p hp => by
      simp only [sq]; rw [h.diff hrs, ite_eq_left rfl, a0, a0, (mem_cell.1 hp).1, (mem_cell.1 hp).2]; ring) fun p hp p' hp' hpp => by
      have a1 : apart f p p' r = 0 := ite_eq_left ((mem_cell.1 hp).1.trans (mem_cell.1 hp').1.symm)
      have a2 : apart f p p' s = 0 := ite_eq_left ((mem_cell.1 hp).2.trans (mem_cell.1 hp').2.symm)
      rw [h.diff hrs, ite_eq_right hpp, a1, a2]; ring
  have e1 : ∀ ω, svar (cell f r s k l) (fun p => e r p ω - e s p ω) = svar (cell f r s k l) fun p => J r p ω - J s p ω := fun ω =>
    svar_shift (one_le_two.trans hc) (ρ r k ω - ρ s l ω) fun p hp => by rw [he, he, (mem_cell.1 hp).1, (mem_cell.1 hp).2]; ring
  simp only [e1]
  exact q

/-- A weighted sum of the sample variances within the cells. -/
lemma PlanProducts.within_sum (h : PlanProducts μ f J X Y γ) (he : ∀ r i ω, e r i ω = J r i ω + ρ r (f r i) ω) (hrs : r ≠ s)
    (hc : ∀ k l, 2 ≤ (cell f r s k l).card) (t : Fin K → Fin K → ℝ) :
    Integrable (fun ω => ∑ k, ∑ l, t k l * svar (cell f r s k l) fun p => e r p ω - e s p ω) μ ∧
    ∫ ω, ∑ k, ∑ l, t k l * svar (cell f r s k l) (fun p => e r p ω - e s p ω) ∂μ = ∑ k, ∑ l, t k l * (2 * (X - Y (cell f r s k l).card)) := by
  have i0 : ∀ k ∈ (univ : Finset (Fin K)), Integrable (fun ω => ∑ l, t k l * svar (cell f r s k l) fun p => e r p ω - e s p ω) μ :=
    fun k _ => integrable_finsetSum _ fun l _ => (h.within he hrs (hc k l)).1.const_mul _
  refine ⟨integrable_finsetSum _ i0, ?_⟩
  rw [integral_finsetSum _ i0]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (h.within he hrs (hc k l)).1.const_mul _]
  exact Finset.sum_congr rfl fun l _ => by rw [integral_const_mul, (h.within he hrs (hc k l)).2]

/-- **The reading for two rounds.** The interactions are taken from the cell means of the losses; the risks cancel. The weights `w` are free. -/
theorem PlanProducts.reading (h : PlanProducts μ f J X Y γ) (he : ∀ r i ω, e r i ω = J r i ω + ρ r (f r i) ω) (hrs : r ≠ s)
    (hc : ∀ k l, 2 ≤ (cell f r s k l).card) (hK : 3 ≤ K) (w : Fin K → Fin K → ℝ) :
    Integrable (fun ω => ∑ k, ∑ l, (w k l / (cell f r s k l).card * svar (cell f r s k l) (fun p => e r p ω - e s p ω)
      - undo w k l * (∑ k', ∑ l', pr k k' * pr l l' * cm f e r s k' l' ω) ^ 2)) μ ∧
    ∫ ω, ∑ k, ∑ l, (w k l / (cell f r s k l).card * svar (cell f r s k l) (fun p => e r p ω - e s p ω)
      - undo w k l * (∑ k', ∑ l', pr k k' * pr l l' * cm f e r s k' l' ω) ^ 2) ∂μ = 2 * ∑ k, ∑ l, w k l * γ (cell f r s k l).card := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have c0 : ∀ k l, (cell f r s k l).card ≠ 0 := fun k l => by have := hc k l; omega
  have c1 : ∀ k l, ((cell f r s k l).card : ℝ) ≠ 0 := fun k l => by exact_mod_cast c0 k l
  have sh : ∀ ω k l, cm f e r s k l ω = cm f J r s k l ω + (ρ r k ω - ρ s l ω) := fun ω k l => by
    have : ∑ i ∈ cell f r s k l, (e r i ω - e s i ω) = ∑ i ∈ cell f r s k l, (J r i ω - J s i ω) + (cell f r s k l).card * (ρ r k ω - ρ s l ω) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => by rw [he, he, (mem_cell.1 hi).1, (mem_cell.1 hi).2]; ring
    have h1 := c1 k l
    unfold cm; rw [this]; field_simp
  have e1 : ∀ ω k l, ∑ k', ∑ l', pr k k' * pr l l' * cm f e r s k' l' ω = ∑ k', ∑ l', pr k k' * pr l l' * cm f J r s k' l' ω := fun ω k l =>
    centred_shift hK0 (fun k => ρ r k ω) (fun l => ρ s l ω) (sh ω) k l
  simp only [e1, Finset.sum_sub_distrib]
  obtain ⟨w1, w2⟩ := h.within_sum he hrs hc fun k l => w k l / (cell f r s k l).card
  have i0 : ∀ k ∈ (univ : Finset (Fin K)), Integrable (fun ω => ∑ l, undo w k l * (∑ k', ∑ l', pr k k' * pr l l' * cm f J r s k' l' ω) ^ 2) μ :=
    fun k _ => integrable_finsetSum _ fun l _ => (h.inter hrs c0 hK0 k l).1.const_mul _
  refine ⟨w1.sub (integrable_finsetSum _ i0), ?_⟩
  rw [integral_sub w1 (integrable_finsetSum _ i0), w2, integral_finsetSum _ i0]
  have v : ∀ k, ∫ ω, ∑ l, undo w k l * (∑ k', ∑ l', pr k k' * pr l l' * cm f J r s k' l' ω) ^ 2 ∂μ
      = ∑ l, undo w k l * ∑ k', ∑ l', pr k k' ^ 2 * pr l l' ^ 2
        * (2 * (X - Y (cell f r s k' l').card) / (cell f r s k' l').card - 2 * γ (cell f r s k' l').card) := fun k => by
    rw [integral_finsetSum _ fun l _ => (h.inter hrs c0 hK0 k l).1.const_mul _]
    exact Finset.sum_congr rfl fun l _ => by rw [integral_const_mul, (h.inter hrs c0 hK0 k l).2]
  have sw : ∀ m : Fin K → Fin K → ℝ, ∑ k, ∑ l, undo w k l * ∑ k', ∑ l', pr k k' ^ 2 * pr l l' ^ 2 * m k' l'
      = ∑ k', ∑ l', w k' l' * m k' l' := fun m => by
    have e2 : ∀ k l, undo w k l * ∑ k', ∑ l', pr k k' ^ 2 * pr l l' ^ 2 * m k' l'
        = ∑ k', ∑ l', undo w k l * (pr k k' ^ 2 * pr l l' ^ 2) * m k' l' := fun k l => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l' _ => by ring
    simp only [e2]
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    simp only [← Finset.sum_mul]
    rw [undo_sum hK]
  rw [Finset.sum_congr rfl fun k _ => v k, sw, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 := c1 k l
  field_simp
  ring

end Table

end DoubleDifference
