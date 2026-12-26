import OneFit.DScale
/-! # The average over a random group as a function of the selection probabilities

The average first-order table has a bounded operator norm, it is Lipschitz in the selection probabilities, and it is the derivative
of the average up to the sign. The constant is `2 (1 + 16 A₀²)` in all three statements. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 d2)

namespace OneFit.BlkD

variable {b h : ℕ} {ℓ A₀ : ℝ} {p p' : Fin b → ℝ} {Φ : Finset (Fin b) → Fin b → ℝ}

/-- The probability `1 - t` of not being selected is positive, and its reciprocal is at most `40/39`. -/
theorem one_sub_bounds (W : Wide b h ℓ) {t : ℝ} (ht : t ≤ (h : ℝ) / b) : 0 < 1 - t ∧ (1 / (1 - t)) ^ 2 ≤ (40 / 39) ^ 2 := by
  have h1 := ht.trans (ratio_le W)
  have h2 : (0 : ℝ) < 1 - t := by linarith
  refine ⟨h2, pow_le_pow_left₀ (by positivity) ?_ 2⟩
  rw [div_le_div_iff₀ h2 (by norm_num)]; linarith

/-- The average table is the average of the table at the random group itself, divided by the probability that `r` is not in the
group. -/
theorem meanTab_eq (Φ : Finset (Fin b) → Fin b → ℝ) (p : Fin b → ℝ) (r i : Fin b) (hr : 0 < 1 - p r) :
    meanTab Φ p r i = 1 / (1 - p r) * Ex p (fun G => d1 Φ G r i) := by
  have h1 := EchoFit.Ex_erase p r (fun G => d1 Φ G r i)
  have h2 : Ex p (fun G => if r ∈ G then 0 else d1 Φ G r i) = Ex p (fun G => d1 Φ G r i) := EchoFit.Ex_congr fun G => by
    by_cases hr : r ∈ G
    · simp only [hr, ite_true]; rw [EchoFit.BlkB.d1_mem Φ hr]
    · simp only [hr, ite_false]
  rw [h2] at h1
  rw [← h1, ← mul_assoc, one_div_mul_cancel hr.ne', one_mul]
  rfl

/-- **The average first-order table has a bounded operator norm.** -/
theorem meanTab_op (W : Wide b h ℓ) (T : Tame Φ A₀ ℓ (2 * h)) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ (h : ℝ) / b)
    (c : Fin b → ℝ) : ∑ i, (∑ r, c r * meanTab Φ p r i) ^ 2 ≤ 2 * (1 + 4 * A₀ ^ 2) * ℓ ^ 2 * ∑ r, c r ^ 2 := by
  have h4 : 0 ≤ ∑ r, c r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : ∀ i, ∑ r, c r * meanTab Φ p r i = Ex p (fun G => ∑ r, c r / (1 - p r) * d1 Φ G r i) := fun i => by
    rw [EchoFit.Ex_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [EchoFit.Ex_const_mul, meanTab_eq Φ p r i (one_sub_bounds W (h1 r)).1]; ring
  have h3 : ∑ r, (c r / (1 - p r)) ^ 2 ≤ (40 / 39) ^ 2 * ∑ r, c r ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [div_eq_mul_one_div, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (one_sub_bounds W (h1 r)).2 (sq_nonneg _)
  have h5 : 0 ≤ (1 + 4 * A₀ ^ 2) * ℓ ^ 2 := by positivity
  have h6 : 0 ≤ (1 + 4 * A₀ ^ 2) * ℓ ^ 2 * ∑ r, c r ^ 2 := mul_nonneg h5 h4
  simp only [e]
  calc _ ≤ ∑ i, Ex p (fun G => (∑ r, c r / (1 - p r) * d1 Φ G r i) ^ 2) :=
        Finset.sum_le_sum fun i _ => EchoFit.sq_Ex_le h0 (le_one W h1) _
    _ = Ex p (fun G => ∑ i, (∑ r, c r / (1 - p r) * d1 Φ G r i) ^ 2) := (EchoFit.Ex_sum _ _ _).symm
    _ ≤ (1 + 4 * A₀ ^ 2) * ℓ ^ 2 * ∑ r, (c r / (1 - p r)) ^ 2 := Ex_first W T h0 h1 _
    _ ≤ (1 + 4 * A₀ ^ 2) * ℓ ^ 2 * ((40 / 39) ^ 2 * ∑ r, c r ^ 2) := mul_le_mul_of_nonneg_left h3 h5
    _ = (40 / 39) ^ 2 * ((1 + 4 * A₀ ^ 2) * ℓ ^ 2 * ∑ r, c r ^ 2) := by ring
    _ ≤ 2 * ((1 + 4 * A₀ ^ 2) * ℓ ^ 2 * ∑ r, c r ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) h6
    _ = _ := by ring

/-- **The average first-order table is Lipschitz in the selection probabilities**, with an explicit constant. -/
theorem meanTab_lip (W : Wide b h ℓ) (T : Tame Φ A₀ ℓ (2 * h)) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ (h : ℝ) / b)
    (hp'0 : ∀ i, 0 ≤ p' i) (hp'1 : ∀ i, p' i ≤ (h : ℝ) / b) :
    ∑ i, ∑ r, (meanTab Φ p r i - meanTab Φ p' r i) ^ 2 ≤ 2 * (1 + 16 * A₀ ^ 2) * ℓ ^ 2 * ∑ r, (p r - p' r) ^ 2 := by
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin b → ℝ, ∀ j, δ j = p j - p' j := ⟨_, fun _ => rfl⟩
  have hq : ∀ s j, p' j + s * δ j = (1 - s) * p' j + s * p j := fun s j => by rw [hδ]; ring
  have hq0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, 0 ≤ p' j + s * δ j := fun s hs j => by
    rw [hq]; exact add_nonneg (mul_nonneg (by linarith [hs.2]) (hp'0 j)) (mul_nonneg hs.1 (hp0 j))
  have hq1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, p' j + s * δ j ≤ (h : ℝ) / b := fun s hs j => by
    rw [hq]
    have h1 := mul_le_mul_of_nonneg_left (hp'1 j) (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s)
    have h2 := mul_le_mul_of_nonneg_left (hp1 j) hs.1
    linarith
  have hD : 0 ≤ ∑ r, δ r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key := EchoFit.BlkB.sum_sq_sub_le (κ := Fin b × Fin b)
    (fun k s => Ex (fun j => p' j + s * δ j) (fun H => d1 Φ (H.erase k.2) k.2 k.1))
    (fun k s => -(1 / (1 - (p' k.2 + s * δ k.2)) * Ex (fun j => p' j + s * δ j)
        (fun G => ∑ l ∈ univ.filter (fun l => l ≠ k.2), δ l / (1 - (p' l + s * δ l)) * d2 Φ G k.2 l k.1)))
    (M := 2 * (1 + 16 * A₀ ^ 2) * ℓ ^ 2 * ∑ r, δ r ^ 2)
    (fun k s hs => EchoFit.BlkB.hasDerivAt_avg Φ p' δ s (fun j => (one_sub_bounds W (hq1 s hs j)).1) k.2 k.1) ?_
  · have e1 : (fun j => p' j + 1 * δ j) = p := funext fun j => by rw [hδ]; ring
    have e0 : (fun j => p' j + 0 * δ j) = p' := funext fun j => by ring
    rw [Fintype.sum_prod_type] at key
    simp only [e1, e0] at key
    simp only [hδ] at key
    exact key
  · intro s hs
    rw [Fintype.sum_prod_type]
    have hκ : ∀ j, (1 / (1 - (p' j + s * δ j))) ^ 2 ≤ (40 / 39) ^ 2 := fun j => (one_sub_bounds W (hq1 s hs j)).2
    have hq1' : ∀ j, p' j + s * δ j ≤ 1 := le_one W (hq1 s hs)
    have h1 : ∀ i r : Fin b, (-(1 / (1 - (p' r + s * δ r)) * Ex (fun j => p' j + s * δ j)
        (fun G => ∑ l ∈ univ.filter (fun l => l ≠ r), δ l / (1 - (p' l + s * δ l)) * d2 Φ G r l i))) ^ 2
        ≤ (40 / 39) ^ 2 * Ex (fun j => p' j + s * δ j)
          (fun G => (∑ l ∈ univ.filter (fun l => l ≠ r), δ l / (1 - (p' l + s * δ l)) * d2 Φ G r l i) ^ 2) := by
      intro i r
      rw [neg_sq, mul_pow]
      exact mul_le_mul (hκ r) (EchoFit.sq_Ex_le (hq0 s hs) hq1' _) (sq_nonneg _) (sq_nonneg _)
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => h1 i r).trans ?_
    simp only [← Finset.mul_sum, ← EchoFit.Ex_sum]
    have h2 := EchoFit.BlkB.Ex_second (scale W) T (hq0 s hs) hq1' (sum_le W (hq1 s hs))
      (fun l => δ l / (1 - (p' l + s * δ l)))
    have h3 : ∑ l, (δ l / (1 - (p' l + s * δ l))) ^ 2 ≤ (40 / 39) ^ 2 * ∑ l, δ l ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [div_eq_mul_one_div, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (hκ l) (sq_nonneg _)
    have h4 : 0 ≤ (1 + 16 * A₀ ^ 2) * ℓ ^ 2 := by positivity
    calc _ ≤ (40 / 39) ^ 2 * ((1 + 16 * A₀ ^ 2) * ℓ ^ 2 * ((40 / 39) ^ 2 * ∑ l, δ l ^ 2)) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 h4)) (sq_nonneg _)
      _ = ((40 / 39) ^ 2 * (40 / 39) ^ 2) * ((1 + 16 * A₀ ^ 2) * ℓ ^ 2 * ∑ l, δ l ^ 2) := by ring
      _ ≤ 2 * ((1 + 16 * A₀ ^ 2) * ℓ ^ 2 * ∑ l, δ l ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg h4 hD)
      _ = _ := by ring

/-- **First-order expansion of the average**, summed over the points of the other fold. -/
theorem curve_sq (W : Wide b h ℓ) (T : Tame Φ A₀ ℓ (2 * h)) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ (h : ℝ) / b)
    (hp'0 : ∀ i, 0 ≤ p' i) (hp'1 : ∀ i, p' i ≤ (h : ℝ) / b) :
    ∑ i, (Ex p (fun D => Φ D i) - Ex p' (fun D => Φ D i) + ∑ r, (p r - p' r) * meanTab Φ p r i) ^ 2
      ≤ 2 * (1 + 16 * A₀ ^ 2) * ℓ ^ 2 * (∑ r, (p r - p' r) ^ 2) ^ 2 := by
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin b → ℝ, ∀ j, δ j = p j - p' j := ⟨_, fun _ => rfl⟩
  have hD : 0 ≤ ∑ r, δ r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key := EchoFit.BlkB.sum_sq_sub_le
    (fun i s => Ex (fun j => p' j + s * δ j) (fun D => Φ D i) + s * ∑ r, δ r * meanTab Φ p r i)
    (fun i s => ∑ r, δ r * (meanTab Φ p r i - meanTab Φ (fun j => p' j + s * δ j) r i))
    (M := 2 * (1 + 16 * A₀ ^ 2) * ℓ ^ 2 * (∑ r, δ r ^ 2) ^ 2) ?_ ?_
  · have e1 : (fun j => p' j + 1 * δ j) = p := funext fun j => by rw [hδ]; ring
    have e0 : (fun j => p' j + 0 * δ j) = p' := funext fun j => by ring
    simp only [← hδ]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) key
    simp only [e1, e0]
    ring
  · intro i s _
    have h1 := (EchoFit.BlkB.hasDerivAt_Ex p' δ (fun D => Φ D i) s).add
      ((hasDerivAt_id s).mul_const (∑ r, δ r * meanTab Φ p r i))
    refine h1.congr_deriv ?_
    rw [one_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h2 : Ex (fun j => p' j + s * δ j) (fun D => Φ (insert r D) i - Φ (D.erase r) i)
        = -meanTab Φ (fun j => p' j + s * δ j) r i := by
      rw [meanTab, ← EchoFit.Ex_neg]
      exact EchoFit.Ex_congr fun G => by unfold d1; rw [Finset.insert_erase_eq_insert]; ring
    rw [h2]; ring
  · intro s hs
    have hq : ∀ j, p' j + s * δ j = (1 - s) * p' j + s * p j := fun j => by rw [hδ]; ring
    have hq0 : ∀ j, 0 ≤ p' j + s * δ j := fun j => by
      rw [hq]; exact add_nonneg (mul_nonneg (by linarith [hs.2]) (hp'0 j)) (mul_nonneg hs.1 (hp0 j))
    have hq1 : ∀ j, p' j + s * δ j ≤ (h : ℝ) / b := fun j => by
      rw [hq]
      have h1 := mul_le_mul_of_nonneg_left (hp'1 j) (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s)
      have h2 := mul_le_mul_of_nonneg_left (hp1 j) hs.1
      linarith
    have h1 := meanTab_lip W T hp0 hp1 hq0 hq1
    have h2 : ∑ r, (p r - (p' r + s * δ r)) ^ 2 ≤ ∑ r, δ r ^ 2 := Finset.sum_le_sum fun r _ => by
      have h3 : p r - (p' r + s * δ r) = (1 - s) * δ r := by rw [hδ]; ring
      rw [h3, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1]))
    refine (Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ (∑ r, δ r ^ 2) * (2 * (1 + 16 * A₀ ^ 2) * ℓ ^ 2 * ∑ r, δ r ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hD
      _ = _ := by ring

end OneFit.BlkD

open OneFit.BlkD in
/-- **Averages of a tame set function over a random group**: the average first-order table is bounded, it gives the first-order
expansion in the selection probabilities, and it is Lipschitz in them. The constant depends on the bound of the losses only. -/
theorem OneFit.blockCurve (A₀ : ℝ) : OneFit.BlockCurve A₀ := by
  have hC : 1 ≤ 2 * (1 + 16 * A₀ ^ 2) := by nlinarith [sq_nonneg A₀]
  refine ⟨2 * (1 + 16 * A₀ ^ 2), by linarith, ?_⟩
  intro b h ℓ W Φ T p hp0 hp1
  have hℓ : 0 < ℓ := zero_lt_one.trans_le W.one_le
  refine ⟨fun c => (meanTab_op W T hp0 hp1 c).trans ?_, fun p' hp'0 hp'1 => ⟨fun i => ?_, meanTab_lip W T hp0 hp1 hp'0 hp'1⟩⟩
  · have h4 : 0 ≤ ∑ r, c r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) h4
    nlinarith [sq_nonneg A₀]
  · have hD : 0 ≤ ∑ r, (p r - p' r) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine (Finset.single_le_sum (f := fun i => (Ex p (fun D => Φ D i) - Ex p' (fun D => Φ D i)
      + ∑ r, (p r - p' r) * meanTab Φ p r i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ?_
    refine (curve_sq W T hp0 hp1 hp'0 hp'1).trans ?_
    calc _ = 2 * (1 + 16 * A₀ ^ 2) * (ℓ ^ 2 * (∑ r, (p r - p' r) ^ 2) ^ 2) := by ring
      _ ≤ (2 * (1 + 16 * A₀ ^ 2)) ^ 2 * (ℓ ^ 2 * (∑ r, (p r - p' r) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hC two_ne_zero) (by positivity)
      _ = _ := by ring
