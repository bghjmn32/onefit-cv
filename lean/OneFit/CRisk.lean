import OneFit.Base
/-! # The loss at a new point as a function of the removed group

On the good event the tables of the held-out losses are bounded. Averaging over a new point in place of the points of the fold
gives the same bounds for the mean square at a new point, up to the conditional probability of the bad event given the points
outside the fold. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 d2 cross unif pick emb DeletionTablesUpTo)

namespace OneFit.BlkC

universe u

variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVNet.CVArray Z K b)

/-- Loss at the point `ζ` of the model of fold `q` that has been trained without the points `B` of fold `k`. -/
def fresh (x : CVNet.Pt K b → Z) (q k : Fin K) (B : Finset (Fin b)) (ζ : Z) : ℝ := A.φ x q (B.map (emb k)) ζ

/-- Drawing the points of fold `q` again does not change the model of fold `q`. -/
theorem fresh_refill (x y : CVNet.Pt K b → Z) (q k : Fin K) : fresh A (CVNet.refill q x y) q k = fresh A x q k := by
  funext B ζ
  unfold fresh
  rw [A.phi_refill]

section Bounds
variable {A} {A₀ : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀)
include hM

/-- The loss at a new point is bounded and measurable in the data and the point. -/
theorem bm_fresh (q k : Fin K) (B : Finset (Fin b)) :
    CVNet.BM fun y : (CVNet.Pt K b → Z) × Z => fresh A y.1 q k B y.2 := ⟨A.meas q _, A₀, fun _ => hM _ _ _ _⟩

/-- So are its first-order differences. -/
theorem bm_d1_fresh (q k : Fin K) (B : Finset (Fin b)) (r : Fin b) :
    CVNet.BM fun y : (CVNet.Pt K b → Z) × Z => d1 (fresh A y.1 q k) B r y.2 :=
  (bm_fresh hM q k B).sub (bm_fresh hM q k (insert r B))

/-- So are its second-order differences. -/
theorem bm_d2_fresh (q k : Fin K) (B : Finset (Fin b)) (j r : Fin b) :
    CVNet.BM fun y : (CVNet.Pt K b → Z) × Z => d2 (fresh A y.1 q k) B j r y.2 :=
  (bm_d1_fresh hM q k B j).sub (bm_d1_fresh hM q k (insert r B) j)

/-- Crude bound on a first-order difference. -/
theorem d1_fresh_sq_le (x : CVNet.Pt K b → Z) (q k : Fin K) (B : Finset (Fin b)) (r : Fin b) (ζ : Z) :
    d1 (fresh A x q k) B r ζ ^ 2 ≤ 4 * A₀ ^ 2 := by
  have h1 := abs_le.mp (hM x q (B.map (emb k)) ζ)
  have h2 := abs_le.mp (hM x q ((insert r B).map (emb k)) ζ)
  have h3 : |d1 (fresh A x q k) B r ζ| ≤ 2 * A₀ := by
    unfold d1 fresh
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc _ = |d1 (fresh A x q k) B r ζ| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * A₀) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ = _ := by ring

/-- Crude bound on a second-order difference. -/
theorem d2_fresh_sq_le (x : CVNet.Pt K b → Z) (q k : Fin K) (B : Finset (Fin b)) (j r : Fin b) (ζ : Z) :
    d2 (fresh A x q k) B j r ζ ^ 2 ≤ 16 * A₀ ^ 2 := by
  have h1 := abs_le.mp (hM x q (B.map (emb k)) ζ)
  have h2 := abs_le.mp (hM x q ((insert j B).map (emb k)) ζ)
  have h3 := abs_le.mp (hM x q ((insert r B).map (emb k)) ζ)
  have h4 := abs_le.mp (hM x q ((insert j (insert r B)).map (emb k)) ζ)
  have h5 : |d2 (fresh A x q k) B j r ζ| ≤ 4 * A₀ := by
    unfold d2 d1 fresh
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc _ = |d2 (fresh A x q k) B j r ζ| ^ 2 := (sq_abs _).symm
    _ ≤ (4 * A₀) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    _ = _ := by ring

end Bounds

section NewPoint
variable {A} {P : Measure Z} [IsProbabilityMeasure P] {A₀ c₀ Cω ℓ : ℝ} {m : ℕ}

/-- **First-order table at a new point**, after up to `m` deletions. -/
theorem fresh_first (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ m) (hb : 0 < b) {k q : Fin K} (hqk : q ≠ k)
    {B : Finset (Fin b)} (hB : B.card ≤ m) (c : Fin b → ℝ) (x : CVNet.Pt K b → Z) :
    b * ∫ ζ, (∑ r, c r * d1 (fresh A x q k) B r ζ) ^ 2 ∂P
      ≤ (ℓ ^ 2 + 4 * A₀ ^ 2 * b ^ 2 * CVNet.foldProb P T.goodᶜ q x) * ∑ r, c r ^ 2 := by
  have hS0 : 0 ≤ ∑ r, c r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : ∀ (x : CVNet.Pt K b → Z) (ζ : Z),
      (∑ r, c r * d1 (fresh A x q k) B r ζ) ^ 2 ≤ (∑ r, c r ^ 2) * (b * (4 * A₀ ^ 2)) := by
    intro x ζ
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hS0)
    refine (Finset.sum_le_sum fun r _ => d1_fresh_sq_le T.bdd x q k B r ζ).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h := CVNet.new_point_le P q (G := fun x ζ => (∑ r, c r * d1 (fresh A x q k) B r ζ) ^ 2)
    ((CVNet.BM.sum _ fun r _ => (bm_d1_fresh T.bdd q k B r).const_mul (c r)).pow 2)
    (fun x y => by funext ζ; simp only [fresh_refill]) T.measurable_good
    (T := ℓ ^ 2 * ∑ r, c r ^ 2) (T' := b * ((∑ r, c r ^ 2) * (b * (4 * A₀ ^ 2)))) (by positivity)
    (fun x hx => (T.tame hb hx hqk).first B hB c)
    (fun x => by
      have h1 : ∑ i : Fin b, (∑ r, c r * d1 (fresh A x q k) B r (x (q, i))) ^ 2
          ≤ ∑ _i : Fin b, (∑ r, c r ^ 2) * (b * (4 * A₀ ^ 2)) := Finset.sum_le_sum fun i _ => hc x _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 : 0 ≤ ℓ ^ 2 * ∑ r, c r ^ 2 := by positivity
      linarith) x
  refine h.trans (le_of_eq ?_)
  ring

/-- **Second-order table at a new point**, after up to `m` deletions. -/
theorem fresh_second (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ m) (hb : 0 < b) {k q : Fin K} (hqk : q ≠ k)
    {B : Finset (Fin b)} (hB : B.card ≤ m) (c : Fin b → ℝ) (x : CVNet.Pt K b → Z) :
    b * ∫ ζ, ∑ j, (∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 (fresh A x q k) B j r ζ) ^ 2 ∂P
      ≤ (ℓ ^ 2 + 16 * A₀ ^ 2 * b ^ 3 * CVNet.foldProb P T.goodᶜ q x) * ∑ r, c r ^ 2 := by
  have hS0 : 0 ≤ ∑ r, c r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : ∀ (x : CVNet.Pt K b → Z) (ζ : Z),
      ∑ j, (∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 (fresh A x q k) B j r ζ) ^ 2
        ≤ b * ((∑ r, c r ^ 2) * (b * (16 * A₀ ^ 2))) := by
    intro x ζ
    have h1 : ∀ j ∈ (univ : Finset (Fin b)), (∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 (fresh A x q k) B j r ζ) ^ 2
        ≤ (∑ r, c r ^ 2) * (b * (16 * A₀ ^ 2)) := by
      intro j _
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
        (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hS0)
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _).trans ?_
        refine (Finset.sum_le_sum fun r _ => d2_fresh_sq_le T.bdd x q k B j r ζ).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h := CVNet.new_point_le P q
    (G := fun x ζ => ∑ j, (∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 (fresh A x q k) B j r ζ) ^ 2)
    (CVNet.BM.sum _ fun j _ => (CVNet.BM.sum _ fun r _ => (bm_d2_fresh T.bdd q k B j r).const_mul (c r)).pow 2)
    (fun x y => by funext ζ; simp only [fresh_refill]) T.measurable_good
    (T := ℓ ^ 2 * ∑ r, c r ^ 2) (T' := b * (b * ((∑ r, c r ^ 2) * (b * (16 * A₀ ^ 2))))) (by positivity)
    (fun x hx => (T.tame hb hx hqk).second B hB c)
    (fun x => by
      have h1 : ∑ i : Fin b, ∑ j, (∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 (fresh A x q k) B j r (x (q, i))) ^ 2
          ≤ ∑ _i : Fin b, b * ((∑ r, c r ^ 2) * (b * (16 * A₀ ^ 2))) := Finset.sum_le_sum fun i _ => hc x _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 : 0 ≤ ℓ ^ 2 * ∑ r, c r ^ 2 := by positivity
      linarith) x
  refine h.trans (le_of_eq ?_)
  ring

end NewPoint

end OneFit.BlkC
