import CVNet.Bagging.SmoothScore
/-! # Scores that satisfy the expansion

* `smoothScore_of_deriv`: one number is predicted and the score is differentiable in the prediction on `[lo, hi]`, with derivative at most `G₁` and `G₂`-Lipschitz; the remainder has the factor `G₂ / 2`;
* `smoothScore_of_two_derivs`: the same with a second derivative at most `G₂`;
* `smoothScore_classBrier`: the Brier score of class frequencies, with any number of classes. -/

open MeasureTheory Finset

namespace CVNet
universe u

/-- Second-order remainder on an interval, for a derivative that is `G`-Lipschitz there. At the end points the derivatives are one-sided. -/
theorem abs_taylor_remainder_le {f f' : ℝ → ℝ} {lo hi G : ℝ} (h1 : ∀ t ∈ Set.Icc lo hi, HasDerivWithinAt f (f' t) (Set.Icc lo hi) t)
    (hl : ∀ s ∈ Set.Icc lo hi, ∀ t ∈ Set.Icc lo hi, |f' s - f' t| ≤ G * |s - t|) {a c : ℝ} (ha : a ∈ Set.Icc lo hi) (hc : c ∈ Set.Icc lo hi) :
    |f c - f a - f' a * (c - a)| ≤ G / 2 * (c - a) ^ 2 := by
  -- along the segment from `a` to `c`
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, a + s * (c - a) ∈ Set.Icc lo hi := fun s hs => by
    have e : a + s * (c - a) = (1 - s) * a + s * c := by ring
    rw [e]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 ha.1), mul_nonneg hs.1 (sub_nonneg.2 hc.1)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 ha.2), mul_nonneg hs.1 (sub_nonneg.2 hc.2)]
  have g1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s * (c - a)) (c - a) s := fun s => by simpa using (hasDerivAt_id' s).mul_const (c - a)
  have g2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => a + s * (c - a)) (c - a) s := fun s => (g1 s).const_add a
  let F : ℝ → ℝ := fun s => f (a + s * (c - a)) - f a - f' a * (s * (c - a))
  let F' : ℝ → ℝ := fun s => (f' (a + s * (c - a)) - f' a) * (c - a)
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F (F' s) (Set.Icc 0 1) s := fun s hs => by
    have g3 : HasDerivWithinAt (f ∘ fun s : ℝ => a + s * (c - a)) (f' (a + s * (c - a)) * (c - a)) (Set.Icc 0 1) s :=
      HasDerivWithinAt.comp s (h1 _ (hmem s hs)) (g2 s).hasDerivWithinAt hmem
    have g4 := (g3.sub_const (f a)).sub ((g1 s).const_mul (f' a)).hasDerivWithinAt
    show HasDerivWithinAt F ((f' (a + s * (c - a)) - f' a) * (c - a)) (Set.Icc 0 1) s
    rw [sub_mul]
    exact g4
  let H : ℝ → ℝ := fun s => G / 2 * (s * (c - a)) ^ 2
  let H' : ℝ → ℝ := fun s => G * (s * (c - a) ^ 2)
  have hq : ∀ s : ℝ, HasDerivAt H (H' s) s := fun s => by
    have g5 := ((g1 s).fun_pow 2).const_mul (G / 2)
    convert g5 using 1
    show G * (s * (c - a) ^ 2) = _
    norm_num
    ring
  have cF : ContinuousOn F (Set.Icc 0 1) := fun s hs => (hd s hs).continuousWithinAt
  have cH : ContinuousOn H (Set.Icc 0 1) := fun s _ => (hq s).continuousAt.continuousWithinAt
  have dF : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt F (F' s) (Set.Ici s) s := fun s hs =>
    (hd s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have bd : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖F' s‖ ≤ H' s := fun s hs => by
    have g := hl _ (hmem s ⟨hs.1, hs.2.le⟩) _ ha
    show ‖(f' (a + s * (c - a)) - f' a) * (c - a)‖ ≤ G * (s * (c - a) ^ 2)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right g (abs_nonneg _)).trans (le_of_eq ?_)
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1, mul_assoc, mul_assoc, ← pow_two, sq_abs]
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' cF dF (B := H) (B' := H') (by simp [F, H]) cH (fun s _ => (hq s).hasDerivWithinAt) bd (Set.right_mem_Icc.2 zero_le_one)
  simpa [F, H, Real.norm_eq_abs] using key

section Scalar
variable {Z : Type u} {ℓ ℓ' : Z → ℝ → ℝ} {lo hi G₁ G₂ : ℝ}

/-- A score of one predicted number with derivative bounded by `G₁` and `G₂`-Lipschitz on `[lo, hi]`. -/
theorem smoothScore_of_deriv (h1 : ∀ z, ∀ t ∈ Set.Icc lo hi, HasDerivWithinAt (ℓ z) (ℓ' z t) (Set.Icc lo hi) t) (hb : ∀ z, ∀ t ∈ Set.Icc lo hi, |ℓ' z t| ≤ G₁)
    (hl : ∀ z, ∀ s ∈ Set.Icc lo hi, ∀ t ∈ Set.Icc lo hi, |ℓ' z s - ℓ' z t| ≤ G₂ * |s - t|) :
    SmoothScore (fun z (v : Unit → ℝ) => ℓ z (v ())) lo hi G₁ (G₂ / 2) where
  lip z u v hu hv := by
    have h := (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le (h1 z) (fun t ht => by rw [Real.norm_eq_abs]; exact hb z t ht) (hv ()) (hu ())
    simpa [Real.norm_eq_abs] using h
  expand z v hv := by
    refine ⟨fun _ => ℓ' z (v ()), fun _ => hb z _ (hv ()), fun u hu => ?_⟩
    have h := abs_taylor_remainder_le (h1 z) (hl z) (hv ()) (hu ())
    simpa using h

/-- A score of one predicted number whose first two derivatives on `[lo, hi]` are at most `G₁` and `G₂`. -/
theorem smoothScore_of_two_derivs {ℓ'' : Z → ℝ → ℝ} (h1 : ∀ z, ∀ t ∈ Set.Icc lo hi, HasDerivWithinAt (ℓ z) (ℓ' z t) (Set.Icc lo hi) t)
    (h2 : ∀ z, ∀ t ∈ Set.Icc lo hi, HasDerivWithinAt (ℓ' z) (ℓ'' z t) (Set.Icc lo hi) t)
    (hb : ∀ z, ∀ t ∈ Set.Icc lo hi, |ℓ' z t| ≤ G₁) (hb2 : ∀ z, ∀ t ∈ Set.Icc lo hi, |ℓ'' z t| ≤ G₂) :
    SmoothScore (fun z (v : Unit → ℝ) => ℓ z (v ())) lo hi G₁ (G₂ / 2) :=
  smoothScore_of_deriv h1 hb fun z s hs t ht => by
    have h := (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le (f := ℓ' z) (f' := ℓ'' z) (C := G₂)
      (fun t ht => h2 z t ht) (fun t ht => by rw [Real.norm_eq_abs]; exact hb2 z t ht) ht hs
    simpa [Real.norm_eq_abs] using h

end Scalar

/-- The Brier score of predicted class frequencies `v` at a test point with label `lab z`. -/
noncomputable def classBrier {Z : Type u} {ι : Type*} [Fintype ι] [DecidableEq ι] (lab : Z → ι) (z : Z) (v : ι → ℝ) : ℝ := ∑ a, (v a - if lab z = a then 1 else 0) ^ 2

theorem smoothScore_classBrier {Z : Type u} {ι : Type*} [Fintype ι] [DecidableEq ι] (lab : Z → ι) : SmoothScore (classBrier lab) 0 1 2 1 where
  lip z u v hu hv := by
    unfold classBrier
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    obtain ⟨u0, u1⟩ := hu a
    obtain ⟨v0, v1⟩ := hv a
    set y : ℝ := if lab z = a then 1 else 0 with hy
    have hy01 : 0 ≤ y ∧ y ≤ 1 := by rw [hy]; split_ifs <;> norm_num
    have e : (u a - y) ^ 2 - (v a - y) ^ 2 = (u a + v a - 2 * y) * (u a - v a) := by ring
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [hy01.1, hy01.2]
  expand z v hv := by
    refine ⟨fun a => 2 * (v a - if lab z = a then 1 else 0), fun a => ?_, fun u _ => ?_⟩
    · obtain ⟨v0, v1⟩ := hv a
      show |2 * (v a - if lab z = a then (1 : ℝ) else 0)| ≤ 2
      rw [abs_le]
      split_ifs <;> constructor <;> linarith
    · unfold classBrier
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, one_mul]
      refine le_of_eq ?_
      have e : ∀ a, (u a - if lab z = a then 1 else 0) ^ 2 - (v a - if lab z = a then 1 else 0) ^ 2 - 2 * (v a - if lab z = a then 1 else 0) * (u a - v a) = (u a - v a) ^ 2 := fun a => by ring
      simp only [e]
      exact abs_of_nonneg (Finset.sum_nonneg fun a _ => sq_nonneg _)

theorem classBrier_le {Z : Type u} {ι : Type*} [Fintype ι] [DecidableEq ι] (lab : Z → ι) (z : Z) {v : ι → ℝ} (hv : ∀ a, v a ∈ Set.Icc (0 : ℝ) 1) : |classBrier lab z v| ≤ Fintype.card ι := by
  unfold classBrier
  rw [abs_of_nonneg (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  calc _ ≤ ∑ _a : ι, (1 : ℝ) := Finset.sum_le_sum fun a _ => by
        obtain ⟨v0, v1⟩ := hv a
        split_ifs <;> nlinarith
    _ = _ := by simp

end CVNet
