import Freeze.TableDifference
/-! # Deletions may keep a tuned quantity at its full-data value: the two tables give the same variance up to `O(1 / n)`

A learner has a tuned quantity `h` (a stopping time, a penalty, a step size, …), chosen from the training data. When a
training point is deleted, the model may be refitted with a new choice of `h`, or with `h` kept at its full-data value.
The first gives the deletion table `d`, the second the frozen table. The quadratic forms of the two tables that enter
the variance estimate differ by at most `24 K² ℓ² λ² / n`, for every sample on which the losses are smooth in `h` with
constant `ℓ` and the choices of `h` move by at most `λ / √n` in total. -/

open MeasureTheory ProbabilityTheory Finset CVNet
open scoped RealInnerProductSpace

namespace Freeze

section Calculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {s : Set H} {f : H → ℝ} {g : H → H}
  {ℓ : ℝ}

/-- A function with gradient bounded by `ℓ` on a convex set is Lipschitz there. -/
theorem abs_sub_le_of_gradient (hs : Convex ℝ s) (hf : ∀ u ∈ s, HasGradientWithinAt f (g u) s u)
    (hg : ∀ u ∈ s, ‖g u‖ ≤ ℓ) {u v : H} (hu : u ∈ s) (hv : v ∈ s) : |f u - f v| ≤ ℓ * ‖u - v‖ := by
  have h := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := ℓ) (fun w hw => (hf w hw).hasFDerivWithinAt)
    (fun w hw => by rw [LinearIsometryEquiv.norm_map]; exact hg w hw) hv hu
  rwa [Real.norm_eq_abs] at h

/-- First-order expansion of a function whose gradient is Lipschitz on a convex set. -/
theorem abs_sub_inner_le_of_gradient (hs : Convex ℝ s) (hf : ∀ u ∈ s, HasGradientWithinAt f (g u) s u)
    (hℓ : 0 ≤ ℓ) (hg : ∀ u ∈ s, ∀ v ∈ s, ‖g u - g v‖ ≤ ℓ * ‖u - v‖) {u v : H} (hu : u ∈ s) (hv : v ∈ s) :
    |f u - f v - ⟪g u, u - v⟫| ≤ ℓ * ‖u - v‖ ^ 2 := by
  have hseg : segment ℝ u v ⊆ s := hs.segment_subset hu hv
  have h := (convex_segment u v).norm_image_sub_le_of_norm_hasFDerivWithin_le' (C := ℓ * ‖u - v‖)
    (φ := InnerProductSpace.toDual ℝ H (g u)) (fun w hw => ((hf w (hseg hw)).hasFDerivWithinAt).mono hseg)
    (fun w hw => by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      refine (hg w (hseg hw) u hu).trans (mul_le_mul_of_nonneg_left ?_ hℓ)
      rw [norm_sub_rev u v]
      exact norm_sub_le_of_mem_segment hw) (right_mem_segment ℝ u v) (left_mem_segment ℝ u v)
  rw [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] at h
  refine h.trans (le_of_eq ?_)
  ring

end Calculus

section Frozen
variable {K b : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The centred table of inner products. -/
theorem center_inner (g : Pt K b → H) (ξ : Fin K → Pt K b → H) (p q : Pt K b) :
    center (fun p q => ⟪g p, ξ p.1 q⟫) p q
      = ⟪g p - ((b : ℝ) - 1)⁻¹ • ∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), g (p.1, u), ξ p.1 q⟫ := by
  unfold center
  rw [inner_sub_left, real_inner_smul_left, sum_inner, div_eq_inv_mul]

theorem center_add (X Y : Pt K b → Pt K b → ℝ) :
    center (fun p q => X p q + Y p q) = fun p q => center X p q + center Y p q := by
  funext p q
  unfold center
  rw [Finset.sum_add_distrib]; ring

theorem norm_center_le (hb : 2 ≤ b) {g : Pt K b → H} {γ : ℝ} (hg : ∀ p, ‖g p‖ ≤ γ) (p : Pt K b) :
    ‖g p - ((b : ℝ) - 1)⁻¹ • ∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), g (p.1, u)‖ ≤ 2 * γ := by
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have h1 : ‖((b : ℝ) - 1)⁻¹ • ∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), g (p.1, u)‖ ≤ γ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hb1, inv_mul_le_iff₀ hb1]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ γ fun u _ => hg _).trans (le_of_eq ?_))
    rw [nsmul_eq_mul, Finset.filter_ne' univ p.2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
  refine (norm_sub_le _ _).trans ?_
  have := hg p
  linarith

/-- The abstract comparison, for the table itself and for the table centred inside the folds. `X` is the frozen table
and `X + Y` the deletion table. -/
theorem abs_Qform_frozen_le (hn : 0 < (K : ℝ) * b) (hb : 2 ≤ b) {X Y : Pt K b → Pt K b → ℝ} {g : Pt K b → H}
    {ξ : Fin K → Pt K b → H} {ℓ lam : ℝ} (hℓ : 0 ≤ ℓ) (hlam : 1 ≤ lam) (hX : RowBound X ℓ) (hg : ∀ p, ‖g p‖ ≤ ℓ)
    (hY : ∀ p q : Pt K b, p.1 ≠ q.1 → |Y p q| ≤ ℓ * ‖ξ p.1 q‖)
    (hYg : ∀ p q : Pt K b, p.1 ≠ q.1 → |Y p q - ⟪g p, ξ p.1 q⟫| ≤ 2 * ℓ * lam / √((K : ℝ) * b) * ‖ξ p.1 q‖)
    (hξ : ∀ k, ∑ q : Pt K b, (if q.1 = k then 0 else ‖ξ k q‖ ^ 2) ≤ lam ^ 2 / ((K : ℝ) * b)) :
    |Qform (fun p q => X p q + Y p q) - Qform X| ≤ (2 * K + 5) * ℓ ^ 2 * lam ^ 2 / ((K : ℝ) * b)
    ∧ |Qform (center fun p q => X p q + Y p q) - Qform (center X)| ≤ (8 * K + 20) * ℓ ^ 2 * lam ^ 2 / ((K : ℝ) * b) := by
  have hl0 : 0 ≤ lam := zero_le_one.trans hlam
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hll : lam ≤ lam ^ 2 := by nlinarith
  have hc : ℓ ^ 2 * lam ≤ ℓ ^ 2 * lam ^ 2 := mul_le_mul_of_nonneg_left hll (sq_nonneg _)
  constructor
  · refine (abs_Qform_add_sub_le hn hℓ hℓ (by positivity : 0 ≤ 2 * ℓ * lam) hl0 hX hg hY hYg hξ).trans ?_
    refine div_le_div_of_nonneg_right ?_ hn.le
    have h1 := mul_le_mul_of_nonneg_left hc hK0
    calc 2 * K * (ℓ * ℓ * lam) + 2 * (2 * ℓ * lam * ℓ * lam) + ℓ ^ 2 * lam ^ 2
        = 2 * (K * (ℓ ^ 2 * lam)) + 5 * (ℓ ^ 2 * lam ^ 2) := by ring
      _ ≤ 2 * (K * (ℓ ^ 2 * lam ^ 2)) + 5 * (ℓ ^ 2 * lam ^ 2) := by linarith
      _ = _ := by ring
  · rw [center_add]
    refine (abs_Qform_add_sub_le hn (X := center X) (Y := center Y) (ξ := ξ)
      (g := fun p => g p - ((b : ℝ) - 1)⁻¹ • ∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), g (p.1, u))
      (α := 2 * ℓ) (γ := 2 * ℓ) (ρ := 4 * ℓ * lam) (L := lam) (by positivity) (by positivity) (by positivity) hl0
      (hX.center hb) (norm_center_le hb hg) ?_ ?_ hξ).trans ?_
    · intro p q hpq
      refine (abs_center_le_budget (W := fun k q => ℓ * ‖ξ k q‖) hb hY p q hpq).trans (le_of_eq ?_)
      ring
    · intro p q hpq
      rw [← center_inner]
      have e : center Y p q - center (fun p q => ⟪g p, ξ p.1 q⟫) p q = center (fun p q => Y p q - ⟪g p, ξ p.1 q⟫) p q := by
        unfold center
        rw [Finset.sum_sub_distrib]; ring
      rw [e]
      refine (abs_center_le_budget (W := fun k q => 2 * ℓ * lam / √((K : ℝ) * b) * ‖ξ k q‖) hb hYg p q hpq).trans
        (le_of_eq ?_)
      ring
    · refine div_le_div_of_nonneg_right ?_ hn.le
      have h1 := mul_le_mul_of_nonneg_left hc hK0
      calc 2 * K * (2 * ℓ * (2 * ℓ) * lam) + 2 * (4 * ℓ * lam * (2 * ℓ) * lam) + (2 * ℓ) ^ 2 * lam ^ 2
          = 8 * (K * (ℓ ^ 2 * lam)) + 20 * (ℓ ^ 2 * lam ^ 2) := by ring
        _ ≤ 8 * (K * (ℓ ^ 2 * lam ^ 2)) + 20 * (ℓ ^ 2 * lam ^ 2) := by linarith
        _ = _ := by ring

variable [CompleteSpace H]

/-- **Keeping the tuned quantity fixed in the deletions changes the variance estimate by `O(1 / n)`.** A statement about
one sample; nothing is random. `n = K b`.

* `h k`: value of the tuned quantity chosen from the training data of fold `k`; `h' k j`: value chosen after deleting
  the training point `j`. They lie in a convex set `H₀` of a Hilbert space `H` of any dimension.
* `e p u`: loss at the held-out point `p` of the model of its fold trained with the tuned quantity set to `u`;
  `e' p j u`: the same after deleting the training point `j`.
* `d`: deletion table when the quantity is chosen again after each deletion. `df`: when it is kept at `h k`.
  `dc`, `dfc`: the two tables centred inside the folds (`P_b`).
* `hF1`: for each fold the frozen table has operator norm at most `ℓ`.
* `hF2a`–`hF2d`: the losses are continuously differentiable in `u`, with gradients `g' p j`; the gradients are bounded
  by `ℓ` and Lipschitz with constant `ℓ`, and deleting one point moves the gradient at `h k` by at most `ℓ / √n`.
* `hF3`: in each fold, deleting the training points one at a time moves the chosen value by at most `λ² / n` in total
  squared length.

Conclusion: `|Q(d) - Q(df)| ≤ 24 K² ℓ² λ² / n`, and the same for the centred tables. -/
theorem frozen_table (hK : 2 ≤ K) (hb : 2 ≤ b) (H₀ : Set H) (hconv : Convex ℝ H₀) (ℓ lam : ℝ) (hℓ : 0 ≤ ℓ)
    (hlam : 1 ≤ lam) (h : Fin K → H) (h' : Fin K → Fin K × Fin b → H) (hmem : ∀ k, h k ∈ H₀)
    (hmem' : ∀ k j, j.1 ≠ k → h' k j ∈ H₀)
    (e : Fin K × Fin b → H → ℝ) (e' : Fin K × Fin b → Fin K × Fin b → H → ℝ)
    (g : Fin K × Fin b → H) (g' : Fin K × Fin b → Fin K × Fin b → H → H)
    (hF1 : ∀ (k : Fin K) (c : Fin K × Fin b → ℝ),
      ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r * (e (k, i) (h k) - e' (k, i) r (h k))) ^ 2
        ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2)
    (hF2a : ∀ p j, p.1 ≠ j.1 → ∀ u ∈ H₀, HasGradientWithinAt (e' p j) (g' p j u) H₀ u)
    (hF2b : ∀ p, ‖g p‖ ≤ ℓ) (hF2b' : ∀ p j, p.1 ≠ j.1 → ∀ u ∈ H₀, ‖g' p j u‖ ≤ ℓ)
    (hF2c : ∀ p j, p.1 ≠ j.1 → ∀ u ∈ H₀, ∀ v ∈ H₀, ‖g' p j u - g' p j v‖ ≤ ℓ * ‖u - v‖)
    (hF2d : ∀ p j, p.1 ≠ j.1 → ‖g p - g' p j (h p.1)‖ ≤ ℓ / √((K : ℝ) * b))
    (hF3 : ∀ k, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), ‖h k - h' k j‖ ^ 2 ≤ lam ^ 2 / ((K : ℝ) * b))
    (d df dc dfc : Fin K × Fin b → Fin K × Fin b → ℝ)
    (hd : ∀ p q, d p q = if p.1 = q.1 then 0 else e p (h p.1) - e' p q (h' p.1 q))
    (hdf : ∀ p q, df p q = if p.1 = q.1 then 0 else e p (h p.1) - e' p q (h p.1))
    (hdc : ∀ p q, dc p q = d p q - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), d (p.1, u) q) / ((b : ℝ) - 1))
    (hdfc : ∀ p q, dfc p q = df p q - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), df (p.1, u) q) / ((b : ℝ) - 1)) :
    |(∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else d p q * d q p) / ((K : ℝ) * b)
        - (∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else df p q * df q p) / ((K : ℝ) * b)|
        ≤ 24 * K ^ 2 * ℓ ^ 2 * lam ^ 2 / ((K : ℝ) * b)
    ∧ |(∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else dc p q * dc q p) / ((K : ℝ) * b)
        - (∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else dfc p q * dfc q p) / ((K : ℝ) * b)|
        ≤ 24 * K ^ 2 * ℓ ^ 2 * lam ^ 2 / ((K : ℝ) * b) := by
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hs := Real.sqrt_pos.mpr hn
  have hl0 : 0 ≤ lam := zero_le_one.trans hlam
  set Y : Pt K b → Pt K b → ℝ := fun p q => if p.1 = q.1 then 0 else e' p q (h p.1) - e' p q (h' p.1 q) with hYd
  set ξ : Fin K → Pt K b → H := fun k q => h k - h' k q with hξd
  have hξ : ∀ k, ∑ q : Pt K b, (if q.1 = k then 0 else ‖ξ k q‖ ^ 2) ≤ lam ^ 2 / ((K : ℝ) * b) := by
    intro k
    refine le_trans (le_of_eq ?_) (hF3 k)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q.1 = k <;> simp [hq, hξd]
  have hξ1 : ∀ p q : Pt K b, p.1 ≠ q.1 → ‖ξ p.1 q‖ ≤ lam / √((K : ℝ) * b) := by
    intro p q hpq
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [div_pow, Real.sq_sqrt hn.le]
    refine le_trans ?_ (hξ p.1)
    have h1 := Finset.single_le_sum (f := fun q : Pt K b => if q.1 = p.1 then 0 else ‖ξ p.1 q‖ ^ 2)
      (fun q _ => by split_ifs; exacts [le_rfl, sq_nonneg _]) (Finset.mem_univ q)
    simpa [Ne.symm hpq] using h1
  have hY : ∀ p q : Pt K b, p.1 ≠ q.1 → |Y p q| ≤ ℓ * ‖ξ p.1 q‖ := by
    intro p q hpq
    simp only [hYd, hpq, ite_false]
    exact abs_sub_le_of_gradient hconv (hF2a p q hpq) (hF2b' p q hpq) (hmem _) (hmem' _ _ (Ne.symm hpq))
  have hYg : ∀ p q : Pt K b, p.1 ≠ q.1 → |Y p q - ⟪g p, ξ p.1 q⟫| ≤ 2 * ℓ * lam / √((K : ℝ) * b) * ‖ξ p.1 q‖ := by
    intro p q hpq
    have h1 := abs_sub_inner_le_of_gradient hconv (hF2a p q hpq) hℓ (hF2c p q hpq) (hmem p.1) (hmem' _ _ (Ne.symm hpq))
    have h2 : |⟪g p - g' p q (h p.1), ξ p.1 q⟫| ≤ ℓ / √((K : ℝ) * b) * ‖ξ p.1 q‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hF2d p q hpq) (norm_nonneg _))
    have e1 : Y p q - ⟪g p, ξ p.1 q⟫
        = (e' p q (h p.1) - e' p q (h' p.1 q) - ⟪g' p q (h p.1), h p.1 - h' p.1 q⟫) - ⟪g p - g' p q (h p.1), ξ p.1 q⟫ := by
      simp only [hYd, hpq, ite_false, hξd]
      rw [inner_sub_left]; ring
    rw [e1]
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    have h3 : ℓ * ‖h p.1 - h' p.1 q‖ ^ 2 ≤ ℓ * (lam / √((K : ℝ) * b)) * ‖ξ p.1 q‖ := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hξ1 p q hpq) (norm_nonneg _)) hℓ
    have h4 : ℓ / √((K : ℝ) * b) * ‖ξ p.1 q‖ ≤ ℓ * (lam / √((K : ℝ) * b)) * ‖ξ p.1 q‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hℓ hlam) hs.le
    calc _ ≤ ℓ * (lam / √((K : ℝ) * b)) * ‖ξ p.1 q‖ + ℓ * (lam / √((K : ℝ) * b)) * ‖ξ p.1 q‖ := add_le_add h3 h4
      _ = _ := by ring
  have hX : RowBound df ℓ := by
    intro k c
    refine le_trans (le_of_eq ?_) (hF1 k c)
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : ¬ k = r.1 := fun e => (Finset.mem_filter.mp hr).2 e.symm
    rw [hdf, ite_eq_right hr']
  have ed : d = fun p q => df p q + Y p q := by
    funext p q
    rw [hd, hdf]
    by_cases hpq : p.1 = q.1
    · simp [hYd, hpq]
    · simp only [hYd, hpq, ite_false]; ring
  have edc : dc = center fun p q => df p q + Y p q := by
    funext p q; rw [hdc, ed]; rfl
  have edfc : dfc = center df := by funext p q; rw [hdfc]; rfl
  obtain ⟨r1, r2⟩ := abs_Qform_frozen_le hn hb hℓ hlam hX hF2b hY hYg hξ
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hq : 0 ≤ ℓ ^ 2 * lam ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [ed]
    refine (show |Qform (fun p q => df p q + Y p q) - Qform df| ≤ _ from r1).trans (div_le_div_of_nonneg_right ?_ hn.le)
    have : 2 * (K : ℝ) + 5 ≤ 24 * K ^ 2 := by nlinarith
    calc _ = (2 * (K : ℝ) + 5) * (ℓ ^ 2 * lam ^ 2) := by ring
      _ ≤ 24 * K ^ 2 * (ℓ ^ 2 * lam ^ 2) := mul_le_mul_of_nonneg_right this hq
      _ = _ := by ring
  · rw [edc, edfc]
    refine (show |Qform (center fun p q => df p q + Y p q) - Qform (center df)| ≤ _ from r2).trans
      (div_le_div_of_nonneg_right ?_ hn.le)
    have : 8 * (K : ℝ) + 20 ≤ 24 * K ^ 2 := by nlinarith
    calc _ = (8 * (K : ℝ) + 20) * (ℓ ^ 2 * lam ^ 2) := by ring
      _ ≤ 24 * K ^ 2 * (ℓ ^ 2 * lam ^ 2) := mul_le_mul_of_nonneg_right this hq
      _ = _ := by ring

end Frozen

end Freeze
