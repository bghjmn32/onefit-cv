import Secret.DropSmall
/-! # Size of the tensor part of the output weights

`|V_k|²` is close to one in mean square: given the raw data it is a quadratic form in the hidden
normals with mean `|A_k|^{2(K-1)}` up to `O(1/d)` and variance `O(1/d)`, and `|A_k|²` is close to
one with all moments bounded free of the dimension. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg measurable_dot₂)
open scoped ENNReal NNReal

namespace Secret
variable {K b d κ : ℕ}

/-- Mean square of `|V|² - 1` over the hidden normals, for a vector `V` of linear forms. -/
theorem lint_quad {J ι : Type*} [Fintype J] [Fintype ι] (u : J → ι → ℝ) :
    ∫⁻ y, ENNReal.ofReal ((∑ j, dot (u j) y ^ 2 - 1) ^ 2) ∂gs ι
      = ENNReal.ofReal ((∑ j, dot (u j) (u j) - 1) ^ 2 + 2 * ∑ i, ∑ j, dot (u i) (u j) ^ 2) := by
  have h1 : ∀ y : ι → ℝ, ∑ j, dot (u j) y ^ 2 = ∑ j : J, 1 * ((u j ⬝ᵥ y) * (u j ⬝ᵥ y)) := fun y =>
    Finset.sum_congr rfl fun i _ => by rw [one_mul, sq]; rfl
  have i1 : Integrable (fun y : ι → ℝ => (∑ j : J, 1 * ((u j ⬝ᵥ y) * (u j ⬝ᵥ y)) - 1) ^ 2) (gs ι) :=
    PriceOfTable.BB.integrable_avg_sq (κ := ι) (fun _ : J => (1 : ℝ)) u u 1
  have i2 := PriceOfTable.BB.avg_mse (κ := ι) (fun _ : J => (1 : ℝ)) u u 1
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun y => sq_nonneg _)]
  congr 1
  refine i2.trans ?_
  simp only [one_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show dot (u i) (u j) * dot (u i) (u j) + dot (u i) (u j) * dot (u i) (u j) = _
  ring

/-- `(c^r - 1)²` is small when `c` is close to one, up to high moments with a small weight. -/
theorem pow_dev {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (r : ℕ) : (c ^ r - 1) ^ 2 ≤ s⁻¹ * (c - 1) ^ 2 + 8 * (r : ℝ) ^ 2 * s * (1 + c ^ (4 * r)) := by
  have h1 : |c ^ r - 1| ≤ r * |c - 1| * (1 + c ^ r) := by
    have h2 : c ^ r - 1 = (c - 1) * ∑ i ∈ range r, c ^ i := (mul_geom_sum c r).symm
    have h3 : ∑ i ∈ range r, c ^ i ≤ r * (1 + c ^ r) := by
      have h4 : ∀ i ∈ range r, c ^ i ≤ 1 + c ^ r := fun i hi => by
        rcases le_total c 1 with h | h
        · have := pow_le_one₀ (n := i) hc h; have := pow_nonneg hc r; linarith
        · have := pow_le_pow_right₀ h (Finset.mem_range.1 hi).le; linarith
      refine (Finset.sum_le_sum h4).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h5 : 0 ≤ ∑ i ∈ range r, c ^ i := Finset.sum_nonneg fun i _ => pow_nonneg hc i
    rw [h2, abs_mul, abs_of_nonneg h5]
    calc |c - 1| * ∑ i ∈ range r, c ^ i ≤ |c - 1| * (r * (1 + c ^ r)) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = _ := by ring
  have hp := pow_nonneg hc r
  have h2 : |c ^ r - 1| ≤ 1 + c ^ r := abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : (c ^ r - 1) ^ 2 ≤ |c - 1| * (r * (1 + c ^ r) ^ 2) := by
    rw [← sq_abs, sq]
    calc |c ^ r - 1| * |c ^ r - 1| ≤ (r * |c - 1| * (1 + c ^ r)) * (1 + c ^ r) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h4 : |c - 1| * (r * (1 + c ^ r) ^ 2) ≤ s⁻¹ * (c - 1) ^ 2 + s * (r * (1 + c ^ r) ^ 2) ^ 2 := by
    have h5 : 0 ≤ s⁻¹ * (|c - 1| - s * (r * (1 + c ^ r) ^ 2)) ^ 2 := by positivity
    have h6 : s⁻¹ * (|c - 1| - s * (r * (1 + c ^ r) ^ 2)) ^ 2 = s⁻¹ * |c - 1| ^ 2 + s * (r * (1 + c ^ r) ^ 2) ^ 2 - 2 * (|c - 1| * (r * (1 + c ^ r) ^ 2)) := by
      field_simp; ring
    rw [sq_abs] at h6
    have h7 : 0 ≤ |c - 1| * (r * (1 + c ^ r) ^ 2) := by positivity
    linarith
  have h5 : (1 + c ^ r) ^ 4 ≤ 8 * (1 + c ^ (4 * r)) := by
    rw [show c ^ (4 * r) = (c ^ r) ^ 4 by rw [← pow_mul, mul_comm]]
    have := add_pow_le zero_le_one hp 4
    norm_num at this ⊢; linarith
  refine h3.trans (h4.trans ?_)
  have h6 : s * (r * (1 + c ^ r) ^ 2) ^ 2 = (r : ℝ) ^ 2 * s * (1 + c ^ r) ^ 4 := by ring
  rw [h6]
  have h7 : 0 ≤ (r : ℝ) ^ 2 * s := by positivity
  have := mul_le_mul_of_nonneg_left h5 h7
  linarith

/-- Mean square of `|V_k|² - 1` over the hidden normals, for fixed raw data. -/
theorem quad_vk_le (hK : 2 ≤ K) (hd : 1 ≤ d) (hard : Bool) (x : Pt K b → Raw d) (k : Fin K) :
    (∑ j, dot (cV0 hard x k (Pi.single j 1)) (cV0 hard x k (Pi.single j 1)) - 1) ^ 2
        + 2 * ∑ i, ∑ j, dot (cV0 hard x k (Pi.single i 1)) (cV0 hard x k (Pi.single j 1)) ^ 2
      ≤ 2 * (dot (avec x k) (avec x k) ^ (K - 1) - 1) ^ 2 + 4 * (K : ℝ) ^ 2 * (d : ℝ)⁻¹ * dot (avec x k) (avec x k) ^ (2 * (K - 1)) := by
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  set c := dot (avec x k) (avec x k) with hc
  have hc0 : 0 ≤ c := dot_self_nonneg _
  set t : ℝ := if hard then (K : ℝ) - 1 else 0 with ht
  have ht0 : 0 ≤ t := by rw [ht]; split_ifs <;> linarith
  have ht1 : t ≤ K - 1 := by rw [ht]; split_ifs <;> linarith
  have hp : c ^ (K - 2) * c = c ^ (K - 1) := by rw [← pow_succ]; congr 1; omega
  have hp2 : c ^ (2 * (K - 1)) = c ^ (K - 1) * c ^ (K - 1) := by rw [← pow_add]; congr 1; omega
  have e1 : ∀ i j, dot (cV0 hard x k (Pi.single i 1)) (cV0 hard x k (Pi.single j 1))
      = (d : ℝ)⁻¹ * (c ^ (K - 1) * (if i = j then 1 else 0) + t * c ^ (K - 2) * (avec x k i * avec x k j)) := fun i j => by
    rw [dot_cV0, dot_single_left (avec x k), dot_single_right (avec x k), dot_single_left, Pi.single_apply, ht]
    cases hard <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring
  have e2 : ∑ j, dot (cV0 hard x k (Pi.single j 1)) (cV0 hard x k (Pi.single j 1)) = c ^ (K - 1) * (1 + t / d) := by
    simp only [e1, ite_true, mul_one]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, show ∑ j, avec x k j * avec x k j = c from rfl, mul_assoc t, hp]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have e3 : ∑ i, ∑ j, dot (cV0 hard x k (Pi.single i 1)) (cV0 hard x k (Pi.single j 1)) ^ 2
      = (d : ℝ)⁻¹ ^ 2 * (c ^ (2 * (K - 1)) * (d + 2 * t + t ^ 2)) := by
    have h1 : ∀ i j, dot (cV0 hard x k (Pi.single i 1)) (cV0 hard x k (Pi.single j 1)) ^ 2
        = (d : ℝ)⁻¹ ^ 2 * (((c ^ (K - 1)) ^ 2 + 2 * c ^ (K - 1) * (t * c ^ (K - 2)) * (avec x k i * avec x k i)) * (if i = j then 1 else 0)
          + (t * c ^ (K - 2)) ^ 2 * ((avec x k i * avec x k i) * (avec x k j * avec x k j))) := fun i j => by
      rw [e1]
      split_ifs with h
      · subst h; ring
      · ring
    simp only [h1, ← Finset.mul_sum, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_mul, show ∑ j, avec x k j * avec x k j = c from rfl]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hp2, ← hp]
    ring
  rw [e2, e3]
  set P := c ^ (K - 1) with hP
  have hP0 : 0 ≤ P := pow_nonneg hc0 _
  have hi : 0 < (d : ℝ)⁻¹ := by positivity
  have hi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd0
  have h1 : (P * (1 + t / d) - 1) ^ 2 ≤ 2 * (P - 1) ^ 2 + 2 * (P * P) * (t ^ 2 * (d : ℝ)⁻¹) := by
    have h2 : (P * (1 + t / d) - 1) ^ 2 ≤ 2 * (P - 1) ^ 2 + 2 * (P * (t * (d : ℝ)⁻¹)) ^ 2 := by
      rw [div_eq_mul_inv]
      nlinarith [sq_nonneg ((P - 1) - P * (t * (d : ℝ)⁻¹))]
    have h3 : (P * (t * (d : ℝ)⁻¹)) ^ 2 ≤ (P * P) * (t ^ 2 * (d : ℝ)⁻¹) := by
      rw [show (P * (t * (d : ℝ)⁻¹)) ^ 2 = (P * P) * (t ^ 2 * (d : ℝ)⁻¹) * (d : ℝ)⁻¹ by ring]
      exact mul_le_of_le_one_right (by positivity) hi1
    linarith
  have h4 : (d : ℝ)⁻¹ ^ 2 * (P * P * (d + 2 * t + t ^ 2)) ≤ (P * P) * ((1 + 2 * t + t ^ 2) * (d : ℝ)⁻¹) := by
    have h5 : (d : ℝ)⁻¹ * (d + 2 * t + t ^ 2) ≤ 1 + 2 * t + t ^ 2 := by
      have h6 : (d : ℝ)⁻¹ * (d + 2 * t + t ^ 2) = 1 + (d : ℝ)⁻¹ * (2 * t + t ^ 2) := by field_simp; ring
      rw [h6]
      have := mul_le_of_le_one_left (by positivity : 0 ≤ 2 * t + t ^ 2) hi1
      linarith
    calc (d : ℝ)⁻¹ ^ 2 * (P * P * (d + 2 * t + t ^ 2)) = (P * P * (d : ℝ)⁻¹) * ((d : ℝ)⁻¹ * (d + 2 * t + t ^ 2)) := by ring
      _ ≤ (P * P * (d : ℝ)⁻¹) * (1 + 2 * t + t ^ 2) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  rw [hp2]
  have h7 : 2 * t ^ 2 + 2 * (1 + 2 * t + t ^ 2) ≤ 4 * (K : ℝ) ^ 2 := by nlinarith
  have h8 : 0 ≤ P * P * (d : ℝ)⁻¹ := by positivity
  have h9 := mul_le_mul_of_nonneg_left h7 h8
  calc _ ≤ 2 * (P - 1) ^ 2 + 2 * (P * P) * (t ^ 2 * (d : ℝ)⁻¹) + 2 * ((P * P) * ((1 + 2 * t + t ^ 2) * (d : ℝ)⁻¹)) := by linarith
    _ = 2 * (P - 1) ^ 2 + P * P * (d : ℝ)⁻¹ * (2 * t ^ 2 + 2 * (1 + 2 * t + t ^ 2)) := by ring
    _ ≤ 2 * (P - 1) ^ 2 + P * P * (d : ℝ)⁻¹ * (4 * (K : ℝ) ^ 2) := by linarith
    _ = _ := by ring

/-- **`|V_k|²` is close to one in mean square**, over hidden constants and sample. -/
theorem size_main (S : Big K b d κ) {s : ℝ} (hs : 0 < s) (hard : Bool) (k : Fin K) :
    ∫⁻ q, ENNReal.ofReal ((dot (vk hard q.1 q.2 k) (vk hard q.1 q.2 k) - 1) ^ 2) ∂(prior K d).prod (sampleLaw K b (pop 0))
      ≤ ENNReal.ofReal (2 * (s⁻¹ * (9 / (κ : ℝ) ^ 2) + 8 * ((K - 1 : ℕ) : ℝ) ^ 2 * s * (1 + 2 ^ (4 * (K - 1)) * gmom (4 * (K - 1))))
        + 4 * (K : ℝ) ^ 2 * (d : ℝ)⁻¹ * (2 ^ (2 * (K - 1)) * gmom (2 * (K - 1)))) := by
  have hb1 : 1 ≤ b := by exact_mod_cast S.b1
  rw [lint_split (((measurable_dot₂ (measurable_vk hard k) (measurable_vk hard k)).sub_const 1).pow_const 2).ennreal_ofReal]
  have B := ((((lenA_dev S k).cmul (inv_nonneg.2 hs.le)).add (((MBd.const (μ := gs (Ux K b d)) zero_le_one).add (lenA_mom S k (4 * (K - 1)))).cmul
    (c := 8 * ((K - 1 : ℕ) : ℝ) ^ 2 * s) (by positivity))).cmul (c := (2 : ℝ)) (by norm_num)).add
      ((lenA_mom S k (2 * (K - 1))).cmul (c := 4 * (K : ℝ) ^ 2 * (d : ℝ)⁻¹) (by positivity))
  refine (lintegral_mono fun q => ?_).trans B.fst.le
  have e1 : ∀ y : Hid K d → ℝ, dot (vk hard (y, vOf q) (xiOf q) k) (vk hard (y, vOf q) (xiOf q) k)
      = ∑ j, dot (cV0 hard (raw q) k (Pi.single j 1)) y ^ 2 := fun y =>
    Finset.sum_congr rfl fun j _ => by rw [← dot_single_left (vk hard (y, vOf q) (xiOf q) k), dot_vk S.hK hb1, shift_raw, sq]
  simp only [e1]
  rw [lint_quad]
  refine ENNReal.ofReal_le_ofReal ((quad_vk_le S.hK S.d1' hard (raw q) k).trans ?_)
  rw [lenA_raw]
  have h := pow_dev (lenA_nonneg k q.1) hs (K - 1)
  linarith

/-- **`|V_k|²` is close to one**: first `κ`, then `b`. -/
theorem size_main_ev (hK : 2 ≤ K) {ρ : ℝ} (hρ : 0 < ρ) : Ev fun _ κ b => ∀ (hard : Bool) (k : Fin K),
    ∫⁻ q, ENNReal.ofReal ((dot (vk hard q.1 q.2 k) (vk hard q.1 q.2 k) - 1) ^ 2) ∂(prior K (dim K b κ)).prod (sampleLaw K b (pop 0)) ≤ ENNReal.ofReal ρ := by
  have g1 := gmom_nonneg (4 * (K - 1)); have g2 := gmom_nonneg (2 * (K - 1))
  set M1 : ℝ := 8 * ((K - 1 : ℕ) : ℝ) ^ 2 * (1 + 2 ^ (4 * (K - 1)) * gmom (4 * (K - 1))) with hM1
  set M2 : ℝ := 4 * (K : ℝ) ^ 2 * (2 ^ (2 * (K - 1)) * gmom (2 * (K - 1))) with hM2
  have m1 : 0 ≤ M1 := by positivity
  have m2 : 0 ≤ M2 := by positivity
  set s : ℝ := ρ / (6 * (M1 + 1)) with hs
  have hs0 : 0 < s := by positivity
  refine ⟨1, one_pos, fun _ _ _ => ⟨max 1 ⌈54 / (s * ρ)⌉₊, fun κ hκ => ⟨max κ ⌈3 * M2 / ρ⌉₊, fun b hb hard k => ?_⟩⟩⟩
  have S : Big K b (dim K b κ) κ := ⟨hK, (le_max_left _ _).trans hκ, (le_max_left _ _).trans hb, dim_cast hK⟩
  refine (size_main S hs0 hard k).trans (ENNReal.ofReal_le_ofReal ?_)
  have hd := S.d1; have hb1 := S.b1; have hk1 := S.κ1
  have h1 : 2 * (s⁻¹ * (9 / (κ : ℝ) ^ 2)) ≤ ρ / 3 := by
    have h2 : 54 / (s * ρ) ≤ κ := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hκ)
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : (κ : ℝ) * (s * ρ) ≤ (κ : ℝ) ^ 2 * (s * ρ) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    rw [show 2 * (s⁻¹ * (9 / (κ : ℝ) ^ 2)) = 18 / (s * (κ : ℝ) ^ 2) by field_simp; ring, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h4 : 2 * (M1 * s) ≤ ρ / 3 := by
    rw [hs, show 2 * (M1 * (ρ / (6 * (M1 + 1)))) = ρ / 3 * (M1 / (M1 + 1)) by field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))
  have h5 : M2 * ((dim K b κ : ℕ) : ℝ)⁻¹ ≤ ρ / 3 := by
    have h6 : 3 * M2 / ρ ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hb)
    have h7 : (b : ℝ) ≤ (dim K b κ : ℕ) := le_trans (by nlinarith) S.bd
    rw [div_le_iff₀ hρ] at h6
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    nlinarith
  have e : 2 * (s⁻¹ * (9 / (κ : ℝ) ^ 2) + 8 * ((K - 1 : ℕ) : ℝ) ^ 2 * s * (1 + 2 ^ (4 * (K - 1)) * gmom (4 * (K - 1))))
        + 4 * (K : ℝ) ^ 2 * ((dim K b κ : ℕ) : ℝ)⁻¹ * (2 ^ (2 * (K - 1)) * gmom (2 * (K - 1)))
      = 2 * (s⁻¹ * (9 / (κ : ℝ) ^ 2)) + 2 * (M1 * s) + M2 * ((dim K b κ : ℕ) : ℝ)⁻¹ := by rw [hM1, hM2]; ring
  rw [e]; linarith

end Secret
