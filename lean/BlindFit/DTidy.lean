import BlindFit.DTrig
/-! # Deletion differences of the table learner: bounds on the table give bounds on the differences

Two properties of the table at the sample are used for every fold: a bound for the largest entry, and a bound for the
operator norm of the block that belongs to the fold. -/

open Finset

namespace BlindFit.BlkD

section Arr
variable {ι κ : Type*} [Fintype ι] [DecidableEq κ] {R : Finset κ} {u : ι → κ → ℝ} {s τ : ℝ}

/-- Every column has a small sum of squares. -/
theorem col_le (hop : ∀ c : κ → ℝ, ∑ i, (∑ r ∈ R, c r * u i r) ^ 2 ≤ s * ∑ r ∈ R, c r ^ 2) {r : κ} (hr : r ∈ R) :
    ∑ i, u i r ^ 2 ≤ s := by
  have h := hop (fun q => if q = r then 1 else 0)
  simpa [ite_mul, Finset.sum_ite_eq', hr] using h

omit [DecidableEq κ] in
/-- Every row has a small sum of squares. -/
theorem row_le (hs : 0 ≤ s) (hop : ∀ c : κ → ℝ, ∑ i, (∑ r ∈ R, c r * u i r) ^ 2 ≤ s * ∑ r ∈ R, c r ^ 2) (i : ι) :
    ∑ r ∈ R, u i r ^ 2 ≤ s := by
  have h := hop (u i)
  have h1 : (∑ r ∈ R, u i r * u i r) ^ 2 ≤ s * ∑ r ∈ R, u i r ^ 2 := by
    refine le_trans ?_ h
    exact Finset.single_le_sum (f := fun j => (∑ r ∈ R, u i r * u j r) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  simp only [← sq] at h1
  have h0 : 0 ≤ ∑ r ∈ R, u i r ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  by_contra hc
  push Not at hc
  nlinarith

/-- The two sums of the first-order expansion. -/
theorem ab_le (hτ : 0 ≤ τ) (hop : ∀ c : κ → ℝ, ∑ i, (∑ r ∈ R, c r * u i r) ^ 2 ≤ s * ∑ r ∈ R, c r ^ 2)
    (hmx : ∀ i, ∀ r ∈ R, u i r ^ 2 ≤ τ) (c : κ → ℝ) :
    ∑ i, ((∑ r ∈ R, c r * (1 - Real.cos (u i r))) ^ 2 + (∑ r ∈ R, c r * Real.sin (u i r)) ^ 2)
      ≤ (2 * s + 3 * (τ * R.card * s)) * ∑ r ∈ R, c r ^ 2 := by
  have h4 : ∑ i, ∑ r ∈ R, u i r ^ 4 ≤ τ * R.card * s := by
    rw [sum_comm]
    calc ∑ r ∈ R, ∑ i, u i r ^ 4 ≤ ∑ r ∈ R, τ * s := by
          refine sum_le_sum fun r hr => ?_
          calc ∑ i, u i r ^ 4 ≤ ∑ i, τ * u i r ^ 2 := sum_le_sum fun i _ => by
                have := hmx i r hr
                nlinarith [sq_nonneg (u i r)]
            _ = τ * ∑ i, u i r ^ 2 := by rw [mul_sum]
            _ ≤ τ * s := mul_le_mul_of_nonneg_left (col_le hop hr) hτ
      _ = τ * R.card * s := by rw [sum_const, nsmul_eq_mul]; ring
  have hC : 0 ≤ ∑ r ∈ R, c r ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have cs : ∀ (i : ι) (g : ℝ → ℝ), (∀ t, |g t| ≤ t ^ 2) →
      (∑ r ∈ R, c r * g (u i r)) ^ 2 ≤ (∑ r ∈ R, c r ^ 2) * ∑ r ∈ R, u i r ^ 4 := by
    intro i g hg
    refine (sum_mul_sq_le_sq_mul_sq R c fun r => g (u i r)).trans ?_
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_) hC
    rw [← sq_abs]
    calc |g (u i r)| ^ 2 ≤ (u i r ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hg _) 2
      _ = u i r ^ 4 := by ring
  have hi : ∀ i, (∑ r ∈ R, c r * (1 - Real.cos (u i r))) ^ 2 + (∑ r ∈ R, c r * Real.sin (u i r)) ^ 2
      ≤ 2 * (∑ r ∈ R, c r * u i r) ^ 2 + 3 * ((∑ r ∈ R, c r ^ 2) * ∑ r ∈ R, u i r ^ 4) := by
    intro i
    have h1 : (∑ r ∈ R, c r * (1 - Real.cos (u i r))) ^ 2 ≤ (∑ r ∈ R, c r ^ 2) * ∑ r ∈ R, u i r ^ 4 :=
      cs i (fun t => 1 - Real.cos t) fun t => (abs_one_sub_cos_le t).trans (by nlinarith [sq_nonneg t])
    have h2 : (∑ r ∈ R, c r * (Real.sin (u i r) - u i r)) ^ 2 ≤ (∑ r ∈ R, c r ^ 2) * ∑ r ∈ R, u i r ^ 4 :=
      cs i (fun t => Real.sin t - t) abs_sin_sub_self_le
    have h3 : ∑ r ∈ R, c r * Real.sin (u i r)
        = ∑ r ∈ R, c r * u i r + ∑ r ∈ R, c r * (Real.sin (u i r) - u i r) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun r _ => by ring
    rw [h3]
    nlinarith [sq_nonneg (∑ r ∈ R, c r * u i r - ∑ r ∈ R, c r * (Real.sin (u i r) - u i r))]
  calc _ ≤ ∑ i, (2 * (∑ r ∈ R, c r * u i r) ^ 2 + 3 * ((∑ r ∈ R, c r ^ 2) * ∑ r ∈ R, u i r ^ 4)) :=
        sum_le_sum fun i _ => hi i
    _ = 2 * ∑ i, (∑ r ∈ R, c r * u i r) ^ 2 + 3 * ((∑ r ∈ R, c r ^ 2) * ∑ i, ∑ r ∈ R, u i r ^ 4) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    _ ≤ 2 * (s * ∑ r ∈ R, c r ^ 2) + 3 * ((∑ r ∈ R, c r ^ 2) * (τ * R.card * s)) := by
        have h5 := hop c
        have h6 := mul_le_mul_of_nonneg_left h4 hC
        linarith
    _ = _ := by ring

/-- First-order differences. -/
theorem first_arr (hτ : 0 ≤ τ) (hop : ∀ c : κ → ℝ, ∑ i, (∑ r ∈ R, c r * u i r) ^ 2 ≤ s * ∑ r ∈ R, c r ^ 2)
    (hmx : ∀ i, ∀ r ∈ R, u i r ^ 2 ≤ τ) (c : κ → ℝ) (f : ι → ℝ) :
    ∑ i, (∑ r ∈ R, c r * (Real.sin (f i) - Real.sin (f i - u i r))) ^ 2
      ≤ (2 * s + 3 * (τ * R.card * s)) * ∑ r ∈ R, c r ^ 2 :=
  (sum_le_sum fun i _ => sum_first_sq_le R c (u i) (f i)).trans (ab_le hτ hop hmx c)

/-- Second-order differences. -/
theorem second_arr (hs : 0 ≤ s) (hτ : 0 ≤ τ)
    (hop : ∀ c : κ → ℝ, ∑ i, (∑ r ∈ R, c r * u i r) ^ 2 ≤ s * ∑ r ∈ R, c r ^ 2)
    (hmx : ∀ i, ∀ r ∈ R, u i r ^ 2 ≤ τ) (c : κ → ℝ) (f : ι → ℝ) :
    ∑ i, ∑ q ∈ R, (∑ r ∈ R.erase q, c r * (Real.sin (f i) - Real.sin (f i - u i q) - Real.sin (f i - u i r)
        + Real.sin (f i - u i q - u i r))) ^ 2
      ≤ (2 * s * (2 * s + 3 * (τ * R.card * s)) + 2 * (τ * s)) * ∑ r ∈ R, c r ^ 2 := by
  set ab : ι → ℝ := fun i =>
    (∑ r ∈ R, c r * (1 - Real.cos (u i r))) ^ 2 + (∑ r ∈ R, c r * Real.sin (u i r)) ^ 2 with hab
  have hab0 : ∀ i, 0 ≤ ab i := fun i => by positivity
  have h1 : ∀ i, ∀ q ∈ R, (∑ r ∈ R.erase q, c r * (Real.sin (f i) - Real.sin (f i - u i q) - Real.sin (f i - u i r)
        + Real.sin (f i - u i q - u i r))) ^ 2 ≤ 2 * (ab i * u i q ^ 2) + 2 * (τ * (c q ^ 2 * u i q ^ 2)) := by
    intro i q hq
    rw [sum_erase_eq_sub hq]
    have hX := sum_second_sq_le R c (u i) (f i) (u i q)
    have hY : (c q * (Real.sin (f i) - Real.sin (f i - u i q) - Real.sin (f i - u i q)
        + Real.sin (f i - u i q - u i q))) ^ 2 ≤ τ * (c q ^ 2 * u i q ^ 2) := by
      have hd := pow_le_pow_left₀ (abs_nonneg _) (abs_diag_le (f i) (u i q)) 2
      rw [sq_abs] at hd
      rw [mul_pow]
      calc _ ≤ c q ^ 2 * (u i q ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hd (sq_nonneg _)
        _ = u i q ^ 2 * (c q ^ 2 * u i q ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hmx i q hq) (by positivity)
    generalize ∑ r ∈ R, c r * (Real.sin (f i) - Real.sin (f i - u i q) - Real.sin (f i - u i r)
        + Real.sin (f i - u i q - u i r)) = X at hX ⊢
    generalize c q * (Real.sin (f i) - Real.sin (f i - u i q) - Real.sin (f i - u i q)
        + Real.sin (f i - u i q - u i q)) = Y at hY ⊢
    have hX' : X ^ 2 ≤ ab i * u i q ^ 2 := by rw [mul_comm]; exact hX
    nlinarith [sq_nonneg (X + Y)]
  have hrow := row_le hs hop
  calc _ ≤ ∑ i, ∑ q ∈ R, (2 * (ab i * u i q ^ 2) + 2 * (τ * (c q ^ 2 * u i q ^ 2))) :=
        sum_le_sum fun i _ => sum_le_sum fun q hq => h1 i q hq
    _ = 2 * ∑ i, ab i * ∑ q ∈ R, u i q ^ 2 + 2 * (τ * ∑ q ∈ R, c q ^ 2 * ∑ i, u i q ^ 2) := by
        simp only [sum_add_distrib, mul_sum]
        congr 1
        rw [sum_comm]
    _ ≤ 2 * ∑ i, ab i * s + 2 * (τ * ∑ q ∈ R, c q ^ 2 * s) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hrow i) (hab0 i)) (by norm_num)) ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun q hq =>
          mul_le_mul_of_nonneg_left (col_le hop hq) (sq_nonneg _)) hτ) (by norm_num)
    _ = 2 * s * ∑ i, ab i + 2 * (τ * s) * ∑ q ∈ R, c q ^ 2 := by
        rw [← sum_mul, ← sum_mul]; ring
    _ ≤ 2 * s * ((2 * s + 3 * (τ * R.card * s)) * ∑ r ∈ R, c r ^ 2) + 2 * (τ * s) * ∑ q ∈ R, c q ^ 2 := by
        have := mul_le_mul_of_nonneg_left (ab_le hτ hop hmx c) (by positivity : 0 ≤ 2 * s)
        linarith
    _ = _ := by ring

end Arr

variable {N K b : ℕ}

/-- The training rows of fold `k`. -/
abbrev tr (k : Fin K) : Finset (CVNet.Pt K b) := univ.filter fun r : CVNet.Pt K b => r.1 ≠ k

/-- Removal of one more training row. -/
theorem fit_insert (n : ℝ) (G : Tab N) (x : CVNet.Pt K b → Fin N) {k : Fin K} {B : Finset (CVNet.Pt K b)}
    {r : CVNet.Pt K b} (hr : r.1 ≠ k) (hB : r ∉ B) (a : Fin N) :
    fit n G (rows x k (insert r B)) a = fit n G (rows x k B) a - G a (x r) / √n := by
  rw [fit_rows, fit_rows, ← sub_div]
  congr 1
  rw [eq_sub_iff_add_eq]
  have h : univ.filter (fun p : CVNet.Pt K b => p.1 ≠ k ∧ p ∉ B)
      = insert r (univ.filter fun p : CVNet.Pt K b => p.1 ≠ k ∧ p ∉ insert r B) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_insert, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : p = r
      · exact Or.inl h3
      · exact Or.inr ⟨h1, h3, h2⟩
    · rintro (rfl | ⟨h1, -, h2⟩)
      · exact ⟨hr, hB⟩
      · exact ⟨h1, h2⟩
  rw [h, sum_insert (by simp), add_comm]

/-- **Bounds on the table give bounds on the deletion differences.** -/
theorem tidy_of_bounds {G : Tab N} {x : CVNet.Pt K b → Fin N} {lg : ℝ} (hlg : 1 ≤ lg) (hn : 1 ≤ (K : ℝ) * b)
    (hmx : ∀ (k : Fin K) (i : Fin b) (r : CVNet.Pt K b), r.1 ≠ k → G (x (k, i)) (x r) ^ 2 ≤ 48 * lg)
    (hop : ∀ (k : Fin K) (c : CVNet.Pt K b → ℝ),
      ∑ i : Fin b, (∑ r ∈ tr k, c r * G (x (k, i)) (x r)) ^ 2 ≤ 224 * ((K : ℝ) * b) * ∑ r ∈ tr k, c r ^ 2) :
    Tidy G (4000 * √lg) x := by
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  have hsn : 0 < √n := Real.sqrt_pos.2 hn0
  have hlg0 : 0 ≤ lg := by linarith
  have hℓ2 : (4000 * √lg) ^ 2 = 16000000 * lg := by rw [mul_pow, Real.sq_sqrt hlg0]; norm_num
  set u : Fin K → Fin b → CVNet.Pt K b → ℝ := fun k i r => G (x (k, i)) (x r) / √n with hu
  set τ : ℝ := 48 * lg / n with hτd
  have hτ : 0 ≤ τ := by positivity
  have hmx' : ∀ (k : Fin K) (i : Fin b), ∀ r ∈ (tr k : Finset (CVNet.Pt K b)), u k i r ^ 2 ≤ τ := by
    intro k i r hr
    rw [hu, hτd]
    simp only [div_pow, Real.sq_sqrt hn0.le]
    exact div_le_div_of_nonneg_right (hmx k i r (mem_filter.1 hr).2) hn0.le
  have hop' : ∀ (k : Fin K) (c : CVNet.Pt K b → ℝ),
      ∑ i : Fin b, (∑ r ∈ tr k, c r * u k i r) ^ 2 ≤ 224 * ∑ r ∈ tr k, c r ^ 2 := by
    intro k c
    have e : ∀ i : Fin b, (∑ r ∈ tr k, c r * u k i r) ^ 2 = (∑ r ∈ tr k, c r * G (x (k, i)) (x r)) ^ 2 / n := by
      intro i
      have : ∑ r ∈ tr k, c r * u k i r = (∑ r ∈ tr k, c r * G (x (k, i)) (x r)) / √n := by
        rw [sum_div]; exact sum_congr rfl fun r _ => by rw [hu]; ring
      rw [this, div_pow, Real.sq_sqrt hn0.le]
    simp only [e]
    rw [← sum_div, div_le_iff₀ hn0]
    refine (hop k c).trans (le_of_eq ?_)
    ring
  have hcard : ∀ k : Fin K, τ * ((tr k : Finset (CVNet.Pt K b)).card : ℝ) ≤ 48 * lg := by
    intro k
    have h1 : ((tr k : Finset (CVNet.Pt K b)).card : ℝ) ≤ n := by
      have := card_le_univ (tr k : Finset (CVNet.Pt K b))
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
      rw [hnd]; exact_mod_cast this
    calc τ * _ ≤ τ * n := mul_le_mul_of_nonneg_left h1 hτ
      _ = 48 * lg := by rw [hτd]; field_simp
  have hτle : τ ≤ 48 * lg := by
    rw [hτd, div_le_iff₀ hn0]; nlinarith
  -- the weights without the rows that have been removed already
  have hc' : ∀ (k : Fin K) (B : Finset (CVNet.Pt K b)) (c : CVNet.Pt K b → ℝ),
      ∑ r ∈ tr k, (if r ∈ B then 0 else c r) ^ 2 ≤ ∑ r ∈ tr k, c r ^ 2 := by
    intro k B c
    refine sum_le_sum fun r _ => ?_
    split_ifs
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
    · exact le_rfl
  have hloss : ∀ (k : Fin K) (i : Fin b) (B : Finset (CVNet.Pt K b)),
      (look K b G).loss x (k, i) B = Real.sin (fit n G (rows x k B) (x (k, i))) := fun _ _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, i⟩ j B hj
    have hj' : j.1 ≠ k := fun h => hj h.symm
    have hR : 0 ≤ 4000 * √lg / √n := by positivity
    by_cases hB : j ∈ B
    · rw [insert_eq_of_mem hB, sub_self, abs_zero]; exact hR
    · rw [hloss, hloss, fit_insert n G x hj' hB]
      refine (abs_step_le _ _).trans ?_
      rw [abs_div, abs_of_pos hsn]
      refine div_le_div_of_nonneg_right ?_ hsn.le
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [hℓ2]
      nlinarith [hmx k i j hj']
  · intro k B c
    have e : ∀ i : Fin b, ∑ r ∈ tr k, c r * ((look K b G).loss x (k, i) B - (look K b G).loss x (k, i) (insert r B))
        = ∑ r ∈ tr k, (if r ∈ B then 0 else c r) * (Real.sin (fit n G (rows x k B) (x (k, i)))
            - Real.sin (fit n G (rows x k B) (x (k, i)) - u k i r)) := by
      intro i
      refine sum_congr rfl fun r hr => ?_
      by_cases hB : r ∈ B
      · rw [insert_eq_of_mem hB, sub_self, mul_zero, ite_eq_left hB, zero_mul]
      · rw [ite_eq_right hB, hloss, hloss, fit_insert n G x (mem_filter.1 hr).2 hB]
    rw [sum_congr rfl fun i _ => congrArg (· ^ 2) (e i)]
    refine (first_arr hτ (hop' k) (hmx' k) _ _).trans ?_
    rw [hℓ2]
    have h1 := hcard k
    refine mul_le_mul ?_ (hc' k B c) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    nlinarith
  · intro k B c
    have e : ∀ i : Fin b, ∀ q ∈ (tr k : Finset (CVNet.Pt K b)),
        (∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k ∧ r ≠ q), c r *
          ((look K b G).loss x (k, i) B - (look K b G).loss x (k, i) (insert q B)
            - (look K b G).loss x (k, i) (insert r B) + (look K b G).loss x (k, i) (insert r (insert q B)))) ^ 2
        ≤ (∑ r ∈ (tr k).erase q, (if r ∈ B then 0 else c r) * (Real.sin (fit n G (rows x k B) (x (k, i)))
            - Real.sin (fit n G (rows x k B) (x (k, i)) - u k i q)
            - Real.sin (fit n G (rows x k B) (x (k, i)) - u k i r)
            + Real.sin (fit n G (rows x k B) (x (k, i)) - u k i q - u k i r))) ^ 2 := by
      intro i q hq
      have hq' : q.1 ≠ k := (mem_filter.1 hq).2
      by_cases hqB : q ∈ B
      · have : ∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k ∧ r ≠ q), c r *
          ((look K b G).loss x (k, i) B - (look K b G).loss x (k, i) (insert q B)
            - (look K b G).loss x (k, i) (insert r B) + (look K b G).loss x (k, i) (insert r (insert q B))) = 0 := by
          refine sum_eq_zero fun r _ => ?_
          rw [insert_eq_of_mem hqB]; ring
        rw [this, zero_pow two_ne_zero]
        exact sq_nonneg _
      · refine le_of_eq (congrArg (· ^ 2) ?_)
        have hs : univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k ∧ r ≠ q) = (tr k).erase q := by
          ext r; simp [and_comm]
        rw [hs]
        refine sum_congr rfl fun r hr => ?_
        obtain ⟨hrq, hr2⟩ := mem_erase.1 hr
        have hr' : r.1 ≠ k := (mem_filter.1 hr2).2
        by_cases hB : r ∈ B
        · rw [insert_eq_of_mem hB, insert_eq_of_mem (mem_insert_of_mem hB), ite_eq_left hB]; ring
        · have hrB : r ∉ insert q B := by
            rw [mem_insert, not_or]; exact ⟨hrq, hB⟩
          rw [ite_eq_right hB, hloss, hloss, hloss, hloss, fit_insert n G x hr' hrB, fit_insert n G x hr' hB,
            fit_insert n G x hq' hqB]
    refine (sum_le_sum fun i _ => sum_le_sum fun q hq => e i q hq).trans ?_
    refine (second_arr (by norm_num) hτ (hop' k) (hmx' k) _ _).trans ?_
    rw [hℓ2]
    have h1 := hcard k
    refine mul_le_mul ?_ (hc' k B c) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    nlinarith

end BlindFit.BlkD
