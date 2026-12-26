import NoSignal.Core

/-! # The second moment of the signed sum, with the smoothing level chosen -/

namespace NoSignal
open Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- the bound before the smoothing level is chosen -/
theorem avg_bound_delta [Nonempty ι] {fold : ι → κ} {w : ι → ι → ℝ}
    (hw : ∀ i j, fold i = fold j → w i j = 0)
    (hle : ∀ i, ∑ m, w i m ^ 2 ≤ 1) {G : Finset ι} (hG1 : ∀ i ∈ G, ∑ m, w i m ^ 2 = 1) {η : ℝ}
    (hGη : ∀ i ∈ G, ∀ l, |w i l| ≤ η) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    |avg (fun s => (∑ i, sg (s i) * pred w i s) ^ 2) / Fintype.card ι - 1 -
        2 / Real.pi * (mainAll w / Fintype.card ι)| ≤
      (smo η δ + #(univ \ G) / Fintype.card ι) +
      2 * Fintype.card κ * √(smo η δ + #(univ \ G) / Fintype.card ι) +
      21 * η ^ 2 / δ ^ 6 + 2 * δ * Fintype.card κ +
      2 / Real.pi * (2 * √(#(univ \ G) / Fintype.card ι * Fintype.card κ)) := by
  have h1 := core_good hw hle hG1 hGη hδ hδ1
  have h2 := abs_mainAll_sub_mainG hw hle G
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hq := smo_nonneg (η := η) hδ
  have hpi := Real.pi_pos
  set n : ℝ := (Fintype.card ι : ℝ)
  set K : ℝ := (Fintype.card κ : ℝ)
  set m : ℝ := (#(univ \ G) : ℝ)
  have hm : 0 ≤ m := by positivity
  have hK : 0 ≤ K := by positivity
  set V := avg (fun s => (∑ i, sg (s i) * pred w i s) ^ 2)
  have e1 : √n * √(n * smo η δ + m) = n * √(smo η δ + m / n) := by
    have : n * smo η δ + m = n * (smo η δ + m / n) := by field_simp
    rw [this, Real.sqrt_mul hn.le, ← mul_assoc, Real.mul_self_sqrt hn.le]
  have e2 : √(m * K) * √n = n * √(m / n * K) := by
    have : m * K = n * (m / n * K) := by field_simp
    rw [this, Real.sqrt_mul hn.le, mul_right_comm, Real.mul_self_sqrt hn.le]
  rw [e1] at h1
  rw [e2] at h2
  have h3 : |V - n - 2 / Real.pi * mainAll w| ≤
      ((n * smo η δ + m) + 2 * K * (n * √(smo η δ + m / n)) + n * (21 * η ^ 2 / δ ^ 6) +
        2 * δ * (n * K)) + 2 / Real.pi * (2 * (n * √(m / n * K))) := by
    have e : V - n - 2 / Real.pi * mainAll w = (V - n - 2 / Real.pi * mainG G w) -
        2 / Real.pi * (mainAll w - mainG G w) := by ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add h1 ?_)
    rw [abs_mul, abs_of_pos (by positivity)]
    gcongr
  have e3 : V / n - 1 - 2 / Real.pi * (mainAll w / n) = (V - n - 2 / Real.pi * mainAll w) / n := by
    field_simp
  rw [e3, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine h3.trans (le_of_eq ?_)
  field_simp

/-- **finite-sample bound in average form**: `ε` is the fraction of bad rows, `η` the largest
normalized weight on the good rows -/
theorem avg_bound [Nonempty ι] (hK : 2 ≤ Fintype.card κ) {fold : ι → κ} {w : ι → ι → ℝ}
    (hw : ∀ i j, fold i = fold j → w i j = 0)
    (hle : ∀ i, ∑ m, w i m ^ 2 ≤ 1) {G : Finset ι} (hG1 : ∀ i ∈ G, ∑ m, w i m ^ 2 = 1) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hGη : ∀ i ∈ G, ∀ l, |w i l| ≤ η) :
    |avg (fun s => (∑ i, sg (s i) * pred w i s) ^ 2) / Fintype.card ι - 1 -
        2 / Real.pi * (mainAll w / Fintype.card ι)| ≤
      21 * Fintype.card κ * √(#(univ \ G) / Fintype.card ι + η ^ (1 / 4 : ℝ)) := by
  set δ : ℝ := η ^ (1 / 4 : ℝ) with hδdef
  have hδ : 0 < δ := Real.rpow_pos_of_pos hη _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hη.le hη1 (by norm_num)
  have hδ4 : δ ^ 4 = η := by
    rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_mul hη.le]; norm_num
  refine (avg_bound_delta hw hle hG1 hGη hδ hδ1).trans ?_
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hmn : (#(univ \ G) : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast card_le_univ _
  set K : ℝ := (Fintype.card κ : ℝ)
  have hK2 : (2:ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hK
  change (2:ℝ) ≤ K at hK2
  set ε : ℝ := (#(univ \ G) : ℝ) / Fintype.card ι with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := (div_le_one hn).2 hmn
  set R : ℝ := √(ε + δ) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = ε + δ := Real.sq_sqrt (by positivity)
  have hpi3 := Real.pi_gt_d2
  have hpi4 := Real.pi_lt_d2
  have hpi := Real.pi_pos
  have a1 : δ ≤ R := by
    rw [hR]; apply Real.le_sqrt_of_sq_le; nlinarith
  have a2 : ε ≤ R := by
    rw [hR]; apply Real.le_sqrt_of_sq_le; nlinarith
  have a3 : δ ^ 2 ≤ R := by nlinarith
  have hs : √(2 * Real.pi) ≤ 2.6 := by
    rw [show (2.6:ℝ) = √(2.6 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsmo : smo η δ ≤ 4.3 * δ := by
    unfold smo
    have e : 3 * η ^ 2 / δ ^ 4 = 3 * δ ^ 4 := by rw [← hδ4]; field_simp
    rw [e]
    have h1 : δ ^ 4 ≤ δ := by
      calc δ ^ 4 ≤ δ ^ 1 := pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
        _ = δ := pow_one δ
    nlinarith
  have b1 : smo η δ + ε ≤ 5.3 * R := by nlinarith
  have b2 : √(smo η δ + ε) ≤ 2.1 * R := by
    rw [show 2.1 * R = √((2.1 * R) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, hRsq]
    nlinarith
  have b3 : 21 * η ^ 2 / δ ^ 6 ≤ 21 * R := by
    have e : 21 * η ^ 2 / δ ^ 6 = 21 * δ ^ 2 := by rw [← hδ4]; field_simp
    rw [e]; linarith
  have b4 : 2 / Real.pi * (2 * √(ε * K)) ≤ 1.3 * (√K * R) := by
    have h1 : √(ε * K) ≤ √K * R := by
      rw [mul_comm ε K, Real.sqrt_mul (by positivity)]
      have h0 : √ε ≤ R := Real.sqrt_le_sqrt (by linarith)
      exact mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg _)
    have h2 : 2 / Real.pi ≤ 0.65 := by
      rw [div_le_iff₀ hpi]; linarith
    calc _ ≤ 0.65 * (2 * (√K * R)) := by gcongr
      _ = _ := by ring
  have b5 : √K ≤ 0.75 * K := by
    rw [show 0.75 * K = √((0.75 * K) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    nlinarith
  have b6 : 2 * K * √(smo η δ + ε) ≤ 2 * K * (2.1 * R) := by gcongr
  have b7 : 2 * δ * K ≤ 2 * R * K := by gcongr
  have b8 : √K * R ≤ 0.75 * K * R := by gcongr
  have b9 : 2 * R ≤ K * R := by gcongr
  calc _ ≤ 5.3 * R + 2 * K * (2.1 * R) + 21 * R + 2 * R * K + 1.3 * (√K * R) := by gcongr
    _ ≤ 21 * K * R := by nlinarith

end NoSignal
