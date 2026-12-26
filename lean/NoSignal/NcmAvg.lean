import NoSignal.NcmDet

/-! Nearest class mean: average over the labels, for fixed features. -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory NetPrice

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

lemma avg_sg_sg (i j : ι) : avg (fun s : ι → Bool => sg (s i) * sg (s j)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl]
    have : ∀ s : ι → Bool, sg (s i) * sg (s i) = 1 := fun s => by cases s i <;> norm_num [sg]
    simp_rw [this]; exact avg_const 1
  · rw [ite_eq_right h]
    refine avg_sg_mul_eq_zero i (fun s => sg (s j)) fun s b => ?_
    show sg (Function.update s i b j) = sg (s j)
    rw [Function.update_of_ne (Ne.symm h)]

/-- orthogonality of the labels -/
lemma avg_lin_sq (S : Finset ι) (c : ι → ℝ) :
    avg (fun s : ι → Bool => (∑ j ∈ S, c j * sg (s j)) ^ 2) = ∑ j ∈ S, c j ^ 2 := by
  have e : ∀ s : ι → Bool, (∑ j ∈ S, c j * sg (s j)) ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, c i * c j * (sg (s i) * sg (s j)) := by
    intro s; rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [avg_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [avg_sum]
  simp_rw [avg_const_mul, avg_sg_sg]
  simp [hi, sq]

lemma avg_sum_sg_sq (S : Finset ι) :
    avg (fun s : ι → Bool => (∑ j ∈ S, sg (s j)) ^ 2) = #S := by
  have h := avg_lin_sq S fun _ => (1:ℝ)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  exact h

lemma dot_vS (S : Finset ι) (X : ι → Fin p → ℝ) (y : ι → ℝ) (u : Fin p → ℝ) :
    dot (vS S X y) u = ∑ j ∈ S, dot (X j) u * y j := by
  unfold dot vS
  simp_rw [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

/-- the terms of the row bound that do not need the small ball estimate -/
noncomputable def restN (S : Finset ι) (t : ℝ) (X : ι → Fin p → ℝ) (x : Fin p → ℝ) : ℝ :=
  16 / #S + 36 / (#S * t ^ 2) * dot (vS S X fun _ => 1) x ^ 2 +
    144 / ((#S : ℝ) ^ 2 * t ^ 2) * (∑ j ∈ S, dot (X j) (vS S X fun _ => 1) ^ 2) +
    24 / ((#S : ℝ) ^ 2 * t) * avg (fun s : ι → Bool => |∑ j ∈ S, sg (s j)| *
      (dot (vS S X fun j => sg (s j)) (vS S X fun j => sg (s j)) +
        dot (vS S X fun _ => 1) (vS S X fun _ => 1)))

lemma restN_nonneg (S : Finset ι) {t : ℝ} (ht : 0 < t) (X : ι → Fin p → ℝ) (x : Fin p → ℝ) :
    0 ≤ restN S t X x := by
  have h : 0 ≤ avg (fun s : ι → Bool => |∑ j ∈ S, sg (s j)| *
      (dot (vS S X fun j => sg (s j)) (vS S X fun j => sg (s j)) +
        dot (vS S X fun _ => 1) (vS S X fun _ => 1))) :=
    avg_nonneg fun s => mul_nonneg (abs_nonneg _) (add_nonneg (dot_self_nonneg' _) (dot_self_nonneg' _))
  unfold restN; positivity

lemma avg_row_le (S : Finset ι) (hL : 0 < (#S : ℝ)) (X : ι → Fin p → ℝ) (x : Fin p → ℝ)
    {t : ℝ} (ht : 0 < t) :
    avg (fun s : ι → Bool => (sgn (ncmScore S X x fun j => sg (s j)) -
        sgn (dot (vS S X fun j => sg (s j)) x)) ^ 2) ≤
      4 * avg (fun s : ι → Bool => if |dot (vS S X fun j => sg (s j)) x| ≤ t then (1:ℝ) else 0) +
        restN S t X x := by
  set L : ℝ := (#S : ℝ) with hLd
  set a := dot (vS S X fun _ => 1) x with ha
  have e : ∀ s : ι → Bool, 4 * (4 * (∑ j ∈ S, sg (s j)) ^ 2 / L ^ 2 +
        (if |dot (vS S X fun j => sg (s j)) x| ≤ t then 1 else 0) +
        9 * ((∑ j ∈ S, sg (s j)) / L * a) ^ 2 / t ^ 2 +
        9 * (2 / L * dot (vS S X fun j => sg (s j)) (vS S X fun _ => 1)) ^ 2 / t ^ 2 +
        3 * (2 * |∑ j ∈ S, sg (s j)| / L ^ 2 * (dot (vS S X fun j => sg (s j)) (vS S X fun j => sg (s j)) +
            dot (vS S X fun _ => 1) (vS S X fun _ => 1))) / t) =
      (16 / L ^ 2 + 36 / (L ^ 2 * t ^ 2) * a ^ 2) * (∑ j ∈ S, sg (s j)) ^ 2 +
      4 * (if |dot (vS S X fun j => sg (s j)) x| ≤ t then 1 else 0) +
      144 / (L ^ 2 * t ^ 2) * (∑ j ∈ S, dot (X j) (vS S X fun _ => 1) * sg (s j)) ^ 2 +
      24 / (L ^ 2 * t) * (|∑ j ∈ S, sg (s j)| *
        (dot (vS S X fun j => sg (s j)) (vS S X fun j => sg (s j)) +
          dot (vS S X fun _ => 1) (vS S X fun _ => 1))) := by
    intro s
    rw [dot_vS S X (fun j => sg (s j)) (vS S X fun _ => 1)]
    field_simp
    ring
  calc _ ≤ avg (fun s : ι → Bool => 4 * (4 * (∑ j ∈ S, sg (s j)) ^ 2 / L ^ 2 +
        (if |dot (vS S X fun j => sg (s j)) x| ≤ t then 1 else 0) +
        9 * ((∑ j ∈ S, sg (s j)) / L * a) ^ 2 / t ^ 2 +
        9 * (2 / L * dot (vS S X fun j => sg (s j)) (vS S X fun _ => 1)) ^ 2 / t ^ 2 +
        3 * (2 * |∑ j ∈ S, sg (s j)| / L ^ 2 * (dot (vS S X fun j => sg (s j)) (vS S X fun j => sg (s j)) +
            dot (vS S X fun _ => 1) (vS S X fun _ => 1))) / t)) :=
        avg_mono fun s => ncm_row_bound S X x (fun j => sg (s j)) hL ht
    _ = _ := by
        simp_rw [e]
        rw [avg_add, avg_add, avg_add, avg_const_mul, avg_const_mul, avg_const_mul, avg_const_mul,
          avg_sum_sg_sq, avg_lin_sq]
        unfold restN
        rw [← hLd, ← ha]
        field_simp
        ring

/-- small ball for a good row -/
lemma avg_small_ball {h : ι → ι → ℝ} {i : ι} {s0 η τ : ℝ} (hs : 0 < s0) (hτ : 0 < τ)
    (hv : s0 / 2 ≤ ∑ m, h i m ^ 2) (hη : ∀ l, |nrm h i l| ≤ η) :
    avg (fun s : ι → Bool => if |∑ j, h i j * sg (s j)| ≤ τ * √(s0 / 2) then (1:ℝ) else 0) ≤
      2 * (τ * √(2 * Real.pi) / 2 + 3 * η ^ 2 / τ ^ 4) := by
  have hv0 : 0 < ∑ m, h i m ^ 2 := by linarith
  have h1 : ∑ l, nrm h i l ^ 2 = 1 := by
    simp_rw [nrm_sq]; rw [← sum_div]; exact div_self hv0.ne'
  calc _ ≤ avg (fun s => 2 * (τ ^ 2 / (τ ^ 2 + lin (nrm h i) s ^ 2))) := by
        refine avg_mono fun s => ?_
        have hp : 0 ≤ 2 * (τ ^ 2 / (τ ^ 2 + lin (nrm h i) s ^ 2)) := by positivity
        split_ifs with hg
        · have e : lin (nrm h i) s = (∑ j, h i j * sg (s j)) / √(∑ m, h i m ^ 2) := by
            unfold lin nrm; rw [sum_div]; exact sum_congr rfl fun l _ => by ring
          have h2 : lin (nrm h i) s ^ 2 ≤ τ ^ 2 := by
            rw [e, div_pow, Real.sq_sqrt hv0.le, div_le_iff₀ hv0]
            calc _ = |∑ j, h i j * sg (s j)| ^ 2 := (sq_abs _).symm
              _ ≤ (τ * √(s0 / 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hg 2
              _ = τ ^ 2 * (s0 / 2) := by rw [mul_pow, Real.sq_sqrt (by positivity)]
              _ ≤ _ := by gcongr
          have h3 : 0 < τ ^ 2 := by positivity
          rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
          linarith
        · exact hp
    _ = 2 * avg (fun s => τ ^ 2 / (τ ^ 2 + lin (nrm h i) s ^ 2)) := avg_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (avg_lorentz_le hτ hη h1) (by norm_num)

/-- `card_bad_le` with the lower bound on the row norm kept -/
lemma card_bad_le' {h : ι → ι → ℝ} {s : ℝ} (hs : 0 < s) {η : ℝ} (hη : 0 < η) :
    ∃ G : Finset ι, (∀ i ∈ G, s / 2 ≤ ∑ m, h i m ^ 2 ∧ ∀ l, |nrm h i l| ≤ η) ∧
      (#(univ \ G) : ℝ) ≤ 4 * ∑ i, devV h s i + 4 / η ^ 4 * ∑ i, devD h s i := by
  classical
  refine ⟨univ.filter fun i => s / 2 ≤ ∑ m, h i m ^ 2 ∧ devD h s i ≤ η ^ 4 / 4, fun i hi => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
    have hv : 0 < ∑ m, h i m ^ 2 := by linarith
    refine ⟨h1, fun l => ?_⟩
    refine abs_le_of_sq_le_sq ?_ hη.le
    rw [nrm_sq, div_le_iff₀ hv]
    have h3 : h i l ^ 4 / s ^ 2 ≤ η ^ 4 / 4 := by
      refine le_trans ?_ h2
      unfold devD
      gcongr
      exact single_le_sum (f := fun j => h i j ^ 4) (fun j _ => by positivity) (mem_univ l)
    have h4 : h i l ^ 2 ≤ η ^ 2 / 2 * s := by
      rw [div_le_iff₀ (by positivity)] at h3
      refine le_of_sq_le_sq ?_ (by positivity)
      calc (h i l ^ 2) ^ 2 = h i l ^ 4 := by ring
        _ ≤ η ^ 4 / 4 * s ^ 2 := h3
        _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg η)]
  · have h5 : ∀ i ∈ univ \ (univ.filter fun i => s / 2 ≤ ∑ m, h i m ^ 2 ∧ devD h s i ≤ η ^ 4 / 4),
        (1:ℝ) ≤ 4 * devV h s i + 4 / η ^ 4 * devD h s i := by
      intro i hi
      have hi' : ¬ (s / 2 ≤ ∑ m, h i m ^ 2 ∧ devD h s i ≤ η ^ 4 / 4) := by
        simpa using (mem_sdiff.1 hi).2
      have hD := devD_nonneg h s i
      have hV := devV_nonneg h s i
      have hη4 : 0 < η ^ 4 := by positivity
      by_cases h6 : s / 2 ≤ ∑ m, h i m ^ 2
      · have h7 : η ^ 4 / 4 < devD h s i := by
          by_contra h8; exact hi' ⟨h6, not_lt.1 h8⟩
        have h8 : 4 / η ^ 4 * (η ^ 4 / 4) ≤ 4 / η ^ 4 * devD h s i :=
          mul_le_mul_of_nonneg_left h7.le (by positivity)
        have h9 : 4 / η ^ 4 * (η ^ 4 / 4) = 1 := by field_simp
        linarith
      · have := one_le_devV hs (not_le.1 h6)
        have h8 : 0 ≤ 4 / η ^ 4 * devD h s i := by positivity
        linarith
    have h6 : ∑ i ∈ univ \ (univ.filter fun i => s / 2 ≤ ∑ m, h i m ^ 2 ∧ devD h s i ≤ η ^ 4 / 4),
        (1:ℝ) ≤ ∑ i, (4 * devV h s i + 4 / η ^ 4 * devD h s i) :=
      (sum_le_sum h5).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        add_nonneg (mul_nonneg (by norm_num) (devV_nonneg h s i))
          (mul_nonneg (by positivity) (devD_nonneg h s i)))
    rw [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, ← mul_sum, ← mul_sum] at h6
    exact h6

end NoSignal
