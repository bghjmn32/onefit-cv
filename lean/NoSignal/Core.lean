import NoSignal.PairBound
import NoSignal.Weights
import NoSignal.Stab

/-! # The main term on good rows, and the effect of bad rows -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- the smoothing error of one row -/
noncomputable def smo (η δ : ℝ) : ℝ := δ * √(2 * Real.pi) / 2 + 3 * η ^ 2 / δ ^ 4

lemma smo_nonneg {η δ : ℝ} (hδ : 0 < δ) : 0 ≤ smo η δ := by unfold smo; positivity

/-- predictions of the rule with weights `w` -/
noncomputable def pred (w : ι → ι → ℝ) (i : ι) (s : ι → Bool) : ℝ := sgn (lin (w i) s)

/-- smoothed predictions on the good rows -/
noncomputable def smooth (G : Finset ι) (w : ι → ι → ℝ) (δ : ℝ) (i : ι) (s : ι → Bool) : ℝ :=
  if i ∈ G then psi δ (lin (w i) s) else 0

lemma pred_blind {fold : ι → κ} {w : ι → ι → ℝ} (hw : ∀ i j, fold i = fold j → w i j = 0) :
    FoldBlind fold (pred w) := by
  intro i j hij s b
  unfold pred
  rw [lin_update (hw i j hij)]

lemma smooth_blind {fold : ι → κ} {w : ι → ι → ℝ} (hw : ∀ i j, fold i = fold j → w i j = 0)
    (G : Finset ι) (δ : ℝ) : FoldBlind fold (smooth G w δ) := by
  intro i j hij s b
  unfold smooth
  rw [lin_update (hw i j hij)]

/-- row-wise bound: `smo` on good rows and `1` on bad rows -/
lemma sum_row_le (G : Finset ι) (c : ι → ℝ) {q : ℝ} (hq : 0 ≤ q) (h1 : ∀ i ∈ G, c i ≤ q)
    (h2 : ∀ i, i ∉ G → c i ≤ 1) :
    ∑ i, c i ≤ Fintype.card ι * q + #(univ \ G) := by
  have hs : ∑ i, c i = ∑ i ∈ univ \ G, c i + ∑ i ∈ G, c i :=
    (sum_sdiff (subset_univ G)).symm
  have h3 : ∑ i ∈ G, c i ≤ Fintype.card ι * q := by
    calc _ ≤ ∑ i ∈ G, q := sum_le_sum h1
      _ = #G * q := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          gcongr
          exact card_le_univ G
  have h4 : ∑ i ∈ univ \ G, c i ≤ #(univ \ G) := by
    calc _ ≤ ∑ i ∈ univ \ G, (1:ℝ) := sum_le_sum fun i hi => h2 i (mem_sdiff.1 hi).2
      _ = _ := by simp
  linarith

/-- the main term restricted to good rows -/
noncomputable def mainG (G : Finset ι) (w : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if i ∈ G ∧ j ∈ G then w i j * w j i / √(1 - corr w i j ^ 2) else 0

/-- **core estimate**, good rows only -/
theorem core_good {fold : ι → κ} {w : ι → ι → ℝ} (hw : ∀ i j, fold i = fold j → w i j = 0)
    (hle : ∀ i, ∑ m, w i m ^ 2 ≤ 1) {G : Finset ι} (hG1 : ∀ i ∈ G, ∑ m, w i m ^ 2 = 1) {η : ℝ}
    (hGη : ∀ i ∈ G, ∀ l, |w i l| ≤ η) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    |avg (fun s => (∑ i, sg (s i) * pred w i s) ^ 2) - Fintype.card ι - 2 / Real.pi * mainG G w| ≤
      (Fintype.card ι * smo η δ + #(univ \ G)) +
      2 * Fintype.card κ * (√(Fintype.card ι) * √(Fintype.card ι * smo η δ + #(univ \ G))) +
      Fintype.card ι * (21 * η ^ 2 / δ ^ 6) + 2 * δ * (Fintype.card ι * Fintype.card κ) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set K : ℝ := (Fintype.card κ : ℝ) with hK
  set E : ℝ := n * smo η δ + #(univ \ G) with hE
  have hn0 : 0 ≤ n := by positivity
  have hq := smo_nonneg (η := η) hδ
  have hE0 : 0 ≤ E := by positivity
  -- second moments
  have hsq1 : ∀ i, avg (fun s => pred w i s ^ 2) ≤ 1 := fun i => by
    calc _ ≤ avg (fun _ : ι → Bool => (1:ℝ)) := avg_mono fun s => sgn_sq_le_one _
      _ = 1 := avg_const 1
  have hsq2 : ∀ i, avg (fun s => smooth G w δ i s ^ 2) ≤ 1 := fun i => by
    calc _ ≤ avg (fun _ : ι → Bool => (1:ℝ)) := avg_mono fun s => by
          unfold smooth
          split_ifs
          · rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) (abs_psi_le_one δ _)
          · norm_num
      _ = 1 := avg_const 1
  have hS1 : ∑ i, avg (fun s => pred w i s ^ 2) ≤ n := by
    calc _ ≤ ∑ i : ι, (1:ℝ) := sum_le_sum fun i _ => hsq1 i
      _ = n := by simp [hn]
  have hS2 : ∑ i, avg (fun s => smooth G w δ i s ^ 2) ≤ n := by
    calc _ ≤ ∑ i : ι, (1:ℝ) := sum_le_sum fun i _ => hsq2 i
      _ = n := by simp [hn]
  have hlor : ∀ i ∈ G, avg (fun s => δ ^ 2 / (δ ^ 2 + lin (w i) s ^ 2)) ≤ smo η δ :=
    fun i hi => avg_lorentz_le hδ (hGη i hi) (hG1 i hi)
  -- diagonal
  have hdiag : |∑ i, avg (fun s => pred w i s ^ 2) - n| ≤ E := by
    have h1 : ∑ i, (1 - avg (fun s => pred w i s ^ 2)) ≤ E := by
      refine sum_row_le G _ hq (fun i hi => ?_) fun i _ => ?_
      · refine le_trans ?_ (hlor i hi)
        have e : 1 - avg (fun s => pred w i s ^ 2) = avg (fun s => 1 - pred w i s ^ 2) := by
          rw [avg_sub (fun _ => (1:ℝ)), avg_const]
        rw [e]
        exact avg_mono fun s => one_sub_sgn_sq_le hδ _
      · have := avg_nonneg fun s : ι → Bool => sq_nonneg (pred w i s)
        linarith
    have h2 : ∑ i, (1 - avg (fun s => pred w i s ^ 2)) = n - ∑ i, avg (fun s => pred w i s ^ 2) := by
      rw [sum_sub_distrib]; simp [hn]
    rw [h2] at h1
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h1
  -- smoothing
  have hsm : ∑ i, avg (fun s => (pred w i s - smooth G w δ i s) ^ 2) ≤ E := by
    refine sum_row_le G _ hq (fun i hi => ?_) fun i hi => ?_
    · refine le_trans ?_ (hlor i hi)
      refine avg_mono fun s => ?_
      unfold smooth pred
      rw [ite_eq_left hi]
      exact sgn_sub_psi_sq_le hδ _
    · have : ∀ s : ι → Bool, (pred w i s - smooth G w δ i s) ^ 2 = pred w i s ^ 2 := by
        intro s; unfold smooth; rw [ite_eq_right hi, sub_zero]
      simp_rw [this]
      exact hsq1 i
  have hb1 := pred_blind hw
  have hb2 := smooth_blind hw G δ
  have hcross : |cross fold (pred w) (pred w) - cross fold (smooth G w δ) (smooth G w δ)| ≤
      2 * K * (√n * √E) := by
    rw [cross_sub_cross]
    have h1 := abs_cross_le (hb1.sub hb2) hb1
    have h2 := abs_cross_le hb2 (hb1.sub hb2)
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ K * (√E * √n) + K * (√n * √E) := by
          refine add_le_add (h1.trans ?_) (h2.trans ?_) <;> gcongr
      _ = _ := by ring
  -- the pairs
  have hpair : |cross fold (smooth G w δ) (smooth G w δ) - 2 / Real.pi * mainG G w| ≤
      n * (21 * η ^ 2 / δ ^ 6) + 2 * δ * (n * K) := by
    have hterm : ∀ i j, |(if fold i = fold j then 0 else
        avg (fun s => sg (s i) * sg (s j) * (smooth G w δ i s * smooth G w δ j s))) -
        2 / Real.pi * (if i ∈ G ∧ j ∈ G then w i j * w j i / √(1 - corr w i j ^ 2) else 0)| ≤
        |w i j * w j i| * (21 * η ^ 2 / δ ^ 6) +
          2 * δ * (|w i j * w j i| / (1 - corr w i j ^ 2)) := by
      intro i j
      have h0 : 0 ≤ 1 - corr w i j ^ 2 :=
        (share_nonneg fold w i (fold j)).trans (share_le_one_sub_corr_sq hw hle i j)
      have hR : 0 ≤ |w i j * w j i| * (21 * η ^ 2 / δ ^ 6) +
          2 * δ * (|w i j * w j i| / (1 - corr w i j ^ 2)) := by positivity
      by_cases hf : fold i = fold j
      · simp only [hf, ite_true, hw i j hf, zero_mul, zero_div, ite_self, mul_zero, sub_zero, abs_zero,
          add_zero, le_refl]
      · rw [ite_eq_right hf]
        by_cases hij : i ∈ G ∧ j ∈ G
        · rw [ite_eq_left hij]
          have hne : i ≠ j := fun h => hf (by rw [h])
          have e : avg (fun s => sg (s i) * sg (s j) * (smooth G w δ i s * smooth G w δ j s)) =
              avg (fun s => sg (s i) * sg (s j) * (psi δ (lin (w i) s) * psi δ (lin (w j) s))) := by
            congr 1; funext s; unfold smooth; rw [ite_eq_left hij.1, ite_eq_left hij.2]
          rw [e]
          by_cases hz : w i j * w j i = 0
          · rw [pair_psi_zero hne (hw i i rfl) (hw j j rfl) hz hδ]
            simp [hz]
          · have hc := corr_sq_lt_one hw hle (left_ne_zero_of_mul hz)
            have hc' : |∑ l, w i l * w j l| < 1 := (sq_lt_one_iff_abs_lt_one _).1 hc
            have h := pair_psi hne (hw i i rfl) (hw j j rfl) (hGη i hij.1) (hGη j hij.2)
              (hG1 i hij.1) (hG1 j hij.2) hc' hδ hδ1
            unfold corr
            refine h.trans (le_of_eq ?_)
            ring
        · rw [ite_eq_right hij]
          have e : ∀ s : ι → Bool, sg (s i) * sg (s j) *
              (smooth G w δ i s * smooth G w δ j s) = 0 := by
            intro s
            unfold smooth
            rcases not_and_or.1 hij with h | h <;> simp [h]
          simp_rw [e]
          rw [avg_const, mul_zero, sub_zero, abs_zero]
          exact hR
    have e : cross fold (smooth G w δ) (smooth G w δ) - 2 / Real.pi * mainG G w =
        ∑ i, ∑ j, ((if fold i = fold j then 0 else
        avg (fun s => sg (s i) * sg (s j) * (smooth G w δ i s * smooth G w δ j s))) -
        2 / Real.pi * (if i ∈ G ∧ j ∈ G then w i j * w j i / √(1 - corr w i j ^ 2) else 0)) := by
      unfold cross mainG
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
    rw [e]
    calc _ ≤ ∑ i, ∑ j, (|w i j * w j i| * (21 * η ^ 2 / δ ^ 6) +
          2 * δ * (|w i j * w j i| / (1 - corr w i j ^ 2))) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hterm i j)
      _ = (∑ i, ∑ j, |w i j * w j i|) * (21 * η ^ 2 / δ ^ 6) +
          2 * δ * ∑ i, ∑ j, |w i j * w j i| / (1 - corr w i j ^ 2) := by
          simp_rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      _ ≤ _ := by
          have h1 := sum_abs_mul_le hle
          have h2 := sum_abs_mul_div_le hw hle
          gcongr
  -- assemble
  rw [avg_total_sq hb1]
  have e : ∑ i, avg (fun s => pred w i s ^ 2) + cross fold (pred w) (pred w) - n -
      2 / Real.pi * mainG G w =
      (∑ i, avg (fun s => pred w i s ^ 2) - n) +
      ((cross fold (pred w) (pred w) - cross fold (smooth G w δ) (smooth G w δ)) +
      (cross fold (smooth G w δ) (smooth G w δ) - 2 / Real.pi * mainG G w)) := by ring
  rw [e]
  calc _ ≤ |∑ i, avg (fun s => pred w i s ^ 2) - n| +
        (|cross fold (pred w) (pred w) - cross fold (smooth G w δ) (smooth G w δ)| +
        |cross fold (smooth G w δ) (smooth G w δ) - 2 / Real.pi * mainG G w|) :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ E + (2 * K * (√n * √E) + (n * (21 * η ^ 2 / δ ^ 6) + 2 * δ * (n * K))) := by gcongr
    _ = _ := by ring

/-- the full main term -/
noncomputable def mainAll (w : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * w j i / √(1 - corr w i j ^ 2)

/-- bad rows move the main term by little -/
lemma abs_mainAll_sub_mainG {fold : ι → κ} {w : ι → ι → ℝ}
    (hw : ∀ i j, fold i = fold j → w i j = 0) (hle : ∀ i, ∑ m, w i m ^ 2 ≤ 1) (G : Finset ι) :
    |mainAll w - mainG G w| ≤
      2 * (√(#(univ \ G) * Fintype.card κ) * √(Fintype.card ι)) := by
  set f : ι × ι → ℝ := fun q => |w q.1 q.2 * w q.2 q.1| / √(1 - corr w q.1 q.2 ^ 2) with hf
  have hf0 : ∀ q, 0 ≤ f q := fun q => by simp only [hf]; positivity
  set T1 : Finset (ι × ι) := (univ \ G) ×ˢ univ with hT1
  set T2 : Finset (ι × ι) := univ ×ˢ (univ \ G) with hT2
  have h1 : ∑ q ∈ T1, f q ≤ √(#(univ \ G) * Fintype.card κ) * √(Fintype.card ι) :=
    sum_bad_le hw hle T1 (univ \ G) fun q hq => (mem_product.1 hq).1
  have h2 : ∑ q ∈ T2, f q = ∑ q ∈ T1, f q := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro q hq; simp only [hT1, hT2, mem_product, Prod.fst_swap, Prod.snd_swap] at hq ⊢
      exact ⟨hq.2, hq.1⟩
    · intro q hq; simp only [hT1, hT2, mem_product, Prod.fst_swap, Prod.snd_swap] at hq ⊢
      exact ⟨hq.2, hq.1⟩
    · intro q _
      simp only [hf, Prod.fst_swap, Prod.snd_swap]
      rw [corr_comm w q.2 q.1, mul_comm (w q.2 q.1)]
  have e : mainAll w - mainG G w = ∑ q : ι × ι,
      (w q.1 q.2 * w q.2 q.1 / √(1 - corr w q.1 q.2 ^ 2) -
        if q.1 ∈ G ∧ q.2 ∈ G then w q.1 q.2 * w q.2 q.1 / √(1 - corr w q.1 q.2 ^ 2) else 0) := by
    rw [sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rfl
  rw [e]
  calc _ ≤ ∑ q : ι × ι, ((if q ∈ T1 then f q else 0) + if q ∈ T2 then f q else 0) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
        by_cases hq : q.1 ∈ G ∧ q.2 ∈ G
        · rw [ite_eq_left hq, sub_self, abs_zero]
          have := hf0 q
          positivity
        · rw [ite_eq_right hq, sub_zero, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
          have h0 := hf0 q
          rcases not_and_or.1 hq with h | h
          · have : q ∈ T1 := by simp [hT1, h]
            rw [ite_eq_left this]
            split_ifs
            · change f q ≤ f q + f q; linarith
            · change f q ≤ f q + 0; linarith
          · have : q ∈ T2 := by simp [hT2, h]
            rw [ite_eq_left this]
            split_ifs
            · change f q ≤ f q + f q; linarith
            · change f q ≤ 0 + f q; linarith
    _ = ∑ q ∈ T1, f q + ∑ q ∈ T2, f q := by
        rw [sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter]
    _ ≤ _ := by rw [h2]; linarith

end NoSignal
