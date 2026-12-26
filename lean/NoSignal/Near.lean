import NoSignal.VarianceBound
import NoSignal.Final

/-! Classifiers that are nearly linear in the labels: replacing the sign of the linear score by any
fold-blind prediction costs the root of the average disagreement. -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- change of the second moment of the signed sum when the predictions change -/
lemma perturb_le {fold : ι → κ} {g p : ι → (ι → Bool) → ℝ} (hg : FoldBlind fold g)
    (hp : FoldBlind fold p) (hg1 : ∀ i s, |g i s| ≤ 1) (hp1 : ∀ i s, |p i s| ≤ 1) :
    |avg (fun s => (∑ i, sg (s i) * g i s) ^ 2) - avg (fun s => (∑ i, sg (s i) * p i s) ^ 2)| ≤
      2 * (Fintype.card κ + 1) *
        (√(Fintype.card ι) * √(∑ i, avg fun s => (g i s - p i s) ^ 2)) := by
  rw [avg_total_sq hg, avg_total_sq hp]
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set K : ℝ := (Fintype.card κ : ℝ) with hK
  set D := ∑ i, avg fun s => (g i s - p i s) ^ 2 with hD
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hsq : ∀ (q : ι → (ι → Bool) → ℝ), (∀ i s, |q i s| ≤ 1) → ∑ i, avg (fun s => q i s ^ 2) ≤ n := by
    intro q hq
    calc _ ≤ ∑ i : ι, (1:ℝ) := by
          refine sum_le_sum fun i _ => ?_
          calc _ ≤ avg (fun _ : ι → Bool => (1:ℝ)) := avg_mono fun s => by
                rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hq i s)
            _ = 1 := avg_const 1
      _ = n := by simp [hn]
  have hcross : |cross fold g g - cross fold p p| ≤ 2 * K * (√n * √D) := by
    rw [cross_sub_cross]
    have h1 := abs_cross_le (hg.sub hp) hg
    have h2 := abs_cross_le hp (hg.sub hp)
    have s1 := Real.sqrt_le_sqrt (hsq g hg1)
    have s2 := Real.sqrt_le_sqrt (hsq p hp1)
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ K * (√D * √n) + K * (√n * √D) := by
          refine add_le_add (h1.trans ?_) (h2.trans ?_) <;> gcongr
      _ = _ := by ring
  have hdiag : |∑ i, avg (fun s => g i s ^ 2) - ∑ i, avg (fun s => p i s ^ 2)| ≤ 2 * (√n * √D) := by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ i, |avg (fun s => g i s ^ 2) - avg (fun s => p i s ^ 2)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, 2 * √(avg fun s => (g i s - p i s) ^ 2) := by
          refine sum_le_sum fun i _ => ?_
          rw [← avg_sub]
          have e : ∀ s, g i s ^ 2 - p i s ^ 2 = (g i s - p i s) * (g i s + p i s) := fun s => by ring
          simp_rw [e]
          have h3 : √(avg fun s => (g i s + p i s) ^ 2) ≤ 2 := by
            refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
            calc _ ≤ avg (fun _ : ι → Bool => (2:ℝ) ^ 2) := avg_mono fun s => by
                  rw [← sq_abs]
                  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                  calc _ ≤ _ := abs_add_le _ _
                    _ ≤ 1 + 1 := add_le_add (hg1 i s) (hp1 i s)
                    _ = 2 := by norm_num
              _ = 2 ^ 2 := avg_const _
          calc _ ≤ _ := abs_avg_mul_le _ _
            _ ≤ √(avg fun s => (g i s - p i s) ^ 2) * 2 := by gcongr
            _ = _ := by ring
      _ = 2 * ∑ i, 1 * √(avg fun s => (g i s - p i s) ^ 2) := by rw [← mul_sum]; simp
      _ ≤ 2 * (√n * √D) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have h4 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : ι => (1:ℝ))
            (fun i => √(avg fun s => (g i s - p i s) ^ 2))
          have e1 : ∑ _i : ι, (1:ℝ) ^ 2 = n := by simp [hn]
          have e2 : ∑ i, √(avg fun s => (g i s - p i s) ^ 2) ^ 2 = D :=
            sum_congr rfl fun i _ => Real.sq_sqrt (avg_nonneg fun s => sq_nonneg _)
          rwa [e1, e2] at h4
  have e : ∑ i, avg (fun s => g i s ^ 2) + cross fold g g -
      (∑ i, avg (fun s => p i s ^ 2) + cross fold p p) =
      (∑ i, avg (fun s => g i s ^ 2) - ∑ i, avg (fun s => p i s ^ 2)) +
        (cross fold g g - cross fold p p) := by ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * (√n * √D) + 2 * K * (√n * √D) := add_le_add hdiag hcross
    _ = _ := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → Ω → ℝ}

/-- error rate of an arbitrary rule with real scores `f i y`; ties count one half -/
noncomputable def errOf (f : ι → (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  (∑ i, (1 / 2 - 1 / 2 * (y i * sgn (f i y)))) / Fintype.card ι

/-- scores that do not use the labels of the own fold -/
def OwnBlind (fold : ι → κ) (f : ι → (ι → ℝ) → ℝ) : Prop :=
  ∀ i j, fold i = fold j → ∀ v x, f i (Function.update v j x) = f i v

omit [Fintype ι] in
lemma sg_update (s : ι → Bool) (j : ι) (b : Bool) :
    (fun i => sg (Function.update s j b i)) = Function.update (fun i => sg (s i)) j (sg b) := by
  funext i
  by_cases h : i = j
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne h]

lemma variance_errOf [Nonempty ι] {fold : ι → κ} {f : ι → (ι → ℝ) → ℝ} (hf : OwnBlind fold f)
    (hy : FairSigns P y) :
    FoldBlind fold (fun i s => sgn (f i fun j => sg (s j))) ∧
    ∫ ω, errOf f (fun i => y i ω) ∂P = 1 / 2 ∧
    4 * Fintype.card ι * variance (fun ω => errOf f (fun i => y i ω)) P =
      avg (fun s => (∑ i, sg (s i) * sgn (f i fun j => sg (s j))) ^ 2) / Fintype.card ι := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hb : FoldBlind fold (fun i s => sgn (f i fun j => sg (s j))) := by
    intro i j hij s b
    show sgn (f i fun l => sg (Function.update s j b l)) = sgn (f i fun l => sg (s l))
    rw [sg_update, hf i j hij]
  have e0 : ∀ s : ι → Bool, errOf f (fun i => sg (s i)) - 1 / 2 =
      -(1 / (2 * Fintype.card ι)) * ∑ i, sg (s i) * sgn (f i fun j => sg (s j)) := by
    intro s
    unfold errOf
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    field_simp
    ring
  have hmean : ∫ ω, errOf f (fun i => y i ω) ∂P = 1 / 2 := by
    rw [integral_eq_avg hy (errOf f)]
    have e : ∀ s : ι → Bool, errOf f (fun i => sg (s i)) =
        1 / 2 + -(1 / (2 * Fintype.card ι)) * ∑ i, sg (s i) * sgn (f i fun j => sg (s j)) := by
      intro s; rw [← e0]; ring
    simp_rw [e]
    rw [avg_add, avg_const, avg_const_mul, avg_sum]
    have : ∀ i, avg (fun s => sg (s i) * sgn (f i fun j => sg (s j))) = 0 := fun i =>
      avg_sg_mul_eq_zero i _ (hb i i rfl)
    simp [this]
  refine ⟨hb, hmean, ?_⟩
  rw [variance_eq_integral (aemeasurable_of_fairSigns hy (errOf f)), hmean,
    integral_eq_avg hy (fun v => (errOf f v - 1 / 2) ^ 2)]
  simp_rw [e0, mul_pow]
  rw [avg_const_mul]
  field_simp
  ring

/-- **Rules that are nearly linear in the labels.**  `f` is any rule whose scores do not use the
labels of the own fold, `h` any label-free weights as in `variance_bound`.  The variance formula of
`h` holds for `f` up to the root of the average squared difference of the two signs. -/
theorem nearly_linear [Nonempty ι] (hK : 2 ≤ Fintype.card κ) (fold : ι → κ) (h : ι → ι → ℝ)
    (hh : ∀ i j, fold i = fold j → h i j = 0) {f : ι → (ι → ℝ) → ℝ} (hf : OwnBlind fold f)
    (hy : FairSigns P y) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (G : Finset ι)
    (hG : ∀ i ∈ G, 0 < ∑ m, h i m ^ 2 ∧ ∀ l, |nrm h i l| ≤ η) :
    |4 * Fintype.card ι * variance (fun ω => errOf f (fun i => y i ω)) P - 1 -
        2 / Real.pi * factorA h| ≤
      21 * Fintype.card κ * √(#(univ \ G) / Fintype.card ι + η ^ (1 / 4 : ℝ)) +
      2 * (Fintype.card κ + 1) * √((∑ i, avg fun s : ι → Bool =>
        (sgn (f i fun j => sg (s j)) - sgn (∑ j, h i j * sg (s j))) ^ 2) / Fintype.card ι) := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 := variance_bound hK fold h hh hy η hη hη1 G hG
  obtain ⟨hb, -, hv⟩ := variance_errOf hf hy
  have hw : ∀ i j, fold i = fold j → nrm h i j = 0 := by
    intro i j hij; unfold nrm; rw [hh i j hij, zero_div]
  have h2 := perturb_le hb (pred_blind hw) (fun i s => abs_sgn_le_one _) (fun i s => abs_sgn_le_one _)
  have hpe : ∀ i (s : ι → Bool), pred (nrm h) i s = sgn (∑ j, h i j * sg (s j)) := by
    intro i s; unfold pred; rw [sgn_lin_nrm]; rfl
  set D := ∑ i, avg fun s : ι → Bool =>
        (sgn (f i fun j => sg (s j)) - sgn (∑ j, h i j * sg (s j))) ^ 2 with hD
  have hD' : ∑ i, avg (fun s : ι → Bool => (sgn (f i fun j => sg (s j)) - pred (nrm h) i s) ^ 2) = D := by
    simp_rw [hpe]; rfl
  rw [hD'] at h2
  rw [(variance_errRate hh hy).2] at h1
  rw [hv]
  set a := avg (fun s => (∑ i, sg (s i) * sgn (f i fun j => sg (s j))) ^ 2)
  set c := avg (fun s => (∑ i, sg (s i) * pred (nrm h) i s) ^ 2)
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  have h3 : |a / n - c / n| ≤ 2 * (Fintype.card κ + 1) * √(D / n) := by
    rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    refine h2.trans (le_of_eq ?_)
    rw [Real.sqrt_div' _ hn.le]
    have hs : √n * √n = n := Real.mul_self_sqrt hn.le
    have hs0 : √n ≠ 0 := (Real.sqrt_pos.2 hn).ne'
    calc 2 * ((Fintype.card κ : ℝ) + 1) * (√n * √D) =
          2 * (Fintype.card κ + 1) * (√D / √n * (√n * √n)) := by field_simp
      _ = _ := by rw [hs]; ring
  have e : a / n - 1 - 2 / Real.pi * factorA h =
      (c / n - 1 - 2 / Real.pi * factorA h) + (a / n - c / n) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h1 h3)

end NoSignal
