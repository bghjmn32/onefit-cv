import OneFit.EFinal
import OneFit.ELastSym
/-! # Smaller groups and moderate sample sizes

When about `n^{4/5} / (4 K)` points are removed, the rate `n^{-1/5}` holds as soon as `n ≥ (4 K)^{10/3}`, where `n = K b` is the
number of data points: for `n ≥ 1024` with two folds, for `n ≥ 21716` with five folds and for `n ≥ 218877` with ten folds. The
constant depends on the number of folds. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (DeletionTablesUpTo EqualPairs FoldSymmetric Reads foldPairs)

namespace OneFit

universe u

namespace BlkE

/-- The error of the reading for groups of `a n^{4/5}` to `2 a n^{4/5}` points. -/
theorem rate_le_fraction {K b h : ℕ} {ℓ a : ℝ} (hn : 0 < (K : ℝ) * b) (ha : 0 < a)
    (h1 : a * ((K : ℝ) * b) ^ (4 / 5 : ℝ) ≤ h) (h2 : (h : ℝ) ≤ 2 * a * ((K : ℝ) * b) ^ (4 / 5 : ℝ)) (hℓ : 1 ≤ ℓ) :
    rate K b h ℓ ≤ (1 / (a * √a) + 2 * a + 1) * (ℓ ^ 3 * ((K : ℝ) * b) ^ (-(1 / 5) : ℝ)) := by
  obtain ⟨t, ht, e5, e4, e1⟩ := fifth_root hn
  rw [e4] at h1 h2
  have hsa := Real.sqrt_pos.mpr ha
  have hℓ0 : 0 < ℓ := by linarith
  have hh : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) h1
  have hs : √a * t ^ 2 ≤ √(h : ℝ) := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) h1)
    rw [mul_pow, Real.sq_sqrt ha.le]; ring
  have a1 : (K : ℝ) * b / (h * √(h : ℝ)) ≤ 1 / (a * √a) * (1 / t) := by
    rw [← e5, one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc t ^ 5 * (a * √a * t) = a * t ^ 4 * (√a * t ^ 2) := by ring
      _ ≤ h * √(h : ℝ) := mul_le_mul h1 hs (by positivity) hh.le
  have a2 : ℓ ^ 3 * h / ((K : ℝ) * b) ≤ 2 * a * (ℓ ^ 3 * (1 / t)) := by
    rw [← e5]
    calc ℓ ^ 3 * h / t ^ 5 ≤ ℓ ^ 3 * (2 * a * t ^ 4) / t ^ 5 := by gcongr
      _ = _ := by field_simp
  have a3 : 1 / (a * √a) * (1 / t) ≤ 1 / (a * √a) * (ℓ ^ 3 * (1 / t)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hℓ)) (by positivity)
  have a4 : 0 ≤ ℓ ^ 3 * (1 / t) := by positivity
  have a5 : (1 / (a * √a) + 2 * a + 1) * (ℓ ^ 3 * (1 / t))
      = 1 / (a * √a) * (ℓ ^ 3 * (1 / t)) + 2 * a * (ℓ ^ 3 * (1 / t)) + ℓ ^ 3 * (1 / t) := by ring
  rw [e1, a5]; unfold rate
  linarith

/-- **The group size `⌈n^{4/5} / (4 K)⌉`** meets all conditions as soon as `n ≥ (4 K)^{10/3}`. -/
theorem fraction_ceil {K b h : ℕ} (hK : 1 ≤ K) (hn : (4 * K) ^ 10 ≤ (K * b) ^ 3)
    (hh : h = ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ) / (4 * K)⌉₊) :
    2 ≤ b ∧ √((K : ℝ) * b) ≤ h ∧ 4 * h ≤ b ∧ 1 / (4 * (K : ℝ)) * ((K : ℝ) * b) ^ (4 / 5 : ℝ) ≤ h ∧
      (h : ℝ) ≤ 2 * (1 / (4 * (K : ℝ))) * ((K : ℝ) * b) ^ (4 / 5 : ℝ) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hnr : (4 * (K : ℝ)) ^ 10 ≤ ((K : ℝ) * b) ^ 3 := by exact_mod_cast hn
  have hn0 : 0 < (K : ℝ) * b := by
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) (lt_of_lt_of_le ?_ hnr)
    rw [zero_pow (by norm_num)]; positivity
  obtain ⟨t, ht, e5, e4, -⟩ := fifth_root hn0
  have h16 : (4 * (K : ℝ)) ^ 2 ≤ t ^ 3 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (5 : ℕ) ≠ 0) (by positivity) ?_
    calc ((4 * (K : ℝ)) ^ 2) ^ 5 = (4 * (K : ℝ)) ^ 10 := by ring
      _ ≤ ((K : ℝ) * b) ^ 3 := hnr
      _ = (t ^ 3) ^ 5 := by rw [← e5]; ring
  have ht2 : 2 ≤ t := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) ht.le (le_trans ?_ h16)
    nlinarith
  have hx0 : 0 < t ^ 4 / (4 * (K : ℝ)) := by positivity
  have x1 : √((K : ℝ) * b) ≤ t ^ 4 / (4 * (K : ℝ)) := by
    refine Real.sqrt_le_iff.mpr ⟨hx0.le, ?_⟩
    rw [← e5, div_pow, le_div_iff₀ (by positivity)]
    calc t ^ 5 * (4 * (K : ℝ)) ^ 2 ≤ t ^ 5 * t ^ 3 := by gcongr
      _ = (t ^ 4) ^ 2 := by ring
  have x2 : 1 ≤ t ^ 4 / (4 * (K : ℝ)) := by
    refine le_trans (Real.one_le_sqrt.mpr ?_) x1
    rw [← e5]; exact one_le_pow₀ (by linarith)
  rw [e4] at hh ⊢
  have y1 : t ^ 4 / (4 * (K : ℝ)) ≤ h := by rw [hh]; exact Nat.le_ceil _
  have y2 : (h : ℝ) < t ^ 4 / (4 * (K : ℝ)) + 1 := by rw [hh]; exact Nat.ceil_lt_add_one hx0.le
  have y3 : 4 * (h : ℝ) ≤ b := by
    have z1 : (K : ℝ) * (4 * (t ^ 4 / (4 * (K : ℝ)))) = t ^ 4 := by field_simp
    have z2 : 4 * (K : ℝ) ≤ t ^ 3 := le_trans (by nlinarith) h16
    have z3 : t ^ 3 ≤ t ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < K)
    calc (K : ℝ) * (4 * h) ≤ K * (4 * (t ^ 4 / (4 * (K : ℝ)) + 1)) := by gcongr
      _ = t ^ 4 + 4 * K := by rw [mul_add, mul_add, z1]; ring
      _ ≤ 2 * t ^ 4 := by linarith
      _ ≤ t * t ^ 4 := by gcongr
      _ = K * b := by rw [← e5]; ring
  have y4 : 4 * h ≤ b := by exact_mod_cast y3
  have y5 : 0 < h := by exact_mod_cast hx0.trans_le y1
  refine ⟨by omega, x1.trans y1, y4, ?_, ?_⟩
  · rw [one_div_mul_eq_div]; exact y1
  · rw [mul_assoc, one_div_mul_eq_div]; linarith

end BlkE

/-- **One more fit, group size `h = ⌈n^{4/5} / (4 K)⌉`.** As soon as `n ≥ (4 K)^{10/3}`, the mean error of `Ĉ₁` is at most
`C ℓ³ n^{-1/5}`, and the coverage error is at most `C (ℓ^{3/2} n^{-1/10} + ℓ⁴ n^{-1/2})`. -/
theorem one_more_fit_small_group {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω c₀ κ₀ : ℝ)
    (hc : 0 < c₀) (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), (4 * K) ^ 10 ≤ (K * b) ^ 3 → h = ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ) / (4 * K)⌉₊ →
      DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → EqualPairs A P → ∀ k q : Fin K, k ≠ q →
        Reads A P (dice b) (fun y => Cone A s A₀ h k q y.1 y.2) κ₀ C (ℓ ^ 3 * ((K : ℝ) * b) ^ (-(1 / 5) : ℝ))
          (ℓ ^ 4 / √((K : ℝ) * b)) ∧
        ∀ z α : ℝ, CVNet.IsTwoSided z α → |((CVNet.sampleLaw K b P).prod (dice b)).real
            {y | |√((K : ℝ) * b) * (A.Rhat y.1 - A.Rbar P y.1)| ≤ z * √(A.Dhat y.1 + Cone A s A₀ h k q y.1 y.2)} - (1 - α)|
          ≤ C * (ℓ ^ (3 / 2 : ℝ) * ((K : ℝ) * b) ^ (-(1 / 10) : ℝ) + ℓ ^ 4 * ((K : ℝ) * b) ^ (-(1 / 2) : ℝ)) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  obtain ⟨C, hC0, hC⟩ := one_more_fit.{u} hK hs0 hs1 hA Cω c₀ κ₀ hc hκ
  have ha : 1 ≤ 1 / (1 / (4 * (K : ℝ)) * √(1 / (4 * (K : ℝ)))) + 2 * (1 / (4 * (K : ℝ))) + 1 := by
    have : 0 ≤ 1 / (1 / (4 * (K : ℝ)) * √(1 / (4 * (K : ℝ)))) + 2 * (1 / (4 * (K : ℝ))) := by positivity
    linarith
  refine ⟨_, mul_nonneg (zero_le_one.trans ha) hC0, fun Z _ P _ b h A ℓ hb hh T hE k q hkq => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := BlkE.fraction_ceil (by omega) hb hh
  have hℓ := T.one_le
  have hn := BlkE.mul_pos_of hK g1
  have R := reads_mono ha hC0 (by positivity) (BlkE.rate_le_fraction hn (by positivity) g4 g5 hℓ)
    (hC Z P b h A ℓ g1 T g2 g3 hE k q hkq)
  refine ⟨R, fun z α hz => ?_⟩
  rw [← BlkE.err_eq hn (by linarith)]
  exact R.plain.cover z α hz

/-- **All pairs, group size `h = ⌈n^{4/5} / (4 K)⌉`**, for every learner, as soon as `n ≥ (4 K)^{10/3}`. -/
theorem all_pairs_small_group {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω c₀ κ₀ : ℝ)
    (hc : 0 < c₀) (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), (4 * K) ^ 10 ≤ (K * b) ^ 3 → h = ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ) / (4 * K)⌉₊ →
      DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) →
        Reads A P (diceRounds (foldPairs K) b) (fun y => ConeAvg A s A₀ h (fun r : foldPairs K => r.1) y.1 y.2) κ₀ C
          (ℓ ^ 3 * ((K : ℝ) * b) ^ (-(1 / 5) : ℝ)) (ℓ ^ 4 / √((K : ℝ) * b)) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  obtain ⟨C, hC0, hC⟩ := all_pairs.{u} hK hs0 hs1 hA Cω c₀ κ₀ hc hκ
  have ha : 1 ≤ 1 / (1 / (4 * (K : ℝ)) * √(1 / (4 * (K : ℝ)))) + 2 * (1 / (4 * (K : ℝ))) + 1 := by
    have : 0 ≤ 1 / (1 / (4 * (K : ℝ)) * √(1 / (4 * (K : ℝ)))) + 2 * (1 / (4 * (K : ℝ))) := by positivity
    linarith
  refine ⟨_, mul_nonneg (zero_le_one.trans ha) hC0, fun Z _ P _ b h A ℓ hb hh T => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := BlkE.fraction_ceil (by omega) hb hh
  have hℓ := T.one_le
  exact reads_mono ha hC0 (by positivity) (BlkE.rate_le_fraction (BlkE.mul_pos_of hK g1) (by positivity) g4 g5 hℓ)
    (hC Z P b h A ℓ g1 T g2 g3)

/-- **`K` training runs in total, group size `h = ⌈n^{4/5} / (4 K)⌉`**, for learners that treat all folds alike, as soon as
`n ≥ (4 K)^{10/3}`. The hypotheses are those of the theorem on one more fit. -/
theorem last_fit_small_group {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω c₀ κ₀ : ℝ)
    (hc : 0 < c₀) (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), (4 * K) ^ 10 ≤ (K * b) ^ 3 → h = ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ) / (4 * K)⌉₊ →
      DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → FoldSymmetric A → ∀ k q : Fin K, k ≠ q →
        ReadsOff A P q (dice b) (fun y => ConeOff A s A₀ h k q y.1 y.2) κ₀ C (ℓ ^ 3 * ((K : ℝ) * b) ^ (-(1 / 5) : ℝ))
          (ℓ ^ 4 / √((K : ℝ) * b)) ∧
        ∀ z α : ℝ, CVNet.IsTwoSided z α → |((CVNet.sampleLaw K b P).prod (dice b)).real
            {y | |√(((K : ℝ) - 1) * b) * (RhatOff A q y.1 - RbarOff A P q y.1)|
              ≤ z * √(DhatOff A q y.1 + ConeOff A s A₀ h k q y.1 y.2)} - (1 - α)|
          ≤ C * (ℓ ^ (3 / 2 : ℝ) * ((K : ℝ) * b) ^ (-(1 / 10) : ℝ) + ℓ ^ 4 * ((K : ℝ) * b) ^ (-(1 / 2) : ℝ)) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  obtain ⟨C, hC0, hC⟩ := last_fit_symmetric.{u} hK hs0 hs1 hA Cω c₀ κ₀ hc hκ
  have ha : 1 ≤ 1 / (1 / (4 * (K : ℝ)) * √(1 / (4 * (K : ℝ)))) + 2 * (1 / (4 * (K : ℝ))) + 1 := by
    have : 0 ≤ 1 / (1 / (4 * (K : ℝ)) * √(1 / (4 * (K : ℝ)))) + 2 * (1 / (4 * (K : ℝ))) := by positivity
    linarith
  refine ⟨_, mul_nonneg (zero_le_one.trans ha) hC0, fun Z _ P _ b h A ℓ hb hh T hS k q hkq => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := BlkE.fraction_ceil (by omega) hb hh
  have hℓ := T.one_le
  have hn := BlkE.mul_pos_of hK g1
  have R := (hC Z P b h A ℓ g1 T g2 g3 hS k q hkq).mono ha hC0 (by positivity)
    (BlkE.rate_le_fraction hn (by positivity) g4 g5 hℓ)
  refine ⟨R, fun z α hz => ?_⟩
  rw [← BlkE.err_eq hn (by linarith)]
  exact R.plain.cover z α hz

end OneFit
