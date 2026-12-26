import OneFit.ELast
/-! # The group size `n^{4/5}`

With a group of `n^{4/5}` to `2 n^{4/5}` points the error of the reading is at most `3 ℓ³ n^{-1/5}`, and the coverage error is of the
order `ℓ^{3/2} n^{-1/10} + ℓ⁴ n^{-1/2}`. The two conditions on the group size hold as soon as a fold has `32768 K⁴` points. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (DeletionTablesUpTo EqualPairs MeanClose Reads Exact Safe pairTarget foldPairs)

namespace OneFit

universe u

section Mono
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {Y : Type} [MeasurableSpace Y] {A : CVNet.CVArray Z K b} {P : Measure Z}
  {Q : Measure Y} {κ₀ C ρ ρ' η a : ℝ}

namespace BlkE

theorem err_mono (ha : 1 ≤ a) (hC : 0 ≤ C) (hη : 0 ≤ η) (h : ρ ≤ a * ρ') : C * √ρ + C * η ≤ a * C * √ρ' + a * C * η := by
  have ha0 : 0 ≤ a := by linarith
  have h1 : √ρ ≤ a * √ρ' := by
    refine (Real.sqrt_le_sqrt h).trans ?_
    rw [Real.sqrt_mul ha0]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨ha0, by nlinarith⟩) (Real.sqrt_nonneg _)
  have h2 : C * √ρ ≤ a * C * √ρ' := (mul_le_mul_of_nonneg_left h1 hC).trans (le_of_eq (by ring))
  have h3 : C * η ≤ a * C * η := by
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) ha
  linarith

theorem mean_mono (hC : 0 ≤ C) (h : ρ ≤ a * ρ') : C * ρ ≤ a * C * ρ' :=
  (mul_le_mul_of_nonneg_left h hC).trans (le_of_eq (by ring))

theorem exact_mono {w : (CVNet.Pt K b → Z) × Y → ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C) (hη : 0 ≤ η) (h : ρ ≤ a * ρ')
    (H : Exact A P Q w C ρ η) : Exact A P Q w (a * C) ρ' η :=
  ⟨fun z α hz => (H.cover z α hz).trans (err_mono ha hC hη h), H.integrable, H.mean.trans (mean_mono hC h)⟩

theorem safe_mono {w : (CVNet.Pt K b → Z) × Y → ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C) (hη : 0 ≤ η) (h : ρ ≤ a * ρ')
    (H : Safe A P Q w C ρ η) : Safe A P Q w (a * C) ρ' η := fun z α hz =>
  le_trans (by linarith [err_mono ha hC hη h]) (H z α hz)

end BlkE

/-- A guarantee with rate `ρ ≤ a ρ'` is a guarantee with rate `ρ'` and an `a` times larger constant. -/
theorem reads_mono {Ĉ : (CVNet.Pt K b → Z) × Y → ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C) (hη : 0 ≤ η) (h : ρ ≤ a * ρ')
    (R : Reads A P Q Ĉ κ₀ C ρ η) : Reads A P Q Ĉ κ₀ (a * C) ρ' η :=
  ⟨R.integrable, R.mean.trans (BlkE.mean_mono hC h), BlkE.exact_mono ha hC hη h R.plain,
    fun κ h1 h2 h3 => BlkE.exact_mono ha hC hη h (R.range κ h1 h2 h3),
    fun κ h1 h2 h3 => BlkE.safe_mono ha hC hη h (R.safe κ h1 h2 h3), R.safe_integrable,
    fun κ h1 h2 h3 => (R.safe_mean κ h1 h2 h3).trans (BlkE.mean_mono hC h),
    fun κ h1 h2 h3 h4 => BlkE.exact_mono ha hC hη h (R.exact κ h1 h2 h3 h4)⟩

theorem ExactOff.mono {q : Fin K} {w : (CVNet.Pt K b → Z) × Y → ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C) (hη : 0 ≤ η) (h : ρ ≤ a * ρ')
    (H : ExactOff A P q Q w C ρ η) : ExactOff A P q Q w (a * C) ρ' η :=
  ⟨fun z α hz => (H.cover z α hz).trans (BlkE.err_mono ha hC hη h), H.integrable, H.mean.trans (BlkE.mean_mono hC h)⟩

/-- The same for the `K - 1` folds other than `q`. -/
theorem ReadsOff.mono {q : Fin K} {Ĉ : (CVNet.Pt K b → Z) × Y → ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C) (hη : 0 ≤ η) (h : ρ ≤ a * ρ')
    (R : ReadsOff A P q Q Ĉ κ₀ C ρ η) : ReadsOff A P q Q Ĉ κ₀ (a * C) ρ' η :=
  ⟨R.plain.mono ha hC hη h, fun κ h1 h2 h3 => (R.range κ h1 h2 h3).mono ha hC hη h,
    fun κ h1 h2 h3 z α hz => le_trans (by linarith [BlkE.err_mono ha hC hη h]) (R.safe κ h1 h2 h3 z α hz), R.safe_integrable,
    fun κ h1 h2 h3 => (R.safe_mean κ h1 h2 h3).trans (BlkE.mean_mono hC h),
    fun κ h1 h2 h3 h4 => (R.exact κ h1 h2 h3 h4).mono ha hC hη h⟩

end Mono

namespace BlkE

/-- Powers of `n` in terms of `t = n^{1/5}`. -/
theorem fifth_root {n : ℝ} (hn : 0 < n) : ∃ t : ℝ, 0 < t ∧ t ^ 5 = n ∧ n ^ (4 / 5 : ℝ) = t ^ 4 ∧ n ^ (-(1 / 5) : ℝ) = 1 / t := by
  refine ⟨n ^ (1 / 5 : ℝ), Real.rpow_pos_of_pos hn _, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num
  · rw [Real.rpow_neg hn.le]; exact (one_div _).symm

/-- **The sizes.** If a fold has at least `32768 K⁴` points and the group has `n^{4/5}` to `2 n^{4/5}` points, the conditions of the
theorems hold and the error of the reading is at most `3 ℓ³ n^{-1/5}`. -/
theorem size_facts {K b h : ℕ} (hK : 1 ≤ K) (hb : 32768 * K ^ 4 ≤ b) (h1 : ((K : ℝ) * b) ^ (4 / 5 : ℝ) ≤ h)
    (h2 : (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (4 / 5 : ℝ)) :
    2 ≤ b ∧ √((K : ℝ) * b) ≤ h ∧ 4 * h ≤ b ∧
      ∀ ℓ : ℝ, 1 ≤ ℓ → rate K b h ℓ ≤ 3 * (ℓ ^ 3 * ((K : ℝ) * b) ^ (-(1 / 5) : ℝ)) := by
  have hK4 : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ hK
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : 32768 * (K : ℝ) ^ 4 ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hbr
  have hn : 0 < (K : ℝ) * b := by positivity
  obtain ⟨t, ht, e5, e4, e1⟩ := fifth_root hn
  rw [e4] at h1 h2
  have ht8 : 8 * (K : ℝ) ≤ t := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (5 : ℕ) ≠ 0) ht.le ?_
    calc (8 * (K : ℝ)) ^ 5 = (K : ℝ) * (32768 * (K : ℝ) ^ 4) := by ring
      _ ≤ (K : ℝ) * b := mul_le_mul_of_nonneg_left hbr (by linarith)
      _ = t ^ 5 := e5.symm
  have ht1 : 1 ≤ t := by linarith
  have hh : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) h1
  refine ⟨by omega, ?_, ?_, fun ℓ hℓ => ?_⟩
  · refine (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩).trans h1
    calc (K : ℝ) * b = t ^ 5 := e5.symm
      _ ≤ t ^ 8 := pow_le_pow_right₀ ht1 (by norm_num)
      _ = _ := by ring
  · have h3 : (K : ℝ) * (4 * h) ≤ K * b := by
      calc (K : ℝ) * (4 * h) ≤ K * (4 * (2 * t ^ 4)) := by gcongr
        _ = 8 * K * t ^ 4 := by ring
        _ ≤ t * t ^ 4 := mul_le_mul_of_nonneg_right ht8 (by positivity)
        _ = K * b := by rw [← e5]; ring
    have h4 : 4 * (h : ℝ) ≤ b := le_of_mul_le_mul_left h3 (by linarith)
    exact_mod_cast h4
  · have hs : t ^ 2 ≤ √(h : ℝ) := Real.le_sqrt_of_sq_le (le_trans (le_of_eq (by ring)) h1)
    have hℓ3 : 1 ≤ ℓ ^ 3 := one_le_pow₀ hℓ
    have a1 : (K : ℝ) * b / (h * √(h : ℝ)) ≤ 1 / t := by
      rw [← e5, div_le_div_iff₀ (by positivity) ht]
      calc t ^ 5 * t = t ^ 4 * t ^ 2 := by ring
        _ ≤ h * √(h : ℝ) := mul_le_mul h1 hs (by positivity) hh.le
        _ = _ := by ring
    have a2 : ℓ ^ 3 * h / ((K : ℝ) * b) ≤ 2 * ℓ ^ 3 * (1 / t) := by
      rw [← e5, mul_one_div, div_le_div_iff₀ (by positivity) ht]
      calc ℓ ^ 3 * h * t ≤ ℓ ^ 3 * (2 * t ^ 4) * t := by gcongr
        _ = _ := by ring
    have a3 : 1 / t ≤ ℓ ^ 3 * (1 / t) := le_mul_of_one_le_left (by positivity) hℓ3
    rw [e1]; unfold rate
    linarith

/-- The group size `⌈n^{4/5}⌉` lies in the range. -/
theorem ceil_mem {n : ℝ} (hn : 1 ≤ n) : n ^ (4 / 5 : ℝ) ≤ (⌈n ^ (4 / 5 : ℝ)⌉₊ : ℝ) ∧
    (⌈n ^ (4 / 5 : ℝ)⌉₊ : ℝ) ≤ 2 * n ^ (4 / 5 : ℝ) := by
  have h1 : 1 ≤ n ^ (4 / 5 : ℝ) := Real.one_le_rpow hn (by norm_num)
  exact ⟨Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ n ^ (4 / 5 : ℝ))]⟩

/-- The error of the coverage in powers of `n`. -/
theorem err_eq {n ℓ C : ℝ} (hn : 0 < n) (hℓ : 0 ≤ ℓ) : C * √(ℓ ^ 3 * n ^ (-(1 / 5) : ℝ)) + C * (ℓ ^ 4 / √n)
    = C * (ℓ ^ (3 / 2 : ℝ) * n ^ (-(1 / 10) : ℝ) + ℓ ^ 4 * n ^ (-(1 / 2) : ℝ)) := by
  have e1 : √(ℓ ^ 3 * n ^ (-(1 / 5) : ℝ)) = ℓ ^ (3 / 2 : ℝ) * n ^ (-(1 / 10) : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hℓ,
      ← Real.rpow_mul hn.le]
    norm_num
  have e2 : ℓ ^ 4 / √n = ℓ ^ 4 * n ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  rw [e1, e2]; ring

end BlkE

/-- **One more fit with a group of about `n^{4/5}` points.** For folds with at least `32768 K⁴` points the mean error of `Ĉ₁` is at
most `C ℓ³ n^{-1/5}`, and the coverage error is at most `C (ℓ^{3/2} n^{-1/10} + ℓ⁴ n^{-1/2})`. -/
theorem one_more_fit_rate_of {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (H : PairMean.{u} K s A₀ Cω) (c₀ κ₀ : ℝ) (hc : 0 < c₀)
    (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 32768 * K ^ 4 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → ((K : ℝ) * b) ^ (4 / 5 : ℝ) ≤ h →
      (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (4 / 5 : ℝ) → EqualPairs A P → ∀ k q : Fin K, k ≠ q →
        Reads A P (dice b) (fun y => Cone A s A₀ h k q y.1 y.2) κ₀ C (ℓ ^ 3 * ((K : ℝ) * b) ^ (-(1 / 5) : ℝ))
          (ℓ ^ 4 / √((K : ℝ) * b)) ∧
        ∀ z α : ℝ, CVNet.IsTwoSided z α → |((CVNet.sampleLaw K b P).prod (dice b)).real
            {y | |√((K : ℝ) * b) * (A.Rhat y.1 - A.Rbar P y.1)| ≤ z * √(A.Dhat y.1 + Cone A s A₀ h k q y.1 y.2)} - (1 - α)|
          ≤ C * (ℓ ^ (3 / 2 : ℝ) * ((K : ℝ) * b) ^ (-(1 / 10) : ℝ) + ℓ ^ 4 * ((K : ℝ) * b) ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := one_more_fit_of.{u} hK H c₀ κ₀ hc hκ
  refine ⟨3 * C, by positivity, fun Z _ P _ b h A ℓ hb T h1 h2 hE k q hkq => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := BlkE.size_facts (by omega) hb h1 h2
  have hℓ := T.one_le
  have R := reads_mono (by norm_num) hC0 (by positivity) (g4 ℓ hℓ) (hC Z P b h A ℓ g1 T g2 g3 hE k q hkq)
  refine ⟨R, fun z α hz => ?_⟩
  rw [← BlkE.err_eq (BlkE.mul_pos_of hK g1) (by linarith)]
  exact R.plain.cover z α hz

/-- **All pairs, with groups of about `n^{4/5}` points**, for every learner. -/
theorem all_pairs_rate_of {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (H : PairMean.{u} K s A₀ Cω) (c₀ κ₀ : ℝ) (hc : 0 < c₀)
    (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 32768 * K ^ 4 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → ((K : ℝ) * b) ^ (4 / 5 : ℝ) ≤ h →
      (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (4 / 5 : ℝ) →
        Reads A P (diceRounds (foldPairs K) b) (fun y => ConeAvg A s A₀ h (fun r : foldPairs K => r.1) y.1 y.2) κ₀ C
          (ℓ ^ 3 * ((K : ℝ) * b) ^ (-(1 / 5) : ℝ)) (ℓ ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨C, hC0, hC⟩ := all_pairs_of.{u} hK H c₀ κ₀ hc hκ
  refine ⟨3 * C, by positivity, fun Z _ P _ b h A ℓ hb T h1 h2 => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := BlkE.size_facts (by omega) hb h1 h2
  have hℓ := T.one_le
  exact reads_mono (by norm_num) hC0 (by positivity) (g4 ℓ hℓ) (hC Z P b h A ℓ g1 T g2 g3)

/-- **`K` training runs in total, with a group of about `n^{4/5}` points.** -/
theorem last_fit_rate_of {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (hA : 0 ≤ A₀) (H : PairMean.{u} K s A₀ Cω) (c₀ κ₀ : ℝ)
    (hc : 0 < c₀) (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (c₁ ℓ : ℝ), 32768 * K ^ 4 ≤ b → DeletionTablesUpTo A P A₀ c₁ Cω ℓ (2 * h) → ((K : ℝ) * b) ^ (4 / 5 : ℝ) ≤ h →
      (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (4 / 5 : ℝ) → EqualPairs A P → ∀ k q : Fin K, k ≠ q → c₀ ≤ s2Off A P q →
        ReadsOff A P q (dice b) (fun y => ConeOff A s A₀ h k q y.1 y.2) κ₀ C (ℓ ^ 3 * ((K : ℝ) * b) ^ (-(1 / 5) : ℝ))
          (ℓ ^ 4 / √((K : ℝ) * b)) ∧
        ∀ z α : ℝ, CVNet.IsTwoSided z α → |((CVNet.sampleLaw K b P).prod (dice b)).real
            {y | |√(((K : ℝ) - 1) * b) * (RhatOff A q y.1 - RbarOff A P q y.1)|
              ≤ z * √(DhatOff A q y.1 + ConeOff A s A₀ h k q y.1 y.2)} - (1 - α)|
          ≤ C * (ℓ ^ (3 / 2 : ℝ) * ((K : ℝ) * b) ^ (-(1 / 10) : ℝ) + ℓ ^ 4 * ((K : ℝ) * b) ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := last_fit_of.{u} hK hA H c₀ κ₀ hc hκ
  refine ⟨3 * C, by positivity, fun Z _ P _ b h A c₁ ℓ hb T h1 h2 hE k q hkq hv => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := BlkE.size_facts (by omega) hb h1 h2
  have hℓ := T.one_le
  have R := (hC Z P b h A c₁ ℓ g1 T g2 g3 hE k q hkq hv).mono (by norm_num) hC0 (by positivity) (g4 ℓ hℓ)
  refine ⟨R, fun z α hz => ?_⟩
  rw [← BlkE.err_eq (BlkE.mul_pos_of hK g1) (by linarith)]
  exact R.plain.cover z α hz

end OneFit
