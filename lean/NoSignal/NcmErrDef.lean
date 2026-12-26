import NoSignal.NearestMean

/-! # The nearest-class-mean rule: the explicit error -/

namespace NoSignal
open NetPrice PolyPrice PriceOfTable

/-- expected remainder terms of the nearest class mean comparison -/
noncomputable def ncmRest (L p t : ℝ) : ℝ :=
  16 / L + 36 / (L * t ^ 2) * (L * p) +
    144 / (L ^ 2 * t ^ 2) * (L * (2 * (p ^ 2 + c4 * p) + 2 * (L * p))) +
    24 / (L ^ 2 * t) * (√L * (2 * (L * p)))

/-- explicit bound on the average squared difference of the two signs -/
noncomputable def ncmErr (K b p : ℕ) (η τ : ℝ) : ℝ :=
  16 * smq K b p + 16 * cst / (trn K b * η ^ 4) +
    8 * (τ * √(2 * Real.pi) / 2 + 3 * η ^ 2 / τ ^ 4) +
    ncmRest (trn K b) p (τ * √(trn K b * p / 2))

end NoSignal
