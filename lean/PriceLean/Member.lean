import PriceLean.Second
/-! # Parameters of the members of the family -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

/-- Variance share `s` of the kernel: `c/μ_{K,b}` for `c ≥ 0` and `-c` for `c < 0`. -/
noncomputable def kerShare (K b : ℕ) (c : ℝ) : ℝ := if 0 ≤ c then c / mu K b else -c

/-- Compensation `B(c) = (t-c)/2` with `t = -(2+c*)`. -/
noncomputable def shiftB (cs c : ℝ) : ℝ := (-(2 + cs) - c) / 2

/-- `A = (1+c*)² / min(1 - c*/μ_{K,b}, 1 + c₀)`: one finite constant shared by the whole family. -/
noncomputable def shiftA (K b : ℕ) (c₀ cs : ℝ) : ℝ := (1 + cs) ^ 2 / min (1 - cs / mu K b) (1 + c₀)

/-- Parameters of the member `(c, θ)`. -/
noncomputable def member (K b : ℕ) (c₀ cs D c θ : ℝ) : Par where
  θ := θ
  r0 := √(D * (1 - kerShare K b c))
  r1 := shiftB cs c * D / √(D * (1 - kerShare K b c))
  r2 := √(shiftA K b c₀ cs * D - (shiftB cs c * D / √(D * (1 - kerShare K b c))) ^ 2)
  ap := if 0 ≤ c then √(c / mu K b * D) else 0
  am := if 0 ≤ c then 0 else √(-c * D)

lemma shiftB_hard (cs : ℝ) : 1 + cs + shiftB cs cs = 0 := by unfold shiftB; ring

lemma shiftB_sum (cs c : ℝ) : c + 2 * shiftB cs c = -(2 + cs) := by unfold shiftB; ring

theorem calib_member {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {c₀ cs D c θ : ℝ} (h₀ : -1 < c₀)
    (hcs₀ : 0 ≤ cs) (hcs : cs < mu K b) (hD : 0 < D) (h1 : c₀ ≤ c) (h2 : c ≤ cs) :
    Calib K b (member K b c₀ cs D c θ) D c (shiftB cs c) (shiftA K b c₀ cs) := by
  have hμ := mu_pos hK hb
  set κ := min (1 - cs / mu K b) (1 + c₀) with hκ
  have k1 : 0 < 1 - cs / mu K b := by rw [sub_pos, div_lt_one hμ]; exact hcs
  have k2 : 0 < 1 + c₀ := by linarith
  have κpos : 0 < κ := lt_min k1 k2
  have hs : κ ≤ 1 - kerShare K b c := by
    unfold kerShare
    split_ifs with hc
    · refine (min_le_left _ _).trans ?_
      have : c / mu K b ≤ cs / mu K b := by gcongr
      linarith
    · refine (min_le_right _ _).trans ?_
      linarith
  have spos : 0 < 1 - kerShare K b c := κpos.trans_le hs
  have r0sq : √(D * (1 - kerShare K b c)) ^ 2 = D * (1 - kerShare K b c) :=
    Real.sq_sqrt (by positivity)
  have r0ne : √(D * (1 - kerShare K b c)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show √(D * (1 - kerShare K b c)) ^ 2 + (if 0 ≤ c then √(c / mu K b * D) else 0) ^ 2
      + (if 0 ≤ c then 0 else √(-c * D)) ^ 2 = D
    rw [r0sq]
    unfold kerShare
    split_ifs with hc
    · rw [Real.sq_sqrt (by positivity)]; ring
    · have : 0 ≤ -c * D := mul_nonneg (by linarith) hD.le
      rw [Real.sq_sqrt this]; ring
  · show (if 0 ≤ c then √(c / mu K b * D) else 0) ^ 2 * mu K b
      - (if 0 ≤ c then 0 else √(-c * D)) ^ 2 = c * D
    split_ifs with hc
    · rw [Real.sq_sqrt (by positivity)]; field_simp; ring
    · have : 0 ≤ -c * D := mul_nonneg (by linarith) hD.le
      rw [Real.sq_sqrt this]; ring
  · show √(D * (1 - kerShare K b c)) * (shiftB cs c * D / √(D * (1 - kerShare K b c)))
      = shiftB cs c * D
    field_simp
  · show (shiftB cs c * D / √(D * (1 - kerShare K b c))) ^ 2
      + √(shiftA K b c₀ cs * D - (shiftB cs c * D / √(D * (1 - kerShare K b c))) ^ 2) ^ 2
        = shiftA K b c₀ cs * D
    have hle : (shiftB cs c * D / √(D * (1 - kerShare K b c))) ^ 2 ≤ shiftA K b c₀ cs * D := by
      rw [div_pow, r0sq]
      have b1 : shiftB cs c ^ 2 ≤ (1 + cs) ^ 2 := by
        unfold shiftB
        have x1 : 0 ≤ 2 + cs + c := by linarith
        have x2 : 2 + cs + c ≤ 2 * (1 + cs) := by linarith
        nlinarith
      have e : (shiftB cs c * D) ^ 2 / (D * (1 - kerShare K b c))
          = shiftB cs c ^ 2 / (1 - kerShare K b c) * D := by field_simp
      rw [e]
      unfold shiftA
      rw [← hκ]
      gcongr
    rw [Real.sq_sqrt (by linarith)]; ring
  · show (if 0 ≤ c then √(c / mu K b * D) else 0) = 0 ∨ (if 0 ≤ c then 0 else √(-c * D)) = 0
    by_cases hc : 0 ≤ c
    · right; simp [hc]
    · left; simp [hc]

/-- A `δ` whose identifiers are all distinct (needs `N ≥ n`). -/
def baseDisc {K b N : ℕ} (h : K * b ≤ N) : Pt K b → Disc N :=
  fun a => (Fin.castLE h (finProdFinEquiv a), fun _ => true)

lemma good_baseDisc {K b N : ℕ} (h : K * b ≤ N) : Good (baseDisc (K := K) (b := b) h) := by
  intro a c hac
  exact finProdFinEquiv.injective (Fin.castLE_injective h hac)

end PriceOfTable
