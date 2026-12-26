import PubRecord.CapAll
import PubRecord.OnePrice
import PubRecord.MainOwn
/-! # The exact price curve -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

/-- Both textbook error bars are right, equally long, and the losses have correlation `ϖ`, with
tolerance `t` and the common variance `d` as unit: the true variances `s₁² s₂²` and the
within-fold variances `D₁ D₂` lie in `(1 ± t)d`, and the within-fold variance of the difference
lies in `(2(1-ϖ) ± t)d` (`D_diff = D₁ + D₂ - 2𝖣₁₂`, so this says that the correlation is close to
`ϖ`). -/
structure OwnNear {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂) (ϖ t d : ℝ) : Prop where
  s₁ : |J.cvA.s2 J.P - d| ≤ t * d
  s₂ : |J.cvB.s2 J.P - d| ≤ t * d
  d₁ : |J.cvA.Dn J.P - d| ≤ t * d
  d₂ : |J.cvB.Dn J.P - d| ≤ t * d
  dd : |J.diff.Dn J.P - 2 * (1 - ϖ) * d| ≤ t * d

/-- At sample size `b` the factor `ρ` is enough: some measurable confidence set that reads the
public record (an independent seed is allowed) covers `R̄¹ - R̄²` with probability at least `1-α`
and has expected length at most `ρ` times the textbook width of the difference, for any two
symmetric runs of the class whose own error bars are right, equally long and have correlation `ϖ`
(tolerance `t`), and whose difference has true variance at least `σ²`. -/
def CurveOK (κ₁ κ₂ : Const) (σ α ϖ t ρ : ℝ) (b : ℕ) : Prop :=
  ∃ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰) (_ : IsProbabilityMeasure ν)
    (C : (b : ℕ) → Set ((PubIn κ₁.K b κ₁.T κ₂.T × 𝒰) × ℝ)), (∀ b, MeasurableSet (C b)) ∧
      ∀ J : Duel.{0} κ₁ κ₂, J.b = b → Symm J → σ ^ 2 ≤ J.diff.s2 J.P → (∃ d, OwnNear J ϖ t d) →
        1 - α ≤ pubSetCover J ν (C J.b) ∧
        pubSetSize J ν (C J.b) ≤ ENNReal.ofReal (ρ * (2 * zq (α / 2) * √(J.diff.Dn J.P / J.n)))

lemma TablesOK.curve {κ₁ κ₂ : Const} {σ α ρ : ℝ} {b : ℕ} (h : TablesOK κ₁ κ₂ σ α ρ b) (ϖ t : ℝ) : CurveOK κ₁ κ₂ σ α ϖ t ρ b := by
  obtain ⟨𝒰, m𝒰, ν, pν, C, mC, H⟩ := h
  exact ⟨𝒰, m𝒰, ν, pν, C, mC, fun J hJ hs hs2 _ => H J hJ hs hs2⟩

lemma OwnNear.cap_le {κ₁ κ₂ : Const} {J : Duel.{u} κ₁ κ₂} {ϖ t d m : ℝ} (h : OwnNear J ϖ t d) (ht : 0 < t) (hm : 0 ≤ m)
    (e : 4 * (1 + t) = m * (2 * (1 - ϖ) - t)) : capOf J ≤ m * J.diff.Dn J.P := by
  have hd0 : 0 ≤ d := by
    have h1 : 0 ≤ t * d := (abs_nonneg _).trans h.s₁
    exact nonneg_of_mul_nonneg_right h1 ht
  have s1 : J.cvA.s2 J.P ≤ (1 + t) * d := by linarith [(abs_le.1 h.s₁).2]
  have s2 : J.cvB.s2 J.P ≤ (1 + t) * d := by linarith [(abs_le.1 h.s₂).2]
  have b1 := Real.sqrt_le_sqrt s1
  have b2 := Real.sqrt_le_sqrt s2
  have b3 : √((1 + t) * d) ^ 2 = (1 + t) * d := Real.sq_sqrt (by positivity)
  have b4 := Real.sqrt_nonneg (J.cvA.s2 J.P)
  have b5 := Real.sqrt_nonneg (J.cvB.s2 J.P)
  have h8 : (2 * (1 - ϖ) - t) * d ≤ J.diff.Dn J.P := by linarith [(abs_le.1 h.dd).1]
  calc capOf J ≤ (√(J.cvA.s2 J.P) + √(J.cvB.s2 J.P)) ^ 2 := capOf_le_sum J
    _ ≤ (√((1 + t) * d) + √((1 + t) * d)) ^ 2 := pow_le_pow_left₀ (add_nonneg b4 b5) (add_le_add b1 b2) 2
    _ = 4 * (1 + t) * d := by rw [← two_mul, mul_pow, b3]; ring
    _ = m * ((2 * (1 - ϖ) - t) * d) := by rw [e]; ring
    _ ≤ m * J.diff.Dn J.P := mul_le_mul_of_nonneg_left h8 hm

/-- The exact price curve. The number of folds `K ≥ 2`, the number of steps `T ≥ 1`, the level `α
∈ (0,1)` and the correlation `ϖ ∈ (-1,1)` are arbitrary. The runs have one initial value for all
folds and full batches, and the error bars of the two runs are individually correct, equally
large and have correlation `ϖ` (with tolerance `t`, see `OwnNear`). Two runs are compared from
existing records only. (1) A factor `ρ > √(min (1 + c_{K,T}) (2/(1-ϖ)))` suffices: there is a
tolerance `t > 0` such that for any two tables of constants and any `σ > 0` the factor `ρ` is
enough for all large sample sizes (networks and optimisers of the two runs may differ). (2) A
factor `ρ < √(min (1 + c_{K,T}) (2/(1-ϖ)))` does not suffice: for every tolerance `t > 0` there
are a table of constants and `σ > 0` such that the factor `ρ` is not enough at any fold size `b ≥
2`, even if the analyst is given the exact standard errors of both runs, the loss columns of
every step and an independent seed, and may report arbitrary measurable sets. -/
theorem curve_exact (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ϖ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hϖ0 : -1 < ϖ) (hϖ1 : ϖ < 1) (ρ : ℝ) :
    (√(min (1 + cKT K T) (2 / (1 - ϖ))) < ρ → ∃ t : ℝ, 0 < t ∧ ∀ κ₁ κ₂ : Const, κ₁.K = K → κ₁.T = T → κ₂.T = T → ∀ σ : ℝ, 0 < σ →
      ∃ N : ℕ, ∀ b, N ≤ b → CurveOK κ₁ κ₂ σ α ϖ t ρ b) ∧
    (ρ < √(min (1 + cKT K T) (2 / (1 - ϖ))) → ∀ t : ℝ, 0 < t → ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ σ : ℝ, 0 < σ ∧ ∀ b, 2 ≤ b →
      ¬ CurveOK κ κ σ α ϖ t ρ b) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have h1ϖ : 0 < 1 - ϖ := by linarith
  constructor
  · intro hρ
    rcases le_total (1 + cKT K T) (2 / (1 - ϖ)) with hle | hle
    ·
      rw [min_eq_left hle] at hρ
      refine ⟨1, one_pos, fun κ₁ κ₂ e₀ e₁ e₂ σ hσ => ?_⟩
      obtain ⟨N, hN⟩ := (pair_price_exact_all K T hK hT h0 h1 ρ).1 hρ κ₁ κ₂ e₀ e₁ e₂ σ hσ
      exact ⟨N, fun b hb => (hN b hb).curve ϖ 1⟩
    ·
      rw [min_eq_right hle] at hρ
      obtain ⟨ρ', h2, h3⟩ := exists_between hρ
      have hρ0 : 0 < ρ' := lt_of_le_of_lt (Real.sqrt_nonneg _) h2
      have h4 : 2 / (1 - ϖ) < ρ' ^ 2 := (Real.sqrt_lt' hρ0).1 h2
      have h5 : 4 < ρ' ^ 2 * (2 * (1 - ϖ)) := by
        rw [div_lt_iff₀ h1ϖ] at h4; linarith
      have h6 : 0 < 4 + ρ' ^ 2 := by positivity
      obtain ⟨t, ht⟩ : ∃ t, t = (ρ' ^ 2 * (2 * (1 - ϖ)) - 4) / (4 + ρ' ^ 2) := ⟨_, rfl⟩
      have ht0 : 0 < t := by rw [ht]; exact div_pos (by linarith) h6
      have ht1 : 4 * (1 + t) = ρ' ^ 2 * (2 * (1 - ϖ) - t) := by
        have h7 : t * (4 + ρ' ^ 2) = ρ' ^ 2 * (2 * (1 - ϖ)) - 4 := by rw [ht]; exact div_mul_cancel₀ _ h6.ne'
        linarith
      obtain ⟨η, hη, hη2⟩ := NetPrice.exists_eta (m := ρ' ^ 2) (ρ := ρ) (by positivity) (by rwa [Real.sqrt_sq hρ0.le])
      rw [Real.sqrt_sq hρ0.le] at hη2
      refine ⟨t, ht0, fun κ₁ κ₂ _ _ _ σ hσ => ?_⟩
      obtain ⟨N, H⟩ := cap_reading.{0, 0} κ₁ κ₂ hσ h0 h1 hη
      refine ⟨N, fun b hb => ⟨Unit, inferInstance, Measure.dirac (), inferInstance,
        fun b => Between (capLo ((1 + η) * zq (α / 2)) (1 + mu κ₁.K b)) (capHi ((1 + η) * zq (α / 2)) (1 + mu κ₁.K b)),
        fun b => measurableSet_between (measurable_capLo _ _) (measurable_capHi _ _), fun J hJ hs hs2 hd => ?_⟩⟩
      obtain ⟨d, hd⟩ := hd
      obtain ⟨a1, a2⟩ := H J (by rw [hJ]; exact hb) hs hs2 Unit (Measure.dirac ())
      refine ⟨a1, (pubSetSize_between J _ _ _).trans_le (a2.trans (ENNReal.ofReal_le_ofReal ?_))⟩
      have hn : 0 < J.n := J.n_pos
      have hcap := hd.cap_le ht0 (sq_nonneg ρ') ht1
      have h8 : √(capOf J / J.n) ≤ ρ' * √(J.diff.Dn J.P / J.n) := by
        calc √(capOf J / J.n) ≤ √(ρ' ^ 2 * (J.diff.Dn J.P / J.n)) :=
              Real.sqrt_le_sqrt (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hcap hn.le)
          _ = ρ' * √(J.diff.Dn J.P / J.n) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ0.le]
      calc (1 + η) ^ 2 * (2 * zq (α / 2) * √(capOf J / J.n))
          ≤ (1 + η) ^ 2 * (2 * zq (α / 2) * (ρ' * √(J.diff.Dn J.P / J.n))) := by gcongr
        _ = ((1 + η) ^ 2 * ρ') * (2 * zq (α / 2) * √(J.diff.Dn J.P / J.n)) := by ring
        _ ≤ ρ * (2 * zq (α / 2) * √(J.diff.Dn J.P / J.n)) := mul_le_mul_of_nonneg_right hη2 (by positivity)
  · intro hρ t ht
    obtain ⟨hc, hcc, hcϖ, hc1⟩ := cw_all (cKT_gt hK T) hϖ0 hϖ1
    obtain ⟨c, hcd⟩ : ∃ c, c = min (cKT K T) ((1 + ϖ) / (1 - ϖ)) := ⟨_, rfl⟩
    rw [← hcd] at hc hcc hcϖ hc1
    rw [← hc1] at hρ
    obtain ⟨g, hg⟩ : ∃ g, g = 2 * (1 - ϖ) := ⟨_, rfl⟩
    have hg0 : 0 < g := by rw [hg]; linarith
    have hg4 : g ≤ 4 := by rw [hg]; linarith
    obtain ⟨q, hq⟩ : ∃ q, q = √(1 + c) := ⟨_, rfl⟩
    have hq0 : 0 < q := by rw [hq]; positivity
    rw [← hq] at hρ
    obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀, ρ₀ = max ρ 0 := ⟨_, rfl⟩
    have r1 : ρ ≤ ρ₀ := hρ₀ ▸ le_max_left _ _
    have r2 : 0 ≤ ρ₀ := hρ₀ ▸ le_max_right _ _
    have r3 : ρ₀ < q := hρ₀ ▸ max_lt hρ hq0
    have h6c : 0 < 2 * (6 + c) := by linarith
    obtain ⟨ε, hεd⟩ : ∃ ε, ε = min ((q - ρ₀) / 2) (min t (g / (2 * (6 + c)))) := ⟨_, rfl⟩
    have hε : 0 < ε := by rw [hεd]; exact lt_min (by linarith) (lt_min ht (by positivity))
    have e1 : ε ≤ (q - ρ₀) / 2 := hεd ▸ min_le_left _ _
    have e2 : ε ≤ t := hεd ▸ (min_le_right _ _).trans (min_le_left _ _)
    have e3 : ε ≤ g / (2 * (6 + c)) := hεd ▸ (min_le_right _ _).trans (min_le_right _ _)
    have e4 : (6 + c) * ε ≤ g / 2 := by rw [le_div_iff₀ h6c] at e3; linarith
    have hcε := mul_nonneg hc.le hε.le
    have e6 : ε ≤ 2 * (1 - ϖ) / 4 := by rw [← hg]; linarith
    obtain ⟨κ, hκK, hκT, δ, hδ, h⟩ := public_record_lower_all.{0} K T hK hT h0 h1 hε hc hcc hcϖ hϖ1
    refine ⟨κ, hκK, hκT, √(min 1 (g / 2)), Real.sqrt_pos.2 (lt_min one_pos (by linarith)), fun b hb hOK => ?_⟩
    have hσ2 : √(min 1 (g / 2)) ^ 2 = min 1 (g / 2) := Real.sq_sqrt (le_min zero_le_one (by linarith))
    obtain ⟨D, -, hO, hP⟩ := h b hb
    obtain ⟨𝒰, m𝒰, ν, pν, C, mC, H⟩ := hOK
    have sH := (hO.hardNums hc.le (by rw [← hg]; exact hg0) (by rw [← hg]; exact hg4) e6).2.2
    have sE := (hO.easyNums (by rw [← hg]; exact hg0) (by rw [← hg]; exact hg4) e6).2.2
    have dE := hO.dE
    rw [← hg] at sH dE
    have oneH : √(min 1 (g / 2)) ^ 2 ≤ D.hard.diff.s2 D.hard.P := by
      rw [hσ2]
      refine (min_le_right _ _).trans ?_
      show g / 2 ≤ D.hard.diff.s2 D.PH
      have a1 := (abs_le.1 sH).1
      have a2 := mul_nonneg hc.le hg0.le
      linarith
    have oneE : √(min 1 (g / 2)) ^ 2 ≤ D.easy.diff.s2 D.easy.P := by
      rw [hσ2]
      refine (min_le_right _ _).trans ?_
      show g / 2 ≤ D.easy.diff.s2 D.PE
      have a1 := (abs_le.1 sE).1
      have a2 := (abs_le.1 dE).1
      linarith
    have near : ∀ {s : ℝ}, |s - 1| ≤ ε → |s - 1| ≤ t * 1 := fun h => by rw [mul_one]; exact h.trans e2
    have nH : OwnNear D.hard ϖ t 1 :=
      ⟨near hO.s2_one, near (hO.s2_AB ▸ hO.s2_one), near hO.d₁H, near hO.d₂H, by rw [mul_one, mul_one]; exact hO.dH.trans e2⟩
    have nE : OwnNear D.easy ϖ t 1 :=
      ⟨near (hO.s2_HE ▸ hO.s2_one), near (hO.s2_HE' ▸ hO.s2_one), near hO.d₁E, near hO.d₂E, by rw [mul_one, mul_one]; exact hO.dE.trans e2⟩
    obtain ⟨cH, -⟩ := H D.hard rfl D.symm_hard oneH ⟨1, nH⟩
    obtain ⟨-, wE⟩ := H D.easy rfl D.symm_easy oneE ⟨1, nE⟩
    have lo := hP 𝒰 ν (C b) (mC b) (by linarith [show 1 - α ≤ pubSetCover D.hard ν (C b) from cH])
    have hn : 0 < D.easy.n := D.easy.n_pos
    have hd : 0 < D.easy.diff.Dn D.PE := by linarith [(abs_le.1 dE).1]
    have hr : 0 < 2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n) := by positivity
    have up : ENNReal.ofReal ((√(1 + c) - ε) * (2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n)))
        ≤ ENNReal.ofReal (ρ₀ * (2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n))) :=
      (lo.trans wE).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right r1 hr.le))
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity), ← hq] at up
    have := le_of_mul_le_mul_right up hr
    linarith

end PubRecord
