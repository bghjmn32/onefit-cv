import PubRecord.OwnAll
import PubRecord.MainOwn
/-! # Published standard errors with finitely many digits -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

section
variable {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂) {𝒰 : Type v} [MeasurableSpace 𝒰]

/-- Everything the analyst holds: the loss columns of both learners at every step, the two
published numbers `s` (which may depend on data and seed), and the seed. -/
noncomputable def told (s : (Pt κ₁.K J.b → J.Z) × 𝒰 → ℝ × ℝ) (q : (Pt κ₁.K J.b → J.Z) × 𝒰) : PubIn κ₁.K J.b κ₁.T κ₂.T × 𝒰 :=
  (((lossA J q.1, lossB J q.1), s q), q.2)

/-- Probability that a confidence set `C`, computed from `told`, covers `R̄¹ - R̄²`. -/
noncomputable def toldCover (ν : Measure 𝒰) (s : (Pt κ₁.K J.b → J.Z) × 𝒰 → ℝ × ℝ) (C : Set ((PubIn κ₁.K J.b κ₁.T κ₂.T × 𝒰) × ℝ)) : ℝ :=
  (J.law.prod ν).real {q | (told J s q, gap J q.1) ∈ C}

/-- Expected length (Lebesgue measure) of the same set, with values in `[0, ∞]`. -/
noncomputable def toldSize (ν : Measure 𝒰) (s : (Pt κ₁.K J.b → J.Z) × 𝒰 → ℝ × ℝ) (C : Set ((PubIn κ₁.K J.b κ₁.T κ₂.T × 𝒰) × ℝ)) : ℝ≥0∞ :=
  ∫⁻ q, volume {t : ℝ | (told J s q, t) ∈ C} ∂J.law.prod ν

lemma toldCover_exact (ν : Measure 𝒰) (C : Set ((PubIn κ₁.K J.b κ₁.T κ₂.T × 𝒰) × ℝ)) :
    toldCover J ν (fun _ => (J.cvA.s2 J.P, J.cvB.s2 J.P)) C = pubSetCover J ν C := rfl

lemma toldSize_exact (ν : Measure 𝒰) (C : Set ((PubIn κ₁.K J.b κ₁.T κ₂.T × 𝒰) × ℝ)) :
    toldSize J ν (fun _ => (J.cvA.s2 J.P, J.cvB.s2 J.P)) C = pubSetSize J ν C := rfl

omit [MeasurableSpace 𝒰] in
lemma measurable_gap : Measurable (gap J) := by
  have h : ∀ A : CVArray J.Z κ₁.K J.b, Measurable (A.Rbar J.P) := fun A => by
    unfold CVArray.Rbar
    exact (Finset.measurable_fun_sum _ fun k _ => A.measurable_risk J.P k ∅).div_const _
  exact (h J.cvA).sub (h J.cvB)

omit [MeasurableSpace 𝒰] in
lemma measurable_pub' : Measurable (pub J) := by
  have a : Measurable (lossA J) := Measurable.of_eval fun t => Measurable.of_eval fun p => (J.S.toCV t).measurable_loss p ∅
  have b : Measurable (lossB J) := Measurable.of_eval fun t => Measurable.of_eval fun p => (J.S'.toCV t).measurable_loss p ∅
  exact (a.prodMk b).prodMk measurable_const

/-- The estimates `s₁`, `s₂` of the two learners are accurate to `ζ`: except with probability
`ζ`, each is within `ζ` of its own true variance. -/
def Accurate (ν : Measure 𝒰) (s₁ s₂ : (Pt κ₁.K J.b → J.Z) × 𝒰 → ℝ) (ζ : ℝ) : Prop :=
  (J.law.prod ν).real {q | ζ < |s₁ q - J.cvA.s2 J.P|} ≤ ζ ∧ (J.law.prod ν).real {q | ζ < |s₂ q - J.cvB.s2 J.P|} ≤ ζ
end

/-- Rounds to `d` decimal places. -/
noncomputable def dec (d : ℕ) (x : ℝ) : ℝ := (round (x * 10 ^ d) : ℝ) / 10 ^ d

lemma measurable_dec (d : ℕ) : Measurable (dec d) := by
  unfold dec
  simp only [round_eq]
  exact ((measurable_from_top.comp (Int.measurable_floor.comp ((measurable_id.mul_const _).add_const _)) :
    Measurable fun x : ℝ => ((⌊x * 10 ^ d + 1 / 2⌋ : ℤ) : ℝ))).div_const _

lemma dec_one {d : ℕ} {x : ℝ} (h : |x - 1| * 10 ^ d ≤ 1 / 4) : dec d x = 1 := by
  have hp : (0 : ℝ) < 10 ^ d := by positivity
  have h1 : |x * 10 ^ d - 10 ^ d| ≤ 1 / 4 := by
    have : x * 10 ^ d - 10 ^ d = (x - 1) * 10 ^ d := by ring
    rw [this, abs_mul, abs_of_pos hp]; exact h
  have h2 := abs_le.1 h1
  have h3 : round (x * 10 ^ d) = (10 : ℤ) ^ d := by
    rw [round_eq, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [h2.1, h2.2]
  unfold dec
  rw [h3]
  push_cast
  exact div_self hp.ne'

/-- The publication format `φ` is too coarse to separate numbers within `r` of 1 (all four true
variances are near 1). -/
def Coarse (φ : ℝ → ℝ) (r : ℝ) : Prop := Measurable φ ∧ ∀ x, |x - 1| ≤ r → φ x = φ 1

lemma coarse_dec (d : ℕ) : Coarse (dec d) (1 / (4 * 10 ^ d)) := by
  have hp : (0 : ℝ) < 10 ^ d := by positivity
  refine ⟨measurable_dec d, fun x hx => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hx
  rw [dec_one (d := d) (x := x) (by linarith), dec_one (d := d) (x := 1) (by rw [sub_self, abs_zero, zero_mul]; norm_num)]

lemma coarse_dec_sqrt (d : ℕ) : Coarse (fun x => dec d √x) (1 / (4 * 10 ^ d)) := by
  have hp : (0 : ℝ) < 10 ^ d := by positivity
  have h1 : (1 : ℝ) ≤ 10 ^ d := one_le_pow₀ (by norm_num)
  refine ⟨(measurable_dec d).comp Real.continuous_sqrt.measurable, fun x hx => ?_⟩
  have hx1 : |x - 1| ≤ 1 := hx.trans (by rw [div_le_one (by positivity)]; linarith)
  have hx0 : 0 ≤ x := by linarith [(abs_le.1 hx1).1]
  have h2 : |√x - 1| ≤ |x - 1| := by
    have h3 : x - 1 = (√x - 1) * (√x + 1) := by linear_combination -(Real.sq_sqrt hx0)
    rw [h3, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √x + 1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [Real.sqrt_nonneg x])
  show dec d √x = dec d √1
  rw [Real.sqrt_one]
  exact (coarse_dec d).2 _ (h2.trans hx)

/-- The price when both learners publish their own estimates. However the two estimates `s₁`,
`s₂` of `s²` are computed (from the whole training run and arbitrary random numbers), if they are
accurate to `ζ` on both populations and published in any format `φ` that is coarse at level `r`,
then every measurable confidence set that reads the loss columns of both learners at every step,
the two published numbers and all random numbers, and covers `R̄¹ - R̄²` with probability at
least `1-α-δ` on the hard population, has expected length at least `q` times the textbook width
`D.ref α` on the easy one. -/
def EstPays {κ : Const} {b : ℕ} (D : Pair κ b) (α δ ζ q r : ℝ) : Prop :=
  ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (s₁ s₂ : (Pt κ.K b → D.Z) × 𝒰 → ℝ),
    Measurable s₁ → Measurable s₂ → Accurate D.hard ν s₁ s₂ ζ → Accurate D.easy ν s₁ s₂ ζ →
    ∀ φ : ℝ → ℝ, Coarse φ r → ∀ C : Set ((PubIn κ.K b κ.T κ.T × 𝒰) × ℝ), MeasurableSet C →
      1 - α - δ ≤ toldCover D.hard ν (fun q => (φ (s₁ q), φ (s₂ q))) C →
      ENNReal.ofReal (q * D.ref α) ≤ toldSize D.easy ν (fun q => (φ (s₁ q), φ (s₂ q))) C

theorem PubPays.told {κ : Const} {b : ℕ} {D : Pair κ b} {α δ q V ζ : ℝ} (h : PubPays.{v} D α δ q) (hδ : 0 < δ)
    (hs : 0 < D.hard.diff.s2 D.PH) (hV : D.hard.diff.s2 D.PH ≤ V) (hζ : ζ ≤ δ / 3)
    (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (s₀ : ℝ × ℝ)
    {s : (Pt κ.K b → D.Z) × 𝒰 → ℝ × ℝ} (ms : Measurable s)
    (hH : (D.hard.law.prod ν).real {q | s q ≠ s₀} ≤ ζ) (hE : (D.easy.law.prod ν).real {q | s q ≠ s₀} ≤ ζ)
    {C : Set ((PubIn κ.K b κ.T κ.T × 𝒰) × ℝ)} (hC : MeasurableSet C) (hc : 1 - α - δ / 3 ≤ toldCover D.hard ν s C) :
    ENNReal.ofReal (q * (2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n)))
      ≤ toldSize D.easy ν s C + ENNReal.ofReal (2 * √(V / (δ / 3 * D.easy.n)) * ζ) := by
  obtain ⟨M, hM⟩ : ∃ M, M = √(V / (δ / 3 * D.easy.n)) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ Real.sqrt_nonneg _
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : Set ((PubIn κ.K b κ.T κ.T × 𝒰) × ℝ),
    C₀ = {p | (((p.1.1.1, s₀), p.1.2), p.2) ∈ C} ∩ Between (pubLo 𝒰 M) (pubHi 𝒰 M) := ⟨_, rfl⟩
  have mC₀ : MeasurableSet C₀ := by
    rw [hC₀]
    refine MeasurableSet.inter ?_ (measurableSet_between (measurable_pubLo M) (measurable_pubHi M))
    have : Measurable fun p : (PubIn κ.K b κ.T κ.T × 𝒰) × ℝ => (((p.1.1.1, s₀), p.1.2), p.2) := by fun_prop
    exact this hC
  have cheb : 1 - δ / 3 ≤ pubCover D.hard ν (pubLo 𝒰 M) (pubHi 𝒰 M) := by
    rw [hM]; exact pub_cheb D.hard ν (α := δ / 3) (by linarith) hs hV
  have c1 : 1 - α - δ ≤ pubSetCover D.hard ν C₀ := by
    obtain ⟨G, hG⟩ : ∃ G : Set ((Pt κ.K b → D.Z) × 𝒰), G = {q | pubLo 𝒰 M (pub D.hard q.1, q.2) ≤ gap D.hard q.1 ∧
      gap D.hard q.1 ≤ pubHi 𝒰 M (pub D.hard q.1, q.2)} := ⟨_, rfl⟩
    have mP : Measurable fun q : (Pt κ.K b → D.Z) × 𝒰 => ((pub D.hard q.1, q.2), gap D.hard q.1) :=
      (((measurable_pub' D.hard).comp measurable_fst).prodMk measurable_snd).prodMk ((measurable_gap D.hard).comp measurable_fst)
    have mG : MeasurableSet G := by
      rw [hG]; exact mP (measurableSet_between (measurable_pubLo M) (measurable_pubHi M))
    have hGc : (D.hard.law.prod ν).real Gᶜ ≤ δ / 3 := by
      rw [probReal_compl_eq_one_sub mG]
      have : (D.hard.law.prod ν).real G = pubCover D.hard ν (pubLo 𝒰 M) (pubHi 𝒰 M) := by rw [hG]; rfl
      linarith
    have sub : {q | (PubRecord.told D.hard s q, gap D.hard q.1) ∈ C}
        ⊆ {q | ((pub D.hard q.1, q.2), gap D.hard q.1) ∈ C₀} ∪ ({q | s q ≠ s₀} ∪ Gᶜ) := by
      intro q hq
      by_cases h1 : s q = s₀
      · by_cases h2 : q ∈ G
        · left
          rw [hG] at h2
          rw [hC₀]
          refine ⟨?_, h2⟩
          show ((((lossA D.hard q.1, lossB D.hard q.1), s₀), q.2), gap D.hard q.1) ∈ C
          rw [← h1]; exact hq
        · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h1)
    have a1 := measureReal_mono (μ := D.hard.law.prod ν) sub (measure_ne_top _ _)
    have a2 := measureReal_union_le (μ := D.hard.law.prod ν) {q | ((pub D.hard q.1, q.2), gap D.hard q.1) ∈ C₀} ({q | s q ≠ s₀} ∪ Gᶜ)
    have a3 := measureReal_union_le (μ := D.hard.law.prod ν) {q | s q ≠ s₀} Gᶜ
    have a4 : 1 - α - δ / 3 ≤ (D.hard.law.prod ν).real {q | (PubRecord.told D.hard s q, gap D.hard q.1) ∈ C} := hc
    show 1 - α - δ ≤ (D.hard.law.prod ν).real {q | ((pub D.hard q.1, q.2), gap D.hard q.1) ∈ C₀}
    linarith
  refine (h 𝒰 ν C₀ mC₀ c1).trans ?_
  have mB : MeasurableSet {q | s q ≠ s₀} := (ms (measurableSet_singleton s₀)).compl
  have pt : ∀ q : (Pt κ.K b → D.Z) × 𝒰, volume {t : ℝ | ((pub D.easy q.1, q.2), t) ∈ C₀}
      ≤ volume {t : ℝ | (PubRecord.told D.easy s q, t) ∈ C} + Set.indicator {q | s q ≠ s₀} (fun _ => ENNReal.ofReal (2 * M)) q := by
    intro q
    by_cases h1 : s q = s₀
    · refine le_add_right (measure_mono fun t ht => ?_)
      rw [hC₀] at ht
      show ((((lossA D.easy q.1, lossB D.easy q.1), s q), q.2), t) ∈ C
      rw [h1]; exact ht.1
    · rw [Set.indicator_of_mem (show q ∈ {q | s q ≠ s₀} from h1)]
      refine le_add_left ((measure_mono (t := {t : ℝ | ((pub D.easy q.1, q.2), t) ∈ Between (pubLo 𝒰 M) (pubHi 𝒰 M)}) fun t ht => ?_).trans
        (le_of_eq ?_))
      · rw [hC₀] at ht; exact ht.2
      · rw [volume_between]
        congr 1; unfold pubLo pubHi; ring
  calc pubSetSize D.easy ν C₀
      ≤ ∫⁻ q, (volume {t : ℝ | (PubRecord.told D.easy s q, t) ∈ C} + Set.indicator {q | s q ≠ s₀} (fun _ => ENNReal.ofReal (2 * M)) q)
          ∂(D.easy.law.prod ν) := lintegral_mono pt
    _ = toldSize D.easy ν s C + ∫⁻ q, Set.indicator {q | s q ≠ s₀} (fun _ => ENNReal.ofReal (2 * M)) q ∂(D.easy.law.prod ν) :=
        lintegral_add_right _ (measurable_const.indicator mB)
    _ ≤ _ := by
        rw [← hM]
        refine add_le_add le_rfl ?_
        rw [lintegral_indicator_const mB, ← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hE (by positivity))

theorem public_record_published (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε ϖ c : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hc0 : 0 < c) (hcc : c ≤ cKT K T) (hcϖ : 1 + c ≤ 2 / (1 - ϖ)) (hϖ1 : ϖ < 1) {r : ℝ} (hr : 0 < r) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ δ ζ : ℝ, 0 < δ ∧ 0 < ζ ∧ ∀ b, 2 ≤ b → ∃ D : Pair κ b,
      (∀ t, D.S₁.lr t = 1) ∧ D.Own c ϖ ε ∧ EstPays.{v} D α δ ζ (√(1 + c) - ε) r := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hϖ : (c - 1) / (c + 1) ≤ ϖ := by
    rw [le_div_iff₀ (by linarith)] at hcϖ
    rw [div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨g, hgd⟩ : ∃ g, g = 2 * (1 - ϖ) := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hgd]; linarith
  have hg4 : g ≤ 4 := by
    have h1 : -1 ≤ (c - 1) / (c + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [hgd]; linarith
  have h1c : 0 < 1 + c := by linarith
  have h6c : 0 < 6 + c := by linarith
  obtain ⟨y, hyd⟩ : ∃ y, y = min (ε / 2) (min (g / (4 * (6 + c))) (r / 2)) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hyd]; positivity
  have hyε : y ≤ ε / 2 := hyd ▸ min_le_left _ _
  have hyg : (6 + c) * y ≤ g / 4 := by
    have h : y ≤ g / (4 * (6 + c)) := hyd ▸ (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hyr : y ≤ r / 2 := hyd ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hyc := mul_nonneg hc0.le hy0.le
  have hyg4 : y ≤ g / 4 := by nlinarith
  obtain ⟨κ, hκK, hκT, δ, hδ, h⟩ := public_record_lower_all.{v} K T hK hT hα hα1 hy0 hc0 hcc hϖ hϖ1
  obtain ⟨V, hVd⟩ : ∃ V, V = (1 + c) * g + g := ⟨_, rfl⟩
  have hV0 : 0 < V := by rw [hVd]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = √(V / (δ / 3)) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = ε / 2 * zq (α / 2) * √(g / 2) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨ζ, hζd⟩ : ∃ ζ, ζ = min (δ / 6) (min (B / (2 * A)) (r / 2)) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζd]; positivity
  have hζ1 : 2 * ζ ≤ δ / 3 := by
    have h : ζ ≤ δ / 6 := hζd ▸ min_le_left _ _
    linarith
  have hζ2 : A * (2 * ζ) ≤ B := by
    have h : ζ ≤ B / (2 * A) := hζd ▸ (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hζ3 : ζ ≤ r / 2 := hζd ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ, hκK, hκT, δ / 3, ζ, by linarith, hζ0, fun b hb => ?_⟩
  obtain ⟨D, lr, own, pays⟩ := h b hb
  refine ⟨D, lr, own.mono (by linarith), fun 𝒰 _ ν _ s₁ s₂ m₁ m₂ aH aE φ hφ C hC hc => ?_⟩
  have hgp : 0 < 2 * (1 - ϖ) := by rw [← hgd]; exact hg0
  have hgp4 : 2 * (1 - ϖ) ≤ 4 := by rw [← hgd]; exact hg4
  have hygp : y ≤ 2 * (1 - ϖ) / 4 := by rw [← hgd]; exact hyg4
  have sH := abs_le.1 (own.hardNums hc0.le hgp hgp4 hygp).2.2
  have dE := abs_le.1 own.dE
  rw [← hgd] at sH dE
  have hcg := mul_pos hc0 hg0
  have sH0 : 0 < D.hard.diff.s2 D.PH := by linarith [sH.1]
  have sHV : D.hard.diff.s2 D.PH ≤ V := by rw [hVd]; linarith [sH.2]
  have dE2 : g / 2 ≤ D.easy.diff.Dn D.PE := by linarith [dE.1]
  have one : ∀ {s e : ℝ}, |s - 1| ≤ y → ¬ ζ < |e - s| → φ e = φ 1 := fun {s e} h1 h2 => by
    refine hφ.2 _ ?_
    have h4 := abs_sub_le e s 1
    linarith [not_lt.1 h2]
  have bad : ∀ (μ : Measure ((Pt κ.K b → D.Z) × 𝒰)) [IsProbabilityMeasure μ] (t₁ t₂ : ℝ), |t₁ - 1| ≤ y → |t₂ - 1| ≤ y →
      μ.real {q | ζ < |s₁ q - t₁|} ≤ ζ → μ.real {q | ζ < |s₂ q - t₂|} ≤ ζ →
      μ.real {q | (φ (s₁ q), φ (s₂ q)) ≠ (φ 1, φ 1)} ≤ 2 * ζ := fun μ _ t₁ t₂ h1 h2 h3 h4 => by
    have sub : {q | (φ (s₁ q), φ (s₂ q)) ≠ (φ 1, φ 1)} ⊆ {q | ζ < |s₁ q - t₁|} ∪ {q | ζ < |s₂ q - t₂|} := by
      intro q hq
      by_contra hn
      rw [Set.mem_union, not_or] at hn
      exact hq (Prod.ext (one h1 hn.1) (one h2 hn.2))
    have a1 := measureReal_mono (μ := μ) sub (measure_ne_top _ _)
    have a2 := measureReal_union_le (μ := μ) {q | ζ < |s₁ q - t₁|} {q | ζ < |s₂ q - t₂|}
    linarith
  have e1 := own.s2_one
  have key := pays.told hδ sH0 sHV hζ1 𝒰 ν (φ 1, φ 1) (s := fun q => (φ (s₁ q), φ (s₂ q)))
    ((hφ.1.comp m₁).prodMk (hφ.1.comp m₂))
    (bad _ _ _ e1 (by rw [← own.s2_AB]; exact e1) aH.1 aH.2)
    (bad _ _ _ (by rw [← own.s2_HE]; exact e1) (by rw [← own.s2_HE']; exact e1) aE.1 aE.2) hC hc
  have hn : 0 < D.easy.n := D.easy.n_pos
  have small : 2 * √(V / (δ / 3 * D.easy.n)) * (2 * ζ) ≤ ε / 2 * (2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n)) := by
    have q1 : √(V / (δ / 3 * D.easy.n)) = A / √(D.easy.n) := by
      rw [hA, ← Real.sqrt_div' _ hn.le, div_div]
    have q2 : √(g / 2) ≤ √(D.easy.diff.Dn D.PE) := Real.sqrt_le_sqrt dE2
    rw [q1, Real.sqrt_div' _ hn.le]
    have q3 : A * (2 * ζ) ≤ ε / 2 * zq (α / 2) * √(D.easy.diff.Dn D.PE) :=
      hζ2.trans (by rw [hB]; exact mul_le_mul_of_nonneg_left q2 (by positivity))
    have q4 := mul_le_mul_of_nonneg_left q3 (by positivity : 0 ≤ 2 / √(D.easy.n))
    calc 2 * (A / √(D.easy.n)) * (2 * ζ) = 2 / √(D.easy.n) * (A * (2 * ζ)) := by ring
      _ ≤ _ := q4
      _ = _ := by ring
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have eR : D.ref α = R := by rw [hR]; rfl
  rw [← hR] at key small
  rw [eR]
  have key2 := key.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal small))
  have e3 : (√(1 + c) - y) * R = (√(1 + c) - y - ε / 2) * R + ε / 2 * R := by ring
  have e4 : (√(1 + c) - ε) * R ≤ (√(1 + c) - y - ε / 2) * R := mul_le_mul_of_nonneg_right (by linarith) hR0
  refine (ENNReal.ofReal_le_ofReal e4).trans ?_
  rw [e3] at key2
  have hp0 : 0 ≤ ε / 2 * R := by positivity
  by_cases hneg : 0 ≤ (√(1 + c) - y - ε / 2) * R
  · rw [ENNReal.ofReal_add hneg hp0] at key2
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 key2
  · rw [ENNReal.ofReal_of_nonpos (not_le.1 hneg).le]; exact zero_le

end PubRecord
