import PriceLean.Final
import PriceLean.Trunc
/-! # Bounded losses -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

section Scale
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z}

/-- Entrywise: clips to `[-H,H]` and rescales into `[0,1]`. -/
noncomputable def squash (H : ℝ) (T : Pt K b → ℝ) : Pt K b → ℝ := fun p => clip H (T p) / (2 * H) + 1 / 2

lemma measurable_squash (H : ℝ) : Measurable (squash (K := K) (b := b) H) :=
  Measurable.of_eval fun p =>
    (((measurable_clip H).comp (measurable_pi_apply p)).div_const _).add_const _

omit [MeasurableSpace Z] in
lemma lossTable_unit (ℓ : Rule Z) (H : ℝ) (x : Pt K b → Z) :
    lossTable (unitRule ℓ H) x = squash H (lossTable ℓ x) := rfl

lemma measurable_unitTable (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (H : ℝ) :
    Measurable (lossTable (K := K) (b := b) (unitRule ℓ H)) := (measurable_squash H).comp hℓ

lemma foldRisk_unit [IsProbabilityMeasure P] (hb : 1 ≤ b)
    (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) {H : ℝ} (hH : 0 ≤ H) (x : Pt K b → Z) (k : Fin K) :
    foldRisk (unitRule ℓ H) P x k = foldRisk (clipRule ℓ H) P x k / (2 * H) + 1 / 2 := by
  have mz : Measurable fun z => ℓ (trainSet x k) z :=
    (measurable_newLoss hℓ (k, ⟨0, hb⟩)).comp measurable_prodMk_left
  have i : Integrable (fun z => clip H (ℓ (trainSet x k) z)) P :=
    Integrable.of_bound ((measurable_clip H).comp mz).aestronglyMeasurable H
      (ae_of_all _ fun z => abs_clip_le_bound hH _)
  unfold foldRisk unitRule clipRule
  rw [integral_add (i.div_const _) (integrable_const _), integral_div]; simp

lemma resid_unit [IsProbabilityMeasure P] (hb : 1 ≤ b)
    (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) {H : ℝ} (hH : 0 ≤ H) (x : Pt K b → Z) (p : Pt K b) :
    resid (unitRule ℓ H) P x p = resid (clipRule ℓ H) P x p / (2 * H) := by
  unfold resid
  rw [foldRisk_unit hb hℓ hH]
  show (clip H (ℓ (trainSet x p.1) (x p)) / (2 * H) + 1 / 2) - _
    = (clip H (ℓ (trainSet x p.1) (x p)) - _) / (2 * H)
  ring

lemma Dn_unit [IsProbabilityMeasure P] (hb : 1 ≤ b)
    (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) {H : ℝ} (hH : 0 ≤ H) :
    Dn K b (unitRule ℓ H) P = Dn K b (clipRule ℓ H) P / (2 * H) ^ 2 := by
  unfold Dn
  simp only [resid_unit hb hℓ hH, div_pow, integral_div]
  rw [← Finset.sum_div, div_right_comm]

lemma Cn_unit [IsProbabilityMeasure P] (hb : 1 ≤ b)
    (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) {H : ℝ} (hH : 0 ≤ H) :
    Cn K b (unitRule ℓ H) P = Cn K b (clipRule ℓ H) P / (2 * H) ^ 2 := by
  have e : ∀ p q : Pt K b, (if p.1 = q.1 then (0 : ℝ) else
      ∫ x, resid (unitRule ℓ H) P x p * resid (unitRule ℓ H) P x q ∂sampleLaw K b P)
      = (if p.1 = q.1 then (0 : ℝ) else
        ∫ x, resid (clipRule ℓ H) P x p * resid (clipRule ℓ H) P x q ∂sampleLaw K b P) / (2 * H) ^ 2 :=
    fun p q => by
      by_cases h : p.1 = q.1
      · simp [h]
      · simp only [h, ite_false, resid_unit hb hℓ hH]
        rw [← integral_div]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        show _ / _ * (_ / _) = _ * _ / _
        rw [div_mul_div_comm, sq]
  unfold Cn
  simp only [e, ← Finset.sum_div]
  rw [div_right_comm]

omit [MeasurableSpace Z] in
lemma Rhat_unit (hK : 1 ≤ K) (hb : 1 ≤ b) (H : ℝ) (x : Pt K b → Z) :
    Rhat (lossTable (unitRule ℓ H) x) = Rhat (lossTable (clipRule ℓ H) x) / (2 * H) + 1 / 2 := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  unfold Rhat
  show (∑ p : Pt K b, (lossTable (clipRule ℓ H) x p / (2 * H) + 1 / 2)) / _ = _
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [add_div, div_right_comm]
  congr 1
  field_simp

lemma Rbar_unit [IsProbabilityMeasure P] (hK : 1 ≤ K) (hb : 1 ≤ b)
    (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) {H : ℝ} (hH : 0 ≤ H) (x : Pt K b → Z) :
    Rbar (unitRule ℓ H) P x = Rbar (clipRule ℓ H) P x / (2 * H) + 1 / 2 := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  unfold Rbar
  simp only [foldRisk_unit hb hℓ hH]
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [add_div, div_right_comm]
  congr 1
  field_simp

lemma tableLaw_unit (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (H : ℝ) :
    tableLaw K b (unitRule ℓ H) P = (tableLaw K b ℓ P).map (squash H) := by
  unfold tableLaw
  rw [Measure.map_map (measurable_squash H) hℓ]; rfl

lemma plainWidth_scale (n α D : ℝ) {a : ℝ} (ha : 0 < a) :
    plainWidth n α (D / a ^ 2) = plainWidth n α D / a := by
  unfold plainWidth
  rw [div_right_comm, Real.sqrt_div' _ (sq_nonneg a), Real.sqrt_sq ha.le]; ring

lemma continuous_plainWidth (n α : ℝ) : Continuous (plainWidth n α) := by
  unfold plainWidth; fun_prop

end Scale

section Transfer
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P₀ P₁ : Measure Z}
  [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]

lemma cover_unit (hK : 1 ≤ K) (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    {H w w' u β δ : ℝ} (hH : 0 < H) (hw : w + u ≤ 2 * H * w')
    (h1 : 1 - β ≤ (sampleLaw K b P₀).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P₀ x| ≤ w})
    (h2 : (sampleLaw K b P₀).real {x | u < |(Rhat (lossTable (clipRule ℓ H) x) - Rbar (clipRule ℓ H) P₀ x)
      - (Rhat (lossTable ℓ x) - Rbar ℓ P₀ x)|} ≤ δ) :
    1 - β - δ ≤ (sampleLaw K b P₀).real
      {x | |Rhat (lossTable (unitRule ℓ H) x) - Rbar (unitRule ℓ H) P₀ x| ≤ w'} := by
  have ha : 0 < 2 * H := by linarith
  have sub : {x : Pt K b → Z | |Rhat (lossTable ℓ x) - Rbar ℓ P₀ x| ≤ w}
      ⊆ {x | |Rhat (lossTable (unitRule ℓ H) x) - Rbar (unitRule ℓ H) P₀ x| ≤ w'}
        ∪ {x | u < |(Rhat (lossTable (clipRule ℓ H) x) - Rbar (clipRule ℓ H) P₀ x)
          - (Rhat (lossTable ℓ x) - Rbar ℓ P₀ x)|} := fun x hx => by
    by_cases hu : u < |(Rhat (lossTable (clipRule ℓ H) x) - Rbar (clipRule ℓ H) P₀ x)
          - (Rhat (lossTable ℓ x) - Rbar ℓ P₀ x)|
    · exact Or.inr hu
    · left
      show |Rhat (lossTable (unitRule ℓ H) x) - Rbar (unitRule ℓ H) P₀ x| ≤ w'
      rw [Rhat_unit hK hb, Rbar_unit hK hb hℓ hH.le, add_sub_add_right_eq_sub, ← sub_div, abs_div,
        abs_of_pos ha, div_le_iff₀ ha]
      have h3 := abs_add_le ((Rhat (lossTable (clipRule ℓ H) x) - Rbar (clipRule ℓ H) P₀ x)
          - (Rhat (lossTable ℓ x) - Rbar ℓ P₀ x)) (Rhat (lossTable ℓ x) - Rbar ℓ P₀ x)
      rw [sub_add_cancel] at h3
      have h4 : |Rhat (lossTable ℓ x) - Rbar ℓ P₀ x| ≤ w := hx
      linarith [not_lt.1 hu]
  have h3 := (measureReal_mono (μ := sampleLaw K b P₀) sub).trans (measureReal_union_le _ _)
  linarith

/-- Transfers a lower bound for widths to the clipped loss. `hlow` is the lower bound for the
original rule, for all confidence sets with coverage `1-(α+δ)`. -/
lemma width_unit (hK : 1 ≤ K) (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    {H u α δ L : ℝ} (hH : 0 < H) (hu : 0 ≤ u)
    {𝒰 : Type*} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (hlow : ∀ C : Set (((Pt K b → ℝ) × 𝒰) × ℝ), MeasurableSet C →
      1 - (α + δ) ≤ coverage K b ℓ P₁ ν C → ENNReal.ofReal L ≤ meanWidth K b ℓ P₀ ν C)
    (hdev : (sampleLaw K b P₁).real {x | u < |Rbar (clipRule ℓ H) P₁ x - Rbar ℓ P₁ x|} ≤ δ)
    {A B : (Pt K b → ℝ) × 𝒰 → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hcov : 1 - α ≤ ((sampleLaw K b P₁).prod ν).real
      {q | A (lossTable (unitRule ℓ H) q.1, q.2) ≤ Rbar (unitRule ℓ H) P₁ q.1 ∧
        Rbar (unitRule ℓ H) P₁ q.1 ≤ B (lossTable (unitRule ℓ H) q.1, q.2)}) :
    ENNReal.ofReal ((L - 2 * u) / (2 * H)) ≤ ∫⁻ q, ENNReal.ofReal
      (B (lossTable (unitRule ℓ H) q.1, q.2) - A (lossTable (unitRule ℓ H) q.1, q.2))
        ∂((sampleLaw K b P₀).prod ν) := by
  have ha : 0 < 2 * H := by linarith
  let φ : (Pt K b → ℝ) × 𝒰 → (Pt K b → ℝ) × 𝒰 := fun y => (squash H y.1, y.2)
  have mφ : Measurable φ := ((measurable_squash H).comp measurable_fst).prodMk measurable_snd
  let A' : (Pt K b → ℝ) × 𝒰 → ℝ := fun y => 2 * H * (A (φ y) - 1 / 2) - u
  let B' : (Pt K b → ℝ) × 𝒰 → ℝ := fun y => 2 * H * (B (φ y) - 1 / 2) + u
  have mA : Measurable A' := (((hA.comp mφ).sub_const _).const_mul _).sub_const _
  have mB : Measurable B' := (((hB.comp mφ).sub_const _).const_mul _).add_const _
  have hC := measurableSet_band mA mB
  set bad : Set ((Pt K b → Z) × 𝒰) := {q | u < |Rbar (clipRule ℓ H) P₁ q.1 - Rbar ℓ P₁ q.1|} with hbad
  have hbadP : ((sampleLaw K b P₁).prod ν).real bad ≤ δ := by
    have e : bad = {x | u < |Rbar (clipRule ℓ H) P₁ x - Rbar ℓ P₁ x|} ×ˢ (univ : Set 𝒰) := by
      ext q; simp [hbad]
    rw [e, measureReal_prod_prod]; simpa using hdev
  have sub : {q : (Pt K b → Z) × 𝒰 | A (lossTable (unitRule ℓ H) q.1, q.2) ≤ Rbar (unitRule ℓ H) P₁ q.1 ∧
        Rbar (unitRule ℓ H) P₁ q.1 ≤ B (lossTable (unitRule ℓ H) q.1, q.2)}
      ⊆ {q | ((lossTable ℓ q.1, q.2), Rbar ℓ P₁ q.1) ∈
        {x : ((Pt K b → ℝ) × 𝒰) × ℝ | A' x.1 ≤ x.2 ∧ x.2 ≤ B' x.1}} ∪ bad := by
    rintro q ⟨h1, h2⟩
    by_cases hq : q ∈ bad
    · exact Or.inr hq
    · left
      have hq' : ¬ u < |Rbar (clipRule ℓ H) P₁ q.1 - Rbar ℓ P₁ q.1| := hq
      have h3 := abs_le.1 (not_lt.1 hq')
      rw [Rbar_unit hK hb hℓ hH.le] at h1 h2
      have h1' : A (φ (lossTable ℓ q.1, q.2)) - 1 / 2 ≤ Rbar (clipRule ℓ H) P₁ q.1 / (2 * H) := by
        have : A (φ (lossTable ℓ q.1, q.2)) ≤ Rbar (clipRule ℓ H) P₁ q.1 / (2 * H) + 1 / 2 := h1
        linarith
      have h2' : Rbar (clipRule ℓ H) P₁ q.1 / (2 * H) ≤ B (φ (lossTable ℓ q.1, q.2)) - 1 / 2 := by
        have : Rbar (clipRule ℓ H) P₁ q.1 / (2 * H) + 1 / 2 ≤ B (φ (lossTable ℓ q.1, q.2)) := h2
        linarith
      rw [le_div_iff₀ ha] at h1'
      rw [div_le_iff₀ ha] at h2'
      constructor
      · show 2 * H * (A (φ (lossTable ℓ q.1, q.2)) - 1 / 2) - u ≤ Rbar ℓ P₁ q.1
        linarith [h3.2]
      · show Rbar ℓ P₁ q.1 ≤ 2 * H * (B (φ (lossTable ℓ q.1, q.2)) - 1 / 2) + u
        linarith [h3.1]
  have hcov' : 1 - (α + δ) ≤ coverage K b ℓ P₁ ν
      {x : ((Pt K b → ℝ) × 𝒰) × ℝ | A' x.1 ≤ x.2 ∧ x.2 ≤ B' x.1} := by
    have h3 := (measureReal_mono (μ := (sampleLaw K b P₁).prod ν) sub).trans (measureReal_union_le _ _)
    unfold coverage
    linarith
  have h := hlow _ hC hcov'
  have hw : meanWidth K b ℓ P₀ ν {x : ((Pt K b → ℝ) × 𝒰) × ℝ | A' x.1 ≤ x.2 ∧ x.2 ≤ B' x.1}
      ≤ ENNReal.ofReal (2 * H) * (∫⁻ q, ENNReal.ofReal
        (B (lossTable (unitRule ℓ H) q.1, q.2) - A (lossTable (unitRule ℓ H) q.1, q.2))
          ∂((sampleLaw K b P₀).prod ν)) + ENNReal.ofReal (2 * u) := by
    have mU : Measurable fun q : (Pt K b → Z) × 𝒰 => (lossTable (unitRule ℓ H) q.1, q.2) :=
      ((measurable_unitTable hℓ H).comp measurable_fst).prodMk measurable_snd
    have mw : Measurable fun q : (Pt K b → Z) × 𝒰 => ENNReal.ofReal
        (B (lossTable (unitRule ℓ H) q.1, q.2) - A (lossTable (unitRule ℓ H) q.1, q.2)) :=
      ((hB.comp mU).sub (hA.comp mU)).ennreal_ofReal
    rw [← lintegral_const_mul _ mw]
    have ec : ENNReal.ofReal (2 * u) = ∫⁻ _ : (Pt K b → Z) × 𝒰, ENNReal.ofReal (2 * u)
        ∂((sampleLaw K b P₀).prod ν) := by simp
    rw [ec, ← lintegral_add_right _ measurable_const]
    unfold meanWidth
    refine lintegral_mono fun q => ?_
    show volume {r : ℝ | A' (lossTable ℓ q.1, q.2) ≤ r ∧ r ≤ B' (lossTable ℓ q.1, q.2)} ≤ _
    rw [volume_band, ← ENNReal.ofReal_mul ha.le]
    refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) ENNReal.ofReal_add_le
    show 2 * H * (B (φ (lossTable ℓ q.1, q.2)) - 1 / 2) + u - (2 * H * (A (φ (lossTable ℓ q.1, q.2)) - 1 / 2) - u)
      = 2 * H * (B (φ (lossTable ℓ q.1, q.2)) - A (φ (lossTable ℓ q.1, q.2))) + 2 * u
    ring
  have h3 := h.trans hw
  rw [ENNReal.ofReal_div_of_pos ha]
  refine ENNReal.div_le_of_le_mul ?_
  rw [ENNReal.ofReal_sub _ (by linarith)]
  exact (tsub_le_iff_right.2 h3).trans_eq (mul_comm _ _)

end Transfer

/-- The main theorem for bounded losses: with losses in `[0,1]` the constant is still
`√(1+μ_{K,b})`. For all `K ≥ 2`, `b ≥ 1`, `0 < α < 1` and `η > 0` there are a learning rule with
losses in `[0,1]` and two populations `P₀`, `P₁` such that: `D_n(P₀) > 0`, `|C_n| ≤ η D_n` under
`P₀`, and the two values of `D_n` differ by a relative error of at most `η`; the loss tables are
within `η` in total variation; the textbook interval `R̂ ± z_{α/2}√(D_n/n)` has coverage at least
`1-α-η` under `P₀`; and every interval `[A,B]` that reads only the loss table (possibly with an
independent seed) and has coverage at least `1-α` under `P₁` has expected width at least
`√(1+μ_{K,b}) - η` times the textbook width under `P₀`. -/
theorem bounded_price {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z),
      Measurable (lossTable (K := K) (b := b) ℓ) ∧ (∀ S z, ℓ S z ∈ Icc (0 : ℝ) 1) ∧
      ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
        0 < Dn K b ℓ P₀ ∧ |Cn K b ℓ P₀| ≤ η * Dn K b ℓ P₀ ∧
        |Dn K b ℓ P₁ - Dn K b ℓ P₀| ≤ η * Dn K b ℓ P₀ ∧
        TVLe (tableLaw K b ℓ P₀) (tableLaw K b ℓ P₁) η ∧
        1 - α - η ≤ (sampleLaw K b P₀).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P₀ x|
          ≤ plainWidth ((K : ℝ) * b) α (Dn K b ℓ P₀) / 2} ∧
        ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
          ∀ A B : (Pt K b → ℝ) × 𝒰 → ℝ, Measurable A → Measurable B →
            1 - α ≤ ((sampleLaw K b P₁).prod ν).real {q | A (lossTable ℓ q.1, q.2) ≤ Rbar ℓ P₁ q.1 ∧
              Rbar ℓ P₁ q.1 ≤ B (lossTable ℓ q.1, q.2)} →
            ENNReal.ofReal ((√(1 + mu K b) - η) * plainWidth ((K : ℝ) * b) α (Dn K b ℓ P₀))
              ≤ ∫⁻ q, ENNReal.ofReal (B (lossTable ℓ q.1, q.2) - A (lossTable ℓ q.1, q.2))
                ∂((sampleLaw K b P₀).prod ν) := by
  have hK1 : 1 ≤ K := by omega
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := by positivity
  obtain ⟨ε₀, cs, hε₀, hε₁, hcs₀, hcs, hratio⟩ := price_ratio_approach hK hb hα hα1 (half_pos hη)
  have hε₂ : 0 < min (ε₀ / 2) (η / 3) := lt_min (by linarith) (by linarith)
  set ε₂ := min (ε₀ / 2) (η / 3) with hε₂def
  obtain ⟨Z, mZ, ℓ, hℓ, G⟩ := price_of_table_only hK hb hε₂
  obtain ⟨P, hP, HP⟩ := G 0 cs 1 (by norm_num) le_rfl hcs₀ hcs one_pos
  obtain ⟨h1, h2, h3, -, h5, -⟩ := HP 0
  have i0 : (0 : ℝ) ∈ Icc 0 cs := ⟨le_rfl, hcs₀⟩
  have i1 : cs ∈ Icc 0 cs := ⟨hcs₀, le_rfl⟩
  have := hP 0 0
  have := hP cs 0
  obtain ⟨r0, d0, c0, -⟩ := h1 0 i0
  obtain ⟨r1, d1, -, -⟩ := h1 cs i1
  have T := h2 0 i0 cs i1
  have E0 := err_near hℓ r0.target (h3 0 i0)
  have low := fun (𝒰 : Type) (m : MeasurableSpace 𝒰) (ν : Measure 𝒰) (hν : IsProbabilityMeasure ν) C hC hcov =>
    h5 (α + ε₀) 𝒰 m ν hν C hC hcov 0 i0
  clear h1 h2 h3 h5 HP
  set P₀ := P 0 0
  set P₁ := P cs 0
  set n : ℝ := (K : ℝ) * b with hndef
  have hW : 0 < plainWidth n α 1 := plainWidth_pos hn one_pos hα hα1
  set W := plainWidth n α 1 with hWdef
  have hα' : 0 < min (η / 3) ((1 - α) / 2) := lt_min (by linarith) (by linarith)
  set α' := α + min (η / 3) ((1 - α) / 2) with hα'def
  have hα'1 : α' < 1 := by have := min_le_right (η / 3) ((1 - α) / 2); linarith
  have hα'2 : α' ≤ α + η / 3 := by have := min_le_left (η / 3) ((1 - α) / 2); linarith
  have hv : 0 < (1 + 0) * 1 / n := by positivity
  have hw' : √((1 + 0) * 1 / n) * zq (α' / 2) < W / 2 := by
    have hz : zq (α' / 2) < zq (α / 2) := zq_strictAnti (by linarith) (by linarith) (by linarith)
    have hs : 0 < √(1 / n) := Real.sqrt_pos.2 (by positivity)
    rw [hWdef]; unfold plainWidth
    rw [show (1 + 0) * 1 / n = 1 / n by ring]
    nlinarith
  set w := √((1 + 0) * 1 / n) * zq (α' / 2) with hwdef
  have hu₁ : 0 < (W / 2 - w) / 2 := by linarith
  set u₁ := (W / 2 - w) / 2 with hu₁def
  have cov0 := cover_of_err_near hℓ r0.target (v := Real.toNNReal ((1 + 0) * 1 / n)) (by simpa using hv)
    (α := α') (w := w) (by linarith) hα'1 (by rw [Real.coe_toNNReal _ hv.le]) E0
  have t0 := tendsto_Dn_clip hb hℓ r0.newLoss r0.loss
  have t1 := tendsto_Dn_clip hb hℓ r1.newLoss r1.loss
  have tc := tendsto_Cn_clip hb hℓ r0.newLoss r0.loss
  rw [d0] at t0; rw [d1] at t1; rw [c0, zero_mul] at tc
  have mRh : ∀ H, Measurable fun x : Pt K b → Z => Rhat (lossTable (clipRule ℓ H) x) := fun H =>
    measurable_Rhat.comp (measurable_clipTable hℓ H)
  have p0 := tendsto_prob_of_pointwise (sampleLaw K b P₀)
    (f := fun H x => Rhat (lossTable (clipRule ℓ H) x) - Rbar (clipRule ℓ H) P₀ x)
    (g := fun x => Rhat (lossTable ℓ x) - Rbar ℓ P₀ x)
    (fun H => (mRh H).sub (measurable_Rbar_gen hb (measurable_clipTable hℓ H)))
    ((measurable_Rhat.comp hℓ).sub (measurable_Rbar_gen hb hℓ))
    (fun x => (tendsto_Rhat_clip x).sub (tendsto_Rbar_clip hb hℓ r0.newLoss x)) hu₁
  have hu : 0 < η / 8 * W := by positivity
  have p1 := tendsto_prob_of_pointwise (sampleLaw K b P₁)
    (f := fun H x => Rbar (clipRule ℓ H) P₁ x) (g := fun x => Rbar ℓ P₁ x)
    (fun H => measurable_Rbar_gen hb (measurable_clipTable hℓ H)) (measurable_Rbar_gen hb hℓ)
    (fun x => tendsto_Rbar_clip hb hℓ r1.newLoss x) hu
  have q0 : Tendsto (fun H => plainWidth n α (Dn K b (clipRule ℓ H) P₀)) atTop (𝓝 W) :=
    ((continuous_plainWidth n α).tendsto 1).comp t0
  have e1 : ∀ᶠ H in atTop, 0 < Dn K b (clipRule ℓ H) P₀ := t0.eventually (lt_mem_nhds one_pos)
  have e2 : ∀ᶠ H in atTop, |Cn K b (clipRule ℓ H) P₀| - η * Dn K b (clipRule ℓ H) P₀ < 0 := by
    have : Tendsto (fun H => |Cn K b (clipRule ℓ H) P₀| - η * Dn K b (clipRule ℓ H) P₀) atTop
        (𝓝 (|0| - η * 1)) := tc.abs.sub (t0.const_mul η)
    exact this.eventually (gt_mem_nhds (by simpa using hη))
  have e3 : ∀ᶠ H in atTop, |Dn K b (clipRule ℓ H) P₁ - Dn K b (clipRule ℓ H) P₀|
      - η * Dn K b (clipRule ℓ H) P₀ < 0 := by
    have : Tendsto (fun H => |Dn K b (clipRule ℓ H) P₁ - Dn K b (clipRule ℓ H) P₀|
      - η * Dn K b (clipRule ℓ H) P₀) atTop (𝓝 (|1 - 1| - η * 1)) := (t1.sub t0).abs.sub (t0.const_mul η)
    exact this.eventually (gt_mem_nhds (by simpa using hη))
  have e4 := p0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 3))
  have e5 := p1.eventually (gt_mem_nhds hε₀)
  have e6 : ∀ᶠ H in atTop, w + u₁ < plainWidth n α (Dn K b (clipRule ℓ H) P₀) / 2 :=
    (q0.div_const 2).eventually (lt_mem_nhds (by linarith))
  have e7 : ∀ᶠ H in atTop, (√(1 + mu K b) - η) * plainWidth n α (Dn K b (clipRule ℓ H) P₀)
      < (√(1 + mu K b) - 3 * η / 4) * W :=
    (q0.const_mul _).eventually (gt_mem_nhds (mul_lt_mul_of_pos_right (by linarith) hW))
  obtain ⟨H, hH, e1, e2, e3, e4, e5, e6, e7⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and e7))))))).exists
  have ha : 0 < 2 * H := by linarith
  have ha2 : 0 < (2 * H) ^ 2 := by positivity
  have eD0 := Dn_unit (P := P₀) hb hℓ hH.le
  have eD1 := Dn_unit (P := P₁) hb hℓ hH.le
  have eC0 := Cn_unit (P := P₀) hb hℓ hH.le
  refine ⟨Z, mZ, unitRule ℓ H, measurable_unitTable hℓ H, unitRule_mem hH ℓ, P₀, P₁, inferInstance,
    inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eD0]; positivity
  · rw [eC0, eD0, abs_div, abs_of_pos ha2, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right ha2).2 (by linarith)
  · rw [eD0, eD1, ← sub_div, abs_div, abs_of_pos ha2, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right ha2).2 (by linarith)
  · rw [tableLaw_unit hℓ, tableLaw_unit hℓ]
    refine (T.map (measurable_squash H)).mono ?_
    have := min_le_right (ε₀ / 2) (η / 3); linarith
  · have h := cover_unit (w' := plainWidth n α (Dn K b (unitRule ℓ H) P₀) / 2) (β := α' + ε₂) (δ := η / 3)
      hK1 hb hℓ hH (w := w) (u := u₁) (by
        rw [eD0, plainWidth_scale _ _ _ ha]
        rw [show 2 * H * (plainWidth n α (Dn K b (clipRule ℓ H) P₀) / (2 * H) / 2)
          = plainWidth n α (Dn K b (clipRule ℓ H) P₀) / 2 by field_simp]
        exact e6.le) (by linarith) e4.le
    have := min_le_right (ε₀ / 2) (η / 3)
    linarith
  · intro 𝒰 m𝒰 ν hν A B hA hB hcov
    have h := width_unit (P₀ := P₀) (P₁ := P₁) (δ := ε₀) hK1 hb hℓ hH hu.le ν
      (low 𝒰 m𝒰 ν hν) e5.le hA hB hcov
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
    rw [eD0, plainWidth_scale _ _ _ ha, ← mul_div_assoc]
    refine (div_le_div_iff_of_pos_right ha).2 (e7.le.trans ?_)
    have h6 := hratio n 1 hn one_pos
    have h7 : priceWidth n α ε₀ cs 1 ≤ priceWidth n (α + ε₀) ε₂ cs 1 := by
      unfold priceWidth
      have hq : zq (α / 2 + ε₀) ≤ zq ((α + ε₀) / 2 + ε₂) := by
        have hle : (α + ε₀) / 2 + ε₂ ≤ α / 2 + ε₀ := by
          have := min_le_left (ε₀ / 2) (η / 3); linarith
        rcases hle.eq_or_lt with h | h
        · rw [h]
        · exact (zq_strictAnti (by linarith) h (by linarith)).le
      gcongr
    have h8 : (√(1 + mu K b) - η / 2) * W ≤ priceWidth n (α + ε₀) ε₂ cs 1 := h6.trans h7
    linarith

end PriceOfTable
