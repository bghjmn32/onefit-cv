import PriceLean.Sharp
/-! # Exact constants, and unbiasedness of `D̂` -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

theorem mu_isLeast {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) :
    IsLeast {κ : ℝ | ∀ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z) (P : Measure Z),
      IsProbabilityMeasure P → Measurable (lossTable (K := K) (b := b) ℓ) →
      (∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) →
      Cn K b ℓ P ≤ κ * Dn K b ℓ P} (mu K b) := by
  refine ⟨fun Z _ ℓ P _ hℓ h2 => (Cn_le_mu hK hb hℓ h2).2, fun κ hκ => ?_⟩
  have hμ := mu_pos hK hb
  by_contra hlt
  have hlt := not_le.1 hlt
  obtain ⟨Z, mZ, ℓ, hℓ, H⟩ := price_of_table_only hK hb one_pos
  obtain ⟨P, hP, HP⟩ := H 0 (max 0 ((κ + mu K b) / 2)) 1 (by norm_num) le_rfl (le_max_left _ _)
    (max_lt hμ (by linarith)) one_pos
  obtain ⟨r, d, c, -⟩ := (HP 0).1 _ ⟨le_max_left _ _, le_rfl⟩
  have := hκ Z mZ ℓ _ (hP _ 0) hℓ r.loss
  rw [c, d] at this
  have := le_max_right 0 ((κ + mu K b) / 2)
  linarith

theorem neg_one_isGreatest {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) :
    IsGreatest {κ : ℝ | ∀ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z) (P : Measure Z),
      IsProbabilityMeasure P → Measurable (lossTable (K := K) (b := b) ℓ) →
      (∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) →
      κ * Dn K b ℓ P ≤ Cn K b ℓ P} (-1) := by
  refine ⟨fun Z _ ℓ P _ hℓ h2 => by
    have := (Cn_le_mu hK hb hℓ h2).1; linarith, fun κ hκ => ?_⟩
  have hμ := mu_pos hK hb
  by_contra hlt
  have hlt := not_le.1 hlt
  obtain ⟨Z, mZ, ℓ, hℓ, H⟩ := price_of_table_only hK hb one_pos
  have h1 : -1 < min 0 ((κ - 1) / 2) := lt_min (by norm_num) (by linarith)
  obtain ⟨P, hP, HP⟩ := H (min 0 ((κ - 1) / 2)) 0 1 h1 (min_le_left _ _) le_rfl hμ one_pos
  obtain ⟨r, d, c, -⟩ := (HP 0).1 _ ⟨le_rfl, min_le_left _ _⟩
  have := hκ Z mZ ℓ _ (hP _ 0) hℓ r.loss
  rw [c, d] at this
  have := min_le_right 0 ((κ - 1) / 2)
  linarith

theorem widening_isLeast {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    IsLeast {lam : ℝ | 0 ≤ lam ∧ ∀ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z) (P : Measure Z),
      IsProbabilityMeasure P → Measurable (lossTable (K := K) (b := b) ℓ) →
      (∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) →
      0 < Dn K b ℓ P + Cn K b ℓ P → ∀ ε : ℝ,
      TVLe ((sampleLaw K b P).map fun x => Rhat (lossTable ℓ x) - Rbar ℓ P x)
        (gaussianReal 0 (Real.toNNReal ((Dn K b ℓ P + Cn K b ℓ P) / ((K : ℝ) * b)))) ε →
      1 - α - ε ≤ (sampleLaw K b P).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P x|
        ≤ lam * (plainWidth ((K : ℝ) * b) α (Dn K b ℓ P) / 2)}} √(1 + mu K b) := by
  refine ⟨⟨Real.sqrt_nonneg _, fun Z _ ℓ P _ hℓ h2 hs ε h => widening_suffices hK hb hℓ h2 hα hα1 hs h⟩, ?_⟩
  rintro lam ⟨hl0, hl⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := by positivity
  by_contra hlt
  have hη : 0 < √(1 + mu K b) - lam := by linarith [not_le.1 hlt]
  obtain ⟨ε, cs, hε, hε1, hcs₀, hcs, hratio⟩ := price_ratio_approach hK hb hα hα1 (half_pos hη)
  obtain ⟨Z, mZ, ℓ, hℓ, H⟩ := price_of_table_only hK hb (half_pos hε)
  obtain ⟨P, hP, HP⟩ := H 0 cs 1 (by norm_num) le_rfl hcs₀ hcs one_pos
  obtain ⟨h1, -, h3, -, h5, -⟩ := HP 0
  have i1 : cs ∈ Icc 0 cs := ⟨hcs₀, le_rfl⟩
  have := hP cs 0
  obtain ⟨r, d, c, -⟩ := h1 cs i1
  have E := err_near hℓ r.target (h3 cs i1)
  have hW := plainWidth_pos (α := α) hn one_pos hα hα1
  set W := plainWidth ((K : ℝ) * b) α 1 with hWdef
  have cov := hl Z mZ ℓ (P cs 0) inferInstance hℓ r.loss (by rw [d, c]; linarith) (ε / 2)
    (by rw [d, c, show (1 : ℝ) + cs * 1 = (1 + cs) * 1 by ring]; exact E)
  rw [d] at cov
  have hC : MeasurableSet {y : ((Pt K b → ℝ) × Unit) × ℝ | |Rhat y.1.1 - y.2| ≤ lam * (W / 2)} :=
    measurableSet_le ((measurable_Rhat.comp (measurable_fst.comp measurable_fst)).sub measurable_snd).abs
      measurable_const
  have cov' : 1 - (α + ε / 2) ≤ coverage K b ℓ (P cs 0) (Measure.dirac ())
      {y : ((Pt K b → ℝ) × Unit) × ℝ | |Rhat y.1.1 - y.2| ≤ lam * (W / 2)} := by
    unfold coverage
    have e : {q : (Pt K b → Z) × Unit | ((lossTable ℓ q.1, q.2), Rbar ℓ (P cs 0) q.1) ∈
        {y : ((Pt K b → ℝ) × Unit) × ℝ | |Rhat y.1.1 - y.2| ≤ lam * (W / 2)}}
        = {x | |Rhat (lossTable ℓ x) - Rbar ℓ (P cs 0) x| ≤ lam * (W / 2)} ×ˢ (univ : Set Unit) := by
      ext q; simp
    rw [e, measureReal_prod_prod]
    simp only [probReal_univ, mul_one]
    linarith
  have low := h5 (α + ε / 2) Unit inferInstance (Measure.dirac ()) inferInstance _ hC cov' cs i1
  have wid : meanWidth K b ℓ (P cs 0) (Measure.dirac ())
      {y : ((Pt K b → ℝ) × Unit) × ℝ | |Rhat y.1.1 - y.2| ≤ lam * (W / 2)} = ENNReal.ofReal (lam * W) := by
    unfold meanWidth
    have e : ∀ q : (Pt K b → Z) × Unit, volume {r : ℝ | ((lossTable ℓ q.1, q.2), r) ∈
        {y : ((Pt K b → ℝ) × Unit) × ℝ | |Rhat y.1.1 - y.2| ≤ lam * (W / 2)}} = ENNReal.ofReal (lam * W) :=
      fun q => by
        have : {r : ℝ | ((lossTable ℓ q.1, q.2), r) ∈
            {y : ((Pt K b → ℝ) × Unit) × ℝ | |Rhat y.1.1 - y.2| ≤ lam * (W / 2)}}
            = Icc (Rhat (lossTable ℓ q.1) - lam * (W / 2)) (Rhat (lossTable ℓ q.1) + lam * (W / 2)) := by
          ext r
          simp only [mem_ofPred_eq, mem_Icc, abs_le]
          constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [this, Real.volume_Icc]; congr 1; ring
    simp only [e]; simp
  rw [wid, ENNReal.ofReal_le_ofReal_iff (by positivity)] at low
  have h6 := hratio _ 1 hn one_pos
  have h7 : priceWidth ((K : ℝ) * b) α ε cs 1 ≤ priceWidth ((K : ℝ) * b) (α + ε / 2) (ε / 2) cs 1 := by
    unfold priceWidth
    have hq : zq (α / 2 + ε) ≤ zq ((α + ε / 2) / 2 + ε / 2) :=
      (zq_strictAnti (by linarith) (by linarith : (α + ε / 2) / 2 + ε / 2 < α / 2 + ε) (by linarith)).le
    gcongr
  have h8 : (√(1 + mu K b) - (√(1 + mu K b) - lam) / 2) * W ≤ lam * W := h6.trans (h7.trans low)
  have h9 := le_of_mul_le_mul_right h8 hW
  linarith

section Dhat
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma Dhat_eq (hb : 1 ≤ b) (x : Pt K b → Z) :
    Dhat (lossTable ℓ x) = (∑ k : Fin K, (∑ i : Fin b, resid ℓ P x (k, i) * resid ℓ P x (k, i)
      - (∑ i : Fin b, ∑ j : Fin b, resid ℓ P x (k, i) * resid ℓ P x (k, j)) / b)) / ((K : ℝ) * (b - 1)) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  unfold Dhat
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  set r : Fin b → ℝ := fun i => resid ℓ P x (k, i) with hr
  have e1 : ∀ i, lossTable ℓ x (k, i) = r i + foldRisk ℓ P x k := fun i => by simp [hr, resid]
  have e2 : (∑ j : Fin b, lossTable ℓ x (k, j)) / b = (∑ j, r j) / b + foldRisk ℓ P x k := by
    simp only [e1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [e2]
  simp only [e1]
  show _ = ∑ i, r i * r i - (∑ i, ∑ j, r i * r j) / b
  rw [← Finset.sum_mul_sum]
  have e3 : ∀ i, (r i + foldRisk ℓ P x k - ((∑ j, r j) / b + foldRisk ℓ P x k)) ^ 2
      = r i * r i - 2 * ((∑ j, r j) / b) * r i + ((∑ j, r j) / b) ^ 2 := fun i => by ring
  simp only [e3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem mean_Dhat (hK : 1 ≤ K) (hb : 2 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) :
    Integrable (fun x : Pt K b → Z => Dhat (lossTable ℓ x)) (sampleLaw K b P) ∧
    ∫ x : Pt K b → Z, Dhat (lossTable ℓ x) ∂sampleLaw K b P = Dn K b ℓ P := by
  have hb1 : 1 ≤ b := by omega
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hb2 : (b : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have h := sqInt_of_table hK hb1 hℓ h2
  have r2 := fun p => memLp_resid_gen hb1 hℓ h2 p
  have hint : ∀ p q : Pt K b, Integrable (fun x => resid ℓ P x p * resid ℓ P x q) (sampleLaw K b P) :=
    fun p q => (r2 p).integrable_mul (r2 q)
  simp only [Dhat_eq (ℓ := ℓ) (P := P) hb1]
  have i1 : ∀ k : Fin K, Integrable (fun x : Pt K b → Z => ∑ i : Fin b, resid ℓ P x (k, i) * resid ℓ P x (k, i))
      (sampleLaw K b P) := fun k => integrable_finsetSum _ fun i _ => hint _ _
  have i2 : ∀ k : Fin K, Integrable (fun x : Pt K b → Z => (∑ i : Fin b, ∑ j : Fin b,
      resid ℓ P x (k, i) * resid ℓ P x (k, j)) / b) (sampleLaw K b P) := fun k =>
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint _ _).div_const _
  have i3 : ∀ k : Fin K, Integrable (fun x : Pt K b → Z => ∑ i : Fin b, resid ℓ P x (k, i) * resid ℓ P x (k, i)
      - (∑ i : Fin b, ∑ j : Fin b, resid ℓ P x (k, i) * resid ℓ P x (k, j)) / b) (sampleLaw K b P) :=
    fun k => (i1 k).sub (i2 k)
  refine ⟨(integrable_finsetSum _ fun k _ => i3 k).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun k _ => i3 k]
  have e : ∀ k : Fin K, ∫ x : Pt K b → Z, (∑ i : Fin b, resid ℓ P x (k, i) * resid ℓ P x (k, i)
      - (∑ i : Fin b, ∑ j : Fin b, resid ℓ P x (k, i) * resid ℓ P x (k, j)) / b) ∂sampleLaw K b P
      = ((b : ℝ) - 1) * Gam ℓ P ((K - 1) * b) ((K - 1) * b) := fun k => by
    rw [integral_sub (i1 k) (i2 k), integral_div, integral_finsetSum _ fun i _ => hint _ _,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint _ _]
    have e1 : ∀ i : Fin b, ∫ x, resid ℓ P x (k, i) * resid ℓ P x (k, i) ∂sampleLaw K b P
        = Gam ℓ P ((K - 1) * b) ((K - 1) * b) := fun i => Mpq_self h (k, i)
    have e2 : ∀ i : Fin b, ∫ x, ∑ j : Fin b, resid ℓ P x (k, i) * resid ℓ P x (k, j) ∂sampleLaw K b P
        = Gam ℓ P ((K - 1) * b) ((K - 1) * b) := fun i => by
      rw [integral_finsetSum _ fun j _ => hint _ _, Finset.sum_eq_single i]
      · exact Mpq_self h (k, i)
      · intro j _ hj
        exact Mpq_same_fold h (fun hh => hj (congrArg Prod.snd hh).symm) rfl
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [e1, e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Dn_eq_Gam hK hb1 h]
  field_simp

theorem mean_widened_le (hK : 2 ≤ K) (hb : 2 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∫ x : Pt K b → Z, √(1 + mu K b) * plainWidth ((K : ℝ) * b) α (Dhat (lossTable ℓ x)) ∂sampleLaw K b P
      ≤ √(1 + mu K b) * plainWidth ((K : ℝ) * b) α (Dn K b ℓ P) := by
  obtain ⟨hi, hm⟩ := mean_Dhat (P := P) (by omega) hb hℓ h2
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have mX : Measurable fun x : Pt K b → Z => √(Dhat (lossTable ℓ x)) :=
    (measurable_Dhat.comp hℓ).sqrt
  have s2 : MemLp (fun x : Pt K b → Z => √(Dhat (lossTable ℓ x))) 2 (sampleLaw K b P) := by
    rw [memLp_two_iff_integrable_sq mX.aestronglyMeasurable]
    simpa only [Real.sq_sqrt (Dhat_nonneg (K := K) (b := b) (by omega) _)] using hi
  have hv := variance_nonneg (fun x : Pt K b → Z => √(Dhat (lossTable ℓ x))) (sampleLaw K b P)
  rw [variance_eq_sub s2] at hv
  simp only [Pi.pow_apply, Real.sq_sqrt (Dhat_nonneg (K := K) (b := b) (by omega) _), hm] at hv
  have key : ∫ x : Pt K b → Z, √(Dhat (lossTable ℓ x)) ∂sampleLaw K b P ≤ √(Dn K b ℓ P) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have e : ∀ D : ℝ, 0 ≤ D → plainWidth ((K : ℝ) * b) α D = 2 * zq (α / 2) / √((K : ℝ) * b) * √D :=
    fun D hD => by unfold plainWidth; rw [Real.sqrt_div hD]; ring
  have hD : 0 ≤ Dn K b ℓ P := by
    rw [← hm]; exact integral_nonneg fun x => Dhat_nonneg (by omega) _
  simp only [e _ (Dhat_nonneg (K := K) (b := b) (by omega) _), e _ hD]
  rw [integral_const_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key (by positivity)) (Real.sqrt_nonneg _)

end Dhat

theorem price_two_sided {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (∀ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z) (P : Measure Z), IsProbabilityMeasure P →
      Measurable (lossTable (K := K) (b := b) ℓ) →
      (∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) →
      0 < Dn K b ℓ P + Cn K b ℓ P → ∀ ε : ℝ,
      TVLe ((sampleLaw K b P).map fun x => Rhat (lossTable ℓ x) - Rbar ℓ P x)
        (gaussianReal 0 (Real.toNNReal ((Dn K b ℓ P + Cn K b ℓ P) / ((K : ℝ) * b)))) ε →
      1 - α - ε ≤ (sampleLaw K b P).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P x|
        ≤ √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dn K b ℓ P) / 2)}) ∧
    (∀ η : ℝ, 0 < η → ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z), Measurable (lossTable (K := K) (b := b) ℓ) ∧ ∀ D : ℝ, 0 < D →
      ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
        Regular K b ℓ P₀ ∧ Regular K b ℓ P₁ ∧
        Dn K b ℓ P₀ = D ∧ Dn K b ℓ P₁ = D ∧ Cn K b ℓ P₀ = 0 ∧
        TVLe (tableLaw K b ℓ P₀) (tableLaw K b ℓ P₁) η ∧
        1 - α - η ≤ (sampleLaw K b P₀).real
          {x | |Rhat (lossTable ℓ x) - Rbar ℓ P₀ x| ≤ plainWidth ((K : ℝ) * b) α D / 2} ∧
        ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
          ∀ C : Set (((Pt K b → ℝ) × 𝒰) × ℝ), MeasurableSet C → 1 - α ≤ coverage K b ℓ P₁ ν C →
            ENNReal.ofReal ((√(1 + mu K b) - η) * plainWidth ((K : ℝ) * b) α D)
              ≤ meanWidth K b ℓ P₀ ν C) :=
  ⟨fun _ _ _ _ _ hℓ h2 hs _ h => widening_suffices hK hb hℓ h2 hα hα1 hs h,
    fun _ hη => price_constant hK hb hα hα1 hη⟩

end PriceOfTable
