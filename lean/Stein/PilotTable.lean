import Mathlib
import CVBasics.Ext.TwoPoint
import Stein.PilotKernel

/-! # Laws of tables: a common lower bound -/

open MeasureTheory ProbabilityTheory Finset

namespace CVBasics.Table
open CVBasics.Lattice CVBasics.TwoPoint

variable {k b d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The number of errors in every fold of the binary table `e`. -/
def tableCount (e : Fin k → Fin b → Bool) : Fin k → ℕ :=
  fun a => (univ.filter fun i => e a i = true).card

/-- The number `M(s)` of tables compatible with the counts `s`. -/
def compatCount (k b : ℕ) (s : Fin k → ℕ) : ℕ :=
  (univ.filter fun e : Fin k → Fin b → Bool => tableCount e = s).card

/-- The law of the loss table `E`. -/
noncomputable def tableLaw (k b d : ℕ) (μΞ : Measure Ξ) (r : MomentRule d Ξ) :
    Measure (Fin k → Fin b → Bool) :=
  (fullLaw k b d μΞ).map (table r)

lemma card_bool_fun (m : ℕ) :
    (univ.filter fun f : Fin b → Bool => (univ.filter fun i => f i = true).card = m).card =
      b.choose m := by
  have hb : b.choose m = (powersetCard m (univ : Finset (Fin b))).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hb]
  refine Finset.card_nbij' (fun f => univ.filter fun i => f i = true) (fun t i => decide (i ∈ t))
    ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_coe, Finset.mem_filter] at hf
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hf.2⟩
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_powersetCard] at ht
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [show (univ.filter fun i => decide (i ∈ t) = true) = t by ext; simp]
    exact ht.2
  · intro f _
    funext i
    simp
  · intro t _
    ext i
    simp

theorem compatCount_eq (s : Fin k → ℕ) : compatCount k b s = ∏ a, b.choose (s a) := by
  have h : (univ.filter fun e : Fin k → Fin b → Bool => tableCount e = s) =
      Fintype.piFinset fun a => univ.filter fun f : Fin b → Bool =>
        (univ.filter fun i => f i = true).card = s a := by
    ext e
    simp [tableCount, Fintype.mem_piFinset, funext_iff]
  rw [compatCount, h, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun a _ => card_bool_fun (s a)

lemma card_false (φ : Fin b → Bool) :
    Fintype.card {i // φ i = false} = b - (univ.filter fun i => φ i = true).card := by
  have h1 : Fintype.card {i // φ i = false} = Fintype.card {i // ¬ (φ i = true)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
  rw [h1, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype]

lemma exists_perm_of_count_eq {f g : Fin b → Bool}
    (h : (univ.filter fun i => f i = true).card = (univ.filter fun i => g i = true).card) :
    ∃ τ : Equiv.Perm (Fin b), ∀ i, g i = f (τ i) := by
  have hc : ∀ c : Bool, Fintype.card {i // g i = c} = Fintype.card {i // f i = c} := by
    intro c
    cases c
    · rw [card_false, card_false, h]
    · rw [Fintype.card_subtype, Fintype.card_subtype]; exact h.symm
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c),
    fun i => (Equiv.ofFiberEquiv_map _ i).symm⟩

/-- Permutes the rows inside every fold. -/
def permData (σ : Fin k → Equiv.Perm (Fin b)) (z : Data k b d) : Data k b d :=
  fun a i => z a (σ a i)

/-- The permutation on the whole observation (the seeds do not move). -/
def permFull (σ : Fin k → Equiv.Perm (Fin b)) (ω : Data k b d × (Fin k → Ξ)) :
    Data k b d × (Fin k → Ξ) :=
  (permData σ ω.1, ω.2)

lemma pi_perm_invariant {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (σ : Equiv.Perm ι) :
    (Measure.pi fun _ : ι => μ).map (fun x i => x (σ i)) = Measure.pi fun _ : ι => μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i))
    (MeasurableSet.univ_pi hs)]
  have : (fun x : ι → α => fun i => x (σ i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun j => s (σ.symm j) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h j; simpa using h (σ.symm j)
    · intro h i; simpa using h (σ i)
  rw [this, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm (fun i => μ (s i))

lemma measurePreserving_permData (σ : Fin k → Equiv.Perm (Fin b)) :
    MeasurePreserving (permData (d := d) σ) (dataLaw k b d) (dataLaw k b d) := by
  unfold dataLaw
  exact measurePreserving_pi (f := fun a (Z : Fin b → Row d) i => Z (σ a i)) _ _ fun a =>
    ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply _, pi_perm_invariant (rowLaw d) (σ a)⟩

lemma measurePreserving_permFull (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ]
    (σ : Fin k → Equiv.Perm (Fin b)) :
    MeasurePreserving (permFull (d := d) σ) (fullLaw k b d μΞ) (fullLaw k b d μΞ) :=
  (measurePreserving_permData σ).prod (MeasurePreserving.id _)

lemma colsum_perm (τ : Equiv.Perm (Fin b)) (Z : Fin b → Row d) (j : Fin d) :
    ∑ i, Z (τ i) j = ∑ i, Z i j :=
  Equiv.sum_comp τ (fun i => Z i j)

lemma gram_perm (τ : Equiv.Perm (Fin b)) (Z : Fin b → Row d) (j l : Fin d) :
    ∑ i, Z (τ i) j * Z (τ i) l = ∑ i, Z i j * Z i l :=
  Equiv.sum_comp τ (fun i => Z i j * Z i l)

lemma trainMean_perm (σ : Fin k → Equiv.Perm (Fin b)) (z : Data k b d) (a : Fin k) :
    trainMean (permData σ z) a = trainMean z a := by
  funext j; simp only [trainMean, permData, colsum_perm]

lemma trainCov_perm (σ : Fin k → Equiv.Perm (Fin b)) (z : Data k b d) (a : Fin k) :
    trainCov (permData σ z) a = trainCov z a := by
  funext j l
  simp only [trainCov, trainMean_perm]
  simp only [permData, gram_perm]

lemma proj_perm (r : MomentRule d Ξ) (σ : Fin k → Equiv.Perm (Fin b))
    (ω : Data k b d × (Fin k → Ξ)) (a : Fin k) (i : Fin b) :
    proj r (permFull σ ω) a i = proj r ω a (σ a i) := by
  have hdir : direction r (permData σ ω.1) ω.2 a = direction r ω.1 ω.2 a := by
    simp only [direction, trainMean_perm, trainCov_perm]
  simp only [proj, permFull, hdir]
  rfl

lemma table_perm (r : MomentRule d Ξ) (σ : Fin k → Equiv.Perm (Fin b))
    (ω : Data k b d × (Fin k → Ξ)) (a : Fin k) (i : Fin b) :
    table r (permFull σ ω) a i = table r ω a (σ a i) := by
  simp only [table, proj_perm]

lemma counts_eq_tableCount (r : MomentRule d Ξ) (ω : Data k b d × (Fin k → Ξ)) :
    counts r ω = tableCount (table r ω) := by
  funext a; simp [counts, tableCount, table]

lemma measurable_table (r : MomentRule d Ξ) : Measurable (table (k := k) (b := b) r) := by
  refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun i => measurable_to_bool ?_
  have : (fun ω => table r ω a i) ⁻¹' {true} = {ω | proj r ω a i < 0} := by ext ω; simp [table]
  rw [this]; exact measurableSet_lt (measurable_proj r a i) measurable_const

instance isProbabilityMeasure_tableLaw (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ]
    (r : MomentRule d Ξ) : IsProbabilityMeasure (tableLaw k b d μΞ r) :=
  ⟨by rw [tableLaw, Measure.map_apply (measurable_table r) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

lemma prob_table_eq (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ] (r : MomentRule d Ξ)
    {e e' : Fin k → Fin b → Bool} (h : tableCount e = tableCount e') :
    (fullLaw k b d μΞ) {ω | table r ω = e'} = (fullLaw k b d μΞ) {ω | table r ω = e} := by
  choose σ hσ using fun a => exists_perm_of_count_eq (f := e a) (g := e' a) (congrFun h a)
  have hset : {ω : Data k b d × (Fin k → Ξ) | table r ω = e'} =
      permFull (fun a => (σ a).symm) ⁻¹' {ω | table r ω = e} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, funext_iff, table_perm]
    constructor
    · intro h' a i
      rw [h' a ((σ a).symm i), hσ a, Equiv.apply_symm_apply]
    · intro h' a i
      rw [hσ a i, ← h' a (σ a i), Equiv.symm_apply_apply]
  rw [hset, (measurePreserving_permFull μΞ _).measure_preimage
    (show MeasurableSet {ω : Data k b d × (Fin k → Ξ) | table r ω = e} from
      (measurable_table r) (measurableSet_singleton e)).nullMeasurableSet]

theorem table_prob (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ] (r : MomentRule d Ξ)
    (e : Fin k → Fin b → Bool) :
    (tableLaw k b d μΞ r).real {e} =
      (fullLaw k b d μΞ).real {ω | counts r ω = tableCount e} / compatCount k b (tableCount e) := by
  set s := tableCount e with hs
  have hT : ∀ e', (tableLaw k b d μΞ r).real {e'} = (fullLaw k b d μΞ).real {ω | table r ω = e'} := by
    intro e'
    rw [tableLaw, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_table r) (measurableSet_singleton e')]
    rfl
  have hcnt : (fullLaw k b d μΞ).real {ω | counts r ω = s} =
      (tableLaw k b d μΞ r).real ↑(univ.filter fun e' : Fin k → Fin b → Bool => tableCount e' = s) := by
    rw [tableLaw, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_table r) (Finset.finite_toSet _).measurableSet]
    congr 2
    ext ω
    simp [counts_eq_tableCount]
  rw [hcnt, ← sum_measureReal_singleton]
  have hconst : ∀ e' ∈ (univ.filter fun e' : Fin k → Fin b → Bool => tableCount e' = s),
      (tableLaw k b d μΞ r).real {e'} = (tableLaw k b d μΞ r).real {e} := by
    intro e' he'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
    rw [hT, hT, measureReal_def, measureReal_def, prob_table_eq μΞ r (he'.trans hs).symm]
  have hcard : ((univ.filter fun e' : Fin k → Fin b → Bool => tableCount e' = s).card : ℝ) =
      compatCount k b s := rfl
  have hM : (compatCount k b s : ℝ) ≠ 0 := by
    have : 0 < compatCount k b s := Finset.card_pos.mpr ⟨e, by simp [hs]⟩
    exact_mod_cast this.ne'
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard]
  field_simp

/-- Weights on tables: `a/M(s)` for tables whose counts lie in the box, 0 for all others. -/
noncomputable def wgt (k b : ℕ) (C a : ℝ) (e : Fin k → Fin b → Bool) : ℝ :=
  if tableCount e ∈ box k b C then a / compatCount k b (tableCount e) else 0

/-- The common dominated measure. -/
noncomputable def commonMeasure (k b : ℕ) (C a : ℝ) : Measure (Fin k → Fin b → Bool) :=
  Measure.sum fun e => ENNReal.ofReal (wgt k b C a e) • Measure.dirac e

lemma wgt_nonneg {C a : ℝ} (ha : 0 ≤ a) (e : Fin k → Fin b → Bool) : 0 ≤ wgt k b C a e := by
  unfold wgt; split_ifs <;> positivity

lemma compatCount_ne_zero {C : ℝ} {s : Fin k → ℕ} (hs : s ∈ box k b C) :
    (compatCount k b s : ℝ) ≠ 0 := by
  rw [compatCount_eq]
  have hle : ∀ a, s a ≤ b := fun a => by
    have := Fintype.mem_piFinset.mp hs a
    simp only [centerSet, Finset.mem_filter, Finset.mem_range] at this
    omega
  exact_mod_cast (Finset.prod_pos fun a _ => Nat.choose_pos (hle a)).ne'

lemma commonMeasure_le {C a : ℝ} (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ] (r : MomentRule d Ξ)
    (hcnt : ∀ s ∈ box k b C, a ≤ (fullLaw k b d μΞ).real {ω | counts r ω = s}) :
    commonMeasure k b C a ≤ tableLaw k b d μΞ r := by
  have hw : ∀ e, ENNReal.ofReal (wgt k b C a e) ≤ tableLaw k b d μΞ r {e} := by
    intro e
    unfold wgt
    split_ifs with he
    · rw [← ofReal_measureReal (measure_ne_top _ _), table_prob]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hcnt _ he) (Nat.cast_nonneg _))
    · simp
  refine Measure.le_iff.mpr fun A hA => ?_
  conv_rhs => rw [← Measure.sum_smul_dirac (tableLaw k b d μΞ r)]
  rw [commonMeasure, Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  refine tsum_le_tsum fun e => ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hw e) (by simp)

lemma commonMeasure_mass {C a : ℝ} (ha : 0 ≤ a) :
    (commonMeasure k b C a).real Set.univ = ∑ _s ∈ box k b C, a := by
  have h1 : commonMeasure k b C a Set.univ = ∑ e, ENNReal.ofReal (wgt k b C a e) := by
    simp [commonMeasure]
  have h2 : ∑ e, wgt k b C a e = ∑ _s ∈ box k b C, a := by
    have hsplit : ∑ e, wgt k b C a e = ∑ e ∈ univ.filter (fun e : Fin k → Fin b → Bool =>
        tableCount e ∈ box k b C), a / compatCount k b (tableCount e) := by
      simp only [wgt]; rw [Finset.sum_filter]
    rw [hsplit, ← Finset.sum_fiberwise_of_maps_to (t := box k b C) (g := tableCount)
      (fun e he => (Finset.mem_filter.mp he).2)]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hfib : ((univ.filter fun e : Fin k → Fin b → Bool => tableCount e ∈ box k b C).filter
        fun e => tableCount e = s) = univ.filter fun e => tableCount e = s := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hs, h⟩
    have hterm : ∀ e ∈ (univ.filter fun e : Fin k → Fin b → Bool => tableCount e = s),
        a / compatCount k b (tableCount e) = a / compatCount k b s := by
      intro e he; rw [(Finset.mem_filter.mp he).2]
    rw [hfib, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hM := compatCount_ne_zero hs
    show (compatCount k b s : ℝ) * (a / compatCount k b s) = a
    field_simp
  rw [measureReal_def, h1, ← ENNReal.ofReal_sum_of_nonneg (fun e _ => wgt_nonneg ha e),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun e _ => wgt_nonneg ha e), h2]

/-- Lower bound at the level of counts and of tables, with the same `a, δ, b₀`: the box has total
mass at least `δ`; the law of the counts of every moment rule gives every cell of the box mass at
least `ν_b(s) = a·b^{−k/2}`, and every table whose counts lie in the box mass at least
`ν_b(s)/M(s)`; the laws of the tables of any two rules (dimension, seed space and seed law may
differ) have total variation distance at most `1 − δ`. -/
def Theorem1Item1Full (k : ℕ) (C : ℝ) : Prop :=
  ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ ∃ b₀ : ℕ, ∀ b ≥ b₀,
    δ ≤ ∑ _s ∈ box k b C, a * (b : ℝ) ^ (-(k : ℝ) / 2) ∧
    (∀ d ≥ 1, ∀ (Ξ : Type) [MeasurableSpace Ξ] (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ]
      (r : MomentRule d Ξ), ∀ s ∈ box k b C,
        a * (b : ℝ) ^ (-(k : ℝ) / 2) ≤ (fullLaw k b d μΞ).real {ω | counts r ω = s}) ∧
    (∀ d ≥ 1, ∀ (Ξ : Type) [MeasurableSpace Ξ] (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ]
      (r : MomentRule d Ξ) (e : Fin k → Fin b → Bool), tableCount e ∈ box k b C →
        a * (b : ℝ) ^ (-(k : ℝ) / 2) / compatCount k b (tableCount e) ≤
          (tableLaw k b d μΞ r).real {e}) ∧
    (∀ d ≥ 1, ∀ d' ≥ 1, ∀ (Ξ Ξ' : Type) [MeasurableSpace Ξ] [MeasurableSpace Ξ']
      (μΞ : Measure Ξ) (μΞ' : Measure Ξ') [IsProbabilityMeasure μΞ] [IsProbabilityMeasure μΞ']
      (r : MomentRule d Ξ) (r' : MomentRule d' Ξ'),
        tvN00 (tableLaw k b d μΞ r) (tableLaw k b d' μΞ' r') ≤ 1 - δ)

theorem item1Full_of_item1 {C : ℝ} (h : Theorem1Item1 k C) : Theorem1Item1Full k C := by
  obtain ⟨a, δ, ha, hδ, b₀, hb⟩ := h
  refine ⟨a, δ, ha, hδ, b₀, fun b hb' => ?_⟩
  obtain ⟨hsum, hcnt⟩ := hb b hb'
  have hν0 : 0 ≤ a * (b : ℝ) ^ (-(k : ℝ) / 2) :=
    mul_nonneg ha.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨hsum, hcnt, fun d hd Ξ _ μΞ _ r e he => ?_,
    fun d hd d' hd' Ξ Ξ' _ _ μΞ μΞ' _ _ r r' => ?_⟩
  · rw [table_prob]
    exact div_le_div_of_nonneg_right (hcnt d hd Ξ μΞ r _ he) (Nat.cast_nonneg _)
  · refine tvN00_le_one_sub_of_common _ _ (commonMeasure k b C (a * (b : ℝ) ^ (-(k : ℝ) / 2)))
      (commonMeasure_le μΞ r (hcnt d hd Ξ μΞ r)) (commonMeasure_le μΞ' r' (hcnt d' hd' Ξ' μΞ' r')) ?_
    rw [commonMeasure_mass hν0]
    exact hsum

theorem theorem1_item1_full (hk : 2 ≤ k) {C : ℝ} (hC : 0 < C) (hlat : LatticeLowerBound) :
    Theorem1Item1Full k C :=
  item1Full_of_item1 (CVBasics.Kernel.theorem1_item1_of_latticeLowerBound hk hC hlat)

end CVBasics.Table
