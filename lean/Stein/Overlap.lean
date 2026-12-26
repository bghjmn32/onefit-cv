import Stein.Transport

/-! # Table laws of moment rules share mass (statement 1) -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
lemma count_encode (e : Fin K → Fin b → Bool) (t : Fin K) :
    foldCount (encode e) t = (Table.tableCount e t : ℝ) := by
  simp [foldCount, encode, Table.tableCount]

lemma count_meas (s : Fin K → ℕ) : MeasurableSet (countIs (b := b) s) := by
  rw [show countIs (b := b) s =
    ⋂ t, {E : Slot K b → ℝ | foldCount E t = s t} by ext; simp [countIs]]
  apply MeasurableSet.iInter
  intro t
  exact measurableSet_eq_fun (by unfold foldCount; fun_prop) measurable_const

lemma count_transport (r : MomentRule d Ξ) (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (s : Fin K → ℕ) :
    (r.cv (K := K) (b := b) (stdRow d) ν).tableLaw.real (countIs s) =
      (Lattice.fullLaw K b d ν).real {ω | Lattice.counts (liftRule r) ω = s} := by
  rw [table_transport, measureReal_def, Measure.map_apply encode_meas (count_meas _),
    Table.tableLaw, Measure.map_apply (Table.measurable_table _)
      ((count_meas _).preimage encode_meas), measureReal_def]
  congr 2
  ext ω
  simp only [Set.mem_preimage, countIs, Set.mem_ofPred_eq, Table.counts_eq_tableCount,
    count_encode, Nat.cast_inj, funext_iff]

def decode (E : Slot K b → ℝ) (a : Fin K) (i : Fin b) : Bool := decide (E (a,i) = 1)
lemma encode_decode {E : Slot K b → ℝ} (h : IsZeroOneTable E) : encode (decode E) = E := by
  funext i
  rcases h i with hi|hi <;> simp [encode, decode, hi]

lemma atom_transport (r : MomentRule d Ξ) (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (E : Slot K b → ℝ) (h : IsZeroOneTable E) :
    (Table.tableLaw K b d ν (liftRule r)).real {decode E} ≤
      (r.cv (K := K) (b := b) (stdRow d) ν).tableLaw.real {E} := by
  rw [table_transport, measureReal_def, measureReal_def,
      Measure.map_apply encode_meas (measurableSet_singleton _)]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  exact Set.singleton_subset_iff.mpr (encode_decode h)

theorem item1 (K : ℕ) (hK : 2 ≤ K) (C : ℝ) (hC : 0 < C) :
    ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ ∃ b₀ : ℕ, ∀ b ≥ b₀,
      δ ≤ ∑ _s ∈ box K b C, a * (b : ℝ) ^ (-(K : ℝ) / 2) ∧
      (∀ d ≥ 1, ∀ (Ξ : Type) [MeasurableSpace Ξ] (μΞ : Measure Ξ) [IsProbabilityMeasure μΞ]
        (r : MomentRule d Ξ),
        (∀ s ∈ box K b C,
          a * (b : ℝ) ^ (-(K : ℝ) / 2) ≤ (r.cv (K := K) (b := b) (stdRow d) μΞ).tableLaw.real (countIs s)) ∧
        (∀ s ∈ box K b C, ∀ E : Slot K b → ℝ, IsZeroOneTable E → E ∈ countIs s →
          a * (b : ℝ) ^ (-(K : ℝ) / 2) / orbit b s ≤
            (r.cv (K := K) (b := b) (stdRow d) μΞ).tableLaw.real {E})) ∧
      (∀ d₀ ≥ 1, ∀ d₁ ≥ 1, ∀ (Ξ₀ Ξ₁ : Type) [MeasurableSpace Ξ₀] [MeasurableSpace Ξ₁]
        (μ₀ : Measure Ξ₀) (μ₁ : Measure Ξ₁) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
        (r₀ : MomentRule d₀ Ξ₀) (r₁ : MomentRule d₁ Ξ₁),
        tvN00 (r₀.cv (K := K) (b := b) (stdRow d₀) μ₀).tableLaw
          (r₁.cv (K := K) (b := b) (stdRow d₁) μ₁).tableLaw ≤ 1 - δ) := by
  obtain ⟨a,δ,ha,hδ,b₀,hb⟩ := LatticeLB.theorem1_item1_complete hK hC
  refine ⟨a,δ,ha,hδ,b₀, fun b h => ?_⟩
  obtain ⟨hs,hcnt,hat,htv⟩ := hb b h
  refine ⟨hs, ?_, ?_⟩
  · intro d hd Ξ _ ν _ r
    constructor
    · intro s hs
      rw [count_transport]
      exact hcnt d hd Ξ ν (liftRule r) s hs
    · intro s hs E hE hc
      have he : Table.tableCount (decode E) = s := by
        funext t
        apply Nat.cast_injective (R := ℝ)
        rw [← count_encode, encode_decode hE]
        exact hc t
      have hl := hat d hd Ξ ν (liftRule r) (decode E) (by rw [he]; exact hs)
      rw [he, Table.compatCount_eq] at hl
      exact hl.trans (atom_transport r ν E hE)
  · intro d₀ hd₀ d₁ hd₁ Ξ₀ Ξ₁ _ _ μ₀ μ₁ _ _ r₀ r₁
    rw [table_transport, table_transport]
    exact (tvN00_map_le _ _ encode_meas).trans
      (htv d₀ hd₀ d₁ hd₁ Ξ₀ Ξ₁ μ₀ μ₁ (liftRule r₀) (liftRule r₁))

end CVBasics.Statements.Section02
