import OpenInterp.Iface
/-! # With many columns every sign pattern occurs; maps that are only used on the good event are measurable

The auxiliary lemmas live in the namespace `OpenPrice`, because the assembly has lemmas with the same short names in
`OpenInterp`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OpenPrice
open PriceOfTable TwoStepNetwork OpenInterp

section Good
variable {K b q : ℕ}

/-- There are only finitely many good sign matrices. -/
lemma finite_good (K b q : ℕ) : {ζ : Fin q → Pt K b → ℝ | OpenInterp.Good ζ}.Finite := by
  refine (Set.finite_range fun τ : Fin q → Typ K b => fun u => sv (τ u)).subset fun ζ hζ => ?_
  exact ⟨fun u => pat (ζ u), funext fun u => sv_pat (hζ.1 u)⟩

lemma measurableSet_good (K b q : ℕ) : MeasurableSet {ζ : Fin q → Pt K b → ℝ | OpenInterp.Good ζ} :=
  (finite_good K b q).measurableSet

lemma gd_of {β : Type*} [Zero β] {ζ : Fin q → Pt K b → ℝ} (h : OpenInterp.Good ζ) (o : β) : gd ζ o = o := by
  unfold gd; exact ite_eq_left h

open Classical in
/-- A map that is measurable for every good sign matrix is measurable once it is set to `0` off the good event. -/
lemma measurable_gd {X β : Type*} [MeasurableSpace X] [MeasurableSpace β] [Zero β] {F : X → (Fin q → Pt K b → ℝ) → β}
    (h : ∀ ζ, OpenInterp.Good ζ → Measurable fun x => F x ζ) :
    Measurable fun c : X × (Fin q → Pt K b → ℝ) => gd c.2 (F c.1 c.2) := by
  intro S hS
  have e : (fun c : X × (Fin q → Pt K b → ℝ) => gd c.2 (F c.1 c.2)) ⁻¹' S
      = (⋃ ζ ∈ {ζ : Fin q → Pt K b → ℝ | OpenInterp.Good ζ}, ((fun x => F x ζ) ⁻¹' S) ×ˢ {ζ})
        ∪ (if (0 : β) ∈ S then (Prod.snd ⁻¹' {ζ : Fin q → Pt K b → ℝ | OpenInterp.Good ζ})ᶜ else ∅) := by
    ext c
    by_cases hc : OpenInterp.Good c.2
    · have e1 : gd c.2 (F c.1 c.2) = F c.1 c.2 := ite_eq_left hc
      constructor
      · intro hx
        rw [mem_preimage, e1] at hx
        exact Or.inl (mem_biUnion (x := c.2) hc ⟨hx, rfl⟩)
      · rintro (hx | hx)
        · obtain ⟨ζ, hζ, h1, h2⟩ := mem_iUnion₂.1 hx
          rw [mem_preimage, e1]
          have h2' : c.2 = ζ := h2
          rw [h2']; exact h1
        · by_cases h0 : (0 : β) ∈ S
          · rw [ite_eq_left h0] at hx; exact absurd hc hx
          · rw [ite_eq_right h0] at hx; exact hx.elim
    · have e1 : gd c.2 (F c.1 c.2) = 0 := ite_eq_right hc
      constructor
      · intro hx
        rw [mem_preimage, e1] at hx
        right; rw [ite_eq_left hx]; exact hc
      · rintro (hx | hx)
        · obtain ⟨ζ, hζ, h1, h2⟩ := mem_iUnion₂.1 hx
          have h2' : c.2 = ζ := h2
          exact absurd (h2' ▸ hζ) hc
        · by_cases h0 : (0 : β) ∈ S
          · rw [mem_preimage, e1]; exact h0
          · rw [ite_eq_right h0] at hx; exact hx.elim
  rw [e]
  refine MeasurableSet.union (MeasurableSet.biUnion (finite_good K b q).countable fun ζ hζ =>
    (h ζ hζ hS).prod (measurableSet_singleton ζ)) ?_
  split_ifs
  · exact (measurable_snd (measurableSet_good K b q)).compl
  · exact MeasurableSet.empty

end Good

section Missing
variable {K b : ℕ}

lemma col_ne_sv_lt (σ : Typ K b) : (colLaw K b).real {sv σ}ᶜ < 1 := by
  rw [probReal_compl_eq_one_sub (measurableSet_singleton _)]
  have h : 0 < (colLaw K b).real {sv σ} := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top _ _⟩
    rw [colLaw_eq, _root_.sum_apply]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun τ : Typ K b =>
      ((Fintype.card (Typ K b) : ℝ≥0∞)⁻¹ • Measure.dirac (sv τ)) {sv σ}) (fun _ _ => zero_le) (Finset.mem_univ σ))
    simp
  linarith

lemma ae_signs (p : ℕ) : ∀ᵐ ζ ∂(Measure.pi fun _ : Fin p => colLaw K b), ∀ u, Signs (ζ u) := by
  rw [ae_all_iff]
  intro u
  exact (measurePreserving_eval (fun _ : Fin p => colLaw K b) u).quasiMeasurePreserving.ae col_signs

/-- Probability that one pattern is missing. -/
lemma pat_missing (p : ℕ) (σ : Typ K b) : (Measure.pi fun _ : Fin p => colLaw K b).real {ζ | ∀ u, ζ u ≠ sv σ}
    = (colLaw K b).real {sv σ}ᶜ ^ p := by
  have e : {ζ : Fin p → Pt K b → ℝ | ∀ u, ζ u ≠ sv σ} = Set.pi univ fun _ => {sv σ}ᶜ := by ext ζ; simp
  rw [e, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rfl

end Missing
end OpenPrice

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

/-- **Every pattern occurs** with probability tending to one. -/
theorem patAll (K b : ℕ) : PatAll K b := by
  intro η hη
  have lim : Tendsto (fun p : ℕ => ∑ σ : Typ K b, (colLaw K b).real {sv σ}ᶜ ^ p) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Typ K b)) fun σ _ =>
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (colLaw K b).real {sv σ}ᶜ) measureReal_nonneg (col_ne_sv_lt σ)
    simpa using this
  obtain ⟨p₀, h₀⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds hη))
  refine ⟨p₀, fun p hp => ?_⟩
  set M := Measure.pi fun _ : Fin p => colLaw K b with hM
  have h1 : M.real {ζ | Good ζ}ᶜ ≤ ∑ σ : Typ K b, (colLaw K b).real {sv σ}ᶜ ^ p := by
    have sub : ({ζ | Good ζ}ᶜ : Set (Fin p → Pt K b → ℝ)) ⊆ {ζ | ¬∀ u, Signs (ζ u)} ∪ ⋃ σ : Typ K b, {ζ | ∀ u, ζ u ≠ sv σ} := by
      intro ζ hζ
      by_cases hs : ∀ u, Signs (ζ u)
      · right
        have : ¬AllPat ζ := fun h => hζ ⟨hs, h⟩
        unfold AllPat at this
        push Not at this
        obtain ⟨σ, hσ⟩ := this
        exact mem_iUnion.2 ⟨σ, hσ⟩
      · exact Or.inl hs
    have z : M.real {ζ | ¬∀ u, Signs (ζ u)} = 0 := by
      rw [measureReal_def, ae_iff.1 (ae_signs p), ENNReal.toReal_zero]
    calc M.real {ζ | Good ζ}ᶜ ≤ M.real {ζ | ¬∀ u, Signs (ζ u)} + M.real (⋃ σ : Typ K b, {ζ | ∀ u, ζ u ≠ sv σ}) :=
          (measureReal_mono sub).trans (measureReal_union_le _ _)
      _ ≤ 0 + ∑ σ : Typ K b, M.real {ζ | ∀ u, ζ u ≠ sv σ} := add_le_add z.le (measureReal_iUnion_fintype_le _)
      _ = _ := by rw [zero_add]; exact Finset.sum_congr rfl fun σ _ => pat_missing p σ
  have h2 := probReal_compl_eq_one_sub (μ := M) (measurableSet_good K b p)
  have h3 := h₀ p hp
  linarith

end OpenInterp
