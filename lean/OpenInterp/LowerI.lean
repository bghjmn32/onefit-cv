import OpenInterp.LabelsI
/-! # Every confidence set computed from all labels and all predictions pays

The location gets a normal prior. On the hard family residuals and target then have nearly the law of the reference
experiment; on the easy family the residuals alone have nearly the same law. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

variable {K b : ℕ} {𝒰 : Type*} [MeasurableSpace 𝒰]

/-! ## Averages over the location -/

section Mix
variable {X Y V O : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace V] [MeasurableSpace O]
  (ρ : Measure X) [IsProbabilityMeasure ρ] (μ : Measure Y) [IsProbabilityMeasure μ] (κ : Measure V) [IsProbabilityMeasure κ]

lemma mix_lintegral {Φ : X × Y → O} (mΦ : Measurable Φ) {G : O × V → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ o, G o ∂(((ρ.prod μ).map Φ).prod κ) = ∫⁻ x, ∫⁻ z, G (Φ (x, z.1), z.2) ∂(μ.prod κ) ∂ρ := by
  have e : ((ρ.prod μ).map Φ).prod κ = ((ρ.prod μ).prod κ).map (Prod.map Φ id) := by
    have := Measure.map_prod_map (ρ.prod μ) κ mΦ measurable_id
    rwa [Measure.map_id] at this
  rw [e, lintegral_map mG (mΦ.prodMap measurable_id)]
  exact lintegral_assoc ρ μ κ (mG.comp (mΦ.prodMap measurable_id))

lemma mix_apply {Φ : X × Y → O} (mΦ : Measurable Φ) {A : Set (O × V)} (hA : MeasurableSet A) :
    (((ρ.prod μ).map Φ).prod κ) A = ∫⁻ x, (μ.prod κ) {z | (Φ (x, z.1), z.2) ∈ A} ∂ρ := by
  rw [← lintegral_indicator_one hA, mix_lintegral ρ μ κ mΦ (measurable_one.indicator hA)]
  refine lintegral_congr fun x => ?_
  have m : Measurable fun z : Y × V => (Φ (x, z.1), z.2) :=
    (mΦ.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
  exact lintegral_indicator_one (m hA)

end Mix

lemma gd_fst {q : ℕ} {α β : Type*} [Zero α] [Zero β] (ζ : Fin q → Pt K b → ℝ) (o : α × β) : gd ζ o.1 = (gd ζ o).1 := by
  by_cases h : Good ζ
  · rw [gd_good h, gd_good h]
  · rw [gd_bad h, gd_bad h]; rfl

/-! ## The reference experiment -/

section Reference
variable {π : IPrm}

/-- The table of the reference experiment. -/
noncomputable def refMap (π : IPrm) (K b p : ℕ) (c : ℝ × (Pt K b → ℝ)) (i : Pt K b) : ℝ :=
  π.lam0 K b - eps p * (c.1 + √(π.D K b) * c.2 i)

lemma measurable_refMap (p : ℕ) : Measurable (refMap π K b p) := by unfold refMap; fun_prop

lemma measurable_ctr (γ : ℝ) : Measurable (ctr π K b γ) := by unfold ctr; fun_prop

lemma prob_easyRef (β : ℝ) (p : ℕ) : IsProbabilityMeasure (easyRef π K b β p) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_refMap (π := π) (K := K) (b := b) p).aemeasurable).2 inferInstance

/-- The table `0` has probability `0` in the reference experiment. -/
lemma easyRef_zero (hK : 1 ≤ K) (hb : 1 ≤ b) {β : ℝ} (hβ : 0 < β) {p : ℕ} (hp : 1 ≤ p) : easyRef π K b β p {0} = 0 := by
  have mE := measurable_refMap (π := π) (K := K) (b := b) p
  have e0 := eps_pos hp
  have v0 : Real.toNNReal β ≠ 0 := by simpa using hβ
  have hn := nullSingletonClass_gaussianReal (μ := 0) (v := Real.toNNReal β) v0
  have hS : MeasurableSet ((refMap π K b p) ⁻¹' {0}) := mE (measurableSet_singleton 0)
  show (((gaussianReal 0 (Real.toNNReal β)).prod (stdG (Pt K b))).map (refMap π K b p)) {0} = 0
  rw [Measure.map_apply mE (measurableSet_singleton 0), Measure.prod_apply_symm hS]
  refine (lintegral_congr fun g => ?_).trans lintegral_zero
  refine measure_mono_null (t := {π.lam0 K b / eps p - √(π.D K b) * g (⟨0, by omega⟩, ⟨0, by omega⟩)}) (fun x hx => ?_)
    (measure_singleton _)
  have h : π.lam0 K b - eps p * (x + √(π.D K b) * g (⟨0, by omega⟩, ⟨0, by omega⟩)) = 0 :=
    congrFun (hx : refMap π K b p (x, g) = 0) (⟨0, by omega⟩, ⟨0, by omega⟩)
  show x = _
  field_simp
  linarith

lemma gaussTarget_zero (hK : 1 ≤ K) (hb : 1 ≤ b) {β γ : ℝ} (hβ : 0 < β) {p : ℕ} (hp : 1 ≤ p) (v : ℝ≥0) :
    (gaussTarget (easyRef π K b β p) (ctr π K b γ) v).real {o | o.1 = 0} = 0 := by
  have hQ := prob_easyRef (π := π) (K := K) (b := b) β p
  have mS : MeasurableSet {o : (Pt K b → ℝ) × ℝ | o.1 = 0} := measurable_fst (measurableSet_singleton 0)
  have h : (gaussTarget (easyRef π K b β p) (ctr π K b γ) v) {o | o.1 = 0} = 0 := by
    unfold gaussTarget
    rw [Measure.map_apply (measurable_gaussShift (measurable_ctr γ)) mS]
    have e : (fun q : (Pt K b → ℝ) × ℝ => (q.1, ctr π K b γ q.1 + q.2)) ⁻¹' {o | o.1 = 0} = ({0} : Set (Pt K b → ℝ)) ×ˢ Set.univ := by
      ext q; simp
    rw [e, Measure.prod_prod, easyRef_zero hK hb hβ hp, zero_mul]
  rw [measureReal_def, h]; rfl

end Reference

/-! ## The lower bound at one number of features -/

/-- Validity for all `|ϑ| ≤ Λ` on a family whose residuals and target are, with a normal prior, close to the reference
experiment forces some member of the easy family with `|ϑ| ≤ Λ` to have a large expected width. -/
theorem lower_gen (h1 : SolFacts) (h3 : FlowE) {π : IPrm} (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) {β γ s2 : ℝ}
    (β0 : 0 < β) (s0 : 0 < s2) {p q : ℕ} (hp : 1 ≤ p) {δ Λ α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ : δ < 1)
    {pt : ℝ → ℝ × ℝ × (Fin q → ℝ) → Feat (p + p ^ 2) × ℝ}
    {out : ℝ → (Pt K b → ℝ) → (Fin q → Pt K b → ℝ) → (Pt K b → ℝ) × ℝ} (F : ∀ ϑ, Fam (π.om p) (pt ϑ) (out ϑ))
    (mH : Measurable fun c : ℝ × (Pt K b → ℝ) × (Fin q → Pt K b → ℝ) => gd c.2.2 (out c.1 c.2.1 c.2.2)) {u : ℝ≥0}
    (hJ : TVLe (((gaussianReal 0 u).prod (drawI K b q)).map fun c => gd c.2.2 (out c.1 c.2.1 c.2.2))
      (gaussTarget (easyRef π K b β p) (ctr π K b γ) (Real.toNNReal ((2 * π.lam0 K b * eps p) ^ 2 * s2))) δ)
    (hT : ∀ ϑ : ℝ, |ϑ| ≤ Λ → TVLe ((drawI K b (p ^ 2)).map fun c => gd c.2 ((π.outE ϑ c.1 c.2).1 : Pt K b → ℝ))
      ((stdG (Pt K b)).map fun g i => π.lam0 K b - eps p * (ϑ + √(π.D K b) * g i)) δ)
    (t1 : (gaussianReal 0 u).real (Set.Icc (-Λ) Λ)ᶜ ≤ δ)
    (t2 : (gaussianReal 0 (Real.toNNReal β)).real (Set.Icc (-Λ) Λ)ᶜ ≤ δ)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {S : Set (Obs K b 𝒰 × ℝ)} (hS : MeasurableSet S)
    (hcov : ∀ ϑ : ℝ, |ϑ| ≤ Λ → 1 - α ≤ covI (π.om p) ((ptLaw q).map (pt ϑ)) ν S) :
    ∃ ϑ : ℝ, |ϑ| ≤ Λ ∧ ENNReal.ofReal (2 * √((2 * π.lam0 K b * eps p) ^ 2 * s2) * zq ((α + 5 * δ) / 2))
      ≤ widI (π.om p) (π.PE K b p ϑ) ν S := by
  have δ0 : 0 ≤ δ := hJ.nonneg
  have e0 := eps_pos hp
  have l0 := IPrm.lam_pos hπ
  have v0 : 0 < (2 * π.lam0 K b * eps p) ^ 2 * s2 := mul_pos (by positivity) s0
  set I := Set.Icc (-Λ) Λ with hI
  have mI : MeasurableSet I := measurableSet_Icc
  have memI : ∀ ϑ, ϑ ∈ I ↔ |ϑ| ≤ Λ := fun ϑ => by rw [hI, Set.mem_Icc, abs_le]
  set M := gaussianReal 0 u with hM
  set κ := (coins K b).prod ν with hκ
  -- the family of the assumption averaged over the location
  obtain ⟨J, eJ⟩ : ∃ J, J = (M.prod (drawI K b q)).map fun c => gd c.2.2 (out c.1 c.2.1 c.2.2) := ⟨_, rfl⟩
  have pJ : IsProbabilityMeasure J := by
    rw [eJ]; exact (Measure.isProbabilityMeasure_map_iff mH.aemeasurable).2 inferInstance
  rw [← eJ] at hJ
  let T₁ : Set (((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰)) := {q | ((q.1.1, q.2), q.1.2) ∈ seedSet S ∨ q.1.1 = 0}
  let T₂ : Set (((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰)) := {q | ((q.1.1, q.2), q.1.2) ∈ holeSet S}
  have mz : MeasurableSet {o : (Pt K b → ℝ) × ℝ | o.1 = 0} := measurable_fst (measurableSet_singleton 0)
  have msw : Measurable fun q : ((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰) => ((q.1.1, q.2), q.1.2) := by fun_prop
  have mT₁ : MeasurableSet T₁ := (msw (measurableSet_seedSet hS)).union (measurable_fst mz)
  have a1 : ENNReal.ofReal (1 - α) * M I ≤ (J.prod κ) T₁ := by
    rw [eJ, mix_apply M (drawI K b q) κ mH mT₁]
    calc ENNReal.ofReal (1 - α) * M I = ∫⁻ _ in I, ENNReal.ofReal (1 - α) ∂M := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ϑ in I, ((drawI K b q).prod κ) {z | (gd z.1.2 (out ϑ z.1.1 z.1.2), z.2) ∈ T₁} ∂M :=
          setLIntegral_mono' mI fun ϑ hϑ => (ENNReal.ofReal_le_ofReal (hcov ϑ ((memI ϑ).1 hϑ))).trans ((F ϑ).cov ν hS)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have zJ : J.real {o | o.1 = 0} ≤ δ := by
    have h := (abs_le.1 (hJ _ mz)).2
    rw [gaussTarget_zero (by omega) hb β0 hp] at h
    linarith
  have a2 : (J.prod κ).real T₁ ≤ (J.prod κ).real T₂ + δ := by
    have h : (J.prod κ).real (Prod.fst ⁻¹' {o | o.1 = 0}) = J.real {o | o.1 = 0} :=
      (measurePreserving_fst (μ := J) (ν := κ)).measureReal_preimage mz.nullMeasurableSet
    have h' : (J.prod κ).real T₁ ≤ (J.prod κ).real T₂ + (J.prod κ).real (Prod.fst ⁻¹' {o | o.1 = 0}) := by
      refine (measureReal_mono fun q hq => ?_).trans (measureReal_union_le _ _)
      by_cases h0 : q.1.1 = 0
      · exact Or.inr h0
      · rcases hq with h | h
        · exact Or.inl ⟨h, h0⟩
        · exact absurd h h0
    linarith
  have cov' : 1 - (α + 2 * δ) ≤ (J.prod κ).real {q | ((q.1.1, q.2), q.1.2) ∈ holeSet S} := by
    have h3 := ENNReal.toReal_mono (measure_ne_top _ _) a1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h3
    have h4 : M.real I = 1 - M.real Iᶜ := by rw [probReal_compl_eq_one_sub mI]; ring
    have h5 : (1 - α) * (1 - δ) ≤ (1 - α) * M.real I := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : 0 ≤ α * δ := mul_nonneg hα δ0
    have h7 : (1 - α) * M.real I ≤ (J.prod κ).real T₁ := h3
    have h8 : 1 - (α + 2 * δ) ≤ (J.prod κ).real T₂ := by nlinarith
    exact h8
  -- the easy family averaged over the location
  obtain ⟨N, hN⟩ : ∃ N, N = gaussianReal 0 (Real.toNNReal β) := ⟨_, rfl⟩
  have pN : IsProbabilityMeasure N := by rw [hN]; infer_instance
  rw [← hN] at t2
  obtain ⟨tv, pc⟩ := tv_cond mI t2 hδ
  have mE := measurable_outE (K := K) (b := b) h1 hπ hp
  have mE1 : Measurable fun c : ℝ × (Pt K b → ℝ) × (Fin (p ^ 2) → Pt K b → ℝ) =>
      (gd c.2.2 (π.outE c.1 c.2.1 c.2.2 : (Pt K b → ℝ) × ℝ)).1 := measurable_fst.comp mE
  have mr := measurable_refMap (π := π) (K := K) (b := b) p
  obtain ⟨P₀, eP⟩ : ∃ P₀, P₀ = (N[|I].prod (drawI K b (p ^ 2))).map
      fun c => (gd c.2.2 (π.outE c.1 c.2.1 c.2.2 : (Pt K b → ℝ) × ℝ)).1 := ⟨_, rfl⟩
  have pP : IsProbabilityMeasure P₀ := by
    rw [eP]; exact (Measure.isProbabilityMeasure_map_iff mE1.aemeasurable).2 inferInstance
  have pQ := prob_easyRef (π := π) (K := K) (b := b) β p
  have hT' : TVLe (easyRef π K b β p) P₀ (2 * δ) := by
    have b1 : TVLe (easyRef π K b β p) ((N[|I].prod (stdG (Pt K b))).map (refMap π K b p)) δ := by
      unfold easyRef; rw [← hN]; exact (tv.prod_right (stdG (Pt K b))).map mr
    have mp1 : MeasurePreserving Prod.fst (drawI K b (p ^ 2)) (stdG (Pt K b)) := by unfold drawI; exact measurePreserving_fst
    have mF : Measurable fun c : ℝ × (Pt K b → ℝ) × (Fin (p ^ 2) → Pt K b → ℝ) => refMap π K b p (c.1, c.2.1) :=
      mr.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have b2 : (N[|I].prod (stdG (Pt K b))).map (refMap π K b p)
        = (N[|I].prod (drawI K b (p ^ 2))).map fun c => refMap π K b p (c.1, c.2.1) := by
      have h := ((MeasurePreserving.id N[|I]).prod mp1).map_eq
      rw [← h, Measure.map_map mr (((MeasurePreserving.id N[|I]).prod mp1).measurable)]
      rfl
    have z1 : N[|I].real Iᶜ ≤ 0 := by
      have h : N[|I] Iᶜ = 0 := ae_iff.1 (ae_cond_mem mI)
      rw [measureReal_def, h]; rfl
    have b3 := tvLe_mix N[|I] (drawI K b (p ^ 2)) mF mE1 mI δ0 z1 fun ϑ hϑ => by
      have h := (hT ϑ ((memI ϑ).1 hϑ)).symm
      have h' : (stdG (Pt K b)).map (fun g i => π.lam0 K b - eps p * (ϑ + √(π.D K b) * g i))
          = (drawI K b (p ^ 2)).map fun c => refMap π K b p (ϑ, c.1) := by
        have m : Measurable fun (g : Pt K b → ℝ) (i : Pt K b) => π.lam0 K b - eps p * (ϑ + √(π.D K b) * g i) := by fun_prop
        rw [← mp1.map_eq, Measure.map_map m mp1.measurable]; rfl
      rw [h'] at h
      simp only [gd_fst] at h
      exact h
    rw [zero_add, ← b2, ← eP] at b3
    exact (b1.trans b3).mono (by linarith)
  have main := width_lower_bound P₀ (easyRef π K b β p) J κ (measurable_ctr γ) (by simpa using v0) (α := α + 2 * δ) hT' hJ
    (measurableSet_holeSet hS) cov'
  have mV : Measurable fun o : (Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰) => volume {r : ℝ | (o, r) ∈ holeSet S} :=
    measurable_measure_prodMk_left (measurableSet_holeSet hS)
  rw [eP, mix_lintegral N[|I] (drawI K b (p ^ 2)) κ mE1 mV, Real.coe_toNNReal _ v0.le,
    show (α + 2 * δ + 2 * δ + δ) / 2 = (α + 5 * δ) / 2 by ring] at main
  -- a member with at least the average width
  obtain ⟨c, hc⟩ : ∃ c, c = ENNReal.ofReal (2 * √((2 * π.lam0 K b * eps p) ^ 2 * s2) * zq ((α + 5 * δ) / 2)) := ⟨_, rfl⟩
  rw [← hc] at main ⊢
  obtain ⟨V, hV⟩ : ∃ V : ℝ → ℝ≥0∞, V = fun ϑ => ∫⁻ z, volume {r : ℝ |
      (((gd z.1.2 (π.outE ϑ z.1.1 z.1.2 : (Pt K b → ℝ) × ℝ)).1, z.2), r) ∈ holeSet S} ∂((drawI K b (p ^ 2)).prod κ) := ⟨_, rfl⟩
  have main' : c ≤ ∫⁻ ϑ, V ϑ ∂N[|I] := by rw [hV]; exact main
  have le : ∀ ϑ, V ϑ ≤ widI (π.om p) (π.PE K b p ϑ) ν S := fun ϑ => by
    rw [hV]; exact (famE h1 h3 hπ hK hb hp ϑ).wid ν
  by_contra hcon
  push Not at hcon
  have small : ∀ᵐ ϑ ∂N[|I], V ϑ < c := by
    filter_upwards [ae_cond_mem mI] with ϑ hϑ
    exact (le ϑ).trans_lt (hcon ϑ ((memI ϑ).1 hϑ))
  have fin : ∫⁻ ϑ, V ϑ ∂N[|I] ≠ ∞ := by
    refine ne_top_of_le_ne_top (hc ▸ ENNReal.ofReal_ne_top : c ≠ ∞)
      ((lintegral_mono_ae (small.mono fun ϑ h => h.le)).trans_eq (?_ : _ = c))
    simp
  obtain ⟨ϑ, h8, h9⟩ := exists_notMem_null_lintegral_le fin (ae_iff.1 small)
  have h10 : V ϑ < c := by
    by_contra h11
    exact h8 h11
  exact absurd (main'.trans h9) (not_le.2 h10)

/-- The bound for sets that are valid on the hard family. -/
theorem lower_at (h1 : SolFacts) (h2 : FlowH) (h3 : FlowE) {π : IPrm} (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b)
    {β γ s2 : ℝ} (hR : Ref π K b β γ s2) {p : ℕ} (hp : 1 ≤ p) {δ Λ α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ : δ < 1)
    (hJ : TVLe (((gaussianReal 0 (Real.toNNReal (π.τH ^ 2))).prod (drawI K b p)).map
      fun c => gd c.2.2 (π.outH c.1 c.2.1 c.2.2 : (Pt K b → ℝ) × ℝ)) ((linG (π.uu (K := K) (b := b))).map (π.post p)) δ)
    (hT : ∀ ϑ : ℝ, |ϑ| ≤ Λ → TVLe ((drawI K b (p ^ 2)).map fun c => gd c.2 ((π.outE ϑ c.1 c.2).1 : Pt K b → ℝ))
      ((stdG (Pt K b)).map fun g i => π.lam0 K b - eps p * (ϑ + √(π.D K b) * g i)) δ)
    (t1 : (gaussianReal 0 (Real.toNNReal (π.τH ^ 2))).real (Set.Icc (-Λ) Λ)ᶜ ≤ δ)
    (t2 : (gaussianReal 0 (Real.toNNReal β)).real (Set.Icc (-Λ) Λ)ᶜ ≤ δ)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {S : Set (Obs K b 𝒰 × ℝ)} (hS : MeasurableSet S)
    (hcov : ∀ ϑ : ℝ, |ϑ| ≤ Λ → 1 - α ≤ covI (π.om p) (π.PH K b p ϑ) ν S) :
    ∃ ϑ : ℝ, |ϑ| ≤ Λ ∧ ENNReal.ofReal (2 * √((2 * π.lam0 K b * eps p) ^ 2 * s2) * zq ((α + 5 * δ) / 2))
      ≤ widI (π.om p) (π.PE K b p ϑ) ν S := by
  rw [hR.law p hp] at hJ
  exact lower_gen h1 h3 hπ hK hb hR.β_pos hR.s2_pos hp hα hα1 hδ (famH h1 h2 hπ hK hb hp)
    (measurable_outH h1 hπ hp) hJ hT t1 t2 ν hS hcov

/-! ## Comparison with the usual width -/

/-- The usual width on the easy family: `2 z_{α/2} · 2 λ₀ ε √(D/n)`. -/
noncomputable def usualW (π : IPrm) (K b p : ℕ) (z : ℝ) : ℝ :=
  2 * (z * √((2 * π.lam0 K b * eps p) ^ 2 * π.D K b / ((K : ℝ) * b)))

lemma usualW_pos {π : IPrm} (hπ : π.Valid K b) (hK : 1 ≤ K) (hb : 1 ≤ b) {p : ℕ} (hp : 1 ≤ p) {z : ℝ} (hz : 0 < z) :
    0 < usualW π K b p z := by
  have e0 := eps_pos hp
  have l0 := IPrm.lam_pos hπ
  have D0 := IPrm.D_pos hπ
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  unfold usualW
  have := Real.sqrt_pos.2 (show 0 < (2 * π.lam0 K b * eps p) ^ 2 * π.D K b / ((K : ℝ) * b) by positivity)
  positivity

/-- A bound with conditional variance `s2` against the usual width. -/
lemma compare_width {π : IPrm} (hπ : π.Valid K b) {p : ℕ} (hp : 1 ≤ p) {m z z' c s2 : ℝ} (hm : 0 ≤ m) (hz' : 0 ≤ z')
    (h1 : m * (π.D K b / ((K : ℝ) * b)) ≤ s2) (H : c * z ≤ √m * z') :
    c * usualW π K b p z ≤ 2 * √((2 * π.lam0 K b * eps p) ^ 2 * s2) * z' := by
  have e0 := eps_pos hp
  have l0 := IPrm.lam_pos hπ
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (K : ℝ) * b := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * π.lam0 K b * eps p := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  unfold usualW
  rw [← hn] at h1 ⊢
  rw [← ha]
  have h5 : √m * √(π.D K b / n) ≤ √s2 := by
    rw [← Real.sqrt_mul hm]
    exact Real.sqrt_le_sqrt h1
  have h6 : √(a ^ 2 * π.D K b / n) = a * √(π.D K b / n) := by
    rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq a0.le]
  have h7 : √(a ^ 2 * s2) = a * √s2 := by rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq a0.le]
  rw [h6, h7]
  calc c * (2 * (z * (a * √(π.D K b / n)))) = 2 * a * √(π.D K b / n) * (c * z) := by ring
    _ ≤ 2 * a * √(π.D K b / n) * (√m * z') := mul_le_mul_of_nonneg_left H (by positivity)
    _ = 2 * a * z' * (√m * √(π.D K b / n)) := by ring
    _ ≤ 2 * a * z' * √s2 := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-- The bound of `lower_at` against the usual width. -/
lemma lower_compare {π : IPrm} (hπ : π.Valid K b) (hK : 1 ≤ K) (hb : 1 ≤ b) {p : ℕ} (hp : 1 ≤ p) {r δ z z' c s2 : ℝ}
    (hr : 0 ≤ 1 + r - δ) (hδ : δ ≤ 1) (hz' : 0 ≤ z') (hs : (1 - δ) * ((π.D K b + π.C K b) / ((K : ℝ) * b)) ≤ s2)
    (hC : |π.C K b / π.D K b - r| ≤ δ) (H : c * z ≤ √((1 - δ) * (1 + r - δ)) * z') :
    c * usualW π K b p z ≤ 2 * √((2 * π.lam0 K b * eps p) ^ 2 * s2) * z' := by
  have D0 := IPrm.D_pos hπ
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : (1 - δ) * (1 + r - δ) * (π.D K b / ((K : ℝ) * b)) ≤ s2 := by
    refine le_trans ?_ hs
    have h2 : (1 + r - δ) * π.D K b ≤ π.D K b + π.C K b := by
      have h3 := (abs_le.1 hC).1
      have h4 : r - δ ≤ π.C K b / π.D K b := by linarith
      rw [le_div_iff₀ D0] at h4
      linarith
    rw [mul_assoc, mul_div_assoc']
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (by positivity)) (by linarith)
  exact compare_width hπ hp (mul_nonneg (by linarith) hr) hz' h1 H

/-- The slack: factors and quantile move by little. (Five times `δ` for `lower_gen`, once for sets that are only valid at level
`1 - α - δ`.) -/
lemma slack {r α ε ρ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ ∧ δ < 1 ∧ α + 6 * δ < 1 ∧
      (√(1 + r) - ε) * zq (α / 2) ≤ √((1 - δ) * (1 + r - δ)) * zq ((α + 6 * δ) / 2) ∧
      (1 - ε) * zq (α / 2) ≤ √(1 - δ) * zq ((α + 6 * δ) / 2) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have h1 : ContinuousAt (fun δ : ℝ => zq ((α + 6 * δ) / 2)) 0 := by
    have hz' : ContinuousAt zq ((α + 6 * (0 : ℝ)) / 2) := by
      simpa using zq_continuousAt (q := α / 2) (by linarith) (by linarith)
    exact ContinuousAt.comp (f := fun δ : ℝ => (α + 6 * δ) / 2) hz' (by fun_prop)
  have hc1 : ContinuousAt (fun δ : ℝ => √((1 - δ) * (1 + r - δ)) * zq ((α + 6 * δ) / 2)) 0 :=
    (by fun_prop : ContinuousAt (fun δ : ℝ => √((1 - δ) * (1 + r - δ))) 0).mul h1
  have hc2 : ContinuousAt (fun δ : ℝ => √(1 - δ) * zq ((α + 6 * δ) / 2)) 0 :=
    (by fun_prop : ContinuousAt (fun δ : ℝ => √(1 - δ)) 0).mul h1
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (√(1 + r) - ε) * zq (α / 2) < √((1 - δ) * (1 + r - δ)) * zq ((α + 6 * δ) / 2) := by
    refine (hc1.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds ?_)
    simp only [sub_zero, mul_zero, add_zero, one_mul]
    exact mul_lt_mul_of_pos_right (by linarith) hz
  have h2' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 - ε) * zq (α / 2) < √(1 - δ) * zq ((α + 6 * δ) / 2) := by
    refine (hc2.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds ?_)
    simp only [sub_zero, mul_zero, add_zero, Real.sqrt_one]
    exact mul_lt_mul_of_pos_right (by linarith) hz
  obtain ⟨δ, ⟨h3, h3'⟩, h4⟩ := ((h2.and h2').and (Ioo_mem_nhdsGT
    (show (0 : ℝ) < min ρ (min 1 ((1 - α) / 6)) from lt_min hρ (lt_min one_pos (by linarith))))).exists
  have h5 := h4.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h6 := h4.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨δ, h4.1, h4.2.le.trans (min_le_left _ _), h5, by linarith, h3.le, h3'.le⟩

end OpenInterp
