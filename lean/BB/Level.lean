import BB.Typical
import BB.Sharp
/-! # Good members of one layer -/
open MeasureTheory ProbabilityTheory Set Matrix Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace PriceOfTable.BB

lemma meas_good {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω} {δ : ℝ≥0∞} (h : μ Eᶜ ≤ δ) :
    ∃ E' ⊆ E, MeasurableSet E' ∧ μ E'ᶜ ≤ δ := by
  refine ⟨(toMeasurable μ Eᶜ)ᶜ, ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
  · intro x hx
    by_contra hc
    exact hx (subset_toMeasurable _ _ hc)
  · rw [compl_compl, measure_toMeasurable]; exact h

section Freq
variable {N K b : ℕ} {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  {enc : ℝ → G} {dec : G → ℝ}

/-- Distribution function of the error `R̂ - R̄` of the member `ω`. -/
noncomputable def errF (K b : ℕ) (enc : ℝ → G) (dec : G → ℝ) (θ : ℝ) (π : HPar) (ω : Hid N G) (x : ℝ) : ℝ :=
  (sampleLaw K b (memP ω)).real {d | Rhat (lossTable (lossOf (memR K enc θ π ω) (evLoss dec)) d)
    - Rbar (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω) d ≤ x}

/-- Probability that `D̂` of the member `ω` is further than `s` from 1. -/
noncomputable def dhF (K b : ℕ) (enc : ℝ → G) (dec : G → ℝ) (θ : ℝ) (π : HPar) (ω : Hid N G) (s : ℝ) : ℝ :=
  (sampleLaw K b (memP ω)).real {d | s < |Dhat (lossTable (lossOf (memR K enc θ π ω) (evLoss dec)) d) - 1|}

variable [NeZero N] [MeasurableSub₂ G]

lemma member_prob (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r) (θ : ℝ) (π : HPar) (ω : Hid N G)
    {B : Set ((Pt K b → ℝ) × ℝ)} (hB : MeasurableSet B) :
    (sampleLaw K b (memP ω)).real {d | (lossTable (lossOf (memR K enc θ π ω) (evLoss dec)) d,
        Rbar (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω) d) ∈ B}
      = (idxLaw K b N).real {i | (tab θ (lam K θ π ω.1) i, tgt θ (lam K θ π ω.1) i) ∈ B} := by
  have m1 : Measurable fun d : Pt K b → Fin N × Lab N G =>
      (lossTable (lossOf (memR K enc θ π ω) (evLoss dec)) d,
        Rbar (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω) d) :=
    ((measurable_tblOf (X := Fin N) (measurable_evLoss (N := N) hdec)).comp
      (measurable_obs_pad enc θ (lam K θ π ω.1) ω.2)).prodMk
      (measurable_Rbar_pad hdec hed θ (lam K θ π ω.1) ω.2)
  have h1 : sampleLaw K b (memP ω) = (idxLaw K b N).map fun i => dat i ω.2 := sampleLaw_pad ω.2
  have h2 := map_measureReal_apply (μ := idxLaw K b N) (f := fun i : Pt K b → Fin N => dat i ω.2)
    .of_discrete (m1 hB)
  rw [← h1] at h2
  refine h2.trans ?_
  congr 1
  ext i
  simp only [mem_preimage, mem_ofPred_eq]
  unfold memR memP
  rw [lossTable_pad hed, Rbar_pad hdec hed]
  rfl

lemma errF_eq (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r) (θ : ℝ) (π : HPar) (ω : Hid N G) (x : ℝ) :
    errF K b enc dec θ π ω x = (idxLaw K b N).real
      {i | Rhat (tab θ (lam K θ π ω.1) i) - tgt θ (lam K θ π ω.1) i ≤ x} :=
  member_prob hdec hed θ π ω (B := {q | Rhat q.1 - q.2 ≤ x})
    (measurableSet_le ((measurable_Rhat.comp measurable_fst).sub measurable_snd) measurable_const)

lemma dhF_eq (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r) (θ : ℝ) (π : HPar) (ω : Hid N G) (s : ℝ) :
    dhF K b enc dec θ π ω s = (idxLaw K b N).real {i | s < |Dhat (tab θ (lam K θ π ω.1) i) - 1|} :=
  member_prob hdec hed θ π ω (B := {q | s < |Dhat q.1 - 1|})
    (measurableSet_lt measurable_const ((measurable_Dhat.comp measurable_fst).sub measurable_const).abs)

omit [AddCommGroup G] [NeZero N] [MeasurableSub₂ G] in
lemma prior_fst_le (m : Measure G) [IsProbabilityMeasure m] (B : Set (Crd N → ℝ)) :
    (prior N m) ((Prod.fst : Hid N G → _) ⁻¹' B) ≤ (stdG (Crd N)) B := by
  have h2 : (prior N m).map Prod.fst = stdG (Crd N) := by
    unfold prior; rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [← h2]
  exact Measure.le_map_apply measurable_fst.aemeasurable _

end Freq

lemma tendsto_bad (K b : ℕ) (t : ℝ) :
    Tendsto (fun N : ℕ => (2 * dltN K b N + ((K : ℝ) * b) ^ 2 / N) / t ^ 2) atTop (𝓝 0) := by
  have t4 : Tendsto (fun N : ℕ => dltN K b N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have t5 : Tendsto (fun N : ℕ => ((K : ℝ) * b) ^ 2 / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  simpa using ((t4.const_mul 2).add t5).div_const (t ^ 2)

section Limit
variable {K b : ℕ} {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableSub₂ G]
  {enc : ℝ → G} {dec : G → ℝ}

theorem cdf_typ (m : Measure G) [IsProbabilityMeasure m] (hdec : Measurable dec)
    (hed : ∀ r, dec (enc r) = r) (θ : ℝ) {π : HPar} (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1) (hK : 2 ≤ K) (hb : 1 ≤ b)
    (t : ℝ) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [NeZero N],
      (prior N m) {ω | |errF K b enc dec θ π ω (t * √(idv π K b : ℝ)) - Phi t| ≤ ε}ᶜ
        ≤ ENNReal.ofReal ε' := by
  set σ := √(idv π K b : ℝ) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 (idv_ne hK hb π))
  have c1 : ∀ᶠ w : ℝ in 𝓝[>] 0, Phi (t + w) < Phi t + ε / 4 := by
    have h1 : ContinuousAt (fun w : ℝ => Phi (t + w)) 0 := (Phi_continuous.comp (by fun_prop)).continuousAt
    exact nhdsWithin_le_nhds (h1.eventually (gt_mem_nhds (by simp; linarith)))
  have c2 : ∀ᶠ w : ℝ in 𝓝[>] 0, Phi t - ε / 4 < Phi (t - w) := by
    have h1 : ContinuousAt (fun w : ℝ => Phi (t - w)) 0 := (Phi_continuous.comp (by fun_prop)).continuousAt
    exact nhdsWithin_le_nhds (h1.eventually (lt_mem_nhds (by simp; linarith)))
  have c3 : ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < w := self_mem_nhdsWithin
  obtain ⟨w, h1, h2, hw0⟩ := (c1.and (c2.and c3)).exists
  set u := w * σ with hud
  have hu0 : 0 < u := mul_pos hw0 hσ0
  have hε4 : 0 < ε / 4 := by linarith
  have lim : Tendsto (fun N : ℕ => (2 * dltN K b N + ((K : ℝ) * b) ^ 2 / N) / (ε / 4) ^ 2
      + (2 * dltN K b N + ((K : ℝ) * b) ^ 2 / N) / (ε / 4) ^ 2 + totA π / N / u ^ 2 / (ε / 4)) atTop (𝓝 0) := by
    have t1 : Tendsto (fun N : ℕ => totA π / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    simpa using ((tendsto_bad K b (ε / 4)).add (tendsto_bad K b (ε / 4))).add
      ((t1.div_const (u ^ 2)).div_const (ε / 4))
  have lim2 : Tendsto (fun N : ℕ => dltN K b N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N₀, h⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds hε')).and
    (lim2.eventually (gt_mem_nhds hε4)))
  refine ⟨N₀, fun N hN _ => ?_⟩
  obtain ⟨hN1, hN2⟩ := h N hN
  let S₁ : Set (Pt K b → ℝ) := {T | Rhat T ≤ t * σ + u}
  let S₂ : Set (Pt K b → ℝ) := {T | Rhat T ≤ t * σ - u}
  have mS₁ : MeasurableSet S₁ := measurableSet_le measurable_Rhat measurable_const
  have mS₂ : MeasurableSet S₂ := measurableSet_le measurable_Rhat measurable_const
  have q1 : qS π S₁ = Phi (t + w) := by
    rw [← q_mean hu hK hb (t + w)]
    show qS π {T | Rhat T ≤ t * σ + w * σ} = _
    rw [← add_mul]
  have q2 : qS π S₂ = Phi (t - w) := by
    rw [← q_mean hu hK hb (t - w)]
    show qS π {T | Rhat T ≤ t * σ - w * σ} = _
    rw [← sub_mul]
  let B₁ : Set (Crd N → ℝ) := {γ | ε / 4 ≤ |∑ i, wI K b N i * indS π S₁ i γ - qS π S₁|}
  let B₂ : Set (Crd N → ℝ) := {γ | ε / 4 ≤ |∑ i, wI K b N i * indS π S₂ i γ - qS π S₂|}
  let B₃ : Set (Crd N → ℝ) := {γ | ε / 4 ≤ ∑ i, wI K b N i * phiI π u i γ}
  have sub : {ω : Hid N G | |errF K b enc dec θ π ω (t * σ) - Phi t| ≤ ε}ᶜ
      ⊆ (Prod.fst : Hid N G → _) ⁻¹' ((B₁ ∪ B₂) ∪ B₃) := by
    intro ω hω
    by_contra hc
    simp only [mem_preimage, mem_union, not_or] at hc
    obtain ⟨⟨n1, n2⟩, n3⟩ := hc
    have n1 : |∑ i, wI K b N i * indS π S₁ i ω.1 - qS π S₁| < ε / 4 := not_le.1 n1
    have n2 : |∑ i, wI K b N i * indS π S₂ i ω.1 - qS π S₂| < ε / 4 := not_le.1 n2
    have n3 : ∑ i, wI K b N i * phiI π u i ω.1 < ε / 4 := not_le.1 n3
    have hf := freq_err (N := N) (π := π) hK hb θ (t * σ) (u := u) ω.1
    rw [← errF_eq hdec hed] at hf
    rw [q1] at n1
    rw [q2] at n2
    refine hω ?_
    show |errF K b enc dec θ π ω (t * σ) - Phi t| ≤ ε
    rw [abs_lt] at n1 n2
    have f1 : errF K b enc dec θ π ω (t * σ) ≤ ∑ i, wI K b N i * indS π S₁ i ω.1
      + ∑ i, wI K b N i * phiI π u i ω.1 + dltN K b N := hf.1
    have f2 : ∑ i, wI K b N i * indS π S₂ i ω.1 - ∑ i, wI K b N i * phiI π u i ω.1
      ≤ errF K b enc dec θ π ω (t * σ) := hf.2
    rw [abs_le]
    constructor <;> linarith [n1.1, n1.2, n2.1, n2.2]
  refine (measure_mono sub).trans ((prior_fst_le m _).trans ?_)
  have p0 : 0 ≤ (2 * dltN K b N + ((K : ℝ) * b) ^ 2 / N) / (ε / 4) ^ 2 := by
    have : 0 ≤ dltN K b N := by unfold dltN; positivity
    positivity
  have p1 : 0 ≤ totA π / N / u ^ 2 / (ε / 4) := by have := totA_nonneg π; positivity
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hN1.le)
  rw [ENNReal.ofReal_add (by linarith) p1, ENNReal.ofReal_add p0 p0]
  exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add (freq_prob π hK hb mS₁ hε4) (freq_prob π hK hb mS₂ hε4))) (phi_prob hK hb hu0 hε4))

theorem dhat_typ (m : Measure G) [IsProbabilityMeasure m] (hdec : Measurable dec)
    (hed : ∀ r, dec (enc r) = r) (θ : ℝ) {π : HPar} (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1) (hK : 2 ≤ K) (hb : 1 ≤ b)
    (s : ℝ) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [NeZero N],
      (prior N m) {ω | dhF K b enc dec θ π ω s ≤ K * chiTail b s + ε}ᶜ ≤ ENNReal.ofReal ε' := by
  have hε2 : 0 < ε / 2 := by linarith
  have lim2 : Tendsto (fun N : ℕ => dltN K b N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N₀, h⟩ := eventually_atTop.1 (((tendsto_bad K b (ε / 2)).eventually (gt_mem_nhds hε')).and
    (lim2.eventually (gt_mem_nhds hε2)))
  refine ⟨N₀, fun N hN _ => ?_⟩
  obtain ⟨hN1, hN2⟩ := h N hN
  let S : Set (Pt K b → ℝ) := {T | s < |Dhat T - 1|}
  have mS : MeasurableSet S := measurableSet_lt measurable_const (measurable_Dhat.sub measurable_const).abs
  let B : Set (Crd N → ℝ) := {γ | ε / 2 ≤ |∑ i, wI K b N i * indS π S i γ - qS π S|}
  have sub : {ω : Hid N G | dhF K b enc dec θ π ω s ≤ K * chiTail b s + ε}ᶜ
      ⊆ (Prod.fst : Hid N G → _) ⁻¹' B := by
    intro ω hω
    by_contra hc
    have n1 : |∑ i, wI K b N i * indS π S i ω.1 - qS π S| < ε / 2 := not_le.1 hc
    have hf := freq_dhat (N := N) (π := π) (K := K) hb θ s ω.1
    rw [← dhF_eq hdec hed] at hf
    refine hω ?_
    show dhF K b enc dec θ π ω s ≤ K * chiTail b s + ε
    have f1 : dhF K b enc dec θ π ω s ≤ ∑ i, wI K b N i * indS π S i ω.1 + dltN K b N := hf
    have f2 : qS π S ≤ K * chiTail b s := q_dhat hu hK hb s
    linarith [(abs_lt.1 n1).2]
  exact (measure_mono sub).trans ((prior_fst_le m _).trans
    ((freq_prob π hK hb mS hε2).trans (ENNReal.ofReal_le_ofReal hN1.le)))

end Limit

/-- A good member of a layer: `D` and `C` are within `ρ` of their targets; the distribution
function of the error is within `ρ` of `Φ` at the first `J` points of a dense sequence; the
probability that `D̂` is further than `1/(j+1)` from 1 hardly exceeds the ideal value (`j < J`);
all hidden losses are at most `H`. -/
structure Good (K b : ℕ) {N : ℕ} (π : HPar) (c ρ : ℝ) (J : ℕ) (H : ℝ) (ω : Hid N UnitAddCircle) : Prop where
  D : |Dn K b (lossOf (memR K encC 0 π ω) (evLoss decC)) (memP ω) - 1| ≤ ρ
  C : |Cn K b (lossOf (memR K encC 0 π ω) (evLoss decC)) (memP ω) - c| ≤ ρ
  cdf : ∀ j < J, |errF K b encC decC 0 π ω (denseSeq ℝ j * √(idv π K b : ℝ)) - Phi (denseSeq ℝ j)| ≤ ρ
  dh : ∀ j < J, dhF K b encC decC 0 π ω (1 / ((j : ℝ) + 1)) ≤ K * chiTail b (1 / ((j : ℝ) + 1)) + ρ
  bd : ∀ A x, |lam K 0 π ω.1 A x| ≤ H

theorem good_eventually {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {π : HPar} (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (J : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [NeZero N], ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ H ≥ H₀,
      ∃ E : Set (Hid N UnitAddCircle), MeasurableSet E ∧ (priorC N) Eᶜ ≤ ENNReal.ofReal ρ ∧
        ∀ ω ∈ E, Good K b π (π.a1 ^ 2 * mu K b) ρ J H ω := by
  have hρ4 : 0 < ρ / 4 := by linarith
  set e := ρ / (4 * ((J : ℝ) + 1)) with he
  have he0 : 0 < e := by positivity
  obtain ⟨M₁, h₁⟩ := typ_eventually (K := K) (b := b) hK hb 0 hu hρ hρ4
  choose M₂ h₂ using fun j : ℕ => cdf_typ (K := K) (b := b) (volume : Measure UnitAddCircle) measurable_decC
    decC_encC 0 hu hK hb (denseSeq ℝ j) hρ he0
  choose M₃ h₃ using fun j : ℕ => dhat_typ (K := K) (b := b) (volume : Measure UnitAddCircle) measurable_decC
    decC_encC 0 hu hK hb (1 / ((j : ℝ) + 1)) hρ he0
  refine ⟨max M₁ ((Finset.range J).sup fun j => max (M₂ j) (M₃ j)), fun N hN _ => ?_⟩
  have g₁ := h₁ N ((le_max_left _ _).trans hN)
  have gj : ∀ j ∈ Finset.range J, max (M₂ j) (M₃ j) ≤ N := fun j hj =>
    (Finset.le_sup (f := fun j => max (M₂ j) (M₃ j)) hj).trans ((le_max_right _ _).trans hN)
  obtain ⟨H₀, hH₀, -, hB⟩ := bounded_prob (N := N) (K := K) (volume : Measure UnitAddCircle) 0 π hρ4
  refine ⟨H₀, hH₀, fun H hH => ?_⟩
  obtain ⟨-, g₄⟩ := hB H hH
  let T : Set (Hid N UnitAddCircle) := typ K b encC decC 0 π (π.a1 ^ 2 * mu K b) ρ
  let B : Set (Hid N UnitAddCircle) := {ω | ∀ A x, |lam K 0 π ω.1 A x| ≤ H}
  let U : ℕ → Set (Hid N UnitAddCircle) := fun j =>
    {ω | |errF K b encC decC 0 π ω (denseSeq ℝ j * √(idv π K b : ℝ)) - Phi (denseSeq ℝ j)| ≤ ρ}
  let V : ℕ → Set (Hid N UnitAddCircle) := fun j =>
    {ω | dhF K b encC decC 0 π ω (1 / ((j : ℝ) + 1)) ≤ K * chiTail b (1 / ((j : ℝ) + 1)) + ρ}
  have sub : {ω : Hid N UnitAddCircle | Good K b π (π.a1 ^ 2 * mu K b) ρ J H ω}ᶜ
      ⊆ (Tᶜ ∪ Bᶜ) ∪ ⋃ j ∈ Finset.range J, ((U j)ᶜ ∪ (V j)ᶜ) := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_iUnion, not_or, not_exists, mem_compl_iff, not_not, Finset.mem_range] at hc
    exact hω ⟨hc.1.1.1, hc.1.1.2, fun j hj => (hc.2 j hj).1, fun j hj => (hc.2 j hj).2, hc.1.2⟩
  have bound : (priorC N) {ω : Hid N UnitAddCircle | Good K b π (π.a1 ^ 2 * mu K b) ρ J H ω}ᶜ
      ≤ ENNReal.ofReal ρ := by
    refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
    have p1 : (priorC N) (Tᶜ ∪ Bᶜ) ≤ ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 4) :=
      (measure_union_le _ _).trans (add_le_add g₁ g₄)
    have p2 : (priorC N) (⋃ j ∈ Finset.range J, ((U j)ᶜ ∪ (V j)ᶜ)) ≤ ENNReal.ofReal (J * (e + e)) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      calc _ ≤ ∑ _j ∈ Finset.range J, ENNReal.ofReal (e + e) := Finset.sum_le_sum fun j hj => by
            rw [ENNReal.ofReal_add he0.le he0.le]
            exact (measure_union_le _ _).trans (add_le_add (h₂ j N ((le_max_left _ _).trans (gj j hj)))
              (h₃ j N ((le_max_right _ _).trans (gj j hj))))
        _ = _ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg J),
              ENNReal.ofReal_natCast]
    refine (add_le_add p1 p2).trans ?_
    rw [← ENNReal.ofReal_add hρ4.le hρ4.le, ← ENNReal.ofReal_add (by linarith) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hJ : (J : ℝ) * (e + e) ≤ ρ / 2 := by
      have h1 : (J : ℝ) * (e + e) = ρ / 2 * ((J : ℝ) / ((J : ℝ) + 1)) := by
        rw [he]; field_simp; ring
      have h2 : (J : ℝ) / ((J : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      rw [h1]
      exact mul_le_of_le_one_right (by linarith) h2
    linarith
  obtain ⟨E, hE, mE, pE⟩ := meas_good bound
  exact ⟨E, mE, pE, fun ω hω => hE hω⟩

end PriceOfTable.BB
