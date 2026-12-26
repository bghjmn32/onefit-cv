import BB.Price
import BB.Cover
/-! # The price in the black-box setting: lower and upper bound -/
open MeasureTheory ProbabilityTheory Set Matrix Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BB

/-- A pair (rule `A`, population `P`) is regular: `P` is a probability law whose input marginal
is uniform on `N` inputs; everything the analyst sees and the target are measurable functions of
the data; and the integrals in the risks, `D` and `C` are genuine (integrable, no conventional
value is used). -/
structure Regular {N : ℕ} {Y O : Type*} [MeasurableSpace Y] [MeasurableSpace O] (K b : ℕ)
    (ev : O → Y → ℝ) (A : BBRule (Fin N) Y O) (P : Measure (Fin N × Y)) : Prop where
  prob : IsProbabilityMeasure P
  unif : P.map Prod.fst = uniformOn univ
  meas_obs : Measurable (obs (K := K) (b := b) A)
  meas_tgt : Measurable (Rbar (K := K) (b := b) (lossOf A ev) P)
  int_loss : ∀ S : Multiset (Fin N × Y), Integrable (lossOf A ev S) P
  int_mom : ∀ p q : Pt K b, Integrable
    (fun x => resid (lossOf A ev) P x p * resid (lossOf A ev) P x q) (sampleLaw K b P)

lemma regular_mem {N K b : ℕ} [NeZero N] {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableSub₂ G] {enc : ℝ → G} {dec : G → ℝ} (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r)
    (θ : ℝ) (π : HPar) (ω : Hid N G) : Regular K b (evLoss dec) (memR K enc θ π ω) (memP ω) where
  prob := by unfold memP; infer_instance
  unif := padPop_fst ω.2
  meas_obs := measurable_obs_pad enc θ (lam K θ π ω.1) ω.2
  meas_tgt := measurable_Rbar_pad hdec hed θ (lam K θ π ω.1) ω.2
  int_loss := fun S => by
    have m0 : Measurable fun x : Fin N => memR K enc θ π ω S x := .of_discrete
    exact integrable_memP ω ((measurable_evLoss hdec).comp
      ((m0.comp measurable_fst).prodMk measurable_snd))
  int_mom := fun p q => integrable_mem ω
    ((measurable_resid_mem hdec hed θ π ω p).mul (measurable_resid_mem hdec hed θ π ω q))

lemma bounded_prob {N K : ℕ} {G : Type*} [MeasurableSpace G] (m : Measure G) [IsProbabilityMeasure m]
    (θ : ℝ) (π : HPar) {ε : ℝ} (hε : 0 < ε) : ∃ H₀ : ℝ, 0 < H₀ ∧ |θ| ≤ H₀ ∧ ∀ H ≥ H₀,
      MeasurableSet {ω : Hid N G | ∀ A x, |lam K θ π ω.1 A x| ≤ H} ∧
      (prior N m) {ω : Hid N G | ∀ A x, |lam K θ π ω.1 A x| ≤ H}ᶜ ≤ ENNReal.ofReal ε := by
  let g : (Crd N → ℝ) → ℝ := fun γ => ∑ A : Finset (Fin N), ∑ x, lam K θ π γ A x ^ 2
  have hi : ∀ A x, Integrable (fun γ => lam K θ π γ A x ^ 2) (stdG (Crd N)) := fun A x => by
    have : MemLp (fun γ : Crd N → ℝ => θ + lamV K π A x ⬝ᵥ γ) 2 (stdG (Crd N)) :=
      (memLp_const θ).add (memLp_dot _)
    exact this.integrable_sq
  have hg : Integrable g (stdG (Crd N)) :=
    integrable_finsetSum _ fun A _ => integrable_finsetSum _ fun x _ => hi A x
  have g0 : 0 ≤ g := fun γ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have E0 : 0 ≤ ∫ γ, g γ ∂stdG (Crd N) := integral_nonneg g0
  set E := ∫ γ, g γ ∂stdG (Crd N) with hE
  have hs := Real.sqrt_nonneg (E / ε)
  refine ⟨√(E / ε) + |θ| + 1, by positivity, by linarith, fun H hH => ⟨?_, ?_⟩⟩
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun A => MeasurableSet.iInter fun x =>
      measurableSet_le ((measurable_lam K θ π A x).comp measurable_fst).abs measurable_const
  have hH0 : 0 < H := by linarith [abs_nonneg θ]
  have hH2 : E ≤ ε * H ^ 2 := by
    have h1 : E / ε ≤ H ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg E0 hε.le)]
      exact pow_le_pow_left₀ hs (by linarith [abs_nonneg θ]) 2
    rwa [div_le_iff₀ hε, mul_comm] at h1
  have sub : {ω : Hid N G | ∀ A x, |lam K θ π ω.1 A x| ≤ H}ᶜ
      ⊆ (Prod.fst : Hid N G → _) ⁻¹' {γ | H ^ 2 ≤ g γ} := by
    intro ω hω
    simp only [mem_compl_iff, mem_ofPred_eq] at hω
    push Not at hω
    obtain ⟨A, x, h⟩ := hω
    show H ^ 2 ≤ g ω.1
    calc H ^ 2 ≤ |lam K θ π ω.1 A x| ^ 2 := pow_le_pow_left₀ hH0.le h.le 2
      _ = lam K θ π ω.1 A x ^ 2 := sq_abs _
      _ ≤ ∑ x, lam K θ π ω.1 A x ^ 2 := Finset.single_le_sum (f := fun x => lam K θ π ω.1 A x ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
      _ ≤ g ω.1 := Finset.single_le_sum (f := fun A => ∑ x, lam K θ π ω.1 A x ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ A)
  have h1 : (prior N m) ((Prod.fst : Hid N G → _) ⁻¹' {γ | H ^ 2 ≤ g γ}) ≤ (stdG (Crd N)) {γ | H ^ 2 ≤ g γ} := by
    have h2 : (prior N m).map Prod.fst = stdG (Crd N) := by
      unfold prior; rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [← h2]
    exact Measure.le_map_apply measurable_fst.aemeasurable _
  refine (measure_mono sub).trans (h1.trans ?_)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ g0) hg (H ^ 2)
  have hHsq : 0 < H ^ 2 := by positivity
  rw [← hE, mul_comm] at h2
  have h3 : (stdG (Crd N)).real {γ | H ^ 2 ≤ g γ} * H ^ 2 ≤ ε * H ^ 2 := h2.trans hH2
  exact le_of_mul_le_mul_right h3 hHsq

lemma loss_bounded {N K : ℕ} [NeZero N] {θ H : ℝ} {π : HPar} {ω : Hid N UnitAddCircle} (hθ : |θ| ≤ H)
    (h : ∀ A x, |lam K θ π ω.1 A x| ≤ H) :
    ∀ᵐ z ∂memP ω, ∀ S, |evLoss decC (memR K encC θ π ω S z.1) z.2| ≤ H := by
  have h1 : ∀ᵐ z ∂memP ω, z.2 = ω.2 z.1 := by
    have m1 : Measurable fun x : Fin N => (x, ω.2 x) := measurable_row ω.2
    have mS : MeasurableSet {z : Fin N × Lab N UnitAddCircle | z.2 = ω.2 z.1} := by
      have m2 : Measurable fun x : Fin N => ω.2 x := .of_discrete
      exact measurableSet_eq_fun measurable_snd (m2.comp measurable_fst)
    unfold memP padPop
    rw [ae_map_iff m1.aemeasurable mS]
    exact ae_of_all _ fun x => rfl
  refine h1.mono fun z hz S => ?_
  have e := lossOf_pad (dec := decC) decC_encC θ (lam K θ π ω.1) ω.2 S z.1
  rw [← hz] at e
  change |lossOf (padRule encC θ (lam K θ π ω.1) ω.2) (evLoss decC) S (z.1, z.2)| ≤ H
  rw [e]
  unfold hid
  split_ifs
  · exact hθ
  · exact h _ _

universe u

theorem blackbox_core (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (α η : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) :
    ∃ (N : ℕ) (Y O : Type) (_ : MeasurableSpace Y) (_ : MeasurableSpace O) (ev : O → Y → ℝ)
      (Easy Hard : Set (BBRule (Fin N) Y O × Measure (Fin N × Y))),
      StandardBorelSpace Y ∧ StandardBorelSpace O ∧ Measurable (Function.uncurry ev) ∧
      Easy.Nonempty ∧ Hard.Nonempty ∧
      (∀ M ∈ Easy, Regular K b ev M.1 M.2 ∧ |Dn K b (lossOf M.1 ev) M.2 - 1| ≤ η
        ∧ |Cn K b (lossOf M.1 ev) M.2| ≤ η) ∧
      (∀ M ∈ Hard, Regular K b ev M.1 M.2 ∧ |Dn K b (lossOf M.1 ev) M.2 - 1| ≤ η
        ∧ |Cn K b (lossOf M.1 ev) M.2 - mu K b| ≤ η) ∧
      (∀ (𝒰 : Type u) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (C : Set ((ObsSpace K b (Fin N) Y O × 𝒰) × ℝ)), MeasurableSet C →
        (∀ M ∈ Hard, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 ν C) →
        ∃ M ∈ Easy, ENNReal.ofReal ((√(1 + mu K b) - η)
          * (2 * zq (α / 2) * √(Dn K b (lossOf M.1 ev) M.2 / ((K : ℝ) * b)))) ≤ bbWidth M.1 M.2 ν C) ∧
      (∀ M ∈ Easy ∪ Hard, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 (Measure.dirac ())
        (rhatI K b ev ((√(1 + mu K b) + η) * (zq (α / 2) * √(1 / ((K : ℝ) * b)))))) ∧
      (∀ M ∈ Easy, ENNReal.ofReal (1 - α) ≤ bbCover M.1 ev M.2 (Measure.dirac ())
        (rhatI K b ev ((1 + η) * (zq (α / 2) * √(1 / ((K : ℝ) * b)))))) ∧
      (∃ H : ℝ, 0 < H ∧ ∀ M ∈ Easy ∪ Hard, ∀ᵐ z ∂M.2, ∀ S, |ev (M.1 S z.1) z.2| ≤ H) := by
  have hμ := mu_pos hK hb
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := by positivity
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hr : 0 < √(1 / ((K : ℝ) * b)) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨cs, ρ, hcs0, hcsμ, hcsη, hρ, hρη, H⟩ := choose_params hK hb hα hα1 (half_pos hη)
  set π₀ := easyP cs (mu K b) with hπ₀
  set π₁ := hardP cs (mu K b) with hπ₁
  have u₀ : π₀.a0 ^ 2 + π₀.a1 ^ 2 = 1 := easyP_unit
  have u₁ : π₁.a0 ^ 2 + π₁.a1 ^ 2 = 1 := hardP_unit hcs0.le hcsμ
  have a₀ : π₀.a1 ^ 2 * mu K b = 0 := by rw [hπ₀, easyP_a1, zero_mul]
  have a₁ : π₁.a1 ^ 2 * mu K b = cs := hardP_a1 hcs0.le hcsμ
  set wE := (1 + η) * (zq (α / 2) * √(1 / ((K : ℝ) * b))) with hwE
  set wH := (√(1 + mu K b) + η) * (zq (α / 2) * √(1 / ((K : ℝ) * b))) with hwH
  have hzr : 0 < zq (α / 2) * √(1 / ((K : ℝ) * b)) := mul_pos hz hr
  have hsμ : 1 ≤ √(1 + mu K b) := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by simp; exact hμ.le)
  have split : ∀ c : ℝ, 0 ≤ c → √((1 + c) / ((K : ℝ) * b)) * zq (α / 2)
      = √(1 + c) * (zq (α / 2) * √(1 / ((K : ℝ) * b))) := fun c hc => by
    have : (1 + c) / ((K : ℝ) * b) = (1 + c) * (1 / ((K : ℝ) * b)) := by ring
    rw [this, Real.sqrt_mul (by linarith)]; ring
  have w1 : √((1 + π₀.a1 ^ 2 * mu K b) / ((K : ℝ) * b)) * zq (α / 2) < wE := by
    rw [a₀, split 0 le_rfl, hwE, add_zero, Real.sqrt_one]
    exact mul_lt_mul_of_pos_right (by linarith) hzr
  have w2 : √((1 + π₀.a1 ^ 2 * mu K b) / ((K : ℝ) * b)) * zq (α / 2) < wH := by
    rw [a₀, split 0 le_rfl, hwH, add_zero, Real.sqrt_one]
    exact mul_lt_mul_of_pos_right (by linarith) hzr
  have w3 : √((1 + π₁.a1 ^ 2 * mu K b) / ((K : ℝ) * b)) * zq (α / 2) < wH := by
    rw [a₁, split cs hcs0.le, hwH]
    refine mul_lt_mul_of_pos_right ?_ hzr
    have : √(1 + cs) ≤ √(1 + mu K b) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hρ4 : 0 < ρ / 4 := by positivity
  obtain ⟨N₁, h₁⟩ := typ_eventually (K := K) (b := b) hK hb 0 u₀ hρ hρ4
  obtain ⟨N₂, h₂⟩ := typ_eventually (K := K) (b := b) hK hb 0 u₁ (half_pos hη) hρ4
  obtain ⟨N₃, h₃⟩ := cover_eventually hK hb 0 (volume : Measure UnitAddCircle) measurable_decC decC_encC
    u₀ hα hα1 hρ4 w1 (Measure.dirac ())
  obtain ⟨N₄, h₄⟩ := cover_eventually hK hb 0 (volume : Measure UnitAddCircle) measurable_decC decC_encC
    u₀ hα hα1 hρ4 w2 (Measure.dirac ())
  obtain ⟨N₅, h₅⟩ := cover_eventually hK hb 0 (volume : Measure UnitAddCircle) measurable_decC decC_encC
    u₁ hα hα1 hρ4 w3 (Measure.dirac ())
  rw [a₀] at h₁
  rw [a₁] at h₂
  have t3 : Tendsto (fun N : ℕ => dltN K b N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have t4 : Tendsto (fun N : ℕ => (1 + bigA cs (mu K b)) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N, hN₁, hN₂, hN₃, hN₄, hN₅, hN₆, hN₇, hN₀⟩ :=
    ((eventually_ge_atTop N₁).and ((eventually_ge_atTop N₂).and ((eventually_ge_atTop N₃).and
      ((eventually_ge_atTop N₄).and ((eventually_ge_atTop N₅).and
        ((t3.eventually (gt_mem_nhds hρ)).and ((t4.eventually (gt_mem_nhds hρ)).and
          (eventually_ge_atTop 1)))))))).exists
  have : NeZero N := ⟨by omega⟩
  let T₀ : Set (Hid N UnitAddCircle) := typ K b encC decC 0 π₀ 0 ρ
  let T₁ : Set (Hid N UnitAddCircle) := typ K b encC decC 0 π₁ cs (η / 2)
  let V : HPar → ℝ → Set (Hid N UnitAddCircle) := fun π w => {ω | ENNReal.ofReal (1 - α)
    ≤ bbCover (memR K encC 0 π ω) (evLoss decC) (memP ω) (Measure.dirac ()) (rhatI K b (evLoss decC) w)}
  have mV : ∀ π w, MeasurableSet (V π w) := fun π w =>
    measurableSet_le measurable_const (measurable_bbCover measurable_encC measurable_decC decC_encC
      (by omega) 0 π (Measure.dirac ()) (measurableSet_rhatI (measurable_evLoss measurable_decC) w))
  obtain ⟨H₀, hH₀, _, hB₀⟩ := bounded_prob (N := N) (K := K) (volume : Measure UnitAddCircle) 0 π₀ hρ4
  obtain ⟨H₁, hH₁, _, hB₁⟩ := bounded_prob (N := N) (K := K) (volume : Measure UnitAddCircle) 0 π₁ hρ4
  let Hb := max H₀ H₁
  have hHb : 0 < Hb := lt_max_of_lt_left hH₀
  let B : HPar → Set (Hid N UnitAddCircle) := fun π => {ω | ∀ A x, |lam K 0 π ω.1 A x| ≤ Hb}
  have mB₀ := hB₀ Hb (le_max_left _ _)
  have mB₁ := hB₁ Hb (le_max_right _ _)
  let E₀ := (T₀ ∩ B π₀) ∩ (V π₀ wE ∩ V π₀ wH)
  let E₁ := (T₁ ∩ B π₁) ∩ V π₁ wH
  have mE₀ : MeasurableSet E₀ := ((measurableSet_typ measurable_decC decC_encC 0 _ _ _).inter mB₀.1).inter
    ((mV _ _).inter (mV _ _))
  have mE₁ : MeasurableSet E₁ :=
    ((measurableSet_typ measurable_decC decC_encC 0 _ _ _).inter mB₁.1).inter (mV _ _)
  have four : ENNReal.ofReal ρ = (ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 4))
      + (ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 4)) := by
    rw [← ENNReal.ofReal_add hρ4.le hρ4.le, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  have pE₀ : (priorC N) E₀ᶜ ≤ ENNReal.ofReal ρ := by
    have e : E₀ᶜ = (T₀ᶜ ∪ (B π₀)ᶜ) ∪ ((V π₀ wE)ᶜ ∪ (V π₀ wH)ᶜ) := by
      show ((T₀ ∩ B π₀) ∩ (V π₀ wE ∩ V π₀ wH))ᶜ = _
      rw [compl_inter, compl_inter, compl_inter]
    rw [e, four]
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · exact (measure_union_le _ _).trans (add_le_add (h₁ N hN₁) mB₀.2)
    · exact (measure_union_le _ _).trans (add_le_add (h₃ N hN₃) (h₄ N hN₄))
  have pE₁ : (priorC N) E₁ᶜ ≤ ENNReal.ofReal ρ := by
    have e : E₁ᶜ = (T₁ᶜ ∪ (B π₁)ᶜ) ∪ (V π₁ wH)ᶜ := by
      show ((T₁ ∩ B π₁) ∩ V π₁ wH)ᶜ = _
      rw [compl_inter, compl_inter]
    rw [e, four]
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · exact (measure_union_le _ _).trans (add_le_add (h₂ N hN₂) mB₁.2)
    · exact (h₅ N hN₅).trans le_self_add
  have hδ0 : 0 ≤ dltN K b N := by unfold dltN; positivity
  have hA0 : 0 ≤ (1 + bigA cs (mu K b)) / N := by
    have := bigA_pos (μ := mu K b) hcs0.le
    positivity
  have hρ1 : ρ < 1 := by
    have := (H ρ 0 0 0 hρ.le le_rfl le_rfl hρ.le le_rfl hρ.le le_rfl hρ.le).1
    linarith
  obtain ⟨k1, k2, k3⟩ := H ρ ρ _ _ hρ.le le_rfl hρ.le le_rfl hA0 hN₇.le hδ0 hN₆.le
  let pr : HPar → Hid N UnitAddCircle → BBRule (Fin N) (Lab N UnitAddCircle) (Out N UnitAddCircle)
      × Measure (Fin N × Lab N UnitAddCircle) := fun π ω => (memR K encC 0 π ω, memP ω)
  refine ⟨N, Lab N UnitAddCircle, Out N UnitAddCircle, inferInstance, inferInstance, evLoss decC,
    pr π₀ '' E₀, pr π₁ '' E₁, inferInstance, inferInstance, measurable_evLoss measurable_decC,
    (nonempty_of_compl hρ1 pE₀).image _, (nonempty_of_compl hρ1 pE₁).image _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨ω, hω, rfl⟩
    refine ⟨regular_mem measurable_decC decC_encC 0 π₀ ω, hω.1.1.1.trans (by linarith), ?_⟩
    have h1 := hω.1.1.2
    rw [sub_zero] at h1
    exact h1.trans (by linarith)
  · rintro _ ⟨ω, hω, rfl⟩
    refine ⟨regular_mem measurable_decC decC_encC 0 π₁ ω, hω.1.1.1.trans (by linarith), ?_⟩
    have h1 := abs_le.1 hω.1.1.2
    exact abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · intro 𝒰 _ ν _ C hC hcov
    have havg : ENNReal.ofReal (1 - (α + ρ))
        ≤ ∫⁻ ω, bbCover (hardR K b 0 cs ω) (evLoss decC) (memP ω) ν C ∂priorC N :=
      cover_avg_of_good mE₁ hα.le hα1.le hρ.le pE₁ fun ω hω => hcov (pr π₁ ω) ⟨ω, hω, rfl⟩
    obtain ⟨ω, hω, hw⟩ := blackbox_exists hK hb 0 hcs0.le hcsμ (α := α + ρ) (ε := ρ) hρ.le (by linarith)
      k1 k2 ν hC mE₀ pE₀ havg
    refine ⟨pr π₀ ω, ⟨ω, hω, rfl⟩, le_trans ?_ hw⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hD : Dn K b (lossOf (easyR K b 0 cs ω) (evLoss decC)) (memP ω) ≤ 1 + ρ := by
      linarith [(abs_le.1 hω.1.1.1).2]
    have hstep : (√(1 + mu K b) - η) * (2 * zq (α / 2)
        * √(Dn K b (lossOf (easyR K b 0 cs ω) (evLoss decC)) (memP ω) / ((K : ℝ) * b)))
        ≤ (√(1 + mu K b) - η / 2) * (2 * zq (α / 2)
        * √(Dn K b (lossOf (easyR K b 0 cs ω) (evLoss decC)) (memP ω) / ((K : ℝ) * b))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine hstep.trans ?_
    rcases le_or_gt 0 (√(1 + mu K b) - η / 2) with hs | hs
    · refine le_trans ?_ k3
      gcongr
    · refine le_trans (mul_nonpos_of_nonpos_of_nonneg hs.le (by positivity)) ?_
      have : 0 ≤ zq ((α + ρ + dltN K b N + ρ) / 2) := zq_nonneg (by linarith)
      exact mul_nonneg (mul_nonneg (by norm_num) k2.le) this
  · rintro _ (⟨ω, hω, rfl⟩ | ⟨ω, hω, rfl⟩)
    · exact hω.2.2
    · exact hω.2
  · rintro _ ⟨ω, hω, rfl⟩
    exact hω.2.1
  · refine ⟨Hb, hHb, ?_⟩
    rintro _ (⟨ω, hω, rfl⟩ | ⟨ω, hω, rfl⟩)
    · exact loss_bounded (by simpa using hHb.le) hω.1.2
    · exact loss_bounded (by simpa using hHb.le) hω.1.2

end PriceOfTable.BB
