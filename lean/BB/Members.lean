import BB.Mse
/-! # Members of the family: their own `D` and `C` -/
open MeasureTheory ProbabilityTheory Set Matrix Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BB

section Members
variable {N K b : ℕ} [NeZero N] {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableSub₂ G] {enc : ℝ → G} {dec : G → ℝ}

omit [MeasurableAdd₂ G] in
lemma resid_mem (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r) (θ : ℝ) (π : HPar) (ω : Hid N G)
    (i : Pt K b → Fin N) (p : Pt K b) :
    resid (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω) (dat i ω.2) p = resV π i p ⬝ᵥ ω.1 := by
  unfold resid memR memP
  rw [lossTable_pad hed, foldRisk_pad hdec hed,
    show (fun p => (dat i ω.2 p).1) = i from rfl, risk_lam, tab, hid_lam, resV, hidV, sub_dotProduct]
  ring

omit [NeZero N] [MeasurableAdd₂ G] in
lemma measurable_resid_mem (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r) (θ : ℝ) (π : HPar)
    (ω : Hid N G) (p : Pt K b) :
    Measurable fun x : Pt K b → Fin N × Lab N G =>
      resid (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω) x p := by
  have m1 : Measurable fun x : Pt K b → Fin N × Lab N G =>
      lossTable (lossOf (memR K enc θ π ω) (evLoss dec)) x p :=
    (measurable_pi_apply p).comp ((measurable_tblOf (X := Fin N) (measurable_evLoss (N := N) hdec)).comp
      (measurable_obs_pad enc θ (lam K θ π ω.1) ω.2))
  have m2 : Measurable fun x : Pt K b → Fin N × Lab N G =>
      foldRisk (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω) x p.1 := by
    unfold memR memP
    simp only [foldRisk_pad hdec hed]
    have h1 : Measurable fun d : Pt K b → Fin N × Lab N G => fun p => (d p).1 := by fun_prop
    have h2 : Measurable fun i : Pt K b → Fin N => risk θ (lam K θ π ω.1) i p.1 := .of_discrete
    exact h2.comp h1
  exact m1.sub m2

omit [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G] in
lemma integrable_mem (ω : Hid N G) {f : (Pt K b → Fin N × Lab N G) → ℝ} (hf : Measurable f) :
    Integrable f (sampleLaw K b (memP ω)) := by
  unfold memP
  rw [sampleLaw_pad]
  exact (integrable_map_measure hf.aestronglyMeasurable Measurable.of_discrete.aemeasurable).2 .of_finite

omit [NeZero N] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G] in
lemma integrable_memP (ω : Hid N G) {f : Fin N × Lab N G → ℝ} (hf : Measurable f) :
    Integrable f (memP ω) := by
  unfold memP padPop
  exact (integrable_map_measure hf.aestronglyMeasurable (measurable_row _).aemeasurable).2 .of_finite

omit [MeasurableAdd₂ G] in
lemma moment_mem (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r) (θ : ℝ) (π : HPar) (ω : Hid N G)
    (p q : Pt K b) :
    ∫ x, resid (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω) x p
        * resid (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω) x q ∂sampleLaw K b (memP ω)
      = Vv π K b N p q ω.1 := by
  have hm : Measurable fun x : Pt K b → Fin N × Lab N G =>
      resid (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω) x p
        * resid (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω) x q :=
    (measurable_resid_mem hdec hed θ π ω p).mul (measurable_resid_mem hdec hed θ π ω q)
  have h1 : sampleLaw K b (memP ω) = (idxLaw K b N).map fun i => dat i ω.2 := sampleLaw_pad ω.2
  rw [h1, integral_map Measurable.of_discrete.aemeasurable hm.aestronglyMeasurable]
  simp only [resid_mem hdec hed]
  rw [integral_fintype .of_finite]
  rfl

omit [MeasurableAdd₂ G] in
lemma Dn_mem (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r) (θ : ℝ) (π : HPar) (ω : Hid N G) :
    Dn K b (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω)
      = (∑ p, Vv π K b N p p ω.1) / ((K : ℝ) * b) := by
  unfold Dn
  simp only [sq, moment_mem hdec hed]

omit [MeasurableAdd₂ G] in
lemma Cn_mem (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r) (θ : ℝ) (π : HPar) (ω : Hid N G) :
    Cn K b (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω)
      = (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else Vv π K b N p q ω.1) / ((K : ℝ) * b) := by
  unfold Cn
  simp only [moment_mem hdec hed]

end Members

section Typical
variable {N K b : ℕ}

lemma measurable_Vv (π : HPar) (p q : Pt K b) : Measurable (Vv π K b N p q) := by
  unfold Vv
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_dot _).mul (measurable_dot _)).const_mul _

/-- Sum of the squared errors over all entries. -/
noncomputable def devS (π : HPar) (K b N : ℕ) (γ : Crd N → ℝ) : ℝ :=
  ∑ p, ∑ q, (Vv π K b N p q γ - hT π K b p q) ^ 2

lemma measurable_devS (π : HPar) : Measurable (devS π K b N) := by
  unfold devS
  exact Finset.measurable_fun_sum _ fun p _ => Finset.measurable_fun_sum _ fun q _ =>
    ((measurable_Vv π p q).sub_const _).pow_const 2

lemma abs_le_of_devS {π : HPar} {γ : Crd N → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : devS π K b N γ ≤ t ^ 2)
    (p q : Pt K b) : |Vv π K b N p q γ - hT π K b p q| ≤ t := by
  refine abs_le_of_sq_le_sq ?_ ht
  refine le_trans ?_ h
  unfold devS
  calc (Vv π K b N p q γ - hT π K b p q) ^ 2
      ≤ ∑ q, (Vv π K b N p q γ - hT π K b p q) ^ 2 :=
        Finset.single_le_sum (f := fun q => (Vv π K b N p q γ - hT π K b p q) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ q)
    _ ≤ _ := Finset.single_le_sum (f := fun p => ∑ q, (Vv π K b N p q γ - hT π K b p q) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p)

/-- Upper bound for the prior average of the sum of squared errors. -/
noncomputable def kapS (π : HPar) (K b N : ℕ) : ℝ := ∑ p : Pt K b, ∑ q : Pt K b, kapN π K b N (hT π K b p q)

lemma kapS_tendsto (π : HPar) (K b : ℕ) : Tendsto (fun N : ℕ => kapS π K b N) atTop (𝓝 0) := by
  have : Tendsto (fun N : ℕ => ∑ p : Pt K b, ∑ q : Pt K b, kapN π K b N (hT π K b p q)) atTop
      (𝓝 (∑ _p : Pt K b, ∑ _q : Pt K b, (0 : ℝ))) :=
    tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => kapN_tendsto π K b _
  simpa [kapS] using this

lemma integral_devS_le [NeZero N] {π : HPar} (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    ∫ γ, devS π K b N γ ∂stdG (Crd N) ≤ kapS π K b N := by
  have hi : ∀ p q : Pt K b, Integrable (fun γ => (Vv π K b N p q γ - hT π K b p q) ^ 2) (stdG (Crd N)) :=
    fun p q => integrable_avg_sq _ _ _ _
  unfold devS kapS
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi p q]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => hi p q]
  exact Finset.sum_le_sum fun q _ => mse_le hu hK hb p q

lemma devS_prob [NeZero N] {π : HPar} (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1) (hK : 2 ≤ K) (hb : 1 ≤ b) {t : ℝ}
    (ht : 0 < t) : (stdG (Crd N)) {γ | t ^ 2 < devS π K b N γ} ≤ ENNReal.ofReal (kapS π K b N / t ^ 2) := by
  have hi : Integrable (devS π K b N) (stdG (Crd N)) := by
    unfold devS
    exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => integrable_avg_sq _ _ _ _
  have h0 : 0 ≤ devS π K b N := fun γ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h0) hi (t ^ 2)
  have ht2 : 0 < t ^ 2 := by positivity
  have h2 : (stdG (Crd N)).real {γ | t ^ 2 ≤ devS π K b N γ} ≤ kapS π K b N / t ^ 2 := by
    rw [le_div_iff₀ ht2, mul_comm]
    exact h1.trans (integral_devS_le hu hK hb)
  have hsub : {γ | t ^ 2 < devS π K b N γ} ⊆ {γ | t ^ 2 ≤ devS π K b N γ} := by
    intro γ h
    simp only [mem_ofPred_eq] at h ⊢
    exact h.le
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h2

end Typical

section Conc
variable {N K b : ℕ} [NeZero N] {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableSub₂ G] {enc : ℝ → G} {dec : G → ℝ}

/-- A typical member: its own `D_n` is within `η` of 1 and its own `C_n` within `η` of `c`. -/
def typ (K b : ℕ) (enc : ℝ → G) (dec : G → ℝ) (θ : ℝ) (π : HPar) (c η : ℝ) : Set (Hid N G) :=
  {ω | |Dn K b (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω) - 1| ≤ η
    ∧ |Cn K b (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω) - c| ≤ η}

omit [MeasurableAdd₂ G] in
lemma measurableSet_typ (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r) (θ : ℝ) (π : HPar) (c η : ℝ) :
    MeasurableSet (typ (N := N) K b enc dec θ π c η) := by
  have m1 : Measurable fun ω : Hid N G => Dn K b (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω) := by
    simp only [Dn_mem hdec hed]
    exact (Finset.measurable_fun_sum _ fun p _ => (measurable_Vv π p p).comp measurable_fst).div_const _
  have m2 : Measurable fun ω : Hid N G => Cn K b (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω) := by
    simp only [Cn_mem hdec hed]
    refine (Finset.measurable_fun_sum _ fun p _ => Finset.measurable_fun_sum _ fun q _ => ?_).div_const _
    split_ifs
    · exact measurable_const
    · exact (measurable_Vv π p q).comp measurable_fst
  have h1 : Measurable fun ω : Hid N G =>
      |Dn K b (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω) - 1| := (m1.sub_const 1).abs
  have h2 : Measurable fun ω : Hid N G =>
      |Cn K b (lossOf (memR K enc θ π ω) (evLoss dec)) (memP ω) - c| := (m2.sub_const c).abs
  exact (measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const)

omit [MeasurableAdd₂ G] in
lemma mem_typ_of_devS (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r) (θ : ℝ) {π : HPar}
    (hK : 2 ≤ K) (hb : 1 ≤ b) {t η : ℝ} (ht : 0 ≤ t) (htη : (((K - 1) * b : ℕ) : ℝ) * t ≤ η)
    {ω : Hid N G} (h : devS π K b N ω.1 ≤ t ^ 2) :
    ω ∈ typ (N := N) K b enc dec θ π (π.a1 ^ 2 * mu K b) η := by
  have hL := L_pos hK hb
  have hL1 : (1 : ℝ) ≤ (((K - 1) * b : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < K - 1) hb
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := by positivity
  have hV := abs_le_of_devS ht h
  have hcard : ((Finset.univ : Finset (Pt K b)).card : ℝ) = K * b := by simp
  refine ⟨?_, ?_⟩
  · rw [Dn_mem hdec hed]
    have e : (∑ p, Vv π K b N p p ω.1) / ((K : ℝ) * b) - 1
        = (∑ p, (Vv π K b N p p ω.1 - hT π K b p p)) / ((K : ℝ) * b) := by
      have h1 : ∀ p : Pt K b, hT π K b p p = 1 := fun p => ite_eq_left rfl
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
      field_simp
    rw [e, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    calc _ ≤ ∑ p, |Vv π K b N p p ω.1 - hT π K b p p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Pt K b, t := Finset.sum_le_sum fun p _ => hV p p
      _ = t * (K * b) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ η * (K * b) := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ htη) hn.le
          exact le_mul_of_one_le_left ht hL1
  · rw [Cn_mem hdec hed]
    set L : ℝ := (((K - 1) * b : ℕ) : ℝ) with hLd
    have pat : ∀ y : ℝ, ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else y) = (K * b) * (L * y) := by
      intro y
      have h1 : ∀ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else y) = L * y := fun p => by
        rw [← sum_pattern' p.1 y]
        exact Finset.sum_congr rfl fun q _ => by simp only [eq_comm]
      simp only [h1, Finset.sum_const, nsmul_eq_mul, hcard]
    have e : (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else Vv π K b N p q ω.1) / ((K : ℝ) * b)
          - π.a1 ^ 2 * mu K b
        = (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else (Vv π K b N p q ω.1 - hT π K b p q))
          / ((K : ℝ) * b) := by
      have h1 : ∀ p q : Pt K b, (if p.1 = q.1 then 0 else (Vv π K b N p q ω.1 - hT π K b p q))
          = (if p.1 = q.1 then 0 else Vv π K b N p q ω.1)
            - (if p.1 = q.1 then 0 else π.a1 ^ 2 * mu K b / L) := fun p q => by
        by_cases hpq : p.1 = q.1
        · simp [hpq]
        · have hne : p ≠ q := fun h => hpq (congrArg Prod.fst h)
          simp only [hpq, ite_false, hT, hne, hLd]
      simp only [h1, Finset.sum_sub_distrib, pat]
      field_simp
    rw [e, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    calc _ ≤ ∑ p : Pt K b, ∑ q : Pt K b,
          |if p.1 = q.1 then 0 else (Vv π K b N p q ω.1 - hT π K b p q)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else t) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
          split_ifs
          · simp
          · exact hV p q
      _ = (L * t) * (K * b) := by rw [pat]; ring
      _ ≤ η * (K * b) := mul_le_mul_of_nonneg_right htη hn.le

omit [MeasurableAdd₂ G] in
theorem typ_prob (m : Measure G) [IsProbabilityMeasure m] (hdec : Measurable dec)
    (hed : ∀ r, dec (enc r) = r) (θ : ℝ) {π : HPar} (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1)
    (hK : 2 ≤ K) (hb : 1 ≤ b) {η : ℝ} (hη : 0 < η) :
    (prior N m) (typ (N := N) K b enc dec θ π (π.a1 ^ 2 * mu K b) η)ᶜ
      ≤ ENNReal.ofReal (kapS π K b N / (η / (((K - 1) * b : ℕ) : ℝ)) ^ 2) := by
  have hL := L_pos hK hb
  set t := η / (((K - 1) * b : ℕ) : ℝ) with ht
  have ht0 : 0 < t := div_pos hη hL
  have sub : (typ (N := N) K b enc dec θ π (π.a1 ^ 2 * mu K b) η)ᶜ
      ⊆ (Prod.fst : Hid N G → _) ⁻¹' {γ | t ^ 2 < devS π K b N γ} := by
    intro ω hω
    by_contra hc
    refine hω (mem_typ_of_devS hdec hed θ hK hb ht0.le (le_of_eq ?_) (not_lt.1 hc))
    rw [ht]; field_simp
  have mS : MeasurableSet {γ : Crd N → ℝ | t ^ 2 < devS π K b N γ} :=
    measurableSet_lt measurable_const (measurable_devS π)
  refine (measure_mono sub).trans ?_
  have h1 : (prior N m) ((Prod.fst : Hid N G → _) ⁻¹' {γ | t ^ 2 < devS π K b N γ})
      = (stdG (Crd N)) {γ | t ^ 2 < devS π K b N γ} := by
    unfold prior
    rw [← Measure.map_apply measurable_fst mS, Measure.map_fst_prod, measure_univ, one_smul]
  rw [h1]
  exact devS_prob hu hK hb ht0

end Conc
end PriceOfTable.BB
