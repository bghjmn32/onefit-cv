import CVNet.Interval
/-! # Several checkpoints of one training run -/

open MeasureTheory Finset

namespace CVNet
universe u

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

theorem CVArray.ext_phi {A B : CVArray Z K b} (h : ∀ x k D ζ, A.φ x k D ζ = B.φ x k D ζ) : A = B := by
  obtain ⟨φ, hr, hm⟩ := A
  obtain ⟨φ', hr', hm'⟩ := B
  have : φ = φ' := by funext x k D ζ; exact h x k D ζ
  subst this
  rfl

namespace GDSpec

/-- Stops at step `t₀`: the first `t₀` steps are unchanged, afterwards the parameters do not
move. -/
def stop (S : GDSpec Z Θ E K b) (t₀ : ℕ) : GDSpec Z Θ E K b :=
  { S with
    keep := fun t => if t < t₀ then S.keep t else 1
    mom := fun t => if t < t₀ then S.mom t else 0
    lr := fun t => if t < t₀ then S.lr t else 0
    ext := fun t => if t < t₀ then S.ext t else 0 }

variable (S : GDSpec Z Θ E K b) (t₀ : ℕ)

theorem stop_run_le (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) {t : ℕ} (ht : t ≤ t₀) :
    (S.stop t₀).run x k B t = S.run x k B t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 : t < t₀ := ht
    have h2 := ih h1.le
    have hg : ∀ θ : Θ, (S.stop t₀).gsum x k B t θ = S.gsum x k B t θ := fun _ => rfl
    have h3 : (S.stop t₀).keep t = S.keep t := by simp only [stop, h1, ite_true]
    have h4 : (S.stop t₀).mom t = S.mom t := by simp only [stop, h1, ite_true]
    have h5 : (S.stop t₀).lr t = S.lr t := by simp only [stop, h1, ite_true]
    have h6 : (S.stop t₀).ext t = S.ext t := by simp only [stop, h1, ite_true]
    simp only [run, h2, hg, h3, h4, h5, h6]

theorem stop_par_add (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (j : ℕ) :
    (S.stop t₀).par x k B (t₀ + j) = S.par x k B t₀ := by
  induction j with
  | zero => exact congrArg Prod.fst (S.stop_run_le t₀ x k B le_rfl)
  | succ j ih =>
    have h1 : ¬ t₀ + j < t₀ := by omega
    rw [← ih, ← Nat.add_assoc]
    show (S.stop t₀).keep (t₀ + j) • ((S.stop t₀).run x k B (t₀ + j)).1
        - (S.stop t₀).lr (t₀ + j) • _ - (S.stop t₀).ext (t₀ + j) • _ = ((S.stop t₀).run x k B (t₀ + j)).1
    simp [stop]

theorem stop_toCV {T : ℕ} (h : t₀ ≤ T) : (S.stop t₀).toCV T = S.toCV t₀ := by
  refine CVArray.ext_phi fun x k D ζ => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  show S.score ζ (S.read ζ ((S.stop t₀).par x k D (t₀ + j))) = S.score ζ (S.read ζ (S.par x k D t₀))
  rw [stop_par_add]

variable {S} in
theorem stop_hyp {P : Measure Z} {T : ℕ} {A C₀ C M : ℝ} {c : ℕ} {Cp : ℕ → ℝ} (hA : 1 ≤ A)
    (h : GDHyp S P T A C₀ C M c Cp) : GDHyp (S.stop t₀) P T A C₀ C M c Cp :=
  { init_le := h.init_le
    keep_le := fun t ht => by
      by_cases h1 : t < t₀
      · simpa only [stop, h1, ite_true] using h.keep_le t ht
      · simpa only [stop, h1, ite_false, abs_one] using hA
    mom_le := fun t ht => by
      by_cases h1 : t < t₀
      · simpa only [stop, h1, ite_true] using h.mom_le t ht
      · simpa only [stop, h1, ite_false, abs_zero] using zero_le_one.trans hA
    lr_le := fun t ht => by
      by_cases h1 : t < t₀
      · simpa only [stop, h1, ite_true] using h.lr_le t ht
      · simpa only [stop, h1, ite_false, abs_zero] using zero_le_one.trans hA
    ext_le := fun t ht => by
      by_cases h1 : t < t₀
      · simpa only [stop, h1, ite_true] using h.ext_le t ht
      · simpa only [stop, h1, ite_false, abs_zero] using zero_le_one.trans hA
    wt_le := h.wt_le
    grad_smooth := h.grad_smooth
    grad_le := h.grad_le
    score_smooth := h.score_smooth
    score_le := h.score_le
    score_bdd := h.score_bdd
    dir_int := h.dir_int
    dir_mom := h.dir_mom
    op_int := h.op_int
    op_mom := h.op_mom }

end GDSpec
end

variable {κ : Const}

/-- The instance at checkpoint `t₀`. -/
def Inst.stop (I : Inst.{u} κ) (t₀ : ℕ) : Inst.{u} κ :=
  { I with
    S := I.S.stop t₀
    hyp := GDSpec.stop_hyp t₀ κ.one_le_A I.hyp }

/-- The `K`-fold procedure at checkpoint `t`: the fold models use the parameters after step `t`.
For `t = T` it is `I.cv`. -/
noncomputable def Inst.cvAt (I : Inst.{u} κ) (t : ℕ) : CVArray I.Z κ.K I.b := I.S.toCV t

theorem Inst.stop_cv (I : Inst.{u} κ) {t₀ : ℕ} (h : t₀ ≤ κ.T) : (I.stop t₀).cv = I.cvAt t₀ :=
  I.S.stop_toCV t₀ h

theorem multistep_network_checkpoints (κ : Const) :
    (∀ (I : Inst.{u} κ) (t : ℕ), t ≤ κ.T →
      (I.cvAt t).s2 I.P = (I.cvAt t).Dn I.P + (I.cvAt t).Cn I.P ∧ (I.cvAt t).s2 I.P ≤ κ.K * (I.cvAt t).Dn I.P) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (I : Inst.{u} κ) (t : ℕ), t ≤ κ.T →
      ∫ x, |(I.cvAt t).Vhat x - (I.cvAt t).s2 I.P| ∂I.law ≤ C * I.n ^ (-(1 / 2 : ℝ) + ε)) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (I : Inst.{u} κ) (t : ℕ), t ≤ κ.T →
      N ≤ I.b → σ ^ 2 ≤ (I.cvAt t).s2 I.P →
        |(I.cvAt t).cover I.P z - (1 - α)| ≤ η ∧
        |I.law.real {x : I.Ω | (I.cvAt t).Rbar I.P x ∈ (I.cvAt t).ci z x} - (1 - α)| ≤ η) := by
  obtain ⟨h1, h2, h3⟩ := multistep_network.{u} κ
  refine ⟨fun I t ht => ?_, fun ε hε => ?_, fun σ hσ z α hz η hη => ?_⟩
  · have h := h1 (I.stop t)
    rw [I.stop_cv ht] at h
    exact h
  · obtain ⟨C, hC⟩ := h2 ε hε
    refine ⟨C, fun I t ht => ?_⟩
    have h := hC (I.stop t)
    rw [I.stop_cv ht] at h
    exact h
  · obtain ⟨N, hN⟩ := h3 σ hσ z α hz η hη
    refine ⟨N, fun I t ht hb hs => ?_⟩
    have h := hN (I.stop t) hb (by rw [I.stop_cv ht]; exact hs)
    rw [I.stop_cv ht] at h
    refine ⟨h, ?_⟩
    have hn : 0 < (κ.K : ℝ) * I.b := by have h4 := I.four_le_n; unfold Inst.n at h4; linarith
    have h5 := (I.cvAt t).cover_eq_ci I.P hn z
    have h6 : I.law.real {x : I.Ω | (I.cvAt t).Rbar I.P x ∈ (I.cvAt t).ci z x} = (I.cvAt t).cover I.P z := h5.symm
    rw [h6]
    exact h

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P]

theorem CVArray.measurableSet_ci {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (z : ℝ) :
    MeasurableSet {x : Pt K b → Z | A.Rbar P x ∈ A.ci z x} := by
  have h1 : Measurable fun x => A.Rhat x :=
    (Finset.measurable_fun_sum _ fun p _ => A.measurable_loss p ∅).div_const _
  have h2 : Measurable fun x => A.Rbar P x :=
    (Finset.measurable_fun_sum _ fun k _ => A.measurable_risk P k ∅).div_const _
  have h3 : Measurable fun x => A.Vhat x := (A.bm_Dhat hM).1.add (A.bm_Qcenter hM).1
  have h4 : Measurable fun x => z * √(max (A.Vhat x) 0 / ((K : ℝ) * b)) :=
    (((h3.max measurable_const).div_const _).sqrt).const_mul z
  have h5 : {x : Pt K b → Z | A.Rbar P x ∈ A.ci z x} =
      {x | A.Rhat x - z * √(max (A.Vhat x) 0 / ((K : ℝ) * b)) ≤ A.Rbar P x} ∩
      {x | A.Rbar P x ≤ A.Rhat x + z * √(max (A.Vhat x) 0 / ((K : ℝ) * b))} := by
    ext x; simp only [ci, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [h5]
  exact (measurableSet_le (h1.sub h4) h2).inter (measurableSet_le h2 (h1.add h4))
end

theorem one_sub_card_mul_le_real_iInter {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (F : ι → Set Ω) (hF : ∀ i ∈ s, MeasurableSet (F i)) {a : ℝ} (h : ∀ i ∈ s, 1 - a ≤ μ.real (F i)) :
    1 - s.card * a ≤ μ.real {ω | ∀ i ∈ s, ω ∈ F i} := by
  have h1 : MeasurableSet {ω | ∀ i ∈ s, ω ∈ F i} := by
    have h2 : {ω | ∀ i ∈ s, ω ∈ F i} = ⋂ i ∈ s, F i := by ext ω; simp
    rw [h2]
    exact Finset.measurableSet_biInter s hF
  have h3 : {ω | ∀ i ∈ s, ω ∈ F i}ᶜ ⊆ ⋃ i ∈ s, (F i)ᶜ := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨i, hi, hω⟩ := hω
    exact Set.mem_biUnion hi hω
  have h4 : μ.real {ω | ∀ i ∈ s, ω ∈ F i}ᶜ ≤ ∑ i ∈ s, μ.real (F i)ᶜ :=
    (measureReal_mono h3 (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le s _)
  have h5 : ∑ i ∈ s, μ.real (F i)ᶜ ≤ ∑ _i ∈ s, a := sum_le_sum fun i hi => by
    rw [probReal_compl_eq_one_sub (hF i hi)]
    linarith [h i hi]
  rw [probReal_compl_eq_one_sub h1] at h4
  rw [sum_const, nsmul_eq_mul] at h5
  linarith

/-- Several checkpoints are covered simultaneously. The threshold `N` depends neither on the
instance nor on the set of checkpoints. With `α` equal to the target error divided by the number
of checkpoints this is the Bonferroni correction. -/
theorem checkpoints_simultaneous (κ : Const) (σ : ℝ) (hσ : 0 < σ) (z α : ℝ) (hz : IsTwoSided z α) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → ∀ s : Finset ℕ, (∀ t ∈ s, t ≤ κ.T ∧ σ ^ 2 ≤ (I.cvAt t).s2 I.P) →
      1 - s.card * (α + η) ≤ I.law.real {x : I.Ω | ∀ t ∈ s, (I.cvAt t).Rbar I.P x ∈ (I.cvAt t).ci z x} := by
  obtain ⟨N, hN⟩ := (multistep_network_checkpoints.{u} κ).2.2 σ hσ z α hz η hη
  refine ⟨N, fun I hb s hs => ?_⟩
  refine one_sub_card_mul_le_real_iInter I.law s (fun t => {x : I.Ω | (I.cvAt t).Rbar I.P x ∈ (I.cvAt t).ci z x})
    (fun t _ => ?_) (fun t ht => ?_)
  · exact (I.cvAt t).measurableSet_ci I.P (M := κ.M) (fun x k B ζ => I.hyp.score_bdd ζ _) z
  · have h := (abs_le.mp (hN I t (hs t ht).1 hb (hs t ht).2).2).1
    linarith

/-- Selecting a checkpoint after looking at the data keeps the interval valid, for an arbitrary
selection rule. There is a measurable event `G` of probability at least `1 - (number)(α + η)`,
independent of the rule, on which the checkpoint chosen by an arbitrary function `pick` of the
sample (measurable or not, with values in the set `s` of checkpoints) is covered by its own
interval. -/
theorem checkpoint_selected_any (κ : Const) (σ : ℝ) (hσ : 0 < σ) (z α : ℝ) (hz : IsTwoSided z α) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → ∀ s : Finset ℕ, (∀ t ∈ s, t ≤ κ.T ∧ σ ^ 2 ≤ (I.cvAt t).s2 I.P) →
      ∃ G : Set I.Ω, MeasurableSet G ∧ 1 - s.card * (α + η) ≤ I.law.real G ∧
        ∀ pick : I.Ω → ℕ, (∀ x, pick x ∈ s) →
          ∀ x ∈ G, (I.cvAt (pick x)).Rbar I.P x ∈ (I.cvAt (pick x)).ci z x := by
  obtain ⟨N, hN⟩ := checkpoints_simultaneous.{u} κ σ hσ z α hz η hη
  refine ⟨N, fun I hb s hs => ⟨{x : I.Ω | ∀ t ∈ s, (I.cvAt t).Rbar I.P x ∈ (I.cvAt t).ci z x}, ?_, hN I hb s hs,
    fun pick hp x hx => hx (pick x) (hp x)⟩⟩
  have h1 : {x : I.Ω | ∀ t ∈ s, (I.cvAt t).Rbar I.P x ∈ (I.cvAt t).ci z x}
      = ⋂ t ∈ s, {x : I.Ω | (I.cvAt t).Rbar I.P x ∈ (I.cvAt t).ci z x} := by ext x; simp
  rw [h1]
  exact Finset.measurableSet_biInter s fun t _ =>
    (I.cvAt t).measurableSet_ci I.P (M := κ.M) (fun x k B ζ => I.hyp.score_bdd ζ _) z

/-- Selecting a checkpoint after looking at the data keeps the interval valid, for a measurable
rule and in terms of probabilities. `pick` is a measurable function of the sample with values in
the set `s` of checkpoints, for example the step with the smallest cross-validation loss (the
earliest one in case of ties). The event of coverage is measurable and has probability at least
`1 - (number)(α + η)`. -/
theorem checkpoint_selected (κ : Const) (σ : ℝ) (hσ : 0 < σ) (z α : ℝ) (hz : IsTwoSided z α) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → ∀ s : Finset ℕ, (∀ t ∈ s, t ≤ κ.T ∧ σ ^ 2 ≤ (I.cvAt t).s2 I.P) →
      ∀ pick : I.Ω → ℕ, Measurable pick → (∀ x, pick x ∈ s) →
        MeasurableSet {x : I.Ω | (I.cvAt (pick x)).Rbar I.P x ∈ (I.cvAt (pick x)).ci z x} ∧
        1 - s.card * (α + η) ≤
          I.law.real {x : I.Ω | (I.cvAt (pick x)).Rbar I.P x ∈ (I.cvAt (pick x)).ci z x} := by
  obtain ⟨N, hN⟩ := checkpoint_selected_any.{u} κ σ hσ z α hz η hη
  refine ⟨N, fun I hb s hs pick hm hp => ⟨?_, ?_⟩⟩
  · have h1 : {x : I.Ω | (I.cvAt (pick x)).Rbar I.P x ∈ (I.cvAt (pick x)).ci z x}
        = ⋃ t ∈ s, (pick ⁻¹' {t} ∩ {x : I.Ω | (I.cvAt t).Rbar I.P x ∈ (I.cvAt t).ci z x}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
      constructor
      · intro h; exact ⟨pick x, hp x, rfl, h⟩
      · rintro ⟨t, _, h2, h3⟩; subst h2; exact h3
    rw [h1]
    exact Finset.measurableSet_biUnion s fun t _ => (hm (measurableSet_singleton t)).inter
      ((I.cvAt t).measurableSet_ci I.P (M := κ.M) (fun x k B ζ => I.hyp.score_bdd ζ _) z)
  · obtain ⟨G, _, hG, h⟩ := hN I hb s hs
    exact hG.trans (measureReal_mono fun x hx => h pick hp x hx)

end CVNet
