import NoSignal.Stab

/-! # Independent fair signs as a uniform average -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `y` is a family of independent fair signs on the probability space `(Ω, P)` -/
structure FairSigns {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (y : ι → Ω → ℝ) : Prop where
  meas : ∀ i, Measurable (y i)
  indep : iIndepFun y P
  plus : ∀ i, P {ω | y i ω = 1} = 1 / 2
  minus : ∀ i, P {ω | y i ω = -1} = 1 / 2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → Ω → ℝ}

/-- which label vector occurred -/
noncomputable def pat (y : ι → Ω → ℝ) (ω : Ω) (i : ι) : Bool := decide (y i ω = 1)

lemma measurableSet_eq_one (hy : FairSigns P y) (i : ι) : MeasurableSet {ω | y i ω = 1} :=
  hy.meas i (measurableSet_singleton 1)

lemma measurable_pat (hy : FairSigns P y) : Measurable (pat y) := by
  refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have : (fun ω => pat y ω i) ⁻¹' {true} = {ω | y i ω = 1} := by ext ω; simp [pat]
  rw [this]
  exact measurableSet_eq_one hy i

lemma ae_eq_sg (hy : FairSigns P y) : ∀ᵐ ω ∂P, ∀ i, y i ω = sg (pat y ω i) := by
  rw [ae_all_iff]
  intro i
  have hm1 := measurableSet_eq_one hy i
  have hm2 : MeasurableSet {ω | y i ω = -1} := hy.meas i (measurableSet_singleton (-1))
  have hdisj : Disjoint {ω | y i ω = 1} {ω | y i ω = -1} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2; norm_num at h2
  have hu : P ({ω | y i ω = 1} ∪ {ω | y i ω = -1}) = 1 := by
    rw [measure_union hdisj hm2, hy.plus i, hy.minus i]
    exact ENNReal.add_halves 1
  have hae : ∀ᵐ ω ∂P, ω ∈ ({ω | y i ω = 1} ∪ {ω | y i ω = -1}) := by
    rw [← prob_compl_eq_zero_iff (hm1.union hm2)] at hu
    exact hu
  filter_upwards [hae] with ω hω
  rcases hω with h | h
  · simp only [Set.mem_ofPred_eq] at h; simp [pat, h]
  · simp only [Set.mem_ofPred_eq] at h
    simp only [pat, h]; norm_num

lemma measure_pat_eq (hy : FairSigns P y) (i : ι) (b : Bool) :
    P {ω | pat y ω i = b} = 1 / 2 := by
  cases b with
  | true =>
    rw [← hy.plus i]
    congr 1; ext ω; simp [pat]
  | false =>
    rw [← hy.minus i]
    apply measure_congr
    filter_upwards [ae_eq_sg hy] with ω hω
    have h := hω i
    show pat y ω i = false ↔ y i ω = -1
    constructor
    · intro h1; rw [h, h1]; simp
    · intro h1
      by_contra h2
      rw [Bool.not_eq_false] at h2
      rw [h2, h1] at h; norm_num at h

lemma map_pat_singleton (hy : FairSigns P y) (s : ι → Bool) :
    (P.map (pat y)).real {s} = 1 / 2 ^ Fintype.card ι := by
  rw [Measure.real, Measure.map_apply (measurable_pat hy) (measurableSet_singleton s)]
  have hind : iIndepFun (fun i ω => pat y ω i) P := by
    have hm : Measurable (fun x : ℝ => decide (x = 1)) := by
      refine measurable_to_bool ?_
      have : (fun x : ℝ => decide (x = 1)) ⁻¹' {true} = {1} := by ext x; simp
      rw [this]; exact measurableSet_singleton 1
    exact hy.indep.comp (fun _ (x : ℝ) => decide (x = 1)) (fun _ => hm)
  have e : pat y ⁻¹' {s} = ⋂ i ∈ (univ : Finset ι), (fun ω => pat y ω i) ⁻¹' {s i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_univ, Set.iInter_true, Set.mem_iInter]
    exact funext_iff
  rw [e, hind.measure_inter_preimage_eq_mul univ (fun i _ => measurableSet_singleton (s i))]
  have : ∀ i, P ((fun ω => pat y ω i) ⁻¹' {s i}) = 1 / 2 := fun i => measure_pat_eq hy i (s i)
  simp_rw [this]
  rw [prod_const, card_univ, ENNReal.toReal_pow]
  simp

/-- expectations over independent fair signs are averages over the `2 ^ n` label vectors -/
lemma integral_eq_avg (hy : FairSigns P y) (F : (ι → ℝ) → ℝ) :
    ∫ ω, F (fun i => y i ω) ∂P = avg (fun s => F (fun i => sg (s i))) := by
  have h1 : ∫ ω, F (fun i => y i ω) ∂P = ∫ ω, (fun s : ι → Bool => F (fun i => sg (s i))) (pat y ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_sg hy] with ω hω
    show F (fun i => y i ω) = F (fun i => sg (pat y ω i))
    congr 1; funext i; exact hω i
  have h2 := integral_map (μ := P) (φ := pat y) (f := fun s : ι → Bool => F (fun i => sg (s i)))
    (measurable_pat hy).aemeasurable (measurable_of_finite _).aestronglyMeasurable
  rw [h1, ← h2, integral_fintype (Integrable.of_finite)]
  simp_rw [map_pat_singleton hy, smul_eq_mul]
  rw [← mul_sum]
  unfold avg
  ring

lemma aemeasurable_of_fairSigns (hy : FairSigns P y) (F : (ι → ℝ) → ℝ) :
    AEMeasurable (fun ω => F (fun i => y i ω)) P := by
  have hm : Measurable (fun ω => (fun s : ι → Bool => F (fun i => sg (s i))) (pat y ω)) :=
    (measurable_of_finite (fun s : ι → Bool => F (fun i => sg (s i)))).comp (measurable_pat hy)
  refine ⟨_, hm, ?_⟩
  filter_upwards [ae_eq_sg hy] with ω hω
  show F (fun i => y i ω) = F (fun i => sg (pat y ω i))
  congr 1; funext i; exact hω i

end NoSignal
