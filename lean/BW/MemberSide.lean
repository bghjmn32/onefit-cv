import BW.Grid
import ZO.Side01
/-! # Typical members satisfy the conditions of one layer -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

lemma grid_exists (A : ℝ) {h : ℝ} (h0 : 0 < h) : ∃ G : Finset ℝ, ∀ x, |x| ≤ A →
    (∃ y ∈ G, x + h ≤ y ∧ y ≤ x + 2 * h) ∧ (∃ y ∈ G, x - 2 * h ≤ y ∧ y ≤ x - h) := by
  classical
  obtain ⟨t, -, ft, ht⟩ := (isCompact_Icc (a := -A) (b := A)).finite_cover_balls (show 0 < h / 2 by positivity)
  refine ⟨ft.toFinset.image (fun c => c + 3 / 2 * h) ∪ ft.toFinset.image (fun c => c - 3 / 2 * h), fun x hx => ?_⟩
  have := ht (abs_le.1 hx)
  simp only [mem_iUnion] at this
  obtain ⟨c, hc, hxc⟩ := this
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hxc
  refine ⟨⟨c + 3 / 2 * h, ?_, by linarith [hxc.1], by linarith [hxc.2]⟩, ⟨c - 3 / 2 * h, ?_, by linarith [hxc.1], by linarith [hxc.2]⟩⟩
  · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨c, ft.mem_toFinset.2 hc, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨c, ft.mem_toFinset.2 hc, rfl⟩)

lemma err_le_one {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P]
    (hK : 0 < K) (hb : 0 < b) (two : ∀ S z, ℓ S z = 0 ∨ ℓ S z = 1) (x : Pt K b → Z) :
    |Rhat (lossTable ℓ x) - Rbar ℓ P x| ≤ 1 := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have n0 : (0 : ℝ) < K * b := by exact_mod_cast Nat.mul_pos hK hb
  have t01 : ∀ p, 0 ≤ lossTable ℓ x p ∧ lossTable ℓ x p ≤ 1 := fun p => by
    rcases two (trainSet x p.1) (x p) with h | h
    · rw [show lossTable ℓ x p = 0 from h]; norm_num
    · rw [show lossTable ℓ x p = 1 from h]; norm_num
  have h1 : 0 ≤ Rhat (lossTable ℓ x) ∧ Rhat (lossTable ℓ x) ≤ 1 := by
    unfold Rhat
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun p _ => (t01 p).1) n0.le
    · rw [div_le_one n0]
      refine (Finset.sum_le_sum fun p _ => (t01 p).2).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact card_Pt
  have h2 : 0 ≤ Rbar ℓ P x ∧ Rbar ℓ P x ≤ 1 := by
    unfold Rbar
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun k _ => (foldRisk_mem two x k).1) K0.le
    · rw [div_le_one K0]
      refine (Finset.sum_le_sum fun k _ => (foldRisk_mem two x k).2).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Finitely many events of the standardised error and of `D̂`. -/
def Ev (K b : ℕ) (a l κ₀ : ℝ) (G : Finset ℝ) : Option (Bool × G) → Set ((Pt K b → ℝ) × ℝ)
  | none => {o | |Dhat o.1 - l| ≤ κ₀ * l}
  | some (true, y) => {o | a * (Rhat o.1 - o.2) ≤ y}
  | some (false, y) => {o | (y : ℝ) < a * (Rhat o.1 - o.2)}

lemma measurableSet_Ev (K b : ℕ) (a l κ₀ : ℝ) (G : Finset ℝ) (i : Option (Bool × G)) : MeasurableSet (Ev K b a l κ₀ G i) := by
  have mW : Measurable fun o : (Pt K b → ℝ) × ℝ => a * (Rhat o.1 - o.2) :=
    ((measurable_Rhat.comp measurable_fst).sub measurable_snd).const_mul a
  rcases i with _ | ⟨_ | _, y⟩
  · exact measurableSet_le (measurable_norm.comp ((measurable_Dhat.comp measurable_fst).sub_const l)) measurable_const
  · exact measurableSet_lt measurable_const mW
  · exact measurableSet_le mW measurable_const

section member
variable {K b M H : ℕ} [NeZero M] [NeZero H] {𝒵 : Type} [MeasurableSpace 𝒵] {β : Multiset 𝒵 → 𝒵 → Bool}
  (P : Measure 𝒵) [IsProbabilityMeasure P]

lemma gIic_mono {v : ℝ≥0} {x y : ℝ} (h : x ≤ y) : (gaussianReal 0 v).real (Iic x) ≤ (gaussianReal 0 v).real (Iic y) :=
  measureReal_mono (Iic_subset_Iic.2 h) (measure_ne_top _ _)

theorem member_side (hb : 0 < b) (hK : 2 ≤ K) (hβ : MeasB K b β)
    (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ)) {v : ℝ≥0} {κ₀ κ t : ℝ} (k0 : 0 < κ₀) (t0 : 0 < t)
    (hs : SideOK K b v κ₀ (ellB β) P) {G : Finset ℝ} (ht : th K b * (K * b) * t = κ₀)
    (hG : ∀ x, |x| ≤ th K b * (K * b) →
      (∃ y ∈ G, x + κ₀ ≤ y ∧ y ≤ x + 2 * κ₀) ∧ (∃ y ∈ G, x - 2 * κ₀ ≤ y ∧ y ≤ x - κ₀))
    (h1 : (2 * (K * b) + 1) * κ ≤ κ₀ * lam b) (h2 : (2 + 1 / t) * κ ≤ κ₀) {ω : Om M H 𝒵}
    (hω : ω.1 ∉ BadU K b β P (Ev K b (th K b * (K * b)) (lam b) κ₀ G) κ) :
    SideOK K b v (3 * κ₀) (err01 (bbR β ω)) (popB ω) := by
  have hK0 : 0 < K := by omega
  obtain ⟨a, ha⟩ : ∃ a, a = th K b * (K * b) := ⟨_, rfl⟩
  have a0 : 0 < a := by
    have := th_pos hK hb
    have K0 : (0 : ℝ) < K := by exact_mod_cast hK0
    have b0 : (0 : ℝ) < b := by exact_mod_cast hb
    rw [ha]; positivity
  have l0 := lam_pos hb
  obtain ⟨gD, gC, gE⟩ := good_memberU P hb hK0 hβ mr (measurableSet_Ev K b _ _ _ G) hω
  have two : ∀ S z, ellB β S z = 0 ∨ ellB β S z = 1 := fun S z => bit_01 _
  have bdB : ∀ s : Pt K b → 𝒵, |a * (Rhat (lossTable (ellB β) s) - Rbar (ellB β) P s)| ≤ a := fun s => by
    rw [abs_mul, abs_of_pos a0]; exact mul_le_of_le_one_right a0.le (err_le_one hK0 hb two s)
  have bdM : ∀ d : Pt K b → Xin M H × Bool, |a * (Rhat (lossTable (err01 (bbR β ω)) d) - Rbar (err01 (bbR β ω)) (popB ω) d)| ≤ a :=
    fun d => by rw [abs_mul, abs_of_pos a0]; exact mul_le_of_le_one_right a0.le (err_le_one hK0 hb (err01_two _) d)
  rw [← ha] at ht hG gE
  have hup := hs.up
  have hlo := hs.lo
  rw [← ha] at hup hlo
  let FB : ℝ → ℝ := fun x => (sampleLaw K b P).real {s | a * (Rhat (lossTable (ellB β) s) - Rbar (ellB β) P s) ≤ x}
  let FM : ℝ → ℝ := fun x => (sampleLaw K b (popB ω)).real
    {d | a * (Rhat (lossTable (err01 (bbR β ω)) d) - Rbar (err01 (bbR β ω)) (popB ω) d) ≤ x}
  have mWB : Measurable fun s : Pt K b → 𝒵 => a * (Rhat (lossTable (ellB β) s) - Rbar (ellB β) P s) :=
    ((measurable_Rhat.comp (measurable_tableB hβ)).sub (measurable_Rbar P mr)).const_mul a
  have cB : ∀ x, (sampleLaw K b P).real {s | x < a * (Rhat (lossTable (ellB β) s) - Rbar (ellB β) P s)} = 1 - FB x := fun x => by
    have := probReal_compl_eq_one_sub (μ := sampleLaw K b P) (measurableSet_le mWB (measurable_const (a := x)))
    rw [← this]; congr 1; ext s; simp
  have cM : ∀ x, (sampleLaw K b (popB ω)).real
      {d | x < a * (Rhat (lossTable (err01 (bbR β ω)) d) - Rbar (err01 (bbR β ω)) (popB ω) d)} = 1 - FM x := fun x => by
    have := probReal_compl_eq_one_sub (μ := sampleLaw K b (popB ω))
      (s := {d | a * (Rhat (lossTable (err01 (bbR β ω)) d) - Rbar (err01 (bbR β ω)) (popB ω) d) ≤ x}) MeasurableSet.of_discrete
    rw [← this]; congr 1; ext d; simp
  have FM1 : ∀ x, FM x ≤ 1 := fun x => measureReal_le_one
  have FM0 : ∀ x, 0 ≤ FM x := fun x => measureReal_nonneg
  have FBhi : ∀ x, a < x → FB x = 1 := fun x hx => by
    have : {s : Pt K b → 𝒵 | a * (Rhat (lossTable (ellB β) s) - Rbar (ellB β) P s) ≤ x} = univ :=
      eq_univ_of_forall fun s => ((abs_le.1 (bdB s)).2.trans hx.le : _ ≤ x)
    show (sampleLaw K b P).real _ = 1
    rw [this]; exact probReal_univ
  have FMhi : ∀ x, a < x → FM x = 1 := fun x hx => by
    have : {d : Pt K b → Xin M H × Bool | a * (Rhat (lossTable (err01 (bbR β ω)) d) - Rbar (err01 (bbR β ω)) (popB ω) d) ≤ x} = univ :=
      eq_univ_of_forall fun d => ((abs_le.1 (bdM d)).2.trans hx.le : _ ≤ x)
    show (sampleLaw K b (popB ω)).real _ = 1
    rw [this]; exact probReal_univ
  have FBlo : ∀ x, x < -a → FB x = 0 := fun x hx => by
    have : {s : Pt K b → 𝒵 | a * (Rhat (lossTable (ellB β) s) - Rbar (ellB β) P s) ≤ x} = ∅ :=
      eq_empty_of_forall_notMem fun s hs => absurd (hx.trans_le (abs_le.1 (bdB s)).1) (not_lt.2 hs)
    show (sampleLaw K b P).real _ = 0
    rw [this]; exact measureReal_empty
  have FMlo : ∀ x, x < -a → FM x = 0 := fun x hx => by
    have : {d : Pt K b → Xin M H × Bool | a * (Rhat (lossTable (err01 (bbR β ω)) d) - Rbar (err01 (bbR β ω)) (popB ω) d) ≤ x} = ∅ :=
      eq_empty_of_forall_notMem fun d hd => absurd (hx.trans_le (abs_le.1 (bdM d)).1) (not_lt.2 hd)
    show (sampleLaw K b (popB ω)).real _ = 0
    rw [this]; exact measureReal_empty
  have mv : ∀ T : Pt K b → ℝ, ∀ r r' : ℝ, |r - r'| ≤ t → |a * (Rhat T - r') - a * (Rhat T - r)| ≤ κ₀ := fun T r r' h => by
    have e : a * (Rhat T - r') - a * (Rhat T - r) = a * (r - r') := by ring
    rw [e, abs_mul, abs_of_pos a0, ← ht]; exact mul_le_mul_of_nonneg_left h a0.le
  constructor
  · intro x
    rw [← ha]
    show FM x ≤ _
    rcases lt_or_ge a x with hx | hx
    · have := hup x
      have e : FB x = 1 := FBhi x hx
      have g := gIic_mono (v := v) (show x + κ₀ ≤ x + 3 * κ₀ by linarith)
      change FB x ≤ _ at this
      linarith [FM1 x]
    rcases lt_or_ge x (-a) with hx' | hx'
    · rw [FMlo x hx']; positivity
    obtain ⟨⟨y, yG, y1, y2⟩, -⟩ := hG x (abs_le.2 ⟨hx', hx⟩)
    have := gE (some (false, ⟨y, yG⟩)) t t0 {o | x < a * (Rhat o.1 - o.2)} fun T r r' hr h => by
      have h' : y < a * (Rhat T - r) := h
      have := (abs_le.1 (mv T r r' hr)).1
      show x < a * (Rhat T - r')
      linarith
    have e1 : (sampleLaw K b P).real (Ebase β P (Ev K b a (lam b) κ₀ G (some (false, ⟨y, yG⟩)))) = 1 - FB y := cB y
    have e2 := cM x
    rw [e1] at this
    have e3 := this.trans (le_of_eq e2)
    have h3 := hup y
    change FB y ≤ _ at h3
    have g := gIic_mono (v := v) (show y + κ₀ ≤ x + 3 * κ₀ by linarith)
    linarith
  · intro x
    rw [← ha]
    show _ ≤ FM x + _
    rcases lt_or_ge a x with hx | hx
    · rw [FMhi x hx]
      have : (gaussianReal 0 v).real (Iic (x - 3 * κ₀)) ≤ 1 := measureReal_le_one
      linarith
    rcases lt_or_ge x (-a) with hx' | hx'
    · have := hlo x
      have e : FB x = 0 := FBlo x hx'
      have g := gIic_mono (v := v) (show x - 3 * κ₀ ≤ x - κ₀ by linarith)
      change _ ≤ FB x + _ at this
      linarith [FM0 x]
    obtain ⟨-, ⟨y, yG, y1, y2⟩⟩ := hG x (abs_le.2 ⟨hx', hx⟩)
    have := gE (some (true, ⟨y, yG⟩)) t t0 {o | a * (Rhat o.1 - o.2) ≤ x} fun T r r' hr h => by
      have h' : a * (Rhat T - r) ≤ y := h
      have := (abs_le.1 (mv T r r' hr)).2
      show a * (Rhat T - r') ≤ x
      linarith
    have e1 : FB y - (2 + 1 / t) * κ ≤ FM x := this
    have h3 := hlo y
    change _ ≤ FB y + _ at h3
    have g := gIic_mono (v := v) (show x - 3 * κ₀ ≤ y - κ₀ by linarith)
    linarith
  · have d1 := hs.dn
    have d2 := abs_sub_le (Dn K b (err01 (bbR β ω)) (popB ω)) (Dn K b (ellB β) P) (lam b)
    have p : 0 < κ₀ * lam b := by positivity
    linarith
  · have d1 := hs.sn
    have e : Dn K b (err01 (bbR β ω)) (popB ω) + Cn K b (err01 (bbR β ω)) (popB ω) - v * lam b
        = (Dn K b (err01 (bbR β ω)) (popB ω) - Dn K b (ellB β) P) + (Cn K b (err01 (bbR β ω)) (popB ω) - Cn K b (ellB β) P)
          + (Dn K b (ellB β) P + Cn K b (ellB β) P - v * lam b) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    linarith
  · have := gE none t t0 {o | |Dhat o.1 - lam b| ≤ κ₀ * lam b} fun T r r' _ h => h
    have m1 : MeasurableSet {s : Pt K b → 𝒵 | κ₀ * lam b < |Dhat (lossTable (ellB β) s) - lam b|} :=
      measurableSet_lt measurable_const (measurable_norm.comp ((measurable_Dhat.comp (measurable_tableB hβ)).sub_const _))
    have e1 : (sampleLaw K b P).real (Ebase β P (Ev K b a (lam b) κ₀ G none))
        = 1 - (sampleLaw K b P).real {s | κ₀ * lam b < |Dhat (lossTable (ellB β) s) - lam b|} := by
      rw [← probReal_compl_eq_one_sub m1]; congr 1; ext s; simp [Ebase, Ev]
    have e2 : (sampleLaw K b (popB ω)).real {d | |Dhat (lossTable (err01 (bbR β ω)) d) - lam b| ≤ κ₀ * lam b}
        = 1 - (sampleLaw K b (popB ω)).real {d | κ₀ * lam b < |Dhat (lossTable (err01 (bbR β ω)) d) - lam b|} := by
      rw [← probReal_compl_eq_one_sub MeasurableSet.of_discrete]; congr 1; ext d; simp
    rw [e1] at this
    have h3 := this.trans (le_of_eq e2)
    have h4 := hs.dh
    have h5 : (sampleLaw K b (popB ω)).real {d | 3 * κ₀ * lam b < |Dhat (lossTable (err01 (bbR β ω)) d) - lam b|}
        ≤ (sampleLaw K b (popB ω)).real {d | κ₀ * lam b < |Dhat (lossTable (err01 (bbR β ω)) d) - lam b|} :=
      measureReal_mono (fun d hd => by
        have hd' : 3 * κ₀ * lam b < |Dhat (lossTable (err01 (bbR β ω)) d) - lam b| := hd
        have : 0 < κ₀ * lam b := by positivity
        show κ₀ * lam b < |Dhat (lossTable (err01 (bbR β ω)) d) - lam b|
        linarith) (measure_ne_top _ _)
    linarith

end member
end PriceOfTable.BW
