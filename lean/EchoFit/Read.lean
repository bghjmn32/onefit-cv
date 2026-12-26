import EchoFit.Total
import EchoFit.Crude
import EchoFit.CoreFinal
/-! # The reading of one pair of folds against the contribution of that pair

On an event of the data the deletion tables are bounded and the within-fold variance is not too small; there the reading is
close to its target in mean over the random numbers. The complement of the event has small probability. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit
universe u
variable [Tuning]

section MeanClose
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The estimate `Ĉ`, a function of the data and of random numbers, is within `B` of the number `c` in mean. -/
structure MeanClose (μ : Measure X) (Q : Measure Y) (Ĉ : X × Y → ℝ) (c B : ℝ) : Prop where
  bm : CVNet.BM fun s : X × Y => |Ĉ s - c|
  mean : ∫ s, |Ĉ s - c| ∂μ.prod Q ≤ B

omit [Tuning] in
theorem MeanClose.mono {μ : Measure X} {Q : Measure Y} {Ĉ : X × Y → ℝ} {c B B' : ℝ} (H : MeanClose μ Q Ĉ c B)
    (h : B ≤ B') : MeanClose μ Q Ĉ c B' := ⟨H.bm, H.mean.trans h⟩

omit [Tuning] in
/-- A bound for every outcome is a bound in mean. -/
theorem MeanClose.of_bdd {μ : Measure X} [IsProbabilityMeasure μ] {Q : Measure Y} [IsProbabilityMeasure Q] {Ĉ : X × Y → ℝ}
    {c B : ℝ} (mC : Measurable Ĉ) (hB : ∀ s, |Ĉ s - c| ≤ B) : MeanClose μ Q Ĉ c B := by
  have b : CVNet.BM fun s : X × Y => |Ĉ s - c| := ⟨(mC.sub_const c).abs, B, fun s => by rw [abs_abs]; exact hB s⟩
  refine ⟨b, (integral_mono b.integrable (CVNet.BM.const B).integrable hB).trans ?_⟩
  simp

omit [Tuning] in
/-- **Averages over rounds.** If the estimate of every round is close in mean, so is the average of the estimates, each with
its own random numbers; the bound does not depend on the number of rounds. -/
theorem MeanClose.average {ι : Type} [Fintype ι] [Nonempty ι] {μ : Measure X} [IsProbabilityMeasure μ] {Q : Measure Y}
    [IsProbabilityMeasure Q] {Ĉ : ι → X × Y → ℝ} {c : ι → ℝ} {B : ℝ}
    (mC : ∀ r, Measurable (Ĉ r)) (H : ∀ r, MeanClose μ Q (Ĉ r) (c r) B) :
    MeanClose μ (Measure.pi fun _ : ι => Q) (fun s => (∑ r, Ĉ r (s.1, s.2 r)) / Fintype.card ι)
      ((∑ r, c r) / Fintype.card ι) B := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set F : ι → X × Y → ℝ := fun r s => |Ĉ r s - c r| with hF
  have hp : ∀ r, MeasurePreserving (Prod.map id (Function.eval r) : X × (ι → Y) → X × Y)
      (μ.prod (Measure.pi fun _ : ι => Q)) (μ.prod Q) := fun r =>
    (MeasurePreserving.id _).prod (measurePreserving_eval (fun _ : ι => Q) r)
  have bF : ∀ r, CVNet.BM fun s : X × (ι → Y) => F r (s.1, s.2 r) := fun r => by
    exact (H r).bm.comp (hp r).measurable
  have eF : ∀ r, ∫ s, F r (s.1, s.2 r) ∂μ.prod (Measure.pi fun _ : ι => Q) = ∫ s, F r s ∂μ.prod Q := fun r => by
    rw [← (hp r).map_eq, integral_map (hp r).measurable.aemeasurable (H r).bm.1.aestronglyMeasurable]
    rfl
  have hle : ∀ s : X × (ι → Y), |(∑ r, Ĉ r (s.1, s.2 r)) / Fintype.card ι - (∑ r, c r) / Fintype.card ι|
      ≤ (∑ r, F r (s.1, s.2 r)) / Fintype.card ι := by
    intro s
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hN]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hN.le
  have bS : CVNet.BM fun s : X × (ι → Y) => (∑ r, F r (s.1, s.2 r)) / Fintype.card ι :=
    (CVNet.BM.sum _ fun r _ => bF r).div_const _
  have bL : CVNet.BM fun s : X × (ι → Y) => |(∑ r, Ĉ r (s.1, s.2 r)) / Fintype.card ι - (∑ r, c r) / Fintype.card ι| := by
    refine ⟨Measurable.abs (Measurable.sub_const ?_ _), bS.2.choose, fun s => ?_⟩
    · exact (Finset.measurable_sum _ fun r _ => (mC r).comp (hp r).measurable).div_const _
    · rw [abs_abs]
      exact (hle s).trans ((le_abs_self _).trans (bS.2.choose_spec s))
  refine ⟨bL, (integral_mono bL.integrable bS.integrable hle).trans ?_⟩
  rw [integral_div, integral_finsetSum _ fun r _ => (bF r).integrable, div_le_iff₀ hN]
  refine (Finset.sum_le_sum fun r _ => (eF r).le.trans (H r).mean).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end MeanClose

section Pair
variable {Z : Type u} [MeasurableSpace Z] {A₁ K b h : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} {A₀ c₀ Cω ℓ : ℝ}

theorem DeletionTablesUpTo.scale (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h)) (hK : 1 ≤ K) (hb : 2 ≤ b)
    (h1 : 30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h) (h0 : 1 ≤ A₁) (h2 : (h : ℝ) ^ 2 ≤ A₁ * (theta ^ 2 * b))
    (h4 : 30 * (h : ℝ) ≤ theta * b) : Scale A₁ b h ℓ := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h3 : Real.log (Real.exp 1 * b) ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hb'.le hK') (Real.exp_pos 1).le)
  exact ⟨by omega, T.one_le, h3.trans T.log_le, by linarith, h0, h2, h4⟩

/-- The event of the data: the deletion tables are bounded and `D̂` is at least `c₀ / (2 K)`. -/
def goodSet (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h)) : Set (CVNet.Pt K b → Z) :=
  {x | x ∈ T.good ∧ c₀ / (2 * K) ≤ A.Dhat x}

omit [Tuning] in
theorem measurable_goodSet (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h)) : MeasurableSet (goodSet T) :=
  T.measurable_good.inter (measurableSet_le measurable_const (measurable_Dhat A))

/-- The smoothing scale is of the size `√(h / b)` on the event. -/
theorem tau_bounds (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h)) (S : Scale A₁ b h ℓ) (hK : 2 ≤ K) (hb : 2 ≤ b)
    {x : CVNet.Pt K b → Z} (hx : x ∈ goodSet T) :
    lam * √(c₀ / (2 * K)) * √((h : ℝ) / b) ≤ tau A h x ∧ tau A h x ≤ lam * √(2 * A₀ ^ 2) * √((h : ℝ) / b) := by
  have eτ : tau A h x = lam * √(A.Dhat x) * √((h : ℝ) / b) := by
    unfold tau; rw [Real.sqrt_mul S.ratio_nonneg]; ring
  have hs0 : 0 ≤ √((h : ℝ) / b) := Real.sqrt_nonneg _
  rw [eτ]
  constructor
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.2) lam_pos.le) hs0
  · have hd : A.Dhat x ≤ 2 * A₀ ^ 2 := by
      rw [A.Dhat_eq_withinForm]
      exact (le_abs_self _).trans (CVNet.abs_withinForm_le hK hb _ fun p => T.bdd x p.1 ∅ (x p))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) lam_pos.le) hs0

/-- For data in the event, the reading is close to the form of the pair, in mean over the random numbers. -/
theorem mean_dice_le (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h)) (S : Scale A₁ b h ℓ) (hK : 2 ≤ K) (hb : 2 ≤ b)
    {B : ℝ} (hcore : CoreAt K b h A₀ ℓ (lam * √(c₀ / (2 * K))) (lam * √(2 * A₀ ^ 2)) B)
    {k q : Fin K} (hkq : k ≠ q) {x : CVNet.Pt K b → Z} (hx : x ∈ goodSet T) :
    CVNet.BM (fun s : Dice b => |Chat A h k q x s - pairForm K (cross A x k q) (cross A x q k)|) ∧
      ∫ s, |Chat A h k q x s - pairForm K (cross A x k q) (cross A x q k)| ∂diceLaw b ≤ B := by
  obtain ⟨h1, h2⟩ := tau_bounds T S hK hb hx
  have hτ0 : 0 ≤ tau A h x := mul_nonneg lam_pos.le (Real.sqrt_nonneg _)
  set φ := cross A x k q with hφ
  set χ := cross A x q k with hχ
  set τ := tau A h x with hτ
  set F : ℝ → Finset (Fin b) → Finset (Fin b) → ℝ := fun ω G H => |reading K h φ χ τ ω G H - pairForm K φ χ| with hF
  have hp : ∀ ω, (ω = 1 ∨ ω = -1) → ∀ G j, 0 ≤ prob h (wgt τ ω (resp φ G)) j ∧ prob h (wgt τ ω (resp φ G)) j ≤ 1 :=
    fun ω hω G j => ⟨prob_nonneg (wgt_nonneg hω) j, prob_le_one (wgt_nonneg hω) j⟩
  have e := integral_dice (p₀ := fun _ : Fin b => (h : ℝ) / b) (fun _ => S.ratio_nonneg) (fun _ => S.ratio_le_one) hp F
  exact ⟨bm_dice (fun _ : Fin b => (h : ℝ) / b) (fun ω G => prob h (wgt τ ω (resp φ G))) F,
    e.le.trans (hcore φ χ (T.tame S.pos hx.1 hkq) (T.tame S.pos hx.1 hkq.symm) τ h1 h2)⟩

/-- **`Ĉ` is close to the contribution of its pair**, in mean over all data and the random numbers. `M` bounds the error for
every outcome; it is multiplied by the probability of the bad data. Nothing is assumed about the other pairs. -/
theorem pair_meanClose [IsProbabilityMeasure P] (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h)) (S : Scale A₁ b h ℓ)
    (hK : 2 ≤ K) (hb : 2 ≤ b) (hC : 0 ≤ Cω)
    {B M : ℝ} (hB : 0 ≤ B) (hcore : CoreAt K b h A₀ ℓ (lam * √(c₀ / (2 * K))) (lam * √(2 * A₀ ^ 2)) B)
    {k q : Fin K} (hkq : k ≠ q) (hM : ∀ s : (CVNet.Pt K b → Z) × Dice b, |Chat A h k q s.1 s.2 - pairTarget A P k q| ≤ M) :
    MeanClose (CVNet.sampleLaw K b P) (diceLaw b) (fun s => Chat A h k q s.1 s.2) (pairTarget A P k q)
      (B + ((K : ℝ) * ((K : ℝ) - 1) / 2 * ((cQ K A₀ Cω + 1) / 2 * (ℓ ^ 2 / √((K : ℝ) * b)))
            + 20 * ((K : ℝ) - 1) * ℓ ^ 2 / b) + M * (CVNet.sampleLaw K b P).real (goodSet T)ᶜ) := by
  have T1 := T.toTables (by have := S.h_pos'; omega)
  have hA := T1.A₀_nonneg hK hb
  have hℓ := S.ℓ_pos.le
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have hbr := S.b_pos
  set μ := CVNet.sampleLaw K b P with hμ
  set κ : ℝ := (K : ℝ) * ((K : ℝ) - 1) / 2 with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; nlinarith
  set Q : (CVNet.Pt K b → Z) → ℝ := fun x => CVNet.Qform (CVNet.center ((keep A k q).delTable x)) with hQ
  set pf : (CVNet.Pt K b → Z) → ℝ := fun x => pairForm K (cross A x k q) (cross A x q k) with hpf
  set c' : ℝ := 20 * ((K : ℝ) - 1) * ℓ ^ 2 / b with hc'
  have hc0 : 0 ≤ c' := by
    have : 0 ≤ (K : ℝ) - 1 := by linarith
    positivity
  have htar : pairTarget A P k q = κ * (keep A k q).Cn P := pairTarget_eq hK (by omega) A P hA T1.bdd hkq
  set g : (CVNet.Pt K b → Z) → ℝ := fun x => κ * |Q x - (keep A k q).Cn P| + c' with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => by positivity
  have hclose : ∀ x ∈ T.good, |pf x - pairTarget A P k q| ≤ g x := by
    intro x hx
    have h1 := pairForm_sub_le (K := K) (by omega) hb hℓ (T.tame S.pos hx hkq) (T.tame S.pos hx hkq.symm)
    have h2 : κ * Q x = ((K : ℝ) - 1) / b * (((b : ℝ) / ((b : ℝ) - 1)) ^ 2 * twoSided (cross A x k q) (cross A x q k)) := by
      show κ * CVNet.Qform (CVNet.center ((keep A k q).delTable x)) = _
      rw [Qform_keep hb hkq x, hκ]
      field_simp
    rw [← h2] at h1
    have h3 : |pf x - pairTarget A P k q| ≤ |pf x - κ * Q x| + κ * |Q x - (keep A k q).Cn P| := by
      rw [htar, ← abs_of_nonneg hκ0, ← abs_mul, abs_of_nonneg hκ0]
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      congr 1; ring
    show _ ≤ κ * |Q x - (keep A k q).Cn P| + c'
    linarith
  have mE : MeasurableSet (goodSet T)ᶜ := (measurable_goodSet T).compl
  set F : (CVNet.Pt K b → Z) × Dice b → ℝ := fun s => |Chat A h k q s.1 s.2 - pairTarget A P k q| with hF
  have bF : CVNet.BM F := ⟨((measurable_Chat A h k q).sub_const _).abs, M, fun s => by rw [hF, abs_abs]; exact hM s⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (CVNet.sampleLaw K b P)
    exact (abs_nonneg _).trans (hM (x, fun _ => 0, true, fun _ => 0))
  set I : (CVNet.Pt K b → Z) → ℝ := (goodSet T)ᶜ.indicator fun _ => (1 : ℝ) with hI
  have bI0 : CVNet.BM I := by
    refine ⟨measurable_const.indicator mE, 1, fun x => ?_⟩
    rw [hI]
    by_cases h : x ∈ (goodSet T)ᶜ
    · rw [Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem h]; simp
  have bI : CVNet.BM fun x => M * I x := bI0.const_mul M
  have T' := keepTables T1 hA k q
  have bW : CVNet.BM fun x => κ * |Q x - (keep A k q).Cn P| :=
    ((((keep A k q).bm_Qcenter T'.bdd).sub (CVNet.BM.const _)).abs).const_mul κ
  have bg : CVNet.BM g := bW.add (CVNet.BM.const c')
  refine ⟨bF, ?_⟩
  rw [integral_prod _ bF.integrable]
  have inner : ∀ x, ∫ s, F (x, s) ∂diceLaw b ≤ B + g x + M * I x := by
    intro x
    have b3 : CVNet.BM fun s => F (x, s) := ⟨bF.1.comp measurable_prodMk_left, bF.2.choose, fun s => bF.2.choose_spec (x, s)⟩
    by_cases h1 : x ∈ goodSet T
    · obtain ⟨b1, b2⟩ := mean_dice_le T S hK hb hcore hkq h1
      have h2 : I x = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h1) _
      have h3 : ∀ s, F (x, s) ≤ |Chat A h k q x s - pf x| + |pf x - pairTarget A P k q| := fun s => by
        show |Chat A h k q x s - pairTarget A P k q| ≤ _
        refine le_trans (le_of_eq ?_) (abs_add_le _ _)
        congr 1; ring
      refine (integral_mono b3.integrable (b1.add (CVNet.BM.const _)).integrable h3).trans ?_
      rw [integral_add b1.integrable (CVNet.BM.const _).integrable, h2, mul_zero, add_zero]
      simp only [integral_const, probReal_univ, one_smul]
      exact add_le_add b2 (hclose x h1.1)
    · have h2 : I x = 1 := Set.indicator_of_mem h1 _
      refine (integral_mono b3.integrable (CVNet.BM.const M).integrable fun s => hM (x, s)).trans ?_
      rw [h2]
      simp only [integral_const, probReal_univ, one_smul, mul_one]
      linarith [hg0 x]
  refine (integral_mono bF.integrable.integral_prod_left (((CVNet.BM.const B).add bg).add bI).integrable inner).trans ?_
  rw [integral_add ((CVNet.BM.const B).add bg).integrable bI.integrable,
    integral_add (CVNet.BM.const B).integrable bg.integrable,
    integral_add bW.integrable (CVNet.BM.const c').integrable, integral_const_mul, integral_const_mul]
  have eI : ∫ x, I x ∂μ = μ.real (goodSet T)ᶜ := integral_indicator_one mE
  rw [eI]
  simp only [integral_const, probReal_univ, one_smul]
  exact add_le_add (add_le_add le_rfl
    (add_le_add (mul_le_mul_of_nonneg_left (integral_abs_Qkeep_sub_Cn T1 hK hb hC k q) hκ0) le_rfl)) le_rfl

/-- The event has probability close to one. -/
theorem prob_goodSet_compl [IsProbabilityMeasure P] (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h)) (S : Scale A₁ b h ℓ)
    (hK : 2 ≤ K) (hb : 2 ≤ b) (hC : 0 ≤ Cω) (hc : 0 < c₀) :
    (CVNet.sampleLaw K b P).real (goodSet T)ᶜ
      ≤ Cω / ((K : ℝ) * b) ^ 8 + 4 * (K : ℝ) ^ 2 * cD K A₀ Cω / c₀ ^ 2 * (ℓ ^ 4 / ((K : ℝ) * b)) := by
  have T1 := T.toTables (by have := S.h_pos'; omega)
  have hsub : (goodSet T)ᶜ ⊆ T.goodᶜ ∪ {x | A.Dhat x < c₀ / (2 * K)} := by
    intro x hx
    by_cases h1 : x ∈ T.good
    · exact Or.inr (not_le.mp fun h2 => hx ⟨h1, h2⟩)
    · exact Or.inl h1
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add T.prob (prob_small_Dhat T1 hK hb hC hc)))

end Pair

end EchoFit
