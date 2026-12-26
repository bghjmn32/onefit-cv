import CVNet.Bagging.CenteringBias
import CVNet.Estimable.RandomTraining
/-! # Randomised learners: the bias depends on the averaged table only

`φ s` is the `K`-fold procedure under the seed `s`. In a run the models of fold `k`, the deletion models included, use the seed `s k`; the seeds of
different folds are independent of each other and of the data, and their law `ν k` may depend on the fold. Since the two factors of a product
`d_{pq} d_{qp}` belong to different folds, averaging over the seeds replaces the table by its average. So the bias of `V̂`, averaged over the seeds, is at
most `h_b` times the energy of the *averaged* table (`abs_seeded_bias_le`): the noise of the seeds does not enter. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u w

variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {𝒮 : Type w} [MeasurableSpace 𝒮]

/-- Functions of the seeds of two different folds are independent. -/
theorem integral_two_folds (ν : Fin K → Measure 𝒮) [∀ k, IsProbabilityMeasure (ν k)] {k l : Fin K} (hkl : k ≠ l) (f g : 𝒮 → ℝ) :
    ∫ s, f (s k) * g (s l) ∂Measure.pi ν = (∫ s, f s ∂ν k) * ∫ s, g s ∂ν l := by
  let F : Fin K → 𝒮 → ℝ := fun v s => if v = k then f s else if v = l then g s else 1
  have h1 : ∀ s : Fin K → 𝒮, f (s k) * g (s l) = ∏ v, F v (s v) := fun s => by
    rw [Finset.prod_eq_mul k l hkl (fun v _ hv => by simp [F, hv.1, hv.2]) (fun h => absurd (mem_univ _) h)
      (fun h => absurd (mem_univ _) h)]
    simp [F, hkl.symm]
  simp only [h1]
  rw [integral_fintype_prod_eq_prod, Finset.prod_eq_mul k l hkl (fun v _ hv => by simp [F, hv.1, hv.2])
    (fun h => absurd (mem_univ _) h) (fun h => absurd (mem_univ _) h)]
  simp [F, hkl.symm]

/-- If row `p` of a table uses the seed of the fold of `p` only, the seed average of `Q` is `Q` of the averaged table. -/
theorem integral_Qform_seeds (ν : Fin K → Measure 𝒮) [∀ k, IsProbabilityMeasure (ν k)] {T : 𝒮 → Pt K b → Pt K b → ℝ}
    (hT : ∀ p q, BM fun s => T s p q) :
    ∫ s : Fin K → 𝒮, Qform (fun p q => T (s p.1) p q) ∂Measure.pi ν = Qform fun p q => ∫ s, T s p q ∂ν p.1 := by
  have hbm : ∀ p q : Pt K b, BM fun s : Fin K → 𝒮 => if p.1 = q.1 then 0 else T (s p.1) p q * T (s q.1) q p := fun p q =>
    BM.ite _ (fun _ => ((hT p q).comp (φ := fun s : Fin K → 𝒮 => s p.1) (measurable_pi_apply _)).mul
      ((hT q p).comp (φ := fun s : Fin K → 𝒮 => s q.1) (measurable_pi_apply _))) fun _ => BM.const 0
  unfold Qform
  rw [integral_div, integral_finsetSum _ fun p _ => (BM.sum _ fun q _ => hbm p q).integrable]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => (hbm p q).integrable]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hpq : p.1 = q.1
  · simp [hpq]
  · simp only [ite_eq_right hpq]
    exact integral_two_folds ν hpq (fun s => T s p q) fun s => T s q p

/-- A randomised `K`-fold procedure: `φ s` is the procedure under the seed `s`; the loss is jointly measurable in seed, sample and test point, and at most `M`. -/
structure SeededArray (φ : 𝒮 → CVArray Z K b) (M : ℝ) : Prop where
  meas : ∀ k B, Measurable fun q : 𝒮 × ((Pt K b → Z) × Z) => (φ q.1).φ q.2.1 k B q.2.2
  bdd : ∀ s x k B ζ, |(φ s).φ x k B ζ| ≤ M

namespace SeededArray
variable {φ : 𝒮 → CVArray Z K b} {M : ℝ} (h : SeededArray φ M)
include h

/-- The procedure whose loss is the seed average of the loss. -/
noncomputable def meanArray (ν : Fin K → Measure 𝒮) [∀ k, IsProbabilityMeasure (ν k)] : CVArray Z K b where
  φ x k B ζ := ∫ s, (φ s).φ x k B ζ ∂ν k
  reads k B B' x x' hB hx := by
    funext ζ
    simp only [(φ _).reads k B B' x x' hB hx]
  meas k B := ((h.meas k B).stronglyMeasurable.integral_prod_left' (μ := ν k)).measurable

theorem bm_phi (k : Fin K) (B : Finset (Pt K b)) : BM fun q : 𝒮 × ((Pt K b → Z) × Z) => (φ q.1).φ q.2.1 k B q.2.2 :=
  ⟨h.meas k B, M, fun _ => h.bdd _ _ _ _ _⟩

theorem bm_seed (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (ζ : Z) : BM fun s => (φ s).φ x k B ζ :=
  (h.bm_phi k B).comp (φ := fun s : 𝒮 => (s, (x, ζ))) (measurable_id.prodMk measurable_const)

theorem bm_seed_risk (P : Measure Z) [IsProbabilityMeasure P] (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) :
    BM fun s => (φ s).risk P x k B :=
  BM.integral_right (F := fun r : 𝒮 × Z => (φ r.1).φ x k B r.2)
    ((h.bm_phi k B).comp (φ := fun r : 𝒮 × Z => (r.1, (x, r.2))) (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))) P

theorem withSeeds_bdd (s : Fin K → 𝒮) : ∀ x k B ζ, |(withSeeds φ s).φ x k B ζ| ≤ M := fun _ _ _ _ => h.bdd _ _ _ _ _

section Mean
variable (ν : Fin K → Measure 𝒮) [∀ k, IsProbabilityMeasure (ν k)]

theorem meanArray_bdd : ∀ x k B ζ, |(h.meanArray ν).φ x k B ζ| ≤ M := fun x k B ζ => by
  have := norm_integral_le_of_norm_le_const (μ := ν k) (f := fun s => (φ s).φ x k B ζ) (C := M)
    (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact h.bdd s x k B ζ)
  simpa [meanArray] using this

theorem integral_risk (P : Measure Z) [IsProbabilityMeasure P] (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) :
    ∫ s, (φ s).risk P x k B ∂ν k = (h.meanArray ν).risk P x k B := by
  have h1 : BM fun r : 𝒮 × Z => (φ r.1).φ x k B r.2 :=
    (h.bm_phi k B).comp (φ := fun r : 𝒮 × Z => (r.1, (x, r.2))) (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  unfold CVArray.risk
  exact integral_integral_swap (f := fun s ζ => (φ s).φ x k B ζ) h1.integrable

/-- The seed average of the deletion table is the table of the averaged procedure. -/
theorem integral_delTable (x : Pt K b → Z) (p q : Pt K b) :
    ∫ s, (φ s).delTable x p q ∂ν p.1 = (h.meanArray ν).delTable x p q := by
  unfold CVArray.delTable CVArray.loss
  by_cases hpq : p.1 = q.1
  · simp [hpq]
  · simp only [ite_eq_right hpq]
    rw [integral_sub (h.bm_seed x p.1 ∅ _).integrable (h.bm_seed x p.1 {q} _).integrable]
    rfl

theorem bm_seed_delTable (x : Pt K b → Z) (p q : Pt K b) : BM fun s => (φ s).delTable x p q := by
  unfold CVArray.delTable CVArray.loss
  exact BM.ite _ (fun _ => (h.bm_seed x p.1 ∅ _).sub (h.bm_seed x p.1 {q} _)) fun _ => BM.const 0

theorem bm_seed_center (x : Pt K b → Z) (p q : Pt K b) : BM fun s => center ((φ s).delTable x) p q := by
  unfold center
  exact (h.bm_seed_delTable x p q).sub ((BM.sum _ fun u _ => h.bm_seed_delTable x (p.1, u) q).div_const _)

theorem integral_center (x : Pt K b → Z) (p q : Pt K b) :
    ∫ s, center ((φ s).delTable x) p q ∂ν p.1 = center ((h.meanArray ν).delTable x) p q := by
  unfold center
  rw [integral_sub (h.bm_seed_delTable x p q).integrable ((BM.sum _ fun u _ => h.bm_seed_delTable x (p.1, u) q).div_const _).integrable,
    integral_div, integral_finsetSum _ fun u _ => (h.bm_seed_delTable x (p.1, u) q).integrable, h.integral_delTable]
  congr 2
  exact Finset.sum_congr rfl fun u _ => h.integral_delTable ν x (p.1, u) q

theorem bm_seed_J (P : Measure Z) [IsProbabilityMeasure P] (x : Pt K b → Z) (p : Pt K b) (B : Finset (Pt K b)) :
    BM fun s => (φ s).J P x p B := (h.bm_seed x p.1 B _).sub (h.bm_seed_risk P x p.1 B)

theorem bm_seed_Delta (P : Measure Z) [IsProbabilityMeasure P] (x : Pt K b → Z) (p q : Pt K b) :
    BM fun s => (φ s).Delta P x p q :=
  BM.ite _ (fun _ => (h.bm_seed_J P x p ∅).sub (h.bm_seed_J P x p (insert q ∅))) fun _ => BM.const 0

theorem integral_J (P : Measure Z) [IsProbabilityMeasure P] (x : Pt K b → Z) (p : Pt K b) (B : Finset (Pt K b)) :
    ∫ s, (φ s).J P x p B ∂ν p.1 = (h.meanArray ν).J P x p B := by
  unfold CVArray.J CVArray.loss
  rw [integral_sub (h.bm_seed x p.1 B _).integrable (h.bm_seed_risk P x p.1 B).integrable, h.integral_risk ν P]
  rfl

theorem integral_Delta (P : Measure Z) [IsProbabilityMeasure P] (x : Pt K b → Z) (p q : Pt K b) :
    ∫ s, (φ s).Delta P x p q ∂ν p.1 = (h.meanArray ν).Delta P x p q := by
  by_cases hpq : p.1 = q.1
  · simp [CVArray.Delta, hpq]
  · simp only [CVArray.Delta_diff _ P x hpq, CVArray.dJ]
    rw [integral_sub (h.bm_seed_J P x p ∅).integrable (h.bm_seed_J P x p (insert q ∅)).integrable, h.integral_J, h.integral_J]

end Mean

/-! ## Joint measurability in seeds and data -/

theorem bm_loss (p : Pt K b) (B : Finset (Pt K b)) :
    BM fun q : (Fin K → 𝒮) × (Pt K b → Z) => (withSeeds φ q.1).loss q.2 p B :=
  (h.bm_phi p.1 B).comp (φ := fun q : (Fin K → 𝒮) × (Pt K b → Z) => (q.1 p.1, (q.2, q.2 p)))
    (((measurable_pi_apply p.1).comp measurable_fst).prodMk
      (measurable_snd.prodMk ((measurable_pi_apply p).comp measurable_snd)))

theorem bm_risk (P : Measure Z) [IsProbabilityMeasure P] (k : Fin K) (B : Finset (Pt K b)) :
    BM fun q : (Fin K → 𝒮) × (Pt K b → Z) => (withSeeds φ q.1).risk P q.2 k B :=
  BM.integral_right (F := fun r : ((Fin K → 𝒮) × (Pt K b → Z)) × Z => (φ (r.1.1 k)).φ r.1.2 k B r.2)
    ((h.bm_phi k B).comp (φ := fun r : ((Fin K → 𝒮) × (Pt K b → Z)) × Z => (r.1.1 k, (r.1.2, r.2)))
      (((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))) P

theorem bm_J (P : Measure Z) [IsProbabilityMeasure P] (p : Pt K b) (B : Finset (Pt K b)) :
    BM fun q : (Fin K → 𝒮) × (Pt K b → Z) => (withSeeds φ q.1).J P q.2 p B := (h.bm_loss p B).sub (h.bm_risk P p.1 B)

theorem bm_delTable (p r : Pt K b) : BM fun q : (Fin K → 𝒮) × (Pt K b → Z) => (withSeeds φ q.1).delTable q.2 p r :=
  BM.ite _ (fun _ => (h.bm_loss p ∅).sub (h.bm_loss p {r})) fun _ => BM.const 0

theorem bm_center (p r : Pt K b) : BM fun q : (Fin K → 𝒮) × (Pt K b → Z) => center ((withSeeds φ q.1).delTable q.2) p r :=
  (h.bm_delTable p r).sub ((BM.sum _ fun u _ => h.bm_delTable (p.1, u) r).div_const _)

theorem bm_Qcenter : BM fun q : (Fin K → 𝒮) × (Pt K b → Z) => Qform (center ((withSeeds φ q.1).delTable q.2)) :=
  (BM.sum _ fun p _ => BM.sum _ fun r _ => BM.ite _ (fun _ => (h.bm_center p r).mul (h.bm_center r p)) fun _ => BM.const 0).div_const _

theorem bm_QDelta (P : Measure Z) [IsProbabilityMeasure P] :
    BM fun q : (Fin K → 𝒮) × (Pt K b → Z) => Qform ((withSeeds φ q.1).Delta P q.2) := by
  have bd : ∀ p r : Pt K b, BM fun q : (Fin K → 𝒮) × (Pt K b → Z) => (withSeeds φ q.1).Delta P q.2 p r := fun p r =>
    BM.ite _ (fun _ => (h.bm_J P p ∅).sub (h.bm_J P p (insert r ∅))) fun _ => BM.const 0
  exact (BM.sum _ fun p _ => BM.sum _ fun r _ => BM.ite _ (fun _ => (bd p r).mul (bd r p)) fun _ => BM.const 0).div_const _

theorem bm_Dhat : BM fun q : (Fin K → 𝒮) × (Pt K b → Z) => (withSeeds φ q.1).Dhat q.2 :=
  (BM.sum _ fun k _ => (BM.sum _ fun i _ => ((h.bm_loss (k, i) ∅).sub
    ((BM.sum _ fun u _ => h.bm_loss (k, u) ∅).div_const _)).pow 2).div_const _).div_const _

theorem bm_Vhat : BM fun q : (Fin K → 𝒮) × (Pt K b → Z) => (withSeeds φ q.1).Vhat q.2 := h.bm_Dhat.add h.bm_Qcenter

theorem bm_error (P : Measure Z) [IsProbabilityMeasure P] :
    BM fun q : (Fin K → 𝒮) × (Pt K b → Z) => (withSeeds φ q.1).Rhat q.2 - (withSeeds φ q.1).Rbar P q.2 :=
  ((BM.sum _ fun p _ => h.bm_loss p ∅).div_const _).sub ((BM.sum _ fun k _ => h.bm_risk P k ∅).div_const _)

end SeededArray

/-- The law of seeds and data: the seeds of the folds are independent of each other and of the i.i.d. sample. -/
noncomputable def seedDataLaw (ν : Fin K → Measure 𝒮) (P : Measure Z) (b : ℕ) : Measure ((Fin K → 𝒮) × (Pt K b → Z)) :=
  (Measure.pi ν).prod (sampleLaw K b P)

instance (ν : Fin K → Measure 𝒮) [∀ k, IsProbabilityMeasure (ν k)] (P : Measure Z) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (seedDataLaw ν P b) := by unfold seedDataLaw; infer_instance

/-- `s² = E[(√n (R̂ - R̄))²]` of a randomised procedure, over data and seeds. `R̄` is the average true risk of the `K` models of the run, seeds included. -/
noncomputable def seededS2 (φ : 𝒮 → CVArray Z K b) (ν : Fin K → Measure 𝒮) (P : Measure Z) : ℝ :=
  ((K : ℝ) * b) * ∫ ω, ((withSeeds φ ω.1).Rhat ω.2 - (withSeeds φ ω.1).Rbar P ω.2) ^ 2 ∂seedDataLaw ν P b

/-- **Bias for randomised learners.** Over data and seeds, `|E V̂ - s²|` is at most `h_b` times the energy of the seed-averaged deletion table. -/
theorem abs_seeded_bias_le {φ : 𝒮 → CVArray Z K b} {M : ℝ} (h : SeededArray φ M) (ν : Fin K → Measure 𝒮) [∀ k, IsProbabilityMeasure (ν k)]
    (P : Measure Z) [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 2 ≤ b) :
    |∫ ω, (withSeeds φ ω.1).Vhat ω.2 ∂seedDataLaw ν P b - seededS2 φ ν P| ≤ looFactor b * (h.meanArray ν).tableEnergy P := by
  set A := h.meanArray ν with hA
  have hAM := h.meanArray_bdd ν
  have b1 := h.bm_Vhat
  have b2 := (h.bm_error P).pow 2
  have b3 := h.bm_Qcenter
  have b4 := h.bm_QDelta P
  have e1 : ∫ ω, (withSeeds φ ω.1).Vhat ω.2 ∂seedDataLaw ν P b
      = ∫ s, ∫ x, (withSeeds φ s).Vhat x ∂sampleLaw K b P ∂Measure.pi ν := by
    unfold seedDataLaw
    exact integral_prod _ b1.integrable
  have e2 : seededS2 φ ν P = ∫ s, (withSeeds φ s).s2 P ∂Measure.pi ν := by
    unfold seededS2 seedDataLaw CVArray.s2
    rw [integral_const_mul]
    congr 1
    exact integral_prod _ b2.integrable
  have bs2 : BM fun s : Fin K → 𝒮 => (withSeeds φ s).s2 P := (BM.integral_right b2 (sampleLaw K b P)).const_mul _
  rw [e1, e2, ← integral_sub (BM.integral_right b1 (sampleLaw K b P)).integrable bs2.integrable]
  have e3 : ∀ s : Fin K → 𝒮, ∫ x, (withSeeds φ s).Vhat x ∂sampleLaw K b P - (withSeeds φ s).s2 P
      = ∫ x, (Qform (center ((withSeeds φ s).delTable x)) - Qform ((withSeeds φ s).Delta P x)) ∂sampleLaw K b P := fun s =>
    (withSeeds φ s).integral_Vhat_sub_s2 P (h.withSeeds_bdd s) hK hb
  simp only [e3]
  rw [integral_integral_swap (f := fun (s : Fin K → 𝒮) (x : Pt K b → Z) => Qform (center ((withSeeds φ s).delTable x)) - Qform ((withSeeds φ s).Delta P x))
    (b3.sub b4).integrable]
  have e4 : ∀ x : Pt K b → Z, ∫ s, (Qform (center ((withSeeds φ s).delTable x)) - Qform ((withSeeds φ s).Delta P x)) ∂Measure.pi ν
      = Qform (center (A.delTable x)) - Qform (A.Delta P x) := fun x => by
    have b5 : BM fun s : Fin K → 𝒮 => Qform (center ((withSeeds φ s).delTable x)) :=
      b3.comp (φ := fun s : Fin K → 𝒮 => (s, x)) (measurable_id.prodMk measurable_const)
    have b6 : BM fun s : Fin K → 𝒮 => Qform ((withSeeds φ s).Delta P x) :=
      b4.comp (φ := fun s : Fin K → 𝒮 => (s, x)) (measurable_id.prodMk measurable_const)
    rw [integral_sub b5.integrable b6.integrable]
    congr 1
    · refine (integral_Qform_seeds ν (T := fun s p q => center ((φ s).delTable x) p q) fun p q => h.bm_seed_center x p q).trans ?_
      congr 1
      funext p q
      exact h.integral_center ν x p q
    · refine (integral_Qform_seeds ν (T := fun s p q => (φ s).Delta P x p q) fun p q => h.bm_seed_Delta P x p q).trans ?_
      congr 1
      funext p q
      exact h.integral_Delta ν P x p q
  simp only [e4]
  rw [← A.integral_Vhat_sub_s2 P hAM hK hb]
  exact A.abs_integral_Vhat_sub_s2_le P hAM hK hb

end CVNet
