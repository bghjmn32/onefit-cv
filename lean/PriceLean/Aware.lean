import PriceLean.Blind
import PriceLean.AttainLow
/-! # Learners that see the split: the constant is exactly `K-1` -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

section Bound
variable {𝒲 Z : Type*} [MeasurableSpace 𝒲] [MeasurableSpace Z] {K b : ℕ} {ω : Measure 𝒲}
  [IsProbabilityMeasure ω] {P : Measure Z} [IsProbabilityMeasure P] {g : Learner 𝒲 Z K b}

lemma Held.same_fold (h : Held ω P g) {p q : Pt K b} (hpq : p ≠ q) (hf : p.1 = q.1) :
    ∫ u, gResid g P u.1 p u.2 * gResid g P u.1 q u.2 ∂ω.prod (sampleLaw K b P) = 0 := by
  rw [h.fubini, ← integral_zero 𝒲 ℝ (μ := ω)]
  refine integral_congr_ae ?_
  filter_upwards [h.cent] with w hw
  exact hw.same_fold hpq hf

lemma Held.fold_sq (h : Held ω P g) (k : Fin K) :
    ∫ u, (∑ i, gResid g P u.1 (k, i) u.2) ^ 2 ∂ω.prod (sampleLaw K b P)
      = ∑ i, ∫ u, gResid g P u.1 (k, i) u.2 ^ 2 ∂ω.prod (sampleLaw K b P) := by
  have e : ∀ u : 𝒲 × (Pt K b → Z), (∑ i, gResid g P u.1 (k, i) u.2) ^ 2
      = ∑ i, ∑ j, gResid g P u.1 (k, i) u.2 * gResid g P u.1 (k, j) u.2 := fun u => by
    rw [pow_two, Finset.sum_mul_sum]
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h.integrable_mul (k, i) (k, j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h.integrable_mul (k, i) (k, j), Finset.sum_eq_single i]
  · exact integral_congr_ae (ae_of_all _ fun u => (pow_two _).symm)
  · intro j _ hj
    exact h.same_fold (fun hh => hj (congrArg Prod.snd hh).symm) rfl
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma Held.total_sq (hK : 1 ≤ K) (hb : 1 ≤ b) (h : Held ω P g) :
    ∫ u, (∑ k : Fin K, ∑ i, gResid g P u.1 (k, i) u.2) ^ 2 ∂ω.prod (sampleLaw K b P)
      = ((K : ℝ) * b) * (gD ω P g + gC ω P g) := by
  rw [← h.sum_all hK hb]
  have e : ∀ u : 𝒲 × (Pt K b → Z), (∑ k : Fin K, ∑ i, gResid g P u.1 (k, i) u.2) ^ 2
      = ∑ p : Pt K b, ∑ q : Pt K b, gResid g P u.1 p u.2 * gResid g P u.1 q u.2 := fun u => by
    rw [← Fintype.sum_prod_type (f := fun p : Pt K b => gResid g P u.1 p u.2), pow_two, Finset.sum_mul_sum]
  simp only [e]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => h.integrable_mul p q]
  exact Finset.sum_congr rfl fun p _ => integral_finsetSum _ fun q _ => h.integrable_mul p q

lemma Held.sum_fold_sq (hK : 1 ≤ K) (hb : 1 ≤ b) (h : Held ω P g) :
    ∑ k : Fin K, ∫ u, (∑ i, gResid g P u.1 (k, i) u.2) ^ 2 ∂ω.prod (sampleLaw K b P)
      = ((K : ℝ) * b) * gD ω P g := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  simp only [h.fold_sq]
  rw [← Fintype.sum_prod_type (f := fun p : Pt K b =>
    ∫ u, gResid g P u.1 p u.2 ^ 2 ∂ω.prod (sampleLaw K b P))]
  unfold gD
  field_simp

theorem aware_bounds (hK : 1 ≤ K) (hb : 1 ≤ b) (h : Held ω P g) :
    -gD ω P g ≤ gC ω P g ∧ gC ω P g ≤ ((K : ℝ) - 1) * gD ω P g := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := by positivity
  have t := h.total_sq hK hb
  have f2 : ∀ k : Fin K, MemLp (fun u : 𝒲 × (Pt K b → Z) => ∑ i, gResid g P u.1 (k, i) u.2) 2
      (ω.prod (sampleLaw K b P)) := fun k => memLp_finsetSum _ fun i _ => (h.resid (k, i)).2
  constructor
  · have h0 : 0 ≤ ((K : ℝ) * b) * (gD ω P g + gC ω P g) := t ▸ integral_nonneg fun u => sq_nonneg _
    have := nonneg_of_mul_nonneg_right h0 hn
    linarith
  · have h1 : ((K : ℝ) * b) * (gD ω P g + gC ω P g) ≤ K * (((K : ℝ) * b) * gD ω P g) := by
      rw [← t, ← h.sum_fold_sq hK hb, ← integral_finsetSum _ fun k _ => (f2 k).integrable_sq,
        ← integral_const_mul]
      refine integral_mono (memLp_finsetSum _ fun k _ => f2 k).integrable_sq
        ((integrable_finsetSum _ fun k _ => (f2 k).integrable_sq).const_mul _) fun u => ?_
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K)))
        (f := fun k => ∑ i, gResid g P u.1 (k, i) u.2)
      simpa using this
    have h2 : ((K : ℝ) * b) * (gD ω P g + gC ω P g) ≤ ((K : ℝ) * b) * (K * gD ω P g) := by linarith
    have := le_of_mul_le_mul_left h2 hn
    linarith

end Bound

section Attain
variable {Z : Type*} {K b : ℕ}

/-- The extremal learner that sees the split: `ψ(z)·∏_{l≠k}(sum of ψ over fold l)`, rescaled into
`[0,1]`. -/
noncomputable def foldRule (K b : ℕ) (ψ : Z → ℝ) : Learner Unit Z K b := fun _ k x z =>
  1 / 2 + ψ z * (∏ l ∈ Finset.univ.erase k, ∑ j, ψ (x (l, j))) / (2 * (b : ℝ) ^ (K - 1))

lemma foldRule_mem {ψ : Z → ℝ} (hb : 1 ≤ b) (h : ∀ z, |ψ z| ≤ 1) (w : Unit) (k : Fin K) (x : Pt K b → Z)
    (z : Z) : foldRule K b ψ w k x z ∈ Icc (0 : ℝ) 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : ∀ l : Fin K, |∑ j, ψ (x (l, j))| ≤ b := fun l => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |ψ (x (l, j))| ≤ ∑ _j : Fin b, (1 : ℝ) := Finset.sum_le_sum fun j _ => h _
      _ = b := by simp
  have h2 : |∏ l ∈ Finset.univ.erase k, ∑ j, ψ (x (l, j))| ≤ (b : ℝ) ^ (K - 1) := by
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) fun l _ => h1 l).trans_eq ?_
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  have h3 : |ψ z * (∏ l ∈ Finset.univ.erase k, ∑ j, ψ (x (l, j))) / (2 * (b : ℝ) ^ (K - 1))| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (b : ℝ) ^ (K - 1)), div_le_iff₀ (by positivity),
      abs_mul]
    calc |ψ z| * |∏ l ∈ Finset.univ.erase k, ∑ j, ψ (x (l, j))| ≤ 1 * (b : ℝ) ^ (K - 1) :=
          mul_le_mul (h z) h2 (abs_nonneg _) zero_le_one
      _ = 1 / 2 * (2 * (b : ℝ) ^ (K - 1)) := by ring
  have := abs_le.1 h3
  unfold foldRule
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

variable [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]

lemma foldRule_held {ψ : Z → ℝ} (hb : 1 ≤ b) (mψ : Measurable ψ) (h : ∀ z, |ψ z| ≤ 1) :
    Held (Measure.dirac ()) P (foldRule K b ψ) := by
  have m : ∀ p : Pt K b, Measurable fun u : Unit × (Pt K b → Z) => gTable (foldRule K b ψ) u.1 u.2 p := fun p => by
    unfold gTable foldRule; fun_prop
  refine ⟨fun w k x x' hx => ?_, m, fun p => ?_⟩
  · funext z
    unfold foldRule
    rw [Finset.prod_congr rfl fun l hl => Finset.sum_congr rfl fun j _ => by
      rw [hx (l, j) (Finset.mem_erase.1 hl).1]]
  · refine MemLp.of_bound (m p).aestronglyMeasurable 1 (ae_of_all _ fun u => ?_)
    have := foldRule_mem hb h u.1 p.1 u.2 (u.2 p)
    show |foldRule K b ψ u.1 p.1 u.2 (u.2 p)| ≤ 1
    rw [abs_of_nonneg this.1]; exact this.2

lemma foldRule_resid {ψ : Z → ℝ} (i0 : Integrable ψ P) (h0 : ∫ z, ψ z ∂P = 0) (w : Unit) (x : Pt K b → Z)
    (p : Pt K b) : gResid (foldRule K b ψ) P w p x
      = ψ (x p) * (∏ l ∈ Finset.univ.erase p.1, ∑ j, ψ (x (l, j))) / (2 * (b : ℝ) ^ (K - 1)) := by
  have e0 : ∀ c d : ℝ, ∫ z, ψ z * c / d ∂P = 0 := fun c d => by
    rw [integral_div, integral_mul_const, h0]; simp
  have e1 : gRisk (foldRule K b ψ) P w x p.1 = 1 / 2 := by
    unfold gRisk foldRule
    rw [integral_add (integrable_const _) ((i0.mul_const _).div_const _), e0]
    simp
  unfold gResid
  rw [e1]
  unfold gTable foldRule
  ring

lemma foldRule_fold_sum {ψ : Z → ℝ} (i0 : Integrable ψ P) (h0 : ∫ z, ψ z ∂P = 0) (w : Unit) (x : Pt K b → Z)
    (k : Fin K) : ∑ i, gResid (foldRule K b ψ) P w (k, i) x
      = (∏ l, ∑ j, ψ (x (l, j))) / (2 * (b : ℝ) ^ (K - 1)) := by
  simp only [foldRule_resid i0 h0]
  rw [← Finset.sum_div, ← Finset.sum_mul, Finset.mul_prod_erase Finset.univ (fun l => ∑ j, ψ (x (l, j)))
    (Finset.mem_univ k)]

theorem aware_attained (hK : 1 ≤ K) (hb : 1 ≤ b) {A : Set Z} (hA : MeasurableSet A) (h0 : 0 < P.real A)
    (h1 : P.real A < 1) :
    ∃ g : Learner Unit Z K b, Held (Measure.dirac ()) P g ∧ (∀ w k x z, g w k x z ∈ Icc (0 : ℝ) 1) ∧
      0 < gD (Measure.dirac ()) P g ∧
      gC (Measure.dirac ()) P g = ((K : ℝ) - 1) * gD (Measure.dirac ()) P g := by
  set ψ := cInd A (P.real A) with hψ
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := by positivity
  have mψ : Measurable ψ := measurable_cInd hA _
  have bψ : ∀ z, |ψ z| ≤ 1 := abs_cInd_le h0.le h1.le
  have iψ : Integrable ψ P := Integrable.of_bound mψ.aestronglyMeasurable 1 (ae_of_all _ bψ)
  have ψ0 : ∫ z, ψ z ∂P = 0 := integral_cInd hA
  have h : Held (Measure.dirac ()) P (foldRule K b ψ) := foldRule_held hb mψ bψ
  have t := h.total_sq hK hb
  have s := h.sum_fold_sq hK hb
  simp only [foldRule_fold_sum iψ ψ0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at t s
  set W : Unit × (Pt K b → Z) → ℝ := fun u => (∏ l : Fin K, ∑ j, ψ (u.2 (l, j))) / (2 * (b : ℝ) ^ (K - 1)) with hW
  have t' : (K : ℝ) ^ 2 * ∫ u, W u ^ 2 ∂(Measure.dirac ()).prod (sampleLaw K b P)
      = ((K : ℝ) * b) * (gD (Measure.dirac ()) P (foldRule K b ψ) + gC (Measure.dirac ()) P (foldRule K b ψ)) := by
    rw [← t, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u => by simp only [hW]; ring)
  have s' : (K : ℝ) * ∫ u, W u ^ 2 ∂(Measure.dirac ()).prod (sampleLaw K b P)
      = ((K : ℝ) * b) * gD (Measure.dirac ()) P (foldRule K b ψ) := s
  have k0 : Fin K := ⟨0, by omega⟩
  have Wm : MemLp W 2 ((Measure.dirac ()).prod (sampleLaw K b P)) := by
    have := memLp_finsetSum Finset.univ fun i _ => (h.resid (k0, i)).2
    refine this.congr_norm ?_ (ae_of_all _ fun u => ?_)
    · have : Measurable W := by simp only [hW]; fun_prop
      exact this.aestronglyMeasurable
    · show ‖∑ i, gResid (foldRule K b ψ) P u.1 (k0, i) u.2‖ = ‖W u‖
      rw [foldRule_fold_sum iψ ψ0]
  have Wpos : 0 < ∫ u, W u ^ 2 ∂(Measure.dirac ()).prod (sampleLaw K b P) := by
    rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) Wm.integrable_sq]
    have hE : 0 < ((Measure.dirac ()).prod (sampleLaw K b P)) ((univ : Set Unit) ×ˢ (univ.pi fun _ : Pt K b => A)) := by
      rw [Measure.prod_prod]
      show 0 < _ * Measure.pi (fun _ => P) (univ.pi fun _ : Pt K b => A)
      rw [Measure.pi_pi, measure_univ, one_mul]
      exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => fun hh => h0.ne' (by simp [measureReal_def, hh]))
    refine hE.trans_le (measure_mono fun u hu => ?_)
    have hu' : ∀ q : Pt K b, u.2 q ∈ A := fun q => hu.2 q (mem_univ _)
    have e : ∀ q : Pt K b, ψ (u.2 q) = 1 - P.real A := fun q => cInd_mem (hu' q)
    have : W u = (∏ _l : Fin K, ∑ _j : Fin b, (1 - P.real A)) / (2 * (b : ℝ) ^ (K - 1)) := by
      simp only [hW, e]
    rw [Function.mem_support, this]
    have h2 : 0 < 1 - P.real A := by linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.prod_const]
    positivity
  refine ⟨foldRule K b ψ, h, foldRule_mem hb bψ, ?_, ?_⟩
  · have : 0 < ((K : ℝ) * b) * gD (Measure.dirac ()) P (foldRule K b ψ) := by rw [← s']; positivity
    exact (mul_pos_iff_of_pos_left hn).1 this
  · have e : ((K : ℝ) * b) * (gD (Measure.dirac ()) P (foldRule K b ψ) + gC (Measure.dirac ()) P (foldRule K b ψ))
        = ((K : ℝ) * b) * (K * gD (Measure.dirac ()) P (foldRule K b ψ)) := by
      rw [← t']; linear_combination (K : ℝ) * s'
    have := mul_left_cancel₀ hn.ne' e
    linarith

end Attain

end PriceOfTable
