import Reciprocity.Folds
import Reciprocity.Drop
/-! # Common parts of the two readings

A finite random choice that is independent of the sample is integrated out at the end. The within part of the variance is read without
bias from the folds. The cross part is at most `L` times the mean increment of the curve over its last `h` steps. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

section Mix
variable {α β 𝒱 σ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace 𝒱] [Fintype σ] {μ₁ : Measure α} {μ₂ : Measure β}
  {ρ : Measure 𝒱} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ρ]

/-- A statistic that depends on a finite independent choice. -/
theorem mix {N : 𝒱 → σ} (hN : ∀ s, MeasurableSet {v | N v = s}) {F : σ → α × β → ℝ}
    (hF : ∀ v, Integrable (F (N v)) (μ₁.prod μ₂)) :
    Integrable (fun ω : α × (β × 𝒱) => F (N ω.2.2) (ω.1, ω.2.1)) (μ₁.prod (μ₂.prod ρ)) ∧
    ∫ ω : α × (β × 𝒱), F (N ω.2.2) (ω.1, ω.2.1) ∂μ₁.prod (μ₂.prod ρ) = ∫ v, ∫ w, F (N v) w ∂μ₁.prod μ₂ ∂ρ ∧
    Integrable (fun v => ∫ w, F (N v) w ∂μ₁.prod μ₂) ρ := by
  classical
  obtain ⟨F', h1, h2⟩ : ∃ F' : σ → α × β → ℝ, (∀ s, Integrable (F' s) (μ₁.prod μ₂)) ∧ ∀ v, F' (N v) = F (N v) := by
    refine ⟨fun s => if ∃ v, N v = s then F s else 0, fun s => ?_, fun v => ite_eq_left ⟨v, rfl⟩⟩
    show Integrable (if ∃ v, N v = s then F s else 0) (μ₁.prod μ₂)
    by_cases h : ∃ v, N v = s
    · rw [ite_eq_left h]; obtain ⟨v, rfl⟩ := h; exact hF v
    · rw [ite_eq_right h]; exact integrable_zero _ _ _
  have e : (fun q : (α × β) × 𝒱 => F (N q.2) q.1)
      = fun q => ∑ s, F' s q.1 * ({v | N v = s} : Set 𝒱).indicator (fun _ => (1 : ℝ)) q.2 := by
    funext q
    rw [Finset.sum_eq_single (N q.2)]
    · rw [h2, Set.indicator_of_mem (show q.2 ∈ {v | N v = N q.2} from rfl), mul_one]
    · intro s _ hs
      rw [Set.indicator_of_notMem (show q.2 ∉ {v | N v = s} from fun h => hs h.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have i : Integrable (fun q : (α × β) × 𝒱 => F (N q.2) q.1) ((μ₁.prod μ₂).prod ρ) := by
    rw [e]
    exact integrable_finsetSum _ fun s _ => (h1 s).mul_prod ((integrable_const (1 : ℝ)).indicator (hN s))
  have a := (measurePreserving_prodAssoc μ₁ μ₂ ρ).symm MeasurableEquiv.prodAssoc
  refine ⟨a.integrable_comp_of_integrable i, ?_, i.integral_prod_right⟩
  rw [← integral_prod_symm _ i]
  exact Ladder.mp_integral a i.aestronglyMeasurable

/-- The independent choice is forgotten. -/
lemma mp_forget : MeasurePreserving (fun ω : α × (β × 𝒱) => (ω.1, ω.2.1)) (μ₁.prod (μ₂.prod ρ)) (μ₁.prod μ₂) :=
  (MeasurePreserving.id μ₁).prod measurePreserving_fst

end Mix

section Fold
variable {K b : ℕ}

/-- The rows of fold `k`. -/
def foldRows (b : ℕ) (k : Fin K) : Finset (Fin K × Fin b) := (univ : Finset (Fin b)).map ⟨fun i => (k, i), fun _ _ h => (Prod.ext_iff.1 h).2⟩

lemma card_foldRows (k : Fin K) : (foldRows b k).card = b := by unfold foldRows; rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma foldRows_out {k : Fin K} {p : Fin K × Fin b} (hp : p ∈ foldRows b k) : p ∉ outFold K b k := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hp
  exact fun h => mem_outFold.1 h rfl

lemma svar_foldRows (k : Fin K) (d : Fin K × Fin b → ℝ) :
    svar (foldRows b k) d = (∑ i, (d (k, i) - (∑ j, d (k, j)) / b) ^ 2) / (b - 1) := by
  unfold svar
  rw [card_foldRows]
  unfold foldRows
  rw [Finset.sum_map, Finset.sum_map]
  rfl

variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z}
  {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]

/-- The average within-fold sample variance is unbiased for the within part. -/
theorem dhat_mean (h : SqAt T P ν ((K - 1) * b)) (hK : 1 ≤ K) (hb : 2 ≤ b) :
    Integrable (fun w : (Fin K × Fin b → Z) × 𝒰 =>
      (∑ k, svar (foldRows b k) fun p => T w.2 ((outFold K b k).val.map w.1) (w.1 p)) / K) ((Measure.pi fun _ => P).prod ν) ∧
    ∫ w : (Fin K × Fin b → Z) × 𝒰, (∑ k, svar (foldRows b k) fun p => T w.2 ((outFold K b k).val.map w.1) (w.1 p)) / K
      ∂(Measure.pi fun _ => P).prod ν = ov T P ν ((K - 1) * b) ((K - 1) * b) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have r := fun k : Fin K => one_reading (B := foldRows b k) h (card_outFold k) (by rw [card_foldRows]; exact hb)
    fun p hp => foldRows_out hp
  refine ⟨(integrable_finsetSum _ fun k _ => (r k).1).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun k _ => (r k).1, Finset.sum_congr rfl fun k _ => (r k).2, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin]
  field_simp

/-- The variance of cross-validation is covered by the within part and the chord of the curve over its last `h` steps. -/
theorem gap_le (h : SqAt T P ν ((K - 1) * b)) (hK : 2 ≤ K) (hb : 1 ≤ b) {t : ℕ} (ht : 1 ≤ t) (htb : t ≤ b) :
    ((K - 1) * b : ℕ) * recip T P ν ((K - 1) * b) ((K - 2) * b)
      ≤ ((K - 1) * b : ℕ) / t * (ov T P ν ((K - 1) * b) ((K - 1) * b) - ov T P ν ((K - 1) * b) ((K - 1) * b - t)) := by
  have hm : (K - 2) * b + b = (K - 1) * b := PriceOfTable.m0_add hK b
  have h1 := (le_abs_self _).trans (abs_recip_le h (c := (K - 2) * b) (by omega))
  have h2 := ov_chord h (m := (K - 2) * b) (a := (K - 1) * b - t) (k := t) (by omega) (by omega)
  rw [show (K - 1) * b - t + t = (K - 1) * b by omega] at h2
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hL0 : (0 : ℝ) ≤ ((K - 1) * b : ℕ) := Nat.cast_nonneg _
  calc (((K - 1) * b : ℕ) : ℝ) * recip T P ν ((K - 1) * b) ((K - 2) * b)
      ≤ ((K - 1) * b : ℕ) * (ov T P ν ((K - 1) * b) ((K - 2) * b + 1) - ov T P ν ((K - 1) * b) ((K - 2) * b)) :=
        mul_le_mul_of_nonneg_left h1 hL0
    _ = ((K - 1) * b : ℕ) / t * (t * (ov T P ν ((K - 1) * b) ((K - 2) * b + 1) - ov T P ν ((K - 1) * b) ((K - 2) * b))) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (div_nonneg hL0 ht0.le)

/-- The variance of cross-validation when a further independent choice is part of the probability space. -/
theorem cv_var_forget {𝒱 : Type*} [MeasurableSpace 𝒱] {ρ : Measure 𝒱} [IsProbabilityMeasure ρ] (h : SqAt T P ν ((K - 1) * b))
    (hK : 1 ≤ K) (hb : 1 ≤ b) :
    Var[fun ω : (Fin K × Fin b → Z) × (𝒰 × 𝒱) => √((K : ℝ) * b) *
        ((∑ p, T ω.2.1 ((outFold K b p.1).val.map ω.1) (ω.1 p)) / (K * b)
          - (∑ k, ∫ ζ, T ω.2.1 ((outFold K b k).val.map ω.1) ζ ∂P) / K); (Measure.pi fun _ : Fin K × Fin b => P).prod (ν.prod ρ)]
      = ov T P ν ((K - 1) * b) ((K - 1) * b) + ((K - 1) * b : ℕ) * recip T P ν ((K - 1) * b) ((K - 2) * b) := by
  have m : AEMeasurable (fun q : (Fin K × Fin b → Z) × 𝒰 => √((K : ℝ) * b) *
      ((∑ p, T q.2 ((outFold K b p.1).val.map q.1) (q.1 p)) / (K * b)
        - (∑ k, ∫ ζ, T q.2 ((outFold K b k).val.map q.1) ζ ∂P) / K)) ((Measure.pi fun _ : Fin K × Fin b => P).prod ν) := by
    simp only [cv_dev hK hb]
    exact (((Finset.measurable_fun_sum _ fun p _ => (h.held (card_outFold p.1) (notMem_own p)).1).div_const _).const_mul _).aemeasurable
  exact (mp_forget.variance_fun_comp m).trans (cv_var h hK hb)

end Fold

end Reciprocity
