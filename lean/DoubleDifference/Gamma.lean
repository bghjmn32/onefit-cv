import DoubleDifference.Perm
import DoubleDifference.Quad
import DoubleDifference.Weights
/-! # The mean of the quadratic form of the losses

`apart f i j r` is one if round `r` puts the rows `i`, `j` into different folds. Mean products of losses have the form needed by
`quad_mean`, with the reciprocal product at the number of rows shared by two rounds as the coefficient of interest. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAt held gl ov recip)

namespace DoubleDifference

section Gamma
variable {K R a : ℕ} {ι : Type*}

/-- One if the round separates the two rows. -/
def apart (f : Fin R → ι → Fin K) (i j : ι) (r : Fin R) : ℝ := if f r i = f r j then 0 else 1

lemma apart_sq (f : Fin R → ι → Fin K) (i j : ι) (r : Fin R) : apart f i j r * apart f i j r = apart f i j r := by
  unfold apart; split_ifs <;> ring

lemma apart_sum (f : Fin R → ι → Fin K) (i j : ι) : ∑ r, apart f i j r = sep f i j := by
  unfold apart sep
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun r _ => by by_cases h : f r i = f r j <;> simp [h]

variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν] [Fintype ι] [DecidableEq ι] {f : Fin R → ι → Fin K}

/-- The loss at the row `i` in round `r`. -/
def ls (T : 𝒰 → Multiset Z → Z → ℝ) (f : Fin R → ι → Fin K) (r : Fin R) (i : ι) (ω : (ι → Z) × 𝒰) : ℝ :=
  T ω.2 ((tr f r (f r i)).val.map ω.1) (ω.1 i)

lemma ls_sq (h : SqAt T P ν ((K - 1) * (K * a))) (hf : Balanced f a) (hR : 2 ≤ R) (r : Fin R) (i : ι) :
    MemLp (ls T f r i) 2 ((Measure.pi fun _ => P).prod ν) := by
  have e : ls T f r i = fun ω => held T P (tr f r (f r i)) i ω + rk T P (tr f r (f r i)) ω := by
    funext ω; unfold ls held gl rk; ring
  rw [e]
  exact (h.held (hf.tr_card hR _ _) notMem_tr).2.add (rk_sq h (hf.tr_card hR _ _))

/-- Mean products of the losses at two rows. -/
theorem pair_moments (h : SqAt T P ν ((K - 1) * (K * a))) (hf : Balanced f a) (hR : 2 ≤ R) :
    ∃ w χ α β : ℝ, ∀ i j, i ≠ j → ∀ r s, ∫ ω, ls T f r i ω * ls T f s j ω ∂(Measure.pi fun _ => P).prod ν
      = w + χ * (apart f i j r + apart f i j s)
        + recip T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)) * (apart f i j r * apart f i j s)
        + if r = s then α + β * apart f i j r else 0 := by
  obtain ⟨w, χ, h1⟩ := raw_moment h ι ((K - 1) * (K * a) - (K * a - a))
  obtain ⟨w₂, χ₂, h2⟩ := raw_moment h ι ((K - 2) * (K * a))
  obtain ⟨w₃, χ₃, h3⟩ := raw_moment h ι ((K - 1) * (K * a))
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = recip T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)) := ⟨_, rfl⟩
  obtain ⟨γ₂, hγ₂⟩ : ∃ γ₂, γ₂ = recip T P ν ((K - 1) * (K * a)) ((K - 2) * (K * a)) := ⟨_, rfl⟩
  refine ⟨w, χ, w₃ - w, w₂ + 2 * χ₂ + γ₂ - w₃ - 2 * χ - γ, fun i j hij r s => ?_⟩
  rw [← hγ]
  have mj : ∀ r, (if j ∈ tr f r (f r i) then (1 : ℝ) else 0) = apart f i j r := fun r => by
    unfold apart; by_cases e : f r i = f r j
    · rw [ite_eq_left e, ite_eq_right fun hm => mem_tr.1 hm e.symm]
    · rw [ite_eq_right e, ite_eq_left (mem_tr.2 (Ne.symm e))]
  have mi : ∀ s, (if i ∈ tr f s (f s j) then (1 : ℝ) else 0) = apart f i j s := fun s => by
    unfold apart; by_cases e : f s i = f s j
    · rw [ite_eq_left e, ite_eq_right fun hm => mem_tr.1 hm e]
    · rw [ite_eq_right e, ite_eq_left (mem_tr.2 e)]
  unfold ls
  by_cases hrs : r = s
  · subst hrs
    rw [ite_eq_left rfl]
    by_cases e : f r i = f r j
    · have e0 : apart f i j r = 0 := by unfold apart; rw [ite_eq_left e]
      rw [h3 (tr f r (f r i)) (tr f r (f r j)) i j (hf.tr_card hR _ _) (hf.tr_card hR _ _) (by rw [e, Finset.inter_self, hf.tr_card hR])
        notMem_tr notMem_tr hij, mj, mi, e0]
      ring
    · have e0 : apart f i j r = 1 := by unfold apart; rw [ite_eq_right e]
      rw [h2 (tr f r (f r i)) (tr f r (f r j)) i j (hf.tr_card hR _ _) (hf.tr_card hR _ _) (hf.shared_own hR e)
        notMem_tr notMem_tr hij, mj, mi, e0, ← hγ₂]
      ring
  · rw [ite_eq_right hrs, h1 (tr f r (f r i)) (tr f s (f s j)) i j (hf.tr_card hR _ _) (hf.tr_card hR _ _) (hf.shared hR hrs _ _)
      notMem_tr notMem_tr hij, mj, mi, ← hγ]
    ring

/-- The quadratic form of the losses, summed over all pairs of rows. The losses of each row are centred over the rounds. -/
noncomputable def formSum (f : Fin R → ι → Fin K) (x₁ x₂ : ℝ) (e : Fin R → ι → ℝ) : ℝ :=
  ∑ i, ∑ j with j ≠ i, ((∑ r, apart f i j r * (e r i - (∑ t, e t i) / R)) * (∑ s, apart f i j s * (e s j - (∑ t, e t j) / R))
    - x₁ * ∑ r, (e r i - (∑ t, e t i) / R) * (e r j - (∑ t, e t j) / R)
    - x₂ * ∑ r, apart f i j r * ((e r i - (∑ t, e t i) / R) * (e r j - (∑ t, e t j) / R)))

/-- **The mean of the form** under the two linear conditions on the weights. -/
theorem formSum_mean (h : SqAt T P ν ((K - 1) * (K * a))) (hf : Balanced f a) (hR : 2 ≤ R) {x₁ x₂ : ℝ}
    (h1 : ∑ i, ∑ j with j ≠ i, ((sep f i j : ℝ) * (1 - sep f i j / R) - x₁ * (R - 1) - x₂ * ((1 - 1 / R) * sep f i j)) = 0)
    (h2 : ∑ i, ∑ j with j ≠ i, ((sep f i j : ℝ) * (1 - sep f i j / R) ^ 2 - x₁ * ((1 - 1 / R) * sep f i j)
      - x₂ * (sep f i j * (1 - 2 / R + sep f i j / R ^ 2))) = 0) :
    Integrable (fun ω => formSum f x₁ x₂ fun r i => ls T f r i ω) ((Measure.pi fun _ => P).prod ν) ∧
    ∫ ω, formSum f x₁ x₂ (fun r i => ls T f r i ω) ∂(Measure.pi fun _ => P).prod ν
      = recip T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a))
        * ∑ i, ∑ j with j ≠ i, ((sep f i j : ℝ) ^ 2 * (1 - sep f i j / R) ^ 2 - x₁ * (sep f i j * (1 - sep f i j / R))
          - x₂ * (sep f i j * (1 - sep f i j / R) ^ 2)) := by
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  obtain ⟨w, χ, α, β, hM⟩ := pair_moments h hf hR
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = recip T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)) := ⟨_, rfl⟩
  rw [← hγ] at hM ⊢
  have m := ls_sq h hf hR
  have e0 : (fun ω => formSum f x₁ x₂ fun r i => ls T f r i ω)
      = fun ω => ∑ i, ∑ j with j ≠ i, ∑ r, ∑ s, quad (apart f i j) x₁ x₂ r s * (ls T f r i ω * ls T f s j ω) := by
    funext ω
    unfold formSum
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      quad_form (apart f i j) x₁ x₂ hR0 (fun r => ls T f r i ω) fun s => ls T f s j ω
  have i1 : ∀ i j r s, Integrable (fun ω => quad (apart f i j) x₁ x₂ r s * (ls T f r i ω * ls T f s j ω)) ((Measure.pi fun _ => P).prod ν) :=
    fun i j r s => (Ladder.int_mul (m r i) (m s j)).const_mul _
  have i2 : ∀ i j r, Integrable (fun ω => ∑ s, quad (apart f i j) x₁ x₂ r s * (ls T f r i ω * ls T f s j ω)) ((Measure.pi fun _ => P).prod ν) :=
    fun i j r => integrable_finsetSum _ fun s _ => i1 i j r s
  have i3 : ∀ i j, Integrable (fun ω => ∑ r, ∑ s, quad (apart f i j) x₁ x₂ r s * (ls T f r i ω * ls T f s j ω)) ((Measure.pi fun _ => P).prod ν) :=
    fun i j => integrable_finsetSum _ fun r _ => i2 i j r
  have i4 : ∀ i, Integrable (fun ω => ∑ j with j ≠ i, ∑ r, ∑ s, quad (apart f i j) x₁ x₂ r s * (ls T f r i ω * ls T f s j ω))
      ((Measure.pi fun _ => P).prod ν) := fun i => integrable_finsetSum _ fun j _ => i3 i j
  have v : ∀ i j, j ≠ i → ∫ ω, ∑ r, ∑ s, quad (apart f i j) x₁ x₂ r s * (ls T f r i ω * ls T f s j ω) ∂(Measure.pi fun _ => P).prod ν
      = γ * ((sep f i j : ℝ) ^ 2 * (1 - sep f i j / R) ^ 2 - x₁ * (sep f i j * (1 - sep f i j / R)) - x₂ * (sep f i j * (1 - sep f i j / R) ^ 2))
        + α * ((sep f i j : ℝ) * (1 - sep f i j / R) - x₁ * (R - 1) - x₂ * ((1 - 1 / R) * sep f i j))
        + β * ((sep f i j : ℝ) * (1 - sep f i j / R) ^ 2 - x₁ * ((1 - 1 / R) * sep f i j) - x₂ * (sep f i j * (1 - 2 / R + sep f i j / R ^ 2))) := by
    intro i j hij
    rw [integral_finsetSum _ fun r _ => i2 i j r, Finset.sum_congr rfl fun r _ => by
      rw [integral_finsetSum _ fun s _ => i1 i j r s, Finset.sum_congr rfl fun s _ => integral_const_mul _ _]]
    rw [← apart_sum f i j]
    exact quad_mean x₁ x₂ hR0 (apart_sq f i j) (hM i j hij.symm)
  rw [e0]
  refine ⟨integrable_finsetSum _ fun i _ => i4 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => i4 i, Finset.sum_congr rfl fun i _ => by
    rw [integral_finsetSum _ fun j _ => i3 i j, Finset.sum_congr rfl fun j hj => v i j (Finset.mem_filter.1 hj).2]]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, h2]
  ring

end Gamma

end DoubleDifference
