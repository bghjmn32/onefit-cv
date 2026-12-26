import CVNet.TraceDef
/-! # Finite averages: linearity, monotonicity, exchange with integrals -/

open MeasureTheory Finset

namespace CVNet
namespace Pooled

section Avg
variable {α : Type*}

/-- Uniform average over a finite set. -/
noncomputable def avg (s : Finset α) (f : α → ℝ) : ℝ := (∑ i ∈ s, f i) / (s.card : ℝ)

theorem avg_mono {s : Finset α} {f g : α → ℝ} (h : ∀ i ∈ s, f i ≤ g i) : avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

theorem avg_const {s : Finset α} (hs : s.Nonempty) (c : ℝ) : avg s (fun _ => c) = c := by
  have h : ((s.card : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hs).ne'
  unfold avg
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ h]

theorem avg_le {s : Finset α} (hs : s.Nonempty) {f : α → ℝ} {c : ℝ} (h : ∀ i ∈ s, f i ≤ c) : avg s f ≤ c :=
  (avg_mono h).trans (le_of_eq (avg_const hs c))

theorem avg_add (s : Finset α) (f g : α → ℝ) : avg s (fun i => f i + g i) = avg s f + avg s g := by
  unfold avg; rw [Finset.sum_add_distrib, add_div]

theorem avg_const_mul (s : Finset α) (c : ℝ) (f : α → ℝ) : avg s (fun i => c * f i) = c * avg s f := by
  unfold avg; rw [← Finset.mul_sum, mul_div_assoc]

theorem avg_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} (s : Finset α) (f : α → X → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    avg s (fun i => ∫ x, f i x ∂μ) = ∫ x, avg s (fun i => f i x) ∂μ := by
  unfold avg
  rw [integral_div, integral_finsetSum _ hf]

theorem avg_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} (s : Finset α) (f : α → X → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x => avg s (fun i => f i x)) μ :=
  (integrable_finsetSum _ hf).div_const _

end Avg

section Src
variable {K b h : ℕ}

theorem mem_srcs {a : Fin K → Finset (Fin b)} : a ∈ srcs K b h ↔ ∀ l, (a l).card = h := by
  simp [srcs, Fintype.mem_piFinset, Finset.mem_powersetCard]

theorem srcs_nonempty (hb : h ≤ b) : (srcs K b h).Nonempty := by
  obtain ⟨t, ht⟩ : ∃ t : Finset (Fin b), t.card = h := by
    have : h ≤ (univ : Finset (Fin b)).card := by simpa using hb
    obtain ⟨t, _, ht⟩ := Finset.exists_subset_card_eq this
    exact ⟨t, ht⟩
  exact ⟨fun _ => t, mem_srcs.2 fun _ => ht⟩

theorem srcMean_eq (f : (Fin K → Finset (Fin b)) → ℝ) : srcMean h f = avg (srcs K b h) f := rfl

theorem mem_srcPts {a : Fin K → Finset (Fin b)} {p : Pt K b} : p ∈ srcPts a ↔ p.2 ∈ a p.1 := by
  simp [srcPts]

theorem sum_srcPts (a : Fin K → Finset (Fin b)) (f : Pt K b → ℝ) :
    ∑ p ∈ srcPts a, f p = ∑ k : Fin K, ∑ i ∈ a k, f (k, i) := by
  unfold srcPts
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i; simp

theorem card_srcPts {a : Fin K → Finset (Fin b)} (ha : ∀ l, (a l).card = h) :
    ((srcPts a).card : ℝ) = K * h := by
  have h1 := sum_srcPts a (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ha, Finset.card_univ, Fintype.card_fin] at h1
  exact h1

end Src

section Sign
variable {K b : ℕ}

theorem signMean_eq (f : (Pt K b → Bool) → ℝ) : signMean f = avg univ f := by
  unfold signMean avg
  congr 1
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  push_cast; rfl

end Sign

end Pooled
end CVNet
