import Reciprocity.SignLearner
import Reciprocity.Majorant
import Reciprocity.Bridge
import PriceLean.AttainLow
/-! # Headline: the bound by one correlation cannot be improved

The statements use nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

attribute [local irreducible] gl

lemma points_mem {L c : ℕ} (hc : c < L) (r : Fin (L + 1)) : (c.choose r : ℝ) / L.choose r ∈ Set.Icc (0 : ℝ) 1 :=
  ratio_mem hc.le (by have := r.2; omega)

lemma point_one {L c : ℕ} : (c.choose ((0 : Fin (L + 1)) : ℕ) : ℝ) / L.choose ((0 : Fin (L + 1)) : ℕ) = 1 := by simp

lemma point_zero {L c : ℕ} (hc : c < L) : (c.choose ((Fin.last L : Fin (L + 1)) : ℕ) : ℝ) / L.choose ((Fin.last L : Fin (L + 1)) : ℕ) = 0 := by
  rw [Fin.val_last, Nat.choose_eq_zero_of_lt hc]; simp

lemma isMajorant_iff {L c : ℕ} {a : ℕ → ℝ} {A : ℝ → ℝ} :
    IsMajorant (fun r : Fin (L + 1) => (c.choose r : ℝ) / L.choose r) (fun r : Fin (L + 1) => a r) A
      ↔ ConcaveOn ℝ (Set.Icc 0 1) A ∧ ∀ r ≤ L, a r ≤ A ((c.choose r : ℝ) / L.choose r) :=
  and_congr_right fun _ => ⟨fun h r hr => h ⟨r, by omega⟩, fun h r => h r (by have := r.2; omega)⟩

/-- **The least concave majorant exists.** For `c < L` there is a smallest function that is concave on `[0,1]` and lies above the points
`((c.choose r) / (L.choose r), a r)`, `r = 0, …, L`. In the library: `exists_least_majorant`. -/
theorem least_concave_majorant_exists (L c : ℕ) (hc : c < L) (a : ℕ → ℝ) :
    ∃ A : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) A ∧ (∀ r ≤ L, a r ≤ A ((c.choose r : ℝ) / L.choose r)) ∧
      ∀ A' : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) A' → (∀ r ≤ L, a r ≤ A' ((c.choose r : ℝ) / L.choose r)) →
        ∀ u ∈ Set.Icc (0 : ℝ) 1, A u ≤ A' u := by
  obtain ⟨A, h1, h2, -⟩ := exists_least_majorant (a := fun r : Fin (L + 1) => a r) (points_mem hc) point_one (point_zero hc)
  exact ⟨A, (isMajorant_iff.1 h1).1, (isMajorant_iff.1 h1).2, fun A' h3 h4 => h2 A' (isMajorant_iff.2 ⟨h3, h4⟩)⟩

/-- **The bound by one correlation is attained everywhere.** Let the law `P` of a row have an event of probability strictly between
zero and one. Take `K ≥ 2` folds of `b ≥ 1` rows, `L = (K - 1) b`, `m = (K - 2) b`, any number `c < L` of shared rows, and let `A` be the
least concave majorant on `[0,1]` of the points `((c.choose r) / (L.choose r), a r)` with `a r = r (m)_{r-1} / (L-1)_{r-1}`. For every
`u` in `[0,1]` there is a learner with losses in `[0,1]`, symmetric in its training rows, for which the within part `D` is positive, two
models that share `c` rows have loss correlation exactly `u`, and the omitted part is exactly `C = A u · D`. So in
`omitted_covariance_le_envelope` no smaller function than `A` can stand on the right. In the library: `exists_sign_learner`,
`least_majorant_attained`. -/
theorem envelope_attained {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (S₀ : Set Z) (hS₀ : MeasurableSet S₀) (hS0 : 0 < P.real S₀) (hS1 : P.real S₀ < 1)
    (K b L m c : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (hL : L = (K - 1) * b) (hm : m = (K - 2) * b) (hc : c < L)
    (a : ℕ → ℝ) (ha : ∀ r, a r = r * (m.descFactorial (r - 1) : ℝ) / ((L - 1).descFactorial (r - 1) : ℝ))
    (A : ℝ → ℝ) (hA : ConcaveOn ℝ (Set.Icc 0 1) A) (hA1 : ∀ r ≤ L, a r ≤ A ((c.choose r : ℝ) / L.choose r))
    (hA2 : ∀ A' : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) A' → (∀ r ≤ L, a r ≤ A' ((c.choose r : ℝ) / L.choose r)) →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, A u ≤ A' u)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∃ loss : 𝒰 → Multiset Z → Z → ℝ, (∀ s S z, loss s S z ∈ Set.Icc (0 : ℝ) 1) ∧
      (Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) ∧
      ∀ (g : 𝒰 → Multiset Z → Z → ℝ) (_ : ∀ s S z, g s S z = loss s S z - ∫ ζ, loss s S ζ ∂P)
        (J : (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ)
        (_ : ∀ ω p, J ω p = g ω.2 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p))
        (D C : ℝ) (_ : D = (∑ p, ∫ ω, J ω p ^ 2 ∂(Measure.pi fun _ => P).prod ν) / (K * b))
        (_ : C = (∑ p, ∑ q with q.1 ≠ p.1, ∫ ω, J ω p * J ω q ∂(Measure.pi fun _ => P).prod ν) / (K * b))
        (Rc : ℝ) (_ : Rc = cov[fun ω : 𝒰 × Z × (Fin c → Z) × (Fin (L - c) → Z) × (Fin (L - c) → Z) =>
              g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.1) ω.2.1,
            fun ω => g ω.1 (univ.val.map ω.2.2.1 + univ.val.map ω.2.2.2.2) ω.2.1;
            ν.prod (P.prod ((Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P))))]),
        0 < D ∧ Rc = u * D ∧ C = A u * D := by
  -- the shares
  obtain ⟨p, p0, p1, p2, p3⟩ := least_majorant_attained (a := fun r : Fin (L + 1) => a r) (points_mem hc) point_one (point_zero hc)
    (isMajorant_iff.2 ⟨hA, hA1⟩) (fun A' h => hA2 A' (isMajorant_iff.1 h).1 (isMajorant_iff.1 h).2) hu
  obtain ⟨p', hp'⟩ : ∃ p' : ℕ → ℝ, ∀ r, p' r = if h : r < L + 1 then p ⟨r, h⟩ else 0 := ⟨_, fun _ => rfl⟩
  have sm : ∀ f : ℕ → ℝ, ∑ r ∈ range (L + 1), p' r * f r = ∑ r : Fin (L + 1), p r * f r := fun f => by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun r _ => by rw [hp', dite_eq_left r.2]
  have q0 : ∀ r, 0 ≤ p' r := fun r => by rw [hp']; split_ifs; exacts [p0 _, le_rfl]
  have q1 : ∑ r ∈ range (L + 1), p' r = 1 := by
    have := sm fun _ => 1
    simp only [mul_one] at this
    rw [this, p1]
  -- the signed event
  set ψ := PriceOfTable.cInd S₀ (P.real S₀) with hψ
  have mψ : Measurable ψ := PriceOfTable.measurable_cInd hS₀ _
  have bψ : ∀ z, |ψ z| ≤ 1 := PriceOfTable.abs_cInd_le hS0.le hS1.le
  have ψ0 : ∫ z, ψ z ∂P = 0 := PriceOfTable.integral_cInd hS₀
  have vpos : 0 < ∫ z, ψ z ^ 2 ∂P := by
    have hne : ∀ z, ψ z ≠ 0 := fun z => by
      by_cases hz : z ∈ S₀
      · rw [hψ, PriceOfTable.cInd_mem hz]; linarith
      · rw [hψ, PriceOfTable.cInd_notMem hz]; linarith
    rw [integral_pos_iff_support_of_nonneg (fun z => sq_nonneg _) (Integrable.of_bound (mψ.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (bψ z)))]
    have : Function.support (fun z => ψ z ^ 2) = Set.univ := by
      ext z; simp [hne z]
    rw [this, measure_univ]; exact zero_lt_one
  subst hL hm
  obtain ⟨T, t1, hs, t2, t3, t4⟩ := exists_sign_learner (𝒰 := 𝒰) (ν := ν) mψ bψ ψ0 rfl vpos hK hb q0 q1
  refine ⟨T, t1, hs.meas, fun g hg J hJ D C hD hC Rc hR => ?_⟩
  obtain rfl : g = gl T P := by funext u S z; rw [hg]; unfold gl; rfl
  have hn : ((K : ℝ) * b) ≠ 0 := by
    have : K * b ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    exact_mod_cast this
  have eR : Rc = ov T P ν ((K - 1) * b) c := by rw [hR]; exact cov_eq_ov T P ν _ c
  have eS : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) = outFold K b k := fun _ => rfl
  simp only [eS] at hJ
  have eJ' : ∀ p ω, J ω p = held T P (outFold K b p.1) p ω := fun p ω => by rw [hJ]; rfl
  have eD : D = ov T P ν ((K - 1) * b) ((K - 1) * b) := by
    rw [hD]; simp only [eJ']; rw [within_sum hs]; field_simp
  have eC : C = ((K - 1) * b : ℕ) * recip T P ν ((K - 1) * b) ((K - 2) * b) := by
    rw [hC]; simp only [eJ']; rw [cross_sum hs]; field_simp
  refine ⟨by rw [eD]; exact t2, ?_, ?_⟩
  · rw [eR, eD, t3 c hc.le, sm fun r => (c.choose r : ℝ) / ((K - 1) * b).choose r, p2]
  · rw [eC, eD, t4, sm fun r => ordWt ((K - 1) * b) ((K - 2) * b) r]
    have : ∀ r : ℕ, ordWt ((K - 1) * b) ((K - 2) * b) r = a r := fun r => (ha r).symm
    simp only [this]
    rw [p3]

end Reciprocity
