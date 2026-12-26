import DoubleDifference.Rounds
import DoubleDifference.Gamma
/-! # Putting the readings of repeated cross-validation together

The plain formulas of the statement are the sample variances and the quadratic form of the library; the three readings together have the mean
stated in the headline. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAt held gl ov recip svar)

namespace DoubleDifference

section Bridge
variable {K R a : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Fin R → ι → Fin K}

/-- The covariance that one round omits is at most the chord of the curve over its last `t` steps, in absolute value. -/
lemma abs_gap_le {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {b : ℕ} (h : SqAt T P ν ((K - 1) * b)) (hK : 2 ≤ K) {t : ℕ} (ht : 1 ≤ t) (htb : t ≤ b) :
    |((K - 1) * b : ℕ) * recip T P ν ((K - 1) * b) ((K - 2) * b)|
      ≤ ((K - 1) * b : ℕ) / t * (ov T P ν ((K - 1) * b) ((K - 1) * b) - ov T P ν ((K - 1) * b) ((K - 1) * b - t)) := by
  have hm : (K - 2) * b + b = (K - 1) * b := PriceOfTable.m0_add hK b
  have h1 := Reciprocity.abs_recip_le h (c := (K - 2) * b) (by omega)
  have h2 := Reciprocity.ov_chord h (m := (K - 2) * b) (a := (K - 1) * b - t) (k := t) (by omega) (by omega)
  rw [show (K - 1) * b - t + t = (K - 1) * b by omega] at h2
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hL0 : (0 : ℝ) ≤ ((K - 1) * b : ℕ) := Nat.cast_nonneg _
  rw [abs_mul, abs_of_nonneg hL0]
  calc (((K - 1) * b : ℕ) : ℝ) * |recip T P ν ((K - 1) * b) ((K - 2) * b)|
      ≤ ((K - 1) * b : ℕ) * (ov T P ν ((K - 1) * b) ((K - 2) * b + 1) - ov T P ν ((K - 1) * b) ((K - 2) * b)) :=
        mul_le_mul_of_nonneg_left h1 hL0
    _ = ((K - 1) * b : ℕ) / t * (t * (ov T P ν ((K - 1) * b) ((K - 2) * b + 1) - ov T P ν ((K - 1) * b) ((K - 2) * b))) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (div_nonneg hL0 ht0.le)

/-- The chord inequality for the shared rows of a balanced plan: `L / (K a - a) = K`. -/
lemma cross_abs {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (h : SqAt T P ν ((K - 1) * (K * a))) (hK : 2 ≤ K) (ha : 1 ≤ a) :
    |((K - 1) * (K * a) : ℕ) * recip T P ν ((K - 1) * (K * a)) ((K - 2) * (K * a))|
      ≤ K * (ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a)) - ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a))) := by
  have h1 : a < K * a := lt_mul_of_one_lt_left (by omega) (by omega)
  have g := abs_gap_le h hK (b := K * a) (t := K * a - a) (by omega) (Nat.sub_le _ _)
  have e : (((K - 1) * (K * a) : ℕ) : ℝ) / (K * a - a : ℕ) = K := by
    have e1 : (K - 1) * (K * a) = K * (K * a - a) := by
      rw [show K * a - a = (K - 1) * a by rw [Nat.sub_mul, one_mul]]; ring
    have e2 : ((K * a - a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show K * a - a ≠ 0 by omega)
    rw [e1]; push_cast; field_simp
  rwa [e] at g

lemma cross_le {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (h : SqAt T P ν ((K - 1) * (K * a))) (hK : 2 ≤ K) (ha : 1 ≤ a) :
    ((K - 1) * (K * a) : ℕ) * recip T P ν ((K - 1) * (K * a)) ((K - 2) * (K * a))
      ≤ K * (ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a)) - ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a))) :=
  (le_abs_self _).trans (cross_abs h hK ha)

omit [DecidableEq ι] in
/-- The usual variance estimate as an average of sample variances. -/
lemma dhat_plain {Z 𝒰 : Type*} {T : 𝒰 → Multiset Z → Z → ℝ} (hf : Balanced f a) (hR : 2 ≤ R) (ω : (ι → Z) × 𝒰) :
    (∑ r, ∑ k, (∑ i with f r i = k, (ls T f r i ω - (∑ j with f r j = k, ls T f r j ω) / (K * a : ℕ)) ^ 2) / ((K * a : ℕ) - 1)) / (R * K)
      = (∑ r, ∑ k, svar (te f r k) fun p => T ω.2 ((tr f r k).val.map ω.1) (ω.1 p)) / (R * K) := by
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
  have c : ∀ p ∈ te f r k, T ω.2 ((tr f r k).val.map ω.1) (ω.1 p) = ls T f r p ω := fun p hp => by unfold ls; rw [mem_te.1 hp]
  rw [Reciprocity.svar_congr c]
  unfold svar
  rw [hf.te_card hR]
  unfold te
  rfl

omit [DecidableEq ι] in
/-- The sample variance of the difference of two rounds over one cell. -/
lemma cell_plain {Z 𝒰 : Type*} {T : 𝒰 → Multiset Z → Z → ℝ} (hf : Balanced f a) (ω : (ι → Z) × 𝒰) {r s : Fin R} (hs : s ≠ r) (k l : Fin K) :
    (∑ i with f r i = k ∧ f s i = l, (ls T f r i ω - ls T f s i ω
        - (∑ j with f r j = k ∧ f s j = l, (ls T f r j ω - ls T f s j ω)) / a) ^ 2) / (a - 1)
      = svar (cell f r s k l) fun p => T ω.2 ((tr f r k).val.map ω.1) (ω.1 p) - T ω.2 ((tr f s l).val.map ω.1) (ω.1 p) := by
  have c : ∀ p ∈ cell f r s k l, T ω.2 ((tr f r k).val.map ω.1) (ω.1 p) - T ω.2 ((tr f s l).val.map ω.1) (ω.1 p)
      = ls T f r p ω - ls T f s p ω := fun p hp => by unfold ls; rw [(mem_cell.1 hp).1, (mem_cell.1 hp).2]
  refine Eq.trans ?_ (Reciprocity.svar_congr c).symm
  unfold svar
  rw [hf r s (Ne.symm hs) k l]
  rfl

omit [DecidableEq ι] in
/-- The drop between two rounds as an average of sample variances. -/
lemma ghat_plain {Z 𝒰 : Type*} {T : 𝒰 → Multiset Z → Z → ℝ} (hf : Balanced f a) (ω : (ι → Z) × 𝒰) :
    (∑ r, ∑ s with s ≠ r, ∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (ls T f r i ω - ls T f s i ω
        - (∑ j with f r j = k ∧ f s j = l, (ls T f r j ω - ls T f s j ω)) / a) ^ 2) / (a - 1) / 2) / (R * (R - 1) * K ^ 2)
      = (∑ r, ∑ s with s ≠ r, ∑ k, ∑ l, svar (cell f r s k l)
          (fun p => T ω.2 ((tr f r k).val.map ω.1) (ω.1 p) - T ω.2 ((tr f s l).val.map ω.1) (ω.1 p)) / 2) / (R * (R - 1) * K ^ 2) :=
  congrArg (· / _) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ hs => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => congrArg (· / 2) (cell_plain hf ω (Finset.mem_filter.1 hs).2 k l))

omit [DecidableEq ι] in
/-- Under the two linear conditions the normalising constant is a sum of squared lengths, so it is positive. -/
lemma Balanced.norm_pos [DecidableEq ι] (hf : Balanced f a) (hK : 2 ≤ K) (hR : 2 ≤ R) (ha : 2 ≤ a) {x₁ x₂ : ℝ}
    (h1 : ∑ i, ∑ j with j ≠ i, ((sep f i j : ℝ) * (1 - sep f i j / R) - x₁ * (R - 1) - x₂ * ((1 - 1 / R) * sep f i j)) = 0)
    (h2 : ∑ i, ∑ j with j ≠ i, ((sep f i j : ℝ) * (1 - sep f i j / R) ^ 2 - x₁ * ((1 - 1 / R) * sep f i j)
      - x₂ * (sep f i j * (1 - 2 / R + sep f i j / R ^ 2))) = 0) :
    0 < ∑ i, ∑ j with j ≠ i, ((sep f i j : ℝ) ^ 2 * (1 - sep f i j / R) ^ 2 - x₁ * (sep f i j * (1 - sep f i j / R))
          - x₂ * (sep f i j * (1 - sep f i j / R) ^ 2)) := by
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have p := hf.size_pos hK hR ha x₁ x₂
  have e : ∑ i, ∑ j with j ≠ i, sizeAt R (sep f i j) (sep f i j) x₁ x₂
      = ∑ i, ∑ j with j ≠ i, ((sep f i j : ℝ) ^ 2 * (1 - sep f i j / R) ^ 2 - x₁ * (sep f i j * (1 - sep f i j / R))
          - x₂ * (sep f i j * (1 - sep f i j / R) ^ 2))
        - x₁ * ∑ i, ∑ j with j ≠ i, ((sep f i j : ℝ) * (1 - sep f i j / R) - x₁ * (R - 1) - x₂ * ((1 - 1 / R) * sep f i j))
        - x₂ * ∑ i, ∑ j with j ≠ i, ((sep f i j : ℝ) * (1 - sep f i j / R) ^ 2 - x₁ * ((1 - 1 / R) * sep f i j)
            - x₂ * (sep f i j * (1 - 2 / R + sep f i j / R ^ 2))) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sizeAt_expand hR0]; ring
  rw [e, h1, h2] at p
  linarith

end Bridge

section Total
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Three readings with means `X`, `X - Y`, `γ`, and a variance that is the matching combination plus the cross part of single rounds. -/
lemma total {D G g V : Ω → ℝ} {X Y γ A C Q k r : ℝ} (hr : 2 ≤ r) (iD : Integrable D μ) (iG : Integrable G μ) (ig : Integrable g μ)
    (vD : ∫ ω, D ω ∂μ = X) (vG : ∫ ω, G ω ∂μ = X - Y) (vg : ∫ ω, g ω ∂μ = γ) (hA : A = (X + C) / r + (1 - 1 / r) * (Y + Q * γ))
    (hC : C ≤ k * (X - Y)) (hV : ∀ ω, V ω = D ω + ((k + 1) / r - 1) * G ω + (1 - 1 / r) * (Q * g ω)) :
    Integrable V μ ∧ ∫ ω, V ω ∂μ = A + (k * ∫ ω, G ω ∂μ - C) / r ∧ 0 ≤ (k * ∫ ω, G ω ∂μ - C) / r ∧
    (IsFiniteMeasure μ → A ≤ ∫ ω, (D ω + ((k + 1) / r - 1) * G ω + (1 - 1 / r) * max (Q * g ω) 0) ∂μ) := by
  have hr0 : (0 : ℝ) < r := by linarith
  have i2 : Integrable (fun ω => D ω + ((k + 1) / r - 1) * G ω) μ := iD.add (iG.const_mul _)
  have i3 : Integrable (fun ω => (1 - 1 / r) * (Q * g ω)) μ := (ig.const_mul _).const_mul _
  have eV : V = fun ω => D ω + ((k + 1) / r - 1) * G ω + (1 - 1 / r) * (Q * g ω) := funext hV
  have iV : Integrable V μ := by rw [eV]; exact i2.add i3
  have vV : ∫ ω, V ω ∂μ = X + ((k + 1) / r - 1) * (X - Y) + (1 - 1 / r) * (Q * γ) := by
    rw [eV, integral_add i2 i3, integral_add iD (iG.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, vD, vG, vg]
  have exc : 0 ≤ (k * ∫ ω, G ω ∂μ - C) / r := div_nonneg (sub_nonneg.2 (by rw [vG]; exact hC)) hr0.le
  have main : ∫ ω, V ω ∂μ = A + (k * ∫ ω, G ω ∂μ - C) / r := by
    rw [vV, hA, vG]; field_simp; ring
  refine ⟨iV, main, exc, fun _ => ?_⟩
  have i4 : Integrable (fun ω => max (Q * g ω) 0) μ := (ig.const_mul Q).sup (integrable_zero _ _ _)
  have hr3 : 0 ≤ 1 - 1 / r := by rw [sub_nonneg, div_le_one hr0]; linarith
  calc A ≤ ∫ ω, V ω ∂μ := by rw [main]; linarith
    _ ≤ _ := integral_mono iV (i2.add (i4.const_mul _)) fun ω => by
      show V ω ≤ D ω + ((k + 1) / r - 1) * G ω + (1 - 1 / r) * max (Q * g ω) 0
      rw [hV]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) hr3)

end Total

section Library
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {K R a : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Fin R → ι → Fin K}

/-- **Repeated cross-validation, in the words of the library.** -/
theorem rounds_total (h : SqAt T P ν ((K - 1) * (K * a))) (hf : Balanced f a) (hR : 2 ≤ R) (hK : 2 ≤ K) (ha : 2 ≤ a) {x₁ x₂ N : ℝ} (hN0 : N ≠ 0)
    (h1 : ∑ i, ∑ j with j ≠ i, ((sep f i j : ℝ) * (1 - sep f i j / R) - x₁ * (R - 1) - x₂ * ((1 - 1 / R) * sep f i j)) = 0)
    (h2 : ∑ i, ∑ j with j ≠ i, ((sep f i j : ℝ) * (1 - sep f i j / R) ^ 2 - x₁ * ((1 - 1 / R) * sep f i j)
      - x₂ * (sep f i j * (1 - 2 / R + sep f i j / R ^ 2))) = 0)
    (hN : N = ∑ i, ∑ j with j ≠ i, ((sep f i j : ℝ) ^ 2 * (1 - sep f i j / R) ^ 2 - x₁ * (sep f i j * (1 - sep f i j / R))
      - x₂ * (sep f i j * (1 - sep f i j / R) ^ 2)))
    {D G g V : (ι → Z) × 𝒰 → ℝ} {n C : ℝ} (hn : n = K * (K * a))
    (hD : ∀ ω, D ω = (∑ r, ∑ k, svar (te f r k) fun p => T ω.2 ((tr f r k).val.map ω.1) (ω.1 p)) / (R * K))
    (hG : ∀ ω, G ω = (∑ r, ∑ s with s ≠ r, ∑ k, ∑ l, svar (cell f r s k l)
      (fun p => T ω.2 ((tr f r k).val.map ω.1) (ω.1 p) - T ω.2 ((tr f s l).val.map ω.1) (ω.1 p)) / 2) / (R * (R - 1) * K ^ 2))
    (hg : ∀ ω, g ω = formSum f x₁ x₂ (fun r i => ls T f r i ω) / N)
    (hC : C = ((K - 1) * (K * a) : ℕ) * recip T P ν ((K - 1) * (K * a)) ((K - 2) * (K * a)))
    (hV : ∀ ω, V ω = D ω + ((K + 1) / R - 1) * G ω + (1 - 1 / R) * (n * (1 - 1 / K) ^ 2 * g ω)) :
    Integrable V ((Measure.pi fun _ => P).prod ν) ∧
    ∫ ω, g ω ∂(Measure.pi fun _ => P).prod ν = recip T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)) ∧
    ∫ ω, V ω ∂(Measure.pi fun _ => P).prod ν
      = Var[fun ω : (ι → Z) × 𝒰 => √n * ((∑ r, ∑ i, ls T f r i ω) / (R * n) - (∑ r, ∑ k, rk T P (tr f r k) ω) / (R * K));
          (Measure.pi fun _ => P).prod ν] + (K * ∫ ω, G ω ∂(Measure.pi fun _ => P).prod ν - C) / R ∧
    0 ≤ (K * ∫ ω, G ω ∂(Measure.pi fun _ => P).prod ν - C) / R ∧
    Var[fun ω : (ι → Z) × 𝒰 => √n * ((∑ r, ∑ i, ls T f r i ω) / (R * n) - (∑ r, ∑ k, rk T P (tr f r k) ω) / (R * K));
          (Measure.pi fun _ => P).prod ν]
      ≤ ∫ ω, (D ω + ((K + 1) / R - 1) * G ω + (1 - 1 / R) * max (n * (1 - 1 / K) ^ 2 * g ω) 0) ∂(Measure.pi fun _ => P).prod ν := by
  obtain ⟨d1, d2⟩ := rounds_dhat h hf hR (by omega) ha
  obtain ⟨g1, g2⟩ := rounds_ghat h hf hR (by omega) ha
  obtain ⟨f1, f2⟩ := formSum_mean h hf hR h1 h2
  rw [← hN] at f2
  rw [← funext hD] at d1
  rw [← funext hG] at g1
  simp only [← hD] at d2
  simp only [← hG] at g2
  have e1 : Integrable g ((Measure.pi fun _ => P).prod ν) := by rw [funext hg]; exact f1.div_const _
  have e2 : ∫ ω, g ω ∂(Measure.pi fun _ => P).prod ν = recip T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)) := by
    simp only [hg]; rw [integral_div, f2]; field_simp
  have v := rounds_var h hf hR (by omega) (by omega)
  rw [← hn] at v
  obtain ⟨t1, t2, t3, t4⟩ := total (V := V) (k := (K : ℝ)) (by exact_mod_cast hR) d1 g1 e1 d2 g2 e2 v (cross_le h hK (by omega))
    (fun ω => by rw [hV, shared_cast (by omega), ← hn])
  rw [← hC] at t2 t3
  refine ⟨t1, e2, t2, t3, ?_⟩
  have := t4 inferInstance
  rwa [shared_cast (by omega), ← hn] at this

end Library

end DoubleDifference
