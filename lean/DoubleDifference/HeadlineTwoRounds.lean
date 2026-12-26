import DoubleDifference.Assemble
/-! # Headline: two rounds, the double difference of the losses

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAt held gl ov recip svar)

namespace DoubleDifference

attribute [local irreducible] gl

/-- The mean over a nonempty finite set of functions with the same mean. -/
lemma avg_mean {Ω β : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Finset β} (hS : S.Nonempty) {g : β → Ω → ℝ} {c : ℝ}
    (hg : ∀ p ∈ S, Integrable (g p) μ) (hc : ∀ p ∈ S, ∫ ω, g p ω ∂μ = c) :
    Integrable (fun ω => (∑ p ∈ S, g p ω) / S.card) μ ∧ ∫ ω, (∑ p ∈ S, g p ω) / S.card ∂μ = c := by
  have h0 : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  refine ⟨(integrable_finsetSum _ hg).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ hg, Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  field_simp

section Two
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {K a : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Fin 2 → ι → Fin K}

/-- Mean products of the differences of the losses in two rounds. -/
lemma diff_moments (h : SqAt T P ν ((K - 1) * (K * a))) (hf : Balanced f a) :
    ∃ A B : ℝ, ∀ i j, i ≠ j →
      Integrable (fun ω => (ls T f 0 i ω - ls T f 1 i ω) * (ls T f 0 j ω - ls T f 1 j ω)) ((Measure.pi fun _ => P).prod ν) ∧
      ∫ ω, (ls T f 0 i ω - ls T f 1 i ω) * (ls T f 0 j ω - ls T f 1 j ω) ∂(Measure.pi fun _ => P).prod ν
        = A + B * (apart f i j 0 + apart f i j 1)
          - 2 * recip T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)) * (apart f i j 0 * apart f i j 1) := by
  obtain ⟨w, χ, α, β, hM⟩ := pair_moments h hf le_rfl
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = recip T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)) := ⟨_, rfl⟩
  rw [← hγ] at hM ⊢
  refine ⟨2 * α, γ + β, fun i j hij => ?_⟩
  have m := ls_sq h hf le_rfl
  have i1 := fun r s => Ladder.int_mul (m r i) (m s j)
  have e : ∀ ω, (ls T f 0 i ω - ls T f 1 i ω) * (ls T f 0 j ω - ls T f 1 j ω)
      = ls T f 0 i ω * ls T f 0 j ω - ls T f 0 i ω * ls T f 1 j ω - ls T f 1 i ω * ls T f 0 j ω + ls T f 1 i ω * ls T f 1 j ω := fun ω => by ring
  refine ⟨Ladder.int_mul ((m 0 i).sub (m 1 i)) ((m 0 j).sub (m 1 j)), ?_⟩
  simp only [e]
  rw [Ladder.integral_comb4 (i1 0 0) (i1 0 1) (i1 1 0) (i1 1 1), hM i j hij, hM i j hij, hM i j hij, hM i j hij]
  simp only [ite_true, zero_ne_one, one_ne_zero, ite_false, apart_sq]
  ring

end Two

/-- **Two rounds of cross-validation read their own variance.** The `n = K b` rows `ω.1` are independent with law `P`, all models use one seed
`ω.2`, and the learner `loss u S z` is symmetric in its training rows `S` and square integrable at training size `L = (K - 1) b`. `K`-fold
cross-validation is run twice with the folds `f` and `f'`, fixed in advance, such that each fold of the first run and each fold of the second run
have exactly `a = b / K ≥ 2` rows in common. `e`, `e'` are the losses at the held-out rows, `J`, `J'` these losses minus the risks of the same
models, and `d = e - e'`. Four averages of the products `d ω i * d ω j` are taken over the ordered pairs `i ≠ j`: `A₁₁` over the pairs that both
runs separate, `A₁₀` and `A₀₁` over the pairs that only the first or only the second run separates, `A₀₀` over the pairs that no run separates. Then
minus one half of the double difference, `ghat = -(A₁₁ - A₁₀ - A₀₁ + A₀₀) / 2`, is exactly unbiased for the covariance of `J ω i` and `J' ω j` for
two rows that both runs separate. `Dhat` is the average within-fold sample variance, `Ghat` half the average sample variance of `d` over the `K²`
cells, and `C` the covariance that the first run omits. The mean of `Vhat = Dhat + (K - 1) / 2 Ghat + n (1 - 1 / K)² / 2 ghat` is the variance of
`√n` times the difference between the mean score of both runs and the mean risk of all `2 K` models, plus `(K E Ghat - C) / 2`, and this excess is
nonnegative. No stability is assumed and the sample size is arbitrary. In the library: `diff_moments`, `rounds_var`, `rounds_dhat`, `rounds_ghat`,
`cross_le`. -/
theorem two_rounds_read_their_variance {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K a b n L : ℕ) (hK : 2 ≤ K) (ha : 2 ≤ a) (hb : b = K * a) (hn : n = K * b) (hL : L = (K - 1) * b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (f f' : Fin n → Fin K) (hf : ∀ k l, (univ.filter fun i => f i = k ∧ f' i = l).card = a)
    (e e' J J' d : (Fin n → Z) × 𝒰 → Fin n → ℝ)
    (he : ∀ ω i, e ω i = loss ω.2 ((univ.filter fun j => f j ≠ f i).val.map ω.1) (ω.1 i))
    (he' : ∀ ω i, e' ω i = loss ω.2 ((univ.filter fun j => f' j ≠ f' i).val.map ω.1) (ω.1 i))
    (hJ : ∀ ω i, J ω i = e ω i - ∫ ζ, loss ω.2 ((univ.filter fun j => f j ≠ f i).val.map ω.1) ζ ∂P)
    (hJ' : ∀ ω i, J' ω i = e' ω i - ∫ ζ, loss ω.2 ((univ.filter fun j => f' j ≠ f' i).val.map ω.1) ζ ∂P)
    (hd : ∀ ω i, d ω i = e ω i - e' ω i)
    (Rhat Rbar A₁₁ A₁₀ A₀₁ A₀₀ ghat Dhat Ghat Vhat : (Fin n → Z) × 𝒰 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ i, e ω i + ∑ i, e' ω i) / (2 * n))
    (hRbar : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ω.2 ((univ.filter fun j => f j ≠ k).val.map ω.1) ζ ∂P
      + ∑ k, ∫ ζ, loss ω.2 ((univ.filter fun j => f' j ≠ k).val.map ω.1) ζ ∂P) / (2 * K))
    (C : ℝ) (hC : C = (∑ i, ∑ j with f j ≠ f i, ∫ ω, J ω i * J ω j ∂(Measure.pi fun _ => P).prod ν) / n)
    (h₁₁ : ∀ ω, A₁₁ ω = (∑ p : Fin n × Fin n with f p.1 ≠ f p.2 ∧ f' p.1 ≠ f' p.2, d ω p.1 * d ω p.2)
      / (univ.filter fun p : Fin n × Fin n => f p.1 ≠ f p.2 ∧ f' p.1 ≠ f' p.2).card)
    (h₁₀ : ∀ ω, A₁₀ ω = (∑ p : Fin n × Fin n with f p.1 ≠ f p.2 ∧ f' p.1 = f' p.2, d ω p.1 * d ω p.2)
      / (univ.filter fun p : Fin n × Fin n => f p.1 ≠ f p.2 ∧ f' p.1 = f' p.2).card)
    (h₀₁ : ∀ ω, A₀₁ ω = (∑ p : Fin n × Fin n with f p.1 = f p.2 ∧ f' p.1 ≠ f' p.2, d ω p.1 * d ω p.2)
      / (univ.filter fun p : Fin n × Fin n => f p.1 = f p.2 ∧ f' p.1 ≠ f' p.2).card)
    (h₀₀ : ∀ ω, A₀₀ ω = (∑ p : Fin n × Fin n with p.1 ≠ p.2 ∧ f p.1 = f p.2 ∧ f' p.1 = f' p.2, d ω p.1 * d ω p.2)
      / (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ f p.1 = f p.2 ∧ f' p.1 = f' p.2).card)
    (hghat : ∀ ω, ghat ω = -(A₁₁ ω - A₁₀ ω - A₀₁ ω + A₀₀ ω) / 2)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i with f i = k, (e ω i - (∑ j with f j = k, e ω j) / b) ^ 2) / (b - 1)
      + ∑ k, (∑ i with f' i = k, (e' ω i - (∑ j with f' j = k, e' ω j) / b) ^ 2) / (b - 1)) / (2 * K))
    (hGhat : ∀ ω, Ghat ω = (∑ k, ∑ l, (∑ i with f i = k ∧ f' i = l, (d ω i - (∑ j with f j = k ∧ f' j = l, d ω j) / a) ^ 2) / (a - 1) / 2) / K ^ 2)
    (hVhat : ∀ ω, Vhat ω = Dhat ω + (K - 1) / 2 * Ghat ω + n * (1 - 1 / K) ^ 2 / 2 * ghat ω) :
    Integrable Vhat ((Measure.pi fun _ => P).prod ν) ∧
    (∀ i j, f i ≠ f j → f' i ≠ f' j →
      ∫ ω, J ω i * J' ω j ∂(Measure.pi fun _ => P).prod ν = ∫ ω, ghat ω ∂(Measure.pi fun _ => P).prod ν) ∧
    ∫ ω, Vhat ω ∂(Measure.pi fun _ => P).prod ν = Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); (Measure.pi fun _ => P).prod ν]
      + (K * ∫ ω, Ghat ω ∂(Measure.pi fun _ => P).prod ν - C) / 2 ∧
    0 ≤ (K * ∫ ω, Ghat ω ∂(Measure.pi fun _ => P).prod ν - C) / 2 := by
  subst hb hL
  have hs : SqAt loss P ν ((K - 1) * (K * a)) := ⟨hmeas, hsq⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin 2 → Fin n → Fin K, F = ![f, f'] := ⟨_, rfl⟩
  have F0 : F 0 = f := by rw [hF]; rfl
  have F1 : F 1 = f' := by rw [hF]; rfl
  have hB : Balanced F a := by
    intro r s hrs k l
    unfold cell
    fin_cases r <;> fin_cases s
    · exact absurd rfl hrs
    · show (univ.filter fun j => F 0 j = k ∧ F 1 j = l).card = a
      rw [F0, F1]; exact hf k l
    · show (univ.filter fun j => F 1 j = k ∧ F 0 j = l).card = a
      rw [F0, F1, ← hf l k]
      exact congrArg Finset.card (Finset.filter_congr fun j _ => and_comm)
    · exact absurd rfl hrs
  have e0 : ∀ ω i, e ω i = ls loss F 0 i ω := fun ω i => by rw [he, ← F0]; rfl
  have e1 : ∀ ω i, e' ω i = ls loss F 1 i ω := fun ω i => by rw [he', ← F1]; rfl
  have hnr : (n : ℝ) = K * (K * a) := by rw [hn]; push_cast; ring
  have hn0 : (n : ℝ) ≠ 0 := by
    rw [hn]; exact_mod_cast (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)) : 0 < K * (K * a)).ne'
  have ap0 : ∀ i j, apart F i j 0 = if f i = f j then 0 else 1 := fun i j => by unfold apart; rw [F0]
  have ap1 : ∀ i j, apart F i j 1 = if f' i = f' j then 0 else 1 := fun i j => by unfold apart; rw [F1]
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = recip loss P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)) := ⟨_, rfl⟩
  -- the four averages
  obtain ⟨A, B, hM⟩ := diff_moments hs hB
  rw [← hγ] at hM
  have ed : ∀ ω i, d ω i = ls loss F 0 i ω - ls loss F 1 i ω := fun ω i => by rw [hd, e0, e1]
  let k : Fin K := ⟨0, by omega⟩
  let l : Fin K := ⟨1, by omega⟩
  have hkl : k ≠ l := fun e => by have := congrArg Fin.val e; simp [k, l] at this
  obtain ⟨i₀, hi₀, j₀, hj₀, hne⟩ := Finset.one_lt_card.1 (show 1 < (univ.filter fun i => f i = k ∧ f' i = k).card by rw [hf]; omega)
  obtain ⟨i₁, hi₁⟩ : (univ.filter fun i => f i = l ∧ f' i = l).Nonempty := Finset.card_pos.1 (by rw [hf]; omega)
  obtain ⟨i₂, hi₂⟩ : (univ.filter fun i => f i = l ∧ f' i = k).Nonempty := Finset.card_pos.1 (by rw [hf]; omega)
  obtain ⟨i₃, hi₃⟩ : (univ.filter fun i => f i = k ∧ f' i = l).Nonempty := Finset.card_pos.1 (by rw [hf]; omega)
  have m0 := (Finset.mem_filter.1 hi₀).2
  have m0' := (Finset.mem_filter.1 hj₀).2
  have m1 := (Finset.mem_filter.1 hi₁).2
  have m2 := (Finset.mem_filter.1 hi₂).2
  have m3 := (Finset.mem_filter.1 hi₃).2
  obtain ⟨a1, a1'⟩ := avg_mean (μ := (Measure.pi fun _ : Fin n => P).prod ν) (c := A + 2 * B - 2 * γ)
    (S := univ.filter fun p : Fin n × Fin n => f p.1 ≠ f p.2 ∧ f' p.1 ≠ f' p.2) (g := fun p ω => d ω p.1 * d ω p.2)
    ⟨(i₀, i₁), by simp [m0.1, m0.2, m1.1, m1.2, hkl]⟩
    (fun p hp => by simp only [ed]; exact (hM p.1 p.2 fun e => (Finset.mem_filter.1 hp).2.1 (by rw [e])).1)
    (fun p hp => by
      have hp' := (Finset.mem_filter.1 hp).2
      simp only [ed]
      rw [(hM p.1 p.2 fun e => hp'.1 (by rw [e])).2, ap0, ap1, ite_eq_right hp'.1, ite_eq_right hp'.2]; ring)
  obtain ⟨a2, a2'⟩ := avg_mean (μ := (Measure.pi fun _ : Fin n => P).prod ν) (c := A + B)
    (S := univ.filter fun p : Fin n × Fin n => f p.1 ≠ f p.2 ∧ f' p.1 = f' p.2) (g := fun p ω => d ω p.1 * d ω p.2)
    ⟨(i₀, i₂), by simp [m0.1, m0.2, m2.1, m2.2, hkl]⟩
    (fun p hp => by simp only [ed]; exact (hM p.1 p.2 fun e => (Finset.mem_filter.1 hp).2.1 (by rw [e])).1)
    (fun p hp => by
      have hp' := (Finset.mem_filter.1 hp).2
      simp only [ed]
      rw [(hM p.1 p.2 fun e => hp'.1 (by rw [e])).2, ap0, ap1, ite_eq_right hp'.1, ite_eq_left hp'.2]; ring)
  obtain ⟨a3, a3'⟩ := avg_mean (μ := (Measure.pi fun _ : Fin n => P).prod ν) (c := A + B)
    (S := univ.filter fun p : Fin n × Fin n => f p.1 = f p.2 ∧ f' p.1 ≠ f' p.2) (g := fun p ω => d ω p.1 * d ω p.2)
    ⟨(i₀, i₃), by simp [m0.1, m0.2, m3.1, m3.2, hkl]⟩
    (fun p hp => by simp only [ed]; exact (hM p.1 p.2 fun e => (Finset.mem_filter.1 hp).2.2 (by rw [e])).1)
    (fun p hp => by
      have hp' := (Finset.mem_filter.1 hp).2
      simp only [ed]
      rw [(hM p.1 p.2 fun e => hp'.2 (by rw [e])).2, ap0, ap1, ite_eq_left hp'.1, ite_eq_right hp'.2]; ring)
  obtain ⟨a4, a4'⟩ := avg_mean (μ := (Measure.pi fun _ : Fin n => P).prod ν) (c := A)
    (S := univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ f p.1 = f p.2 ∧ f' p.1 = f' p.2) (g := fun p ω => d ω p.1 * d ω p.2)
    ⟨(i₀, j₀), by simp [m0.1, m0.2, m0'.1, m0'.2, hne]⟩
    (fun p hp => by simp only [ed]; exact (hM p.1 p.2 (Finset.mem_filter.1 hp).2.1).1)
    (fun p hp => by
      have hp' := (Finset.mem_filter.1 hp).2
      simp only [ed]
      rw [(hM p.1 p.2 hp'.1).2, ap0, ap1, ite_eq_left hp'.2.1, ite_eq_left hp'.2.2]; ring)
  simp only [← h₁₁] at a1 a1'
  simp only [← h₁₀] at a2 a2'
  simp only [← h₀₁] at a3 a3'
  simp only [← h₀₀] at a4 a4'
  have iS : Integrable (fun ω => A₁₁ ω - A₁₀ ω - A₀₁ ω + A₀₀ ω) ((Measure.pi fun _ => P).prod ν) := ((a1.sub a2).sub a3).add a4
  have G1 : Integrable ghat ((Measure.pi fun _ => P).prod ν) := by rw [funext hghat]; exact iS.neg.div_const _
  have G2 : ∫ ω, ghat ω ∂(Measure.pi fun _ => P).prod ν = γ := by
    simp only [hghat]
    rw [integral_div, integral_neg, Ladder.integral_comb4 a1 a2 a3 a4, a1', a2', a3', a4']; ring
  -- the two other readings
  obtain ⟨d1, d2⟩ := rounds_dhat hs hB le_rfl (by omega) ha
  simp only [← dhat_plain hB le_rfl] at d1 d2
  have eD : ∀ ω, Dhat ω = (∑ r, ∑ k, (∑ i with F r i = k, (ls loss F r i ω - (∑ j with F r j = k, ls loss F r j ω) / (K * a : ℕ)) ^ 2)
      / ((K * a : ℕ) - 1)) / ((2 : ℕ) * K) := fun ω => by
    rw [hDhat, Fin.sum_univ_two]
    simp only [e0, e1, F0, F1, Nat.cast_ofNat]
  simp only [← eD] at d1 d2
  obtain ⟨g1, g2⟩ := cells_mean (r := 0) (s := 1) hs hB le_rfl ha one_ne_zero
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have eG : ∀ ω, Ghat ω = (∑ k, ∑ l, svar (cell F 0 1 k l) (fun p => loss ω.2 ((tr F 0 k).val.map ω.1) (ω.1 p)
      - loss ω.2 ((tr F 1 l).val.map ω.1) (ω.1 p)) / 2) / K ^ 2 := fun ω => by
    simp only [← cell_plain hB ω one_ne_zero, ← ed, F0, F1]
    exact hGhat ω
  have iG : Integrable Ghat ((Measure.pi fun _ => P).prod ν) := by rw [funext eG]; exact g1.div_const _
  have vG : ∫ ω, Ghat ω ∂(Measure.pi fun _ => P).prod ν = ov loss P ν ((K - 1) * (K * a)) ((K - 1) * (K * a))
      - ov loss P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)) := by
    simp only [eG]; rw [integral_div, g2]; field_simp
  have eJ : ∀ i ω, J ω i = held loss P (tr F 0 (F 0 i)) i ω := fun i ω => by rw [hJ, he, F0, ← F0]; unfold held gl; rfl
  have eJ' : ∀ i ω, J' ω i = held loss P (tr F 1 (F 1 i)) i ω := fun i ω => by rw [hJ', he', ← F1]; unfold held gl; rfl
  have eC : C = ((K - 1) * (K * a) : ℕ) * recip loss P ν ((K - 1) * (K * a)) ((K - 2) * (K * a)) := by
    have := cross_rows hs hB le_rfl 0
    rw [← hnr, F0] at this
    rw [hC]; simp only [eJ, F0]; rw [this]; field_simp
  have v := rounds_var hs hB le_rfl (by omega) (by omega)
  rw [← hnr, ← hγ, shared_cast_n (by omega) hnr] at v
  obtain ⟨t1, t2, t3, -⟩ := total (V := Vhat) (Q := n * (1 - 1 / K) ^ 2) (k := (K : ℝ)) (r := ((2 : ℕ) : ℝ)) (by norm_num) d1 iG G1 d2 vG G2
    v (cross_le hs hK (by omega))
    (fun ω => by rw [hVhat]; push_cast; ring)
  rw [← eC, Nat.cast_ofNat] at t2 t3
  have eF : (fun ω => √(n : ℝ) * (Rhat ω - Rbar ω)) = fun ω : (Fin n → Z) × 𝒰 =>
      √(n : ℝ) * ((∑ r, ∑ i, loss ω.2 ((tr F r (F r i)).val.map ω.1) (ω.1 i)) / ((2 : ℕ) * n)
        - (∑ r, ∑ k, rk loss P (tr F r k) ω) / ((2 : ℕ) * K)) := funext fun ω => by
    rw [hRhat, hRbar, Fin.sum_univ_two, Fin.sum_univ_two, Nat.cast_ofNat]
    simp only [e0, e1, ← F0, ← F1]; rfl
  rw [eF]
  refine ⟨t1, fun i j hi hj => ?_, t2, t3⟩
  rw [G2, hγ]
  simp only [eJ, eJ']
  exact Reciprocity.pair_eq hs (hB.tr_card le_rfl _ _) (hB.tr_card le_rfl _ _) notMem_tr notMem_tr (mem_tr.2 (by rw [F0]; exact Ne.symm hi))
    (mem_tr.2 (by rw [F1]; exact hj)) (hB.shared le_rfl zero_ne_one _ _)

end DoubleDifference
