import EchoFit.Rounds
import EchoFit.DEqual
import NetPrice.Sym
/-! # Two more fits are enough

The theorems for a general learner. `Reads` collects the conclusions: the interval with variance `D̂ + Ĉ` has the nominal
coverage and `D̂ + Ĉ` is close to the true variance; the estimate with a floor at zero and a cap `κ D̂` is never much too short
if the missing term is at most `κ` times the within-fold part, and it is exact if the missing term is not negative. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit
universe u
variable [Tuning]

section Algebra
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

omit [Tuning] in
/-- If all pairs of folds contribute equally, every pair contributes the missing term. -/
theorem Cn_eq_pairTarget (hK : 2 ≤ K) (hb : 0 < b) (A : CVNet.CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ}
    (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hE : EqualPairs A P) {k q : Fin K} (hkq : k ≠ q) :
    A.Cn P = pairTarget A P k q := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [Cn_of_equalPairs A P hM hE hkq]
  unfold pairTarget
  field_simp

omit [Tuning] in
/-- For every learner the missing term is at most `K - 1` times the within-fold part. -/
theorem Cn_le_mul (hK : 2 ≤ K) (hb : 1 ≤ b) (A : CVNet.CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ}
    (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) : A.Cn P ≤ ((K : ℝ) - 1) * A.Dn P := by
  obtain ⟨h1, h2⟩ := CVNet.s2_decomp hK hb P A hM
  linarith

omit [Tuning] in
/-- For every learner the true variance is at most `κ` times the within-fold part, for every `κ ≥ K`. -/
theorem s2_le_mul (hK : 2 ≤ K) (hb : 1 ≤ b) (A : CVNet.CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ}
    (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) {κ : ℝ} (hκ : (K : ℝ) ≤ κ) : A.s2 P ≤ κ * A.Dn P := by
  obtain ⟨_, h2⟩ := CVNet.s2_decomp hK hb P A hM
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h3 : 0 ≤ A.s2 P := mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  have h5 : 0 ≤ A.Dn P := by
    by_contra h6
    nlinarith [not_le.mp h6]
  exact h2.trans (mul_le_mul_of_nonneg_right hκ h5)

/-- The pairs of different folds, each counted once. -/
def foldPairs (K : ℕ) : Finset (Fin K × Fin K) := univ.filter fun p => p.1 < p.2

omit [Tuning] in
theorem sum_foldPairs {K : ℕ} (F : Fin K → Fin K → ℝ) (hF : ∀ k q, F k q = F q k) :
    ∑ p ∈ foldPairs K, F p.1 p.2 = (∑ k, ∑ q, if k = q then 0 else F k q) / 2 := by
  have e : ∀ k q : Fin K, (if k = q then 0 else F k q) = (if k < q then F k q else 0) + (if q < k then F k q else 0) := by
    intro k q
    rcases lt_trichotomy k q with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have swap : (∑ k : Fin K, ∑ q : Fin K, if q < k then F k q else 0) = ∑ k : Fin K, ∑ q : Fin K, if k < q then F k q else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => by rw [hF q k]
  simp only [e, Finset.sum_add_distrib]
  rw [swap]
  unfold foldPairs
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  ring

omit [Tuning] in
/-- There are `K (K - 1) / 2` pairs. -/
theorem card_foldPairs (K : ℕ) : ((foldPairs K).card : ℝ) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
  have h := sum_foldPairs (K := K) (fun _ _ => (1 : ℝ)) fun _ _ => rfl
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  have e : ∀ k q : Fin K, (if k = q then (0 : ℝ) else 1) = 1 - if k = q then 1 else 0 := fun k q => by split_ifs <;> norm_num
  simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

omit [Tuning] in
/-- The missing term is the average over the pairs of their contributions, for every learner. -/
theorem Cn_eq_average (hK : 2 ≤ K) (hb : 0 < b) (A : CVNet.CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ}
    (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) :
    A.Cn P = (∑ r : foldPairs K, pairTarget A P r.1.1 r.1.2) / Fintype.card (foldPairs K) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have h1 : (K : ℝ) ≠ 0 := by linarith
  have h2 : (K : ℝ) - 1 ≠ 0 := by linarith
  rw [Finset.sum_coe_sort (foldPairs K) fun p => pairTarget A P p.1 p.2, Fintype.card_coe, card_foldPairs]
  unfold pairTarget
  rw [Cn_eq_foldCov A P hM, ← Finset.mul_sum, sum_foldPairs _ (foldCov_comm A P)]
  field_simp

end Algebra

/-- **Two more fits are enough.** The learner may be any rule whose deletion tables stay bounded after up to `2h` points have
been removed, with pairs of folds that contribute equally. One pair of folds is read once, with group size
`30 log (e n) ≤ h ≤ a √n`. The error is `C (ℓ⁵ h^{-1/2})^{1/2} + C ℓ⁴ n^{-1/2}` for the coverage. -/
theorem two_more_fits {K : ℕ} (hK : 2 ≤ K) (a A₀ c₀ Cω κ₀ : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → EqualPairs A P →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) → ∀ k q : Fin K, k ≠ q →
        Reads A P (diceLaw b) (fun s => Chat A h k q s.1 s.2) κ₀ C (ℓ ^ 5 * (1 / √(h : ℝ))) (ℓ ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨C, hC0, hC⟩ := reads_all.{u} hK a A₀ c₀ Cω κ₀ hc
  exact ⟨C, hC0, fun Z _ P _ b h A ℓ hb T hE h1 h2 k q hkq =>
    (hC Z P b h A ℓ hb T h1 h2).1 k q hkq (Cn_eq_pairTarget hK (by omega) A P T.bdd hE hkq)⟩

/-- **More rounds.** Any number of rounds, with pairs of folds chosen in advance, repetitions allowed, and independent random
numbers: the average of the numbers `Ĉ` has the same guarantee with the same constant. -/
theorem more_rounds {K : ℕ} (hK : 2 ≤ K) (a A₀ c₀ Cω κ₀ : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → EqualPairs A P →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      ∀ (R : ℕ) (p : Fin R → Fin K × Fin K), 0 < R → (∀ r, (p r).1 ≠ (p r).2) →
        Reads A P (diceLawRounds (Fin R) b) (fun s => ChatAvg A h p s.1 s.2) κ₀ C (ℓ ^ 5 * (1 / √(h : ℝ)))
          (ℓ ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨C, hC0, hC⟩ := reads_all.{u} hK a A₀ c₀ Cω κ₀ hc
  refine ⟨C, hC0, fun Z _ P _ b h A ℓ hb T hE h1 h2 R p hR hp => ?_⟩
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  refine (hC Z P b h A ℓ hb T h1 h2).2 (Fin R) p hp ?_
  have hN : (0 : ℝ) < Fintype.card (Fin R) := by exact_mod_cast Fintype.card_pos
  rw [eq_div_iff hN.ne', Finset.sum_congr rfl fun r _ =>
    (Cn_eq_pairTarget hK (by omega) A P T.bdd hE (hp r)).symm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **`K (K - 1)` more fits are enough for every learner.** Nothing is assumed about symmetry: the learner may treat the
folds differently and may depend on the order of its training points. Each of the `K (K - 1) / 2` pairs of folds is read once
with two more fits, and `Ĉ` is the average of the readings. -/
theorem all_pairs {K : ℕ} (hK : 2 ≤ K) (a A₀ c₀ Cω κ₀ : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
        Reads A P (diceLawRounds (foldPairs K) b) (fun s => ChatAvg A h (fun r : foldPairs K => r.1) s.1 s.2) κ₀ C
          (ℓ ^ 5 * (1 / √(h : ℝ))) (ℓ ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨C, hC0, hC⟩ := reads_all.{u} hK a A₀ c₀ Cω κ₀ hc
  refine ⟨C, hC0, fun Z _ P _ b h A ℓ hb T h1 h2 => ?_⟩
  have : Nonempty (foldPairs K) :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr zero_lt_one⟩⟩⟩
  exact (hC Z P b h A ℓ hb T h1 h2).2 (foldPairs K) (fun r => r.1) (fun r => (Finset.mem_filter.mp r.2).2.ne)
    (Cn_eq_average hK (by omega) A P T.bdd)

/-- The default tuning constants. All theorems above and below hold for every choice. -/
noncomputable instance (priority := low) defaultTuning : Tuning := ⟨1 / 10, 9 / 10, by norm_num, by norm_num, by norm_num⟩

end EchoFit
