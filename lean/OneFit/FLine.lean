import BlindFit.Final
import OneFit.FRatio
/-! # The dividing line: fits chosen in advance, however many, against one fit chosen after a look

One class of learners is used throughout. After the held-out losses of one fold have been seen, one more fit gives the ratio of the two
parts of the variance. This fit can take the place of the last fold model, so `K` fits in total are enough. If all training sets are
fixed before a model has been seen, the `K` fold models together with any number of further models are not enough. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset Filter Topology
open BlindFit (Tab look unifPt seen)

namespace OneFit
universe u

section Models
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- **Only `K` models are used.** The reading and the within-fold part from the folds other than `q` are determined by the `K - 1`
models of the folds other than `q` and by the one model of fold `q` that is trained without the selected group. The model of fold `q`
from the `K`-fold run does not occur. The group is determined by the losses of the model of fold `k` and by the random numbers. -/
theorem uses_K_models {A A' : CVNet.CVArray Z K b} {s M : ℝ} {h : ℕ} {k q : Fin K} (hkq : k ≠ q) {x : CVNet.Pt K b → Z} {t : Fin b → ℝ}
    (h1 : ∀ l, l ≠ q → A.φ x l ∅ = A'.φ x l ∅)
    (h2 : A.φ x q ((EchoFit.pick (incls A s M h k x) t).map (EchoFit.emb k))
      = A'.φ x q ((EchoFit.pick (incls A s M h k x) t).map (EchoFit.emb k))) :
    Cone A s M h k q x t = Cone A' s M h k q x t ∧ withinOff A q x = withinOff A' q x := by
  have e1 : ∀ l, l ≠ q → ∀ i, A.loss x (l, i) ∅ = A'.loss x (l, i) ∅ := fun l hl i => congrFun (h1 l hl) (x (l, i))
  have e2 : incls A s M h k x = incls A' s M h k x := funext fun i => by unfold incls; rw [e1 k hkq i]
  rw [e2] at h2
  refine ⟨?_, ?_⟩
  · have e3 : ∀ i, EchoFit.cross A x q k (EchoFit.pick (incls A' s M h k x) t) i
        = EchoFit.cross A' x q k (EchoFit.pick (incls A' s M h k x) t) i := fun i => congrFun h2 (x (q, i))
    have e4 : ∀ i, back A x q k (EchoFit.pick (incls A' s M h k x) t) i
        = back A' x q k (EchoFit.pick (incls A' s M h k x) t) i := fun i => congrFun h2 (x (k, i))
    unfold Cone
    simp only [e2, reading, e3, e4, e1 k hkq]
  · unfold withinOff
    refine congrArg (· / ((K : ℝ) - 1)) (Finset.sum_congr rfl fun l hl => ?_)
    unfold foldVar
    simp only [e1 l (Finset.ne_of_mem_erase hl)]

/-- A learner whose model is a function of the multiset of its training points treats all folds alike. -/
theorem foldSymmetric_of_train (A : CVNet.CVArray Z K b) (train : Multiset Z → Z → ℝ)
    (hA : ∀ (x : CVNet.Pt K b → Z) (k : Fin K) (ζ : Z),
      A.φ x k ∅ ζ = train ((univ.filter fun p : CVNet.Pt K b => p.1 ≠ k).val.map x) ζ) : EchoFit.FoldSymmetric A := by
  intro σ x k ζ
  rw [hA, hA]
  congr 1
  have h : (univ.filter fun p : CVNet.Pt K b => p.1 ≠ σ k)
      = (univ.filter fun p : CVNet.Pt K b => p.1 ≠ k).map (EchoFit.BlkD.relabel b σ).toEmbedding := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    exact not_congr (Equiv.symm_apply_eq σ).symm
  rw [h, Finset.map_val, Multiset.map_map]
  rfl

end Models

/-- Tables bounded by `ℓ` are bounded by every larger number. -/
def widen {Z : Type u} [MeasurableSpace Z] {K b m : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} {A₀ c₀ Cω ℓ ℓ' : ℝ}
    (T : EchoFit.DeletionTablesUpTo A P A₀ c₀ Cω ℓ m) (h : ℓ ≤ ℓ') : EchoFit.DeletionTablesUpTo A P A₀ c₀ Cω ℓ' m where
  good := T.good
  measurable_good := T.measurable_good
  bdd := T.bdd
  prob := T.prob
  entry := fun x hx p j B hpj hB => (T.entry x hx p j B hpj hB).trans (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _))
  first := fun x hx k B hB c => (T.first x hx k B hB c).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith [T.one_le]) h 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  second := fun x hx k B hB c => (T.second x hx k B hB c).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith [T.one_le]) h 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  one_le := T.one_le.trans h
  log_le := T.log_le.trans (pow_le_pow_left₀ (by linarith [T.one_le]) h 2)
  nondeg := T.nondeg

/-- The learners of the class treat all folds alike. -/
theorem equalFolds_look {N K b : ℕ} [NeZero N] (G : Tab N) : EqualFolds (look K b G) (unifPt N) := by
  refine equalFolds_of_foldSymmetric _ _ (foldSymmetric_of_train (look K b G)
    (fun S ζ => Real.sin ((S.map (G ζ)).sum / √((K : ℝ) * b))) fun x k ζ => ?_)
  show Real.sin (BlindFit.fit ((K : ℝ) * b) G (BlindFit.rows x k ∅) ζ) = _
  rw [BlindFit.fit_rows, Multiset.map_map]
  simp only [Finset.notMem_empty, not_false_eq_true, and_true]
  rfl

/-- **The dividing line.** For every bound `M₀` there is one class of learners with bounded deletion tables, such that:
* (last of `K`) `K` fits in total are enough if the training set of the last one is chosen after the losses of fold `k` have been seen;
* (one more) the same with one fit after a complete `K`-fold run;
* (two more) the same with two more fits, the second chosen after the first;
* (preset) for all `M ≤ M₀`, every rule that chooses `M` further training sets from the data and the coins, and every estimator that
  sees all `K + M` models, there is a learner in the class for which the ratio is missed by `1 / (5 (K + M))` with probability at least
  `39 / 100`. The case `M = 0` is the `K`-fold run alone. -/
def Line (K : ℕ) (s : ℝ) : Prop := ∃ (C : ℝ) (b₀ : ℕ), ∀ b : ℕ, b₀ ≤ b → ∀ M₀ : ℕ,
  ∃ (N : ℕ) (_ : NeZero N) (𝓛 : Set (Tab N)),
    (∀ G ∈ 𝓛, 1 / 4 ≤ (look K b G).Dn (unifPt N)) ∧
    (∀ G ∈ 𝓛, Nonempty (EchoFit.DeletionTablesUpTo (look K b G) (unifPt N) 1 (1 / 4) 1
        (C * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) b) ∧ EchoFit.EqualPairs (look K b G) (unifPt N)) ∧
    (∀ G ∈ 𝓛, ∀ k q : Fin K, k ≠ q → ∀ t : ℝ, 0 < t →
      ((CVNet.sampleLaw K b (unifPt N)).prod (dice b)).real
          {y | t < |Cone (look K b G) s 1 (size K b) k q y.1 y.2 / withinOff (look K b G) q y.1
            - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|}
        ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * (1 + 1 / t)) ∧
    (∀ G ∈ 𝓛, ∀ k q : Fin K, k ≠ q → ∀ t : ℝ, 0 < t →
      ((CVNet.sampleLaw K b (unifPt N)).prod (dice b)).real
          {y | t < |Cone (look K b G) s 1 (size K b) k q y.1 y.2 / (look K b G).Dhat y.1
            - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|}
        ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * (1 + 1 / t)) ∧
    (∀ G ∈ 𝓛, ∀ k q : Fin K, k ≠ q → ∀ t : ℝ, 0 < t →
      ((CVNet.sampleLaw K b (unifPt N)).prod (EchoFit.diceLaw b)).real
          {y | t < |EchoFit.Chat (look K b G) (Nat.sqrt b) k q y.1 y.2 / (look K b G).Dhat y.1
            - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|}
        ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ) * (1 + 1 / t)) ∧
    ∀ M : ℕ, M ≤ M₀ → ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Fin N → ℝ), Measurable plan →
      ∀ est : ((CVNet.Pt K b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) → ℝ, Measurable est →
      ∃ G ∈ 𝓛, 39 / 100 ≤ ((CVNet.sampleLaw K b (unifPt N)).prod ν).real
        {y | 1 / (5 * ((K : ℝ) + M)) ≤ |est (seen G plan y)
          - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|}

/-- **The dividing line from the mean error of one reading.** The class of learners is the one of the theorem on two more fits. -/
theorem one_fit_beats_every_schedule_of {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hP : PairMean.{0} K s 1 1) : Line K s := by
  obtain ⟨C₁, b₁, h₁⟩ := BlindFit.headlineUpTo K hK
  obtain ⟨C₂, b₂, hC₂, h₂⟩ := ratio_rate_one.{0} hK (c₀ := 1 / 4) (by norm_num) hP C₁
  refine ⟨max C₁ C₂, max (max b₁ b₂) 1, fun b hb M₀ => ?_⟩
  have hb1 : b₁ ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hb2 : b₂ ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hb3 : 1 ≤ b := (le_max_right _ _).trans hb
  obtain ⟨N, hN, 𝓛, g0, g1, g2, g3⟩ := h₁ b hb1 M₀
  have hL := EchoFit.BlkD.one_le_logE (K := K) (b := b) (by omega) hb3
  have up : ∀ G ∈ 𝓛, ∀ k q : Fin K, k ≠ q → ∀ t : ℝ, 0 < t →
      C₂ * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * (1 + 1 / t)
        ≤ max C₁ C₂ * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * (1 + 1 / t) :=
    fun G _ k q _ t ht => by gcongr; exact le_max_right _ _
  refine ⟨N, hN, 𝓛, g0, fun G hG => ⟨?_, (g1 G hG).2⟩, fun G hG k q hkq t ht => ?_, fun G hG k q hkq t ht => ?_,
    fun G hG k q hkq t ht => ?_, g3⟩
  · obtain ⟨T⟩ := (g1 G hG).1
    have hle : C₁ * √(Real.log (Real.exp 1 * ((K : ℝ) * b))) ≤ max C₁ C₂ * √(Real.log (Real.exp 1 * ((K : ℝ) * b))) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    exact ⟨widen T hle⟩
  · exact ((h₂ (Fin N) (unifPt N) b (look K b G) hb2 (g1 G hG).1 (g1 G hG).2 k q hkq t ht).2 (equalFolds_look G)).trans
      (up G hG k q hkq t ht)
  · exact (h₂ (Fin N) (unifPt N) b (look K b G) hb2 (g1 G hG).1 (g1 G hG).2 k q hkq t ht).1.trans (up G hG k q hkq t ht)
  · refine (g2 G hG k q hkq t ht).trans ?_
    gcongr
    exact le_max_left _ _

end OneFit
