import OneFit.FTwoLine
import EchoFit.Limit
/-! # The dividing line as a comparison of rules

A rule sees the data and independent coins, chooses training sets, sees the trained models and returns a number. It does not know the
learner; it only knows that the learner belongs to a class `𝓛`.
* A rule with a look trains two models. It sees the model of fold `k` before it chooses the second training set (`first`, `second`).
* A rule without a look chooses all training sets before it has seen a model. It may train any number `M` of models, and it is given the `K`
  models of the folds as well (`BlindFit.seen`).

`look_beats_schedule`: for every accuracy `ε` one rule with two fits is within `ε` of the ratio of the two parts of the variance, with
probability at least `1 - ε`, for every learner of the class. Every rule with one fit, and every rule without a look, fails for some learner of
the class. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset Filter Topology
open BlindFit (Tab look unifPt seen fit rows)

namespace OneFit

section Rules
variable {N K b : ℕ} {𝒰 : Type}

/-- What is known after the first fit: the data, the coins and the model of fold `k`. -/
noncomputable def first (G : Tab N) (k : Fin K) (y : (CVNet.Pt K b → Fin N) × 𝒰) : ((CVNet.Pt K b → Fin N) × 𝒰) × (Fin N → ℝ) :=
  (y, fit ((K : ℝ) * b) G (rows y.1 k ∅))

/-- What is known after the second fit. Its training set is chosen by the rule `next` from what is known after the first fit. -/
noncomputable def second (G : Tab N) (k : Fin K) (next : ((CVNet.Pt K b → Fin N) × 𝒰) × (Fin N → ℝ) → Fin N → ℝ)
    (y : (CVNet.Pt K b → Fin N) × 𝒰) : (((CVNet.Pt K b → Fin N) × 𝒰) × (Fin N → ℝ)) × (Fin N → ℝ) :=
  (first G k y, fit ((K : ℝ) * b) G (next (first G k y)))

end Rules

namespace BlkF
variable {N K b : ℕ}

/-- What is known after the first fit, with one uniform number for each position in a fold as coins. -/
abbrev Known (N K b : ℕ) : Type := ((CVNet.Pt K b → Fin N) × (Fin b → ℝ)) × (Fin N → ℝ)

theorem measurable_at {Ω : Type*} [MeasurableSpace Ω] {v : Ω → Fin N → ℝ} {a : Ω → Fin N} (hv : Measurable v) (ha : Measurable a) :
    Measurable fun ω => v ω (a ω) := by
  have e : (fun ω => v ω (a ω)) = fun ω => ∑ c, if a ω = c then v ω c else 0 := funext fun ω => by simp
  rw [e]
  exact Finset.measurable_sum _ fun c _ => Measurable.ite (ha (measurableSet_singleton c)) ((measurable_pi_apply c).comp hv)
    measurable_const

/-- The reading of a random table with a selected group is measurable. -/
theorem measurable_reading {Ω : Type*} [MeasurableSpace Ω] (s M : ℝ) (K h : ℕ) {b : ℕ} {old new back u : Ω → Fin b → ℝ}
    (m1 : ∀ i, Measurable fun ω => old ω i) (m2 : ∀ i, Measurable fun ω => new ω i) (m3 : ∀ i, Measurable fun ω => back ω i)
    (m4 : ∀ i, Measurable fun ω => u ω i) :
    Measurable fun ω => reading s M K h (old ω) (new ω) (back ω) (EchoFit.pick (fun i => incl s M b h (old ω i)) (u ω)) := by
  have m5 : ∀ i, Measurable fun ω => incl s M b h (old ω i) := fun i => by
    unfold incl
    exact measurable_const.add (measurable_const.mul (m1 i))
  refine EchoFit.measurable_pick (p := fun ω i => incl s M b h (old ω i)) (u := u) m5 m4
    (F := fun ω D => reading s M K h (old ω) (new ω) (back ω) D) fun D => ?_
  have e1 : Measurable fun ω => (∑ j, new ω j) / (b : ℝ) := (Finset.measurable_sum _ fun j _ => m2 j).div_const _
  have e2 : Measurable fun ω => (∑ i, old ω i) / (b : ℝ) := (Finset.measurable_sum _ fun i _ => m1 i).div_const _
  have e3 : Measurable fun ω => (∑ i ∈ D, (back ω i - old ω i) / incl s M b h (old ω i)) / (b : ℝ) :=
    (Finset.measurable_sum _ fun i _ => ((m3 i).sub (m1 i)).div (m5 i)).div_const _
  exact measurable_const.mul ((e1.sub e2).sub e3)

/-- Held-out losses of fold `k`, computed from the first model. -/
noncomputable def oldLoss (k : Fin K) (ω : Known N K b) (i : Fin b) : ℝ := Real.sin (ω.2 (ω.1.1 (k, i)))

theorem measurable_oldLoss (k : Fin K) (i : Fin b) : Measurable fun ω : Known N K b => oldLoss k ω i :=
  Real.measurable_sin.comp (measurable_at measurable_snd ((measurable_pi_apply (k, i)).comp (measurable_fst.comp measurable_fst)))

theorem measurable_prob (s : ℝ) (h : ℕ) (k : Fin K) (i : Fin b) : Measurable fun ω : Known N K b => incl s 1 b h (oldLoss k ω i) := by
  unfold incl
  exact measurable_const.add (measurable_const.mul (measurable_oldLoss k i))

/-- The selected group of fold `k`. -/
noncomputable def group (s : ℝ) (h : ℕ) (k : Fin K) (ω : Known N K b) : Finset (Fin b) :=
  EchoFit.pick (fun i => incl s 1 b h (oldLoss k ω i)) ω.1.2

/-- **The rule for the second training set**: the data outside fold `q` without the selected group of fold `k`. -/
noncomputable def nextRule (s : ℝ) (h : ℕ) (k q : Fin K) (ω : Known N K b) : Fin N → ℝ :=
  rows ω.1.1 q ((group s h k ω).map (EchoFit.emb k))

/-- **The estimator**: the reading divided by the sample variance of the held-out losses of fold `k`. -/
noncomputable def estRule (s : ℝ) (h : ℕ) (k q : Fin K) (ω : Known N K b × (Fin N → ℝ)) : ℝ :=
  reading s 1 K h (oldLoss k ω.1) (fun j => Real.sin (ω.2 (ω.1.1.1 (q, j)))) (fun i => Real.sin (ω.2 (ω.1.1.1 (k, i)))) (group s h k ω.1)
    / ((∑ i, (oldLoss k ω.1 i - (∑ j, oldLoss k ω.1 j) / b) ^ 2) / ((b : ℝ) - 1))

theorem measurable_nextRule (s : ℝ) (h : ℕ) (k q : Fin K) : Measurable (nextRule (N := N) (b := b) s h k q) := by
  refine measurable_pi_iff.2 fun c => ?_
  have H := EchoFit.measurable_pick (X := Known N K b) (p := fun ω i => incl s 1 b h (oldLoss k ω i)) (u := fun ω => ω.1.2)
    (fun i => measurable_prob s h k i) (fun i => (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
    (F := fun ω D => rows ω.1.1 q (D.map (EchoFit.emb k)) c) fun D => by
      unfold rows
      have m1 : ∀ p : CVNet.Pt K b, Measurable fun ω : Known N K b => ω.1.1 p := fun p =>
        (measurable_pi_apply p).comp (measurable_fst.comp measurable_fst)
      exact Finset.measurable_sum _ fun p _ => Measurable.ite (m1 p (measurableSet_singleton c)) measurable_const measurable_const
  exact H

theorem measurable_estRule (s : ℝ) (h : ℕ) (k q : Fin K) : Measurable (estRule (N := N) (b := b) s h k q) := by
  have m1 : ∀ i : Fin b, Measurable fun ω : Known N K b × (Fin N → ℝ) => oldLoss k ω.1 i := fun i =>
    (measurable_oldLoss k i).comp measurable_fst
  have m2 : ∀ p : CVNet.Pt K b, Measurable fun ω : Known N K b × (Fin N → ℝ) => Real.sin (ω.2 (ω.1.1.1 p)) := fun p =>
    Real.measurable_sin.comp (measurable_at measurable_snd
      ((measurable_pi_apply p).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))))
  have m4 : ∀ i : Fin b, Measurable fun ω : Known N K b × (Fin N → ℝ) => (oldLoss k ω.1 i - (∑ j, oldLoss k ω.1 j) / b) ^ 2 := fun i =>
    ((m1 i).sub ((Finset.measurable_sum _ fun j _ => m1 j).div_const _)).pow_const 2
  have m5 : Measurable fun ω : Known N K b × (Fin N → ℝ) =>
      (∑ i, (oldLoss k ω.1 i - (∑ j, oldLoss k ω.1 j) / b) ^ 2) / ((b : ℝ) - 1) := (Finset.measurable_sum _ fun i _ => m4 i).div_const _
  exact (measurable_reading s 1 K h (old := fun ω : Known N K b × (Fin N → ℝ) => oldLoss k ω.1)
    (new := fun ω j => Real.sin (ω.2 (ω.1.1.1 (q, j)))) (back := fun ω i => Real.sin (ω.2 (ω.1.1.1 (k, i))))
    (u := fun ω => ω.1.1.2) m1 (fun j => m2 (q, j)) (fun i => m2 (k, i))
    (fun i => (measurable_pi_apply i).comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))).div m5

/-- The estimator returns the quotient of the theorem on two fits. -/
theorem estRule_second (s : ℝ) (h : ℕ) (k q : Fin K) (G : Tab N) (y : (CVNet.Pt K b → Fin N) × (Fin b → ℝ)) :
    estRule s h k q (second G k (nextRule s h k q) y) = Cone (look K b G) s 1 h k q y.1 y.2 / foldVar (look K b G) k y.1 := rfl

/-- `log^{3/2} (e n) / n^{1/5} → 0`. -/
theorem eventually_small {K : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ b : ℕ in atTop, Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) ≤ θ := by
  filter_upwards [(EchoFit.BlkD.log_pow_div 15 hK).eventually (ge_mem_nhds (pow_pos hθ 10)), eventually_gt_atTop 0] with b h1 hb
  have hb0 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hL := EchoFit.BlkD.one_le_logE hK hb
  have hn : (b : ℝ) ≤ (K : ℝ) * b := by nlinarith
  have e : (Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ)) ^ 10
      = Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 15 / ((K : ℝ) * b) ^ 2 := by
    rw [div_pow, ← Real.rpow_natCast (Real.log _ ^ (3 / 2 : ℝ)), ← Real.rpow_mul (by linarith),
      ← Real.rpow_natCast (((K : ℝ) * b) ^ (1 / 5 : ℝ)), ← Real.rpow_mul (by linarith), ← Real.rpow_natCast, ← Real.rpow_natCast]
    norm_num
  have h2 : Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 15 / ((K : ℝ) * b) ^ 2 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 15 / b :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith)
  exact (pow_le_pow_iff_left₀ (by positivity) hθ.le (by norm_num : (10 : ℕ) ≠ 0)).mp ((e.le.trans h2).trans h1)

end BlkF

open BlkF

/-- **Two fits with a look, against any number of fits without a look.** For every accuracy `ε`, all large fold sizes and every bound `M₀`
there is one class `𝓛` of learners with three properties.
* (two fits) For every pair of folds `k ≠ q` there are a rule for the second training set, which sees the data, the coins and the model of fold
  `k` and removes some points of fold `k` from the training set of fold `q`, and an estimator that sees these two models, such that for every
  learner of the class the ratio of the two parts of the variance is missed by more than `ε` with probability at most `ε`.
* (one fit) For every rule that trains a single model, there is a learner in the class for which the ratio is missed by at least
  `1 / (5 (K + 1))` with probability at least `39 / 100`.
* (schedule) For every `M ≤ M₀`, every rule that chooses `M` training sets from the data and the coins alone, and every estimator that sees
  these `M` models and the `K` models of the folds, there is a learner in the class for which the ratio is missed by at least `1 / (5 (K + M))`
  with probability at least `39 / 100`. -/
theorem look_beats_schedule {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) : ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ M₀ : ℕ,
    ∃ (N : ℕ) (_ : NeZero N) (𝓛 : Set (Tab N)),
      (∀ G ∈ 𝓛, 1 / 4 ≤ (look K b G).Dn (unifPt N)) ∧
      (∀ k q : Fin K, k ≠ q →
        ∃ (next : ((CVNet.Pt K b → Fin N) × (Fin b → ℝ)) × (Fin N → ℝ) → Fin N → ℝ)
          (est : (((CVNet.Pt K b → Fin N) × (Fin b → ℝ)) × (Fin N → ℝ)) × (Fin N → ℝ) → ℝ),
          Measurable next ∧ Measurable est ∧ (∀ ω, ∃ D : Finset (Fin b), next ω = rows ω.1.1 q (D.map (EchoFit.emb k))) ∧
          ∀ G ∈ 𝓛, ((CVNet.sampleLaw K b (unifPt N)).prod (dice b)).real
            {y | ε < |est (second G k next y) - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|} ≤ ε) ∧
      (∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin N → ℝ), Measurable plan →
        ∀ est : ((CVNet.Pt K b → Fin N) × 𝒰) × (Fin N → ℝ) → ℝ, Measurable est →
        ∃ G ∈ 𝓛, 39 / 100 ≤ ((CVNet.sampleLaw K b (unifPt N)).prod ν).real
          {y | 1 / (5 * ((K : ℝ) + 1)) ≤ |est (y, fit ((K : ℝ) * b) G (plan y))
            - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|}) ∧
      ∀ M : ℕ, M ≤ M₀ → ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Fin N → ℝ), Measurable plan →
        ∀ est : ((CVNet.Pt K b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) → ℝ, Measurable est →
        ∃ G ∈ 𝓛, 39 / 100 ≤ ((CVNet.sampleLaw K b (unifPt N)).prod ν).real
          {y | 1 / (5 * ((K : ℝ) + M)) ≤ |est (seen G plan y)
            - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|} := by
  obtain ⟨C, b₀, hC⟩ := two_fits_beat_every_schedule hK (s := 1 / 2) (by norm_num) (by norm_num)
  have hw : 0 < 1 + 1 / ε := by positivity
  have hc : 0 < |C| + 1 := by positivity
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.mp (eventually_small (K := K) (by omega)
    (show 0 < ε / ((|C| + 1) * (1 + 1 / ε)) by positivity))
  refine ⟨max b₀ (max b₁ 1), fun b hb M₀ => ?_⟩
  obtain ⟨N, hN, 𝓛, h1, h2, h3⟩ := hC b ((le_max_left _ _).trans hb) (max M₀ 1)
  refine ⟨N, hN, 𝓛, h1, fun k q hkq => ⟨nextRule (1 / 2) (size K b) k q, estRule (1 / 2) (size K b) k q,
    measurable_nextRule _ _ _ _, measurable_estRule _ _ _ _, fun ω => ⟨_, rfl⟩, fun G hG => ?_⟩, ?_,
    fun M hM => h3 M (hM.trans (le_max_left _ _))⟩
  · simp only [estRule_second]
    refine (h2 G hG k q hkq ε hε).trans ?_
    have h4 := hb₁ b (((le_max_left _ _).trans (le_max_right _ _)).trans hb)
    have hL := EchoFit.BlkD.one_le_logE (K := K) (b := b) (by omega) (((le_max_right _ _).trans (le_max_right _ _)).trans hb)
    obtain ⟨y, hy⟩ : ∃ y, y = Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by rw [hy]; positivity
    rw [← hy] at h4
    calc C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * (1 + 1 / ε) = C * y * (1 + 1 / ε) := by
          rw [hy]; ring
      _ ≤ (|C| + 1) * (ε / ((|C| + 1) * (1 + 1 / ε))) * (1 + 1 / ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul ((le_abs_self C).trans (by linarith)) h4 hy0 hc.le) hw.le
      _ = ε := by field_simp
  · intro 𝒰 _ ν _ plan hp est he
    obtain ⟨G, hG, h⟩ := h3 1 (le_max_right _ _) 𝒰 ν (fun y _ => plan y) (measurable_pi_iff.2 fun _ => hp) (fun ω => est (ω.1, ω.2.2 0))
      (he.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd))))
    refine ⟨G, hG, ?_⟩
    rw [Nat.cast_one] at h
    exact h

end OneFit
