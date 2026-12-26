import CVNet.StableTraining.StableTrainingInterval
import EchoFit.DEqual
/-! # One gradient step in the proportional regime keeps the deletion tables bounded after any number of deletions

The training rules are those of `GDSpec`: the parameters meet a sample through a readout of bounded dimension, and the number of
parameters may be of the order of the sample size. Removing the points of `B` first is the same as training with the weights of
`B` set to zero. After one step the conditions `StableAt` on the data set do not involve the points that were removed, so the
bounds of the library for the tables hold for every `B` on one and the same event. -/

open MeasureTheory ProbabilityTheory Finset Module CVNet

namespace EchoFit
universe u v w

namespace BlkD

section
variable {Z : Type u} {Θ : Type v} {E : Type w} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- The same training rule with the weights of the points of `B` set to zero. -/
def muteGD (S : GDSpec Z Θ E K b) (B : Finset (Pt K b)) : GDSpec Z Θ E K b :=
  { S with wt := fun k t s => if s ∈ B then 0 else S.wt k t s }

variable (S : GDSpec Z Θ E K b)

theorem trainPts_union (k : Fin K) (B' B : Finset (Pt K b)) :
    GDSpec.trainPts k (B' ∪ B) = (GDSpec.trainPts k B').filter fun p => p ∉ B := by
  ext p
  simp only [GDSpec.trainPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_or]
  tauto

theorem trainPts_insert (k : Fin K) (B : Finset (Pt K b)) (j : Pt K b) :
    GDSpec.trainPts k (insert j B) = (GDSpec.trainPts k B).erase j := by
  ext p; simp only [GDSpec.trainPts, mem_filter, mem_univ, true_and, mem_erase, mem_insert]; tauto

theorem gsum_muteGD (B : Finset (Pt K b)) (x : Pt K b → Z) (k : Fin K) (B' : Finset (Pt K b)) (t : ℕ) (θ : Θ) :
    (muteGD S B).gsum x k B' t θ = S.gsum x k (B' ∪ B) t θ := by
  unfold GDSpec.gsum
  rw [trainPts_union, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p ∈ B <;> simp [h, muteGD]

/-- Removing the points of `B` first is the same as training with their weights set to zero. -/
theorem run_muteGD (B : Finset (Pt K b)) (x : Pt K b → Z) (k : Fin K) (B' : Finset (Pt K b)) (t : ℕ) :
    (muteGD S B).run x k B' t = S.run x k (B' ∪ B) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [GDSpec.run, ih, gsum_muteGD]; rfl

theorem par_muteGD (B : Finset (Pt K b)) (x : Pt K b → Z) (k : Fin K) (B' : Finset (Pt K b)) (t : ℕ) :
    (muteGD S B).par x k B' t = S.par x k (B' ∪ B) t := congrArg Prod.fst (run_muteGD S B x k B' t)

theorem loss_muteGD (T : ℕ) (B : Finset (Pt K b)) (x : Pt K b → Z) (p : Pt K b) (B' : Finset (Pt K b)) :
    ((muteGD S B).toCV T).loss x p B' = (S.toCV T).loss x p (B' ∪ B) := by
  show S.score (x p) (S.read (x p) ((muteGD S B).par x p.1 B' T)) = S.score (x p) (S.read (x p) (S.par x p.1 (B' ∪ B) T))
  rw [par_muteGD]

variable {S} {A ϱ Λ τ : ℝ}

theorem plainGD_muteGD (h : S.PlainGD A) (hA : 0 ≤ A) (B : Finset (Pt K b)) : (muteGD S B).PlainGD A where
  mom_zero := h.mom_zero
  ext_zero := h.ext_zero
  lr_nonneg := h.lr_nonneg
  wt_le := fun k t s => by
    show |if s ∈ B then 0 else S.wt k t s| ≤ A
    by_cases hs : s ∈ B
    · simp only [hs, ite_true, abs_zero]; exact hA
    · simp only [hs, ite_false]; exact h.wt_le k t s
  grad_smooth := h.grad_smooth
  grad_le := h.grad_le
  score_smooth := h.score_smooth
  score_le := h.score_le

/-- During one step nothing is amplified. -/
theorem transition_one (S : GDSpec Z Θ E K b) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) :
    S.transition x k B (0 + 1) 1 = ContinuousLinearMap.id ℝ Θ := by
  simp [GDSpec.transition]

/-- The effect of removing `j` on the parameters after one step does not depend on what has been removed before. -/
theorem par_one_sub (hS : S.PlainGD A) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) {j : Pt K b}
    (hj : j ∈ GDSpec.trainPts k B) : S.par x k B 1 - S.par x k (insert j B) 1
      = -(S.lr 0 • ((((K : ℝ) - 1) * b)⁻¹ • (S.wt k 0 j •
          (ContinuousLinearMap.adjoint (S.read (x j))) (S.grad (x j) (S.read (x j) (S.init k)))))) := by
  have e : ∀ B, S.par x k B 1 = S.keep 0 • S.init k - S.lr 0 • S.gsum x k B 0 (S.init k) := fun B =>
    StableTraining.par_succ hS x k B 0
  have h1 := Finset.add_sum_erase (GDSpec.trainPts k B) (fun s => S.wt k 0 s •
    (ContinuousLinearMap.adjoint (S.read (x s))) (S.grad (x s) (S.read (x s) (S.init k)))) hj
  rw [e, e]
  unfold GDSpec.gsum
  rw [trainPts_insert, ← h1, smul_add, smul_add]
  abel

/-- **After one step the conditions on the data set do not involve the points removed before.** -/
theorem stableAt_muteGD (hS : S.PlainGD A) {x : Pt K b → Z} {k : Fin K} (h : S.StableAt 1 ϱ Λ τ x k)
    (B : Finset (Pt K b)) : (muteGD S B).StableAt 1 ϱ Λ τ x k where
  stack := h.stack
  envelope := by
    obtain ⟨w, h0, h1, h2⟩ := h.envelope
    refine ⟨w, h0, fun B' _ t ht e he => ?_, h2⟩
    obtain ⟨rfl, rfl⟩ : t = 1 ∧ e = 0 := by omega
    have h3 := h1 ∅ (by simp) 1 le_rfl 0 one_pos
    rw [transition_one] at h3 ⊢
    exact h3
  cross := by
    intro B' _ j hj hjk s hs t ht e he
    obtain ⟨rfl, rfl⟩ : t = 1 ∧ e = 0 := by omega
    have hs' : s ∈ GDSpec.trainPts k {j} := by
      simp only [GDSpec.trainPts, mem_filter, mem_univ, true_and, mem_singleton] at hs ⊢
      exact ⟨hs.1, fun e => hs.2 (e ▸ hj)⟩
    have h3 := h.cross {j} (by simp) j (mem_singleton_self j) hjk s hs' 1 le_rfl 0 one_pos
    rw [transition_one] at h3 ⊢
    exact h3
  heldOut := by
    intro i B' _ j hj
    rw [par_muteGD, par_muteGD, Finset.insert_union]
    by_cases hjB : j ∈ B
    · rw [Finset.insert_eq_of_mem (Finset.mem_union_right B' hjB), sub_self, map_zero, norm_zero, norm_zero, mul_zero]
    · have hjk := (Finset.mem_filter.mp hj).2
      have hj1 : j ∈ GDSpec.trainPts k (B' ∪ B) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk.1, fun h => (Finset.mem_union.mp h).elim hjk.2 hjB⟩
      have hj2 : j ∈ GDSpec.trainPts k ∅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk.1, Finset.notMem_empty j⟩
      have h3 := h.heldOut i ∅ (by simp) j hj2
      rw [par_one_sub hS x k _ hj2] at h3
      rw [par_one_sub hS x k _ hj1]
      exact h3

/-- Relabelled folds give relabelled runs when all folds start from the same point and all weights of a step are equal. -/
theorem run_relabel {θ₀ : Θ} {a : ℕ → ℝ} (hi : ∀ k, S.init k = θ₀) (hw : ∀ k t s, S.wt k t s = a t)
    (σ : Equiv.Perm (Fin K)) (x : Pt K b → Z) (k : Fin K) (t : ℕ) :
    S.run (fun p => x (σ p.1, p.2)) k ∅ t = S.run x (σ k) ∅ t := by
  have e : GDSpec.trainPts (σ k) (∅ : Finset (Pt K b)) = (GDSpec.trainPts k ∅).map (relabel b σ).toEmbedding := by
    ext p
    simp only [GDSpec.trainPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv, Finset.notMem_empty,
      not_false_eq_true, and_true]
    exact not_congr (Equiv.symm_apply_eq σ).symm
  have hg : ∀ (t : ℕ) (θ : Θ), S.gsum (fun p => x (σ p.1, p.2)) k ∅ t θ = S.gsum x (σ k) ∅ t θ := fun t θ => by
    unfold GDSpec.gsum
    rw [e, Finset.sum_map]
    simp only [hw]
    rfl
  induction t with
  | zero => simp only [GDSpec.run, hi]
  | succ t ih => simp only [GDSpec.run, ih, hg]

end

end BlkD

section
variable {Z : Type u} {Θ : Type v} {E : Type w} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- **Equal pairs of folds for gradient training**, for any number of steps: all folds start from the same point and all samples
have the same weight at a step. -/
theorem gd_equalPairs (S : GDSpec Z Θ E K b) (P : Measure Z) [IsProbabilityMeasure P] (T : ℕ) {θ₀ : Θ} {a : ℕ → ℝ}
    (hi : ∀ k, S.init k = θ₀) (hw : ∀ k t s, S.wt k t s = a t) : EqualPairs (S.toCV T) P := by
  refine equalPairs_of_foldSymmetric (S.toCV T) P fun σ x k ζ => ?_
  show S.score ζ (S.read ζ (S.run (fun p => x (σ p.1, p.2)) k ∅ T).1) = S.score ζ (S.read ζ (S.run x (σ k) ∅ T).1)
  rw [BlkD.run_relabel hi hw]

end

/-- **One gradient step satisfies the interface of the two-fit theorem for every number of deletions**, with
`ℓ = C Λ¹¹ (log (2 e n))³`. The number of parameters is not restricted; the readout has dimension at most `m`. -/
theorem tablesUpTo_of_one_step (A ϱ Cx : ℝ) (m : ℕ) : ∃ C₀ C : ℝ, 1 ≤ C₀ ∧ 1 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (K b : ℕ) (S : GDSpec Z Θ E K b) (Cω c₀ Λ : ℝ), 2 ≤ K → 2 ≤ b →
        S.StableTraining P 1 A ϱ Cx Cω Λ m → c₀ ≤ (S.toCV 1).s2 P →
        C₀ * Λ ^ 6 * Real.log (Real.exp 1 * ((K : ℝ) * b * ((1 : ℕ) + 1))) ≤ √((K : ℝ) * b) → ∀ M : ℕ,
        Nonempty (DeletionTablesUpTo (S.toCV 1) P A c₀ ((2 * m + 2) * Cx + Cω)
          (C * Λ ^ 11 * Real.log (Real.exp 1 * ((K : ℝ) * b * ((1 : ℕ) + 1))) ^ 3) M) := by
  obtain ⟨C₀, C, hC₀, hC, H⟩ := deletion_tables_of_stable.{u, v, w} A |ϱ|
  set M₀ := levelConst (max Cx 0) m with hM
  have hM1 : 1 ≤ M₀ := one_le_levelConst (le_max_right _ _) m
  refine ⟨C₀ * M₀, C * M₀ ^ 3, one_le_mul_of_one_le_of_one_le hC₀ hM1,
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hM1), ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ K b S Cω c₀ Λ hK hb hS hs2 hsmall M
  have hCx : 0 ≤ Cx := hS.reading.nonneg
  rw [max_eq_left hCx] at hM
  obtain ⟨hlog, hlog'⟩ := one_le_log_size hK hb 1
  have hn4 := four_le_size hK hb
  have hA : 0 ≤ A := (abs_nonneg _).trans (hS.plain.wt_le ⟨0, by omega⟩ 0 (⟨0, by omega⟩, ⟨0, by omega⟩))
  set n : ℝ := (K : ℝ) * b with hn
  set lg := Real.log (Real.exp 1 * (n * ((1 : ℕ) + 1))) with hlg
  have hlg0 : 0 ≤ lg := by linarith
  obtain ⟨-, -, -, hτ1, hτ2⟩ := readingLevel_facts hCx m hlog
  set τ : ℝ := readingLevel Cx m lg with hτ
  rw [← hM] at hτ2
  have hτ6 : τ ^ 6 = M₀ ^ 3 * lg ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hτ2, mul_pow]
  have hΛ := hS.one_le
  -- one exceptional event for all removed sets
  set μ := sampleLaw K b P with hμ
  set bad : Set (Pt K b → Z) := {x | ¬ ∀ k, S.StableAt 1 |ϱ| Λ τ x k} with hbad
  have hbadP : μ.real bad ≤ ((2 * m + 2) * Cx + Cω) / n ^ 8 := prob_not_stableAt_le hK hb hS
  have hstable : ∀ x ∈ (toMeasurable μ bad)ᶜ, ∀ k, S.StableAt 1 |ϱ| Λ τ x k := by
    intro x hx
    have hx' : x ∉ bad := fun h => hx (subset_toMeasurable μ bad h)
    rwa [hbad, Set.mem_ofPred_eq, not_not] at hx'
  have hsm : C₀ * Λ ^ 6 * τ ^ 2 ≤ √((K : ℝ) * b) := by
    rw [hτ2]
    refine le_trans (le_of_eq ?_) hsmall
    ring
  have hℓ : C * Λ ^ 11 * τ ^ 6 = C * M₀ ^ 3 * Λ ^ 11 * lg ^ 3 := by rw [hτ6]; ring
  have key := fun x hx B => H Z Θ E K b (BlkD.muteGD S B) 1 Λ τ x hK (by omega) (BlkD.plainGD_muteGD hS.plain hA B) hΛ hτ1 hsm
    fun k => BlkD.stableAt_muteGD hS.plain (hstable x hx k) B
  rw [hℓ] at key
  simp only [CVArray.del2, BlkD.loss_muteGD, Finset.empty_union, Finset.singleton_union, Finset.insert_union] at key
  have hℓ1 : lg ^ 3 ≤ C * M₀ ^ 3 * Λ ^ 11 * lg ^ 3 := by
    refine le_mul_of_one_le_left (by positivity) ?_
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hM1)) (one_le_pow₀ hΛ)
  exact ⟨{
    good := (toMeasurable μ bad)ᶜ
    measurable_good := (measurableSet_toMeasurable _ _).compl
    bdd := fun x k B ζ => hS.plain.abs_score_le ζ _
    prob := by
      rw [compl_compl, measureReal_def, measure_toMeasurable]
      exact hbadP
    entry := fun x hx p j B hpj _ => by
      have h1 := (key x hx B).1 p j ∅ hpj (by simp)
      simpa only [Finset.empty_union, Finset.insert_union] using h1
    first := fun x hx k B _ => (key x hx B).2.1 k
    second := fun x hx k B _ => (key x hx B).2.2 k
    one_le := (one_le_pow₀ hlog).trans hℓ1
    log_le := by
      have h1 : lg ≤ lg ^ 3 := le_self_pow₀ hlog (by norm_num)
      have h2 : 1 ≤ C * M₀ ^ 3 * Λ ^ 11 * lg ^ 3 := (one_le_pow₀ hlog).trans hℓ1
      refine hlog'.trans ?_
      calc lg ≤ C * M₀ ^ 3 * Λ ^ 11 * lg ^ 3 := h1.trans hℓ1
        _ ≤ (C * M₀ ^ 3 * Λ ^ 11 * lg ^ 3) ^ 2 := le_self_pow₀ h2 (by norm_num)
    nondeg := hs2 }⟩

end EchoFit
