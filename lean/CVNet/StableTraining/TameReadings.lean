import CVNet.StableTraining.ReadingTails
import CVNet.StableTraining.RunMeasurable
/-! # The conditions on the data set hold with high probability

`TameReadings` says that no sample reads a direction computed without it at more than `u` times the
length of the direction, for the directions that occur when at most two training points are deleted.
It fails with probability `O(n⁻⁸)` for `u` of order `√log (n T)`, for every number `T` of steps. Together
with the bound on the data matrix and the bounded amplification it gives the conditions `GDSpec.StableAt`. -/

open MeasureTheory ProbabilityTheory Finset Module

namespace CVNet

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- **Bounded amplification** of training on the data set `x`, fold `k`: one envelope `w t e` bounds the
effect at time `t` of a unit perturbation of the gradient at step `e`, along every run that leaves out
at most two points, and `∑_{e < t} w t e ≤ Λ` for every `t ≤ T`. -/
def BoundedAmplification (T : ℕ) (Λ : ℝ) (x : Pt K b → Z) (k : Fin K) : Prop :=
  ∃ w : ℕ → ℕ → ℝ, (∀ t e, 0 ≤ w t e) ∧
    (∀ B : Finset (Pt K b), B.card ≤ 2 → ∀ t ≤ T, ∀ e < t,
      S.lr e * ‖S.transition x k B (e + 1) t‖ ≤ w t e) ∧
    ∀ t ≤ T, ∑ e ∈ range t, w t e ≤ Λ

/-- Each sample reads the directions computed without it at a level at most `u`. -/
structure TameReadings (T : ℕ) (u : ℝ) (x : Pt K b → Z) : Prop where
  cross : ∀ (k : Fin K) (B : Finset (Pt K b)), B.card ≤ 2 → ∀ j ∈ B, j.1 ≠ k → ∀ s ∈ trainPts k B,
    ∀ t ≤ T, ∀ e < t, ∀ i : Fin (finrank ℝ E),
      ‖S.read (x j) (S.crossDir x k B s (e + 1) t (stdOrthonormalBasis ℝ E i))‖
        ≤ u * ‖S.crossDir x k B s (e + 1) t (stdOrthonormalBasis ℝ E i)‖
  heldOut : ∀ (k : Fin K) (i : Fin b) (B : Finset (Pt K b)), B.card ≤ 1 → ∀ j ∈ trainPts k B,
    ‖S.read (x (k, i)) (S.par x k B T - S.par x k (insert j B) T)‖
      ≤ u * ‖S.par x k B T - S.par x k (insert j B) T‖

/-- A set with at most one element is given by an optional element. -/
theorem exists_option_eq {α : Type*} [DecidableEq α] {B : Finset α} (h : B.card ≤ 1) : ∃ o : Option α, o.toFinset = B := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · exact ⟨none, by rw [Finset.card_eq_zero.1 h0]; rfl⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    exact ⟨some a, by rw [ha]; rfl⟩

theorem size_facts (hK : 1 ≤ K) (hb : 1 ≤ b) :
    (1 : ℝ) ≤ (K : ℝ) * b ∧ (K : ℝ) ≤ (K : ℝ) * b := by
  have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  constructor <;> nlinarith

theorem card_option_pt : (Fintype.card (Option (Pt K b)) : ℝ) = (K : ℝ) * b + 1 := by
  rw [Fintype.card_option]
  simp [Pt]

theorem card_pt' : (Fintype.card (Pt K b) : ℝ) = (K : ℝ) * b := by simp [Pt]

/-- **Readings are tame with high probability**, for every number `T` of steps; `T` enters through `log (e n (T + 1))`. -/
theorem prob_not_tame_le {P : Measure Z} [IsProbabilityMeasure P] {Cx u : ℝ} {m T : ℕ}
    (h : SubGaussianReading S.read P Cx) (hd : ∀ z, Differentiable ℝ (S.grad z)) (hK : 1 ≤ K) (hb : 1 ≤ b)
    (hm : finrank ℝ E ≤ m) (hu0 : 0 ≤ u)
    (hu : Cx * (((4 : ℕ) : ℝ) + 8) * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ≤ u ^ 2) :
    (sampleLaw K b P).real {x | ¬ S.TameReadings T u x} ≤ (2 * m + 2) * Cx / ((K : ℝ) * b) ^ 8 := by
  classical
  obtain ⟨hn1, hKn⟩ := size_facts (K := K) (b := b) hK hb
  set n : ℝ := (K : ℝ) * b with hn
  have hn0 : 0 < n := by linarith
  have hC := h.nonneg
  -- the directions read by a deleted training point
  let ι₁ := (Fin K × Pt K b × Option (Pt K b) × Pt K b) × (Fin (T + 1) × Fin (T + 1) × Fin (finrank ℝ E))
  let B₁ : ι₁ → Finset (Pt K b) := fun i => insert i.1.2.1 i.1.2.2.1.toFinset
  let I₁ : Finset ι₁ := univ.filter fun i => i.1.2.2.2 ∈ trainPts i.1.1 (B₁ i)
  let a₁ : ι₁ → (Pt K b → Z) → Θ := fun i x =>
    S.crossDir x i.1.1 (B₁ i) i.1.2.2.2 ((i.2.2.1 : ℕ) + 1) (i.2.1 : ℕ) (stdOrthonormalBasis ℝ E i.2.2.2)
  have h1 := h.tail_family S.meas_read I₁ (fun i => i.1.2.1) a₁
    (fun i _ => S.measurable_crossDir hd _ _ _ _ _ _)
    (fun i hi x z => S.crossDir_update x (Finset.mem_insert_self _ _) (Finset.mem_filter.1 hi).2 z _ _ _) hu0
  -- the directions read by a held-out point
  let ι₂ := Pt K b × Option (Pt K b) × Pt K b
  let I₂ : Finset ι₂ := univ
  let a₂ : ι₂ → (Pt K b → Z) → Θ := fun i x =>
    S.par x i.1.1 i.2.1.toFinset T - S.par x i.1.1 (insert i.2.2 i.2.1.toFinset) T
  have h2 := h.tail_family S.meas_read I₂ (fun i => i.1) a₂
    (fun i _ => (S.measurable_par _ _ _).sub (S.measurable_par _ _ _))
    (fun i _ x z => by
      show S.par (Function.update x i.1 z) i.1.1 _ T - S.par (Function.update x i.1 z) i.1.1 _ T = _
      rw [S.par_update x (Or.inl rfl) z T, S.par_update x (Or.inl rfl) z T]) hu0
  have hsub : {x | ¬ S.TameReadings T u x} ⊆
      {x | ∃ i ∈ I₁, u * ‖a₁ i x‖ < ‖S.read (x i.1.2.1) (a₁ i x)‖}
        ∪ {x | ∃ i ∈ I₂, u * ‖a₂ i x‖ < ‖S.read (x i.1) (a₂ i x)‖} := by
    intro x hx
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨g1, g2⟩ := hcon
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at g1 g2
    refine hx ⟨?_, ?_⟩
    · intro k B hB j hj _ s hs t ht e he i
      have hc : (B.erase j).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hj]; omega
      obtain ⟨o, ho⟩ := exists_option_eq hc
      have hBo : insert j o.toFinset = B := by rw [ho, Finset.insert_erase hj]
      have h3 := g1 ((k, j, o, s), (⟨t, by omega⟩, ⟨e, by omega⟩, i))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, by show s ∈ trainPts k (insert j o.toFinset); rw [hBo]; exact hs⟩)
      have h4 : a₁ ((k, j, o, s), (⟨t, by omega⟩, ⟨e, by omega⟩, i)) x
          = S.crossDir x k B s (e + 1) t (stdOrthonormalBasis ℝ E i) := by
        show S.crossDir x k (insert j o.toFinset) s (e + 1) t (stdOrthonormalBasis ℝ E i) = _
        rw [hBo]
      rw [h4] at h3
      exact h3
    · intro k i B hB j _
      obtain ⟨o, ho⟩ := exists_option_eq hB
      have h3 := g2 ((k, i), o, j) (Finset.mem_univ _)
      have h4 : a₂ ((k, i), o, j) x = S.par x k B T - S.par x k (insert j B) T := by
        show S.par x k o.toFinset T - S.par x k (insert j o.toFinset) T = _
        rw [ho]
      rw [h4] at h3
      exact h3
  have hT1 : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have hm' : (finrank ℝ E : ℝ) ≤ m := by exact_mod_cast hm
  have hn2 : n + 1 ≤ 2 * n := by linarith
  have hN1 : 1 ≤ n * ((T : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hn1 hT1
  have hT0 : 0 ≤ (T : ℝ) + 1 := by linarith
  have c1 : (I₁.card : ℝ) ≤ (2 * m) * (n * ((T : ℝ) + 1)) ^ 4 := by
    have c2 : (I₁.card : ℝ) ≤ (Fintype.card ι₁ : ℝ) := by exact_mod_cast Finset.card_le_univ I₁
    refine c2.trans ?_
    have c3 : (Fintype.card ι₁ : ℝ) = (K * (n * ((n + 1) * n))) * (((T : ℝ) + 1) * (((T : ℝ) + 1) * (finrank ℝ E : ℝ))) := by
      simp only [ι₁, Fintype.card_prod, Nat.cast_mul, card_option_pt, Fintype.card_fin, ← hn, Nat.cast_add, Nat.cast_one]
    rw [c3]
    calc ((K : ℝ) * (n * ((n + 1) * n))) * (((T : ℝ) + 1) * (((T : ℝ) + 1) * (finrank ℝ E : ℝ)))
        ≤ (n * (n * ((2 * n) * n))) * (((T : ℝ) + 1) * (((T : ℝ) + 1) * m)) := by gcongr
      _ = (2 * m) * n ^ 4 * ((T : ℝ) + 1) ^ 2 := by ring
      _ ≤ (2 * m) * n ^ 4 * ((T : ℝ) + 1) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (by norm_num)) (by positivity)
      _ = _ := by ring
  have c4 : (I₂.card : ℝ) ≤ 2 * (n * ((T : ℝ) + 1)) ^ 4 := by
    have c5 : (I₂.card : ℝ) = n * ((n + 1) * n) := by
      simp only [I₂, ι₂, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, card_option_pt, Fintype.card_fin, ← hn]
    rw [c5]
    calc n * ((n + 1) * n) ≤ n * ((2 * n) * n) := by gcongr
      _ = 2 * n ^ 3 := by ring
      _ ≤ 2 * (n * ((T : ℝ) + 1)) ^ 3 := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0.le (le_mul_of_one_le_right hn0.le hT1) 3) (by norm_num)
      _ ≤ 2 * (n * ((T : ℝ) + 1)) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by norm_num)) (by norm_num)
  have t1 := card_mul_tail_le (Cx := Cx) (N := 2 * m) (n := n * ((T : ℝ) + 1)) (u := u) hC (by positivity) hN1 c1 hu
  have t2 := card_mul_tail_le (Cx := Cx) (N := 2) (n := n * ((T : ℝ) + 1)) (u := u) hC (by positivity) hN1 c4 hu
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  refine (add_le_add (h1.trans t1) (h2.trans t2)).trans ?_
  rw [← add_div]
  have h5 : n ^ 8 ≤ (n * ((T : ℝ) + 1)) ^ 8 := pow_le_pow_left₀ hn0.le (le_mul_of_one_le_right hn0.le hT1) 8
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h5).trans (le_of_eq ?_)
  congr 1
  ring

/-- **The conditions on the data set.** Tame readings, a bounded data matrix and a bounded amplification
give `StableAt`, with `τ = (m + 1) u` when the readout has dimension at most `m`. -/
theorem TameReadings.stableAt {S : GDSpec Z Θ E K b} {T : ℕ} {u ϱ Λ : ℝ} {m : ℕ} {x : Pt K b → Z}
    (h : S.TameReadings T u x) (hu : 0 ≤ u) (hϱ : 0 ≤ ϱ) (hm : finrank ℝ E ≤ m)
    (hstack : ∀ v : Θ, ∑ p, ‖S.read (x p) v‖ ^ 2 ≤ ϱ ^ 2 * ((K : ℝ) * b) * ‖v‖ ^ 2) {k : Fin K}
    (hamp : S.BoundedAmplification T Λ x k) : S.StableAt T ϱ Λ ((m + 1) * u) x k := by
  have hn : 0 ≤ (K : ℝ) * b := by positivity
  have hs : 0 ≤ ϱ * √((K : ℝ) * b) := mul_nonneg hϱ (Real.sqrt_nonneg _)
  have hread : ∀ p, ‖S.read (x p)‖ ≤ ϱ * √((K : ℝ) * b) := by
    intro p
    refine ContinuousLinearMap.opNorm_le_bound _ hs fun v => ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 := Finset.single_le_sum (f := fun p => ‖S.read (x p) v‖ ^ 2) (fun p _ => sq_nonneg _) (Finset.mem_univ p)
    refine (h1.trans (hstack v)).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt hn]
  refine ⟨hstack, hamp, ?_, ?_⟩
  · intro B hB j hj hjk s hs' t ht e he
    set Φ := S.transition x k B (e + 1) t with hΦ
    set M : E →L[ℝ] E := (S.read (x s)) ∘L Φ ∘L (ContinuousLinearMap.adjoint (S.read (x j))) with hM
    have h1 : ‖M‖ = ‖ContinuousLinearMap.adjoint M‖ := (LinearIsometryEquiv.norm_map _ _).symm
    rw [h1]
    refine (opNorm_le_sum_basis (stdOrthonormalBasis ℝ E) _).trans ?_
    have h2 : ∀ i, ContinuousLinearMap.adjoint M (stdOrthonormalBasis ℝ E i)
        = S.read (x j) (S.crossDir x k B s (e + 1) t (stdOrthonormalBasis ℝ E i)) := by
      intro i
      rw [hM, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      rfl
    have h3 : ∀ i ∈ (univ : Finset (Fin (finrank ℝ E))), ‖ContinuousLinearMap.adjoint M (stdOrthonormalBasis ℝ E i)‖
        ≤ u * (‖Φ‖ * (ϱ * √((K : ℝ) * b))) := by
      intro i _
      rw [h2 i]
      refine (h.cross k B hB j hj hjk s hs' t ht e he i).trans (mul_le_mul_of_nonneg_left ?_ hu)
      refine (S.norm_crossDir_le x k B s (e + 1) t _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [(stdOrthonormalBasis ℝ E).norm_eq_one, mul_one]
      exact hread s
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm' : (finrank ℝ E : ℝ) ≤ (m : ℝ) + 1 := by
      have : (finrank ℝ E : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have h4 : 0 ≤ u * (‖Φ‖ * (ϱ * √((K : ℝ) * b))) := by positivity
    refine (mul_le_mul_of_nonneg_right hm' h4).trans (le_of_eq ?_)
    ring
  · intro i B hB j hj
    refine (h.heldOut k i B hB j hj).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_mul_of_one_le_left hu (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])

end GDSpec
end
end CVNet
