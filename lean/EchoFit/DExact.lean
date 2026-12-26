import EchoFit.DConvex
/-! # Exact fits of convex losses with a ridge penalty

The bounds of `DConvex` do not depend on the number of steps. Gradient descent with a small constant step converges to the solution of
the first-order condition of the penalised training problem, so the bounds hold for the exact fit, whichever solver computes it. -/

open MeasureTheory ProbabilityTheory Finset Module CVNet Filter Topology

namespace EchoFit
universe u v w

namespace BlkD

section
variable {Z : Type u} {Θ : Type v} {E : Type w} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K b : ℕ}
  {S : GDSpec Z Θ E K b} {A ϱ lam : ℝ}

/-- **Gradient descent with a constant step converges to the exact fit**, on every data set with a bounded data matrix. -/
theorem tendsto_par (hS : S.PlainGD A) (hc : ∀ T, S.ConvexDecay T A ϱ lam) (hK : 2 ≤ K) {η : ℝ} (hη : 0 < η)
    (hlr : ∀ t, S.lr t = η) (hwt : ∀ k t s, S.wt k t s = S.wt k 0 s) {x : Pt K b → Z} (hx : S.BoundedStack ϱ x) {k : Fin K}
    {B : Finset (Pt K b)} {θ : Θ} (hθ : lam • θ + S.gsum x k B 0 θ = 0) :
    Tendsto (fun T => S.par x k B T) atTop (𝓝 θ) := by
  have hlam := (hc 0).lam_pos
  have h0 : ∀ t, S.stepMap x k B t θ = θ := fun t => by
    have e1 : S.gsum x k B t θ = S.gsum x k B 0 θ := by
      unfold GDSpec.gsum
      congr 1
      exact Finset.sum_congr rfl fun s _ => by rw [hwt k t s]
    unfold GDSpec.stepMap
    rw [(hc (t + 1)).keep_eq t (by omega), hlr, e1, eq_neg_of_add_eq_zero_right hθ]
    module
  have hq0 : 0 ≤ 1 - η * lam := by
    have h1 := (hc 1).step 0 one_pos
    rw [hlr] at h1
    have h2 : 0 ≤ η * (2 * A ^ 2 * ϱ ^ 2) := by positivity
    linarith [mul_add η lam (2 * A ^ 2 * ϱ ^ 2)]
  have hq1 : 1 - η * lam < 1 := by linarith [mul_pos hη hlam]
  have h1 : ∀ t, ‖S.par x k B t - θ‖ ≤ (1 - η * lam) ^ t * ‖S.par x k B 0 - θ‖ := by
    intro t
    induction t with
    | zero => rw [pow_zero, one_mul]
    | succ t ih =>
      have h2 := norm_stepMap_sub_le hS (hc (t + 1)) hK hx k B (t := t) (by omega) (S.par x k B t) θ
      rw [h0, ← GDSpec.par_succ_eq_stepMap hS, hlr] at h2
      calc _ ≤ _ := h2
        _ ≤ (1 - η * lam) * ((1 - η * lam) ^ t * ‖S.par x k B 0 - θ‖) := mul_le_mul_of_nonneg_left ih hq0
        _ = _ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) h1 ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖S.par x k B 0 - θ‖

end

end BlkD

/-- **Exact fits of convex losses with a ridge penalty satisfy the interface of the theorem on extra fits for every number of
deletions.** `fit x k B` solves the first-order condition of the penalised training problem of fold `k` without the points of `B`;
`S` only supplies the losses, the sample weights and the evaluation. -/
theorem tablesUpTo_of_exact_fit (A ϱ ρ lam : ℝ) : ∃ C₀ κ : ℝ, 1 ≤ κ ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (K b : ℕ) (S : GDSpec Z Θ E K b) (η Cω c₀ : ℝ) (L : CVArray Z K b)
      (fit : (Pt K b → Z) → Fin K → Finset (Pt K b) → Θ), 2 ≤ K → 2 ≤ b →
        S.PlainGD A → (∀ T, S.ConvexDecay T A ϱ lam) → 0 < η → (∀ t, S.lr t = η) → (∀ k t s, S.wt k t s = S.wt k 0 s) →
        (∀ x k B, lam • fit x k B + S.gsum x k B 0 (fit x k B) = 0) →
        (∀ x k B ζ, L.φ x k B ζ = S.score ζ (S.read ζ (fit x k B))) →
        (sampleLaw K b P).real {x | ¬ (S.BoundedStack ϱ x ∧ ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b))}
          ≤ Cω / ((K : ℝ) * b) ^ 8 →
        c₀ ≤ L.s2 P → C₀ ≤ √((K : ℝ) * b) → ∀ M : ℕ,
        Nonempty (DeletionTablesUpTo L P A c₀ Cω (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) M) := by
  obtain ⟨τ, hτd⟩ : ∃ τ : ℝ, τ = max 1 ρ := ⟨_, rfl⟩
  have hτ : 1 ≤ τ := by rw [hτd]; exact le_max_left _ _
  have hρ : ρ ≤ τ := by rw [hτd]; exact le_max_right _ _
  have hH := StableTraining.one_le_hbd A ϱ
  have hΛ : 1 ≤ max 1 (1 / lam) := le_max_left _ _
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 30000000 * StableTraining.hbd A ϱ ^ 30 * max 1 (1 / lam) ^ 11 * τ ^ 6 := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by
    have h1 := one_le_pow₀ hH (n := 30)
    have h2 := one_le_pow₀ hΛ (n := 11)
    have h3 := one_le_pow₀ hτ (n := 6)
    rw [hκ]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) h2) h3
  refine ⟨40800 * StableTraining.hbd A ϱ ^ 16 * max 1 (1 / lam) ^ 6 * τ ^ 2, κ, hκ1, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ K b S η Cω c₀ F fit hK hb hS hT hη hlr hwt hfit hF hbad hs2 hsm M
  have hn4 := four_le_size hK hb
  have hL : 1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (K : ℝ) * b by linarith)]
  set L := Real.log (Real.exp 1 * ((K : ℝ) * b)) with hLd
  have hL1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have hκℓ : κ ≤ κ * √L := le_mul_of_one_le_right (by linarith) hL1
  have hsq : κ ^ 2 ≤ (κ * √L) ^ 2 := pow_le_pow_left₀ (by linarith) hκℓ 2
  set μ := sampleLaw K b P with hμ
  set bad : Set (Pt K b → Z) := {x | ¬ (S.BoundedStack ϱ x ∧ ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b))} with hbadd
  have hgood : ∀ x ∈ (toMeasurable μ bad)ᶜ, S.BoundedStack ϱ x ∧ ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b) := by
    intro x hx
    have hx' : x ∉ bad := fun h => hx (subset_toMeasurable μ bad h)
    rwa [hbadd, Set.mem_ofPred_eq, not_not] at hx'
  have hplain := fun (x : Pt K b → Z) B => BlkD.plainGD_muteGD hS (hS.nonneg (x (⟨0, by omega⟩, ⟨0, by omega⟩))) B
  have key := fun T x hx B => BlkD.tables_of_amplification (S := BlkD.muteGD S B) (Λ := max 1 (1 / lam)) (T := T) (ρ := ρ) (τ := τ) (x := x)
    (hplain x B) hK (by omega) (hgood x hx).1 hΛ
    (fun k => (BlkD.convexDecay_muteGD (hT T) B).boundedAmplification (hplain x B) hK (hgood x hx).1 k)
    (fun k B' j hj => (BlkD.norm_par_sub_le_convex (hplain x B) (BlkD.convexDecay_muteGD (hT T) B) hK (by omega) (hgood x hx).1 k B' hj T
      le_rfl).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
    hτ hρ (hgood x hx).2 hsm
  rw [← hκ] at key
  simp only [CVArray.del2, BlkD.loss_muteGD, Finset.empty_union, Finset.singleton_union, Finset.insert_union] at key
  have hlim : ∀ x ∈ (toMeasurable μ bad)ᶜ, ∀ p B, Tendsto (fun T => (S.toCV T).loss x p B) atTop (𝓝 (F.loss x p B)) := by
    intro x hx p B
    have h1 := BlkD.tendsto_par hS hT hK hη hlr hwt (hgood x hx).1 (hfit x p.1 B)
    have h2 : F.loss x p B = S.score (x p) (S.read (x p) (fit x p.1 B)) := hF x p.1 B (x p)
    rw [h2]
    exact (((hS.score_smooth (x p)).continuous.tendsto _).comp ((S.read (x p)).continuous.tendsto _)).comp h1
  exact ⟨{
    good := (toMeasurable μ bad)ᶜ
    measurable_good := (measurableSet_toMeasurable _ _).compl
    bdd := fun x k B ζ => by rw [hF]; exact hS.abs_score_le ζ _
    prob := by
      rw [compl_compl, measureReal_def, measure_toMeasurable]
      exact hbad
    entry := fun x hx p j B hpj _ => by
      refine le_trans ?_ (div_le_div_of_nonneg_right hκℓ (Real.sqrt_nonneg _))
      exact le_of_tendsto ((hlim x hx p B).sub (hlim x hx p (insert j B))).abs
        (Eventually.of_forall fun T => (key T x hx B).1 p j hpj)
    first := fun x hx k B _ c => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      exact le_of_tendsto (tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun r _ =>
        ((hlim x hx (k, i) B).sub (hlim x hx (k, i) (insert r B))).const_mul (c r)).pow 2)
        (Eventually.of_forall fun T => (key T x hx B).2.1 k c)
    second := fun x hx k B _ c => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      exact le_of_tendsto (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun q _ => (tendsto_finsetSum _ fun r _ =>
        ((((hlim x hx (k, i) B).sub (hlim x hx (k, i) (insert q B))).sub (hlim x hx (k, i) (insert r B))).add
          (hlim x hx (k, i) (insert r (insert q B)))).const_mul (c r)).pow 2)
        (Eventually.of_forall fun T => (key T x hx B).2.2 k c)
    one_le := hκ1.trans hκℓ
    log_le := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hκ1)
    nondeg := hs2 }⟩

end EchoFit
