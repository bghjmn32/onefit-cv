import EchoFit.DSteps
/-! # Any number of gradient steps, with inputs of growing dimension: the deletion tables

`tablesUpTo_of_bounded_time` verifies the interface of the two-fit theorem for training over a bounded learning time, with any
number of steps and any number of removed points. The squared operator norm of a single readout may grow like `√n`. -/

open MeasureTheory ProbabilityTheory Finset Module CVNet

namespace EchoFit
universe u v w

namespace BlkD

/-- Bound on the total amplification during a learning time `H₀`. -/
noncomputable def ampConst (A ϱ H₀ : ℝ) : ℝ := max 1 (H₀ * Real.exp (2 * A ^ 2 * ϱ ^ 2 * H₀))

section
variable {Z : Type u} {Θ : Type v} {E : Type w} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K b : ℕ}
  {S : GDSpec Z Θ E K b} {A ϱ H₀ ρ τ : ℝ} {T : ℕ}

open StableTraining in
/-- The quantitative conditions of the library on the runs of one fold. Only the operator norm of the data matrix and the norms
of single readouts enter. -/
theorem ctl_of_bounded_time (hS : S.PlainGD A) (hT : S.BoundedTime T H₀) (hK : 2 ≤ K) (hb : 1 ≤ b) {x : Pt K b → Z}
    (hx : S.BoundedStack ϱ x) (hτ : 1 ≤ τ) (hρ : ρ ≤ τ) (hr : ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b))
    (hsm : 40800 * hbd A ϱ ^ 16 * ampConst A ϱ H₀ ^ 6 * τ ^ 2 ≤ √((K : ℝ) * b)) (k : Fin K) :
    ∃ w, (foldRuns hS x k).Ctl T (hbd A ϱ) (√((K : ℝ) * b)) (ampConst A ϱ H₀) τ w := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn : (1 : ℝ) ≤ (K : ℝ) * b := by nlinarith
  have hsq : √((K : ℝ) * b) ^ 2 = (K : ℝ) * b := Real.sq_sqrt (by linarith)
  have h1H := one_le_hbd A ϱ
  obtain ⟨hA1, hA2, hϱ⟩ := le_hbd A ϱ
  obtain ⟨w, hw0, hwe, hws⟩ := hT.boundedAmplification hS hK hx k
  refine ⟨w, ⟨h1H, Real.one_le_sqrt.2 hn, le_max_left _ _, hτ, ?_, ?_, ?_, hS.lr_nonneg, ?_, ?_, ?_, hw0, ?_, hws, ?_, hsm⟩⟩
  · rw [hsq]
    have h1 : (GDSpec.trainPts (b := b) k ∅).card ≤ K * b := by
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      simp
    exact_mod_cast h1
  · show 0 ≤ (((K : ℝ) - 1) * b)⁻¹
    have : 0 ≤ ((K : ℝ) - 1) * b := mul_nonneg (by linarith) (by linarith)
    positivity
  · show (((K : ℝ) - 1) * b)⁻¹ * _ ≤ 2
    rw [hsq]
    have h1 : 0 < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
    rw [inv_mul_le_iff₀ h1]
    nlinarith
  · intro t s
    exact (hS.grad_smooth (x s)).const_smul (S.wt k t s)
  · intro t s e i hi
    show ‖iteratedFDeriv ℝ i (fun e => S.wt k t s • S.grad (x s) e) e‖ ≤ _
    have h1 : iteratedFDeriv ℝ i (fun e => S.wt k t s • S.grad (x s) e) e
        = S.wt k t s • iteratedFDeriv ℝ i (S.grad (x s)) e :=
      iteratedFDeriv_const_smul_apply ((((hS.grad_smooth (x s)).of_le (by exact_mod_cast hi))).contDiffAt)
    rw [h1, norm_smul, Real.norm_eq_abs]
    have h2 := hS.wt_le k t s
    have h3 := hS.grad_le (x s) e i hi
    calc |S.wt k t s| * ‖iteratedFDeriv ℝ i (S.grad (x s)) e‖ ≤ A * A :=
          mul_le_mul h2 h3 (norm_nonneg _) ((abs_nonneg _).trans h2)
      _ = A ^ 2 := by ring
      _ ≤ _ := hA2
  · intro v
    refine (hx v).trans ?_
    rw [hsq]
    have h1 : ϱ ^ 2 ≤ hbd A ϱ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hϱ 2
    have : 0 ≤ (K : ℝ) * b := by linarith
    gcongr
  · intro D hD t ht e he
    rw [foldRuns_Φ]; exact hwe D hD t ht e he
  · intro D _ j _ _ s _ t _ e _
    rw [foldRuns_Φ]
    show ‖(S.read (x s)) ∘L (S.transition x k D (e + 1) t) ∘L (ContinuousLinearMap.adjoint (S.read (x j)))‖ ≤ _
    have h0 := Real.sqrt_nonneg ((K : ℝ) * b)
    have h1 : ‖S.read (x s)‖ * ‖S.read (x j)‖ ≤ τ * (hbd A ϱ * √((K : ℝ) * b)) := by
      have h2 : ‖S.read (x s)‖ * ‖S.read (x j)‖ ≤ ρ * √((K : ℝ) * b) := by
        nlinarith [hr s, hr j, sq_nonneg (‖S.read (x s)‖ - ‖S.read (x j)‖)]
      have h3 := mul_le_mul_of_nonneg_right hρ h0
      have h4 : √((K : ℝ) * b) ≤ hbd A ϱ * √((K : ℝ) * b) := le_mul_of_one_le_left h0 h1H
      exact h2.trans (h3.trans (mul_le_mul_of_nonneg_left h4 (by linarith)))
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    calc _ = ‖S.read (x s)‖ * ‖S.read (x j)‖ * ‖S.transition x k D (e + 1) t‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

open StableTraining in
/-- The held-out points of a fold read every deletion at size `O(1 / √n)`. -/
theorem farRead_of_bounded_time (hS : S.PlainGD A) (hT : S.BoundedTime T H₀) (hK : 2 ≤ K) (hb : 1 ≤ b) {x : Pt K b → Z}
    (hx : S.BoundedStack ϱ x) (hτ : 1 ≤ τ) (hρ : ρ ≤ τ) (hr : ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b)) (k : Fin K) :
    FarRead (foldRuns hS x k) T (hbd A ϱ) (√((K : ℝ) * b)) (ampConst A ϱ H₀) τ (univ.filter fun p : Pt K b => p.1 = k)
      fun p => S.score (x p) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := by nlinarith
  have hsq : √((K : ℝ) * b) ^ 2 = (K : ℝ) * b := Real.sq_sqrt hn.le
  obtain ⟨hA1, hA2, -⟩ := le_hbd A ϱ
  have h1H := one_le_hbd A ϱ
  refine ⟨?_, fun i => hS.score_smooth (x i), fun i e m hm =>
    (hS.score_le (x i) e m hm).trans ((le_abs_self _).trans hA1), ?_⟩
  · rw [hsq]
    have h1 : (univ.filter fun p : Pt K b => p.1 = k).card ≤ K * b := by
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      simp
    exact_mod_cast h1
  · intro i _ D _ j hj
    have hj' : j ∈ GDSpec.trainPts k D := by rw [trainPts_eq_sdiff]; exact hj
    show ‖S.read (x i) (S.par x k D T - S.par x k (insert j D) T)‖ ≤ _
    set h := √((K : ℝ) * b) with hh
    have hh0 : 0 < h := Real.sqrt_pos.2 hn
    have hρ0 : 0 ≤ ρ * h := (sq_nonneg _).trans (hr j)
    have hr' : ∀ p, ‖S.read (x p)‖ ≤ √(ρ * h) := fun p => Real.le_sqrt_of_sq_le (hr p)
    have h1 := norm_par_sub_le hS hT hK hb hx k D hj' (Real.sqrt_nonneg _) (hr' j) T le_rfl
    set s₀ := ∑ u ∈ range T, S.lr u with hs₀
    have hs₀0 : 0 ≤ s₀ := Finset.sum_nonneg fun u _ => hS.lr_nonneg u
    have h2 : s₀ * Real.exp (2 * A ^ 2 * ϱ ^ 2 * s₀) ≤ ampConst A ϱ H₀ := by
      refine le_trans ?_ (le_max_right _ _)
      exact mul_le_mul hT.sum_lr (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hT.sum_lr (by positivity)))
        (Real.exp_pos _).le (hs₀0.trans hT.sum_lr)
    have hΛ0 : 0 < ampConst A ϱ H₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h3 : ‖S.read (x i) (S.par x k D T - S.par x k (insert j D) T)‖
        ≤ √(ρ * h) * (2 * A ^ 2 * √(ρ * h) / ((K : ℝ) * b) * ampConst A ϱ H₀) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hr' i)
        (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (norm_nonneg _) (Real.sqrt_nonneg _))
    refine h3.trans ?_
    have e1 : √(ρ * h) * (2 * A ^ 2 * √(ρ * h) / ((K : ℝ) * b) * ampConst A ϱ H₀)
        = 2 * A ^ 2 * ampConst A ϱ H₀ * ρ / h := by
      have e2 : √(ρ * h) * √(ρ * h) = ρ * h := Real.mul_self_sqrt hρ0
      calc _ = 2 * A ^ 2 * ampConst A ϱ H₀ * (√(ρ * h) * √(ρ * h)) / ((K : ℝ) * b) := by ring
        _ = _ := by rw [e2, ← hsq]; field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hh0.le
    have h4 : A ^ 2 ≤ hbd A ϱ ^ 2 := hA2.trans (by nlinarith)
    have h5 : ρ * (2 * A ^ 2 * ampConst A ϱ H₀) ≤ τ * (2 * A ^ 2 * ampConst A ϱ H₀) :=
      mul_le_mul_of_nonneg_right hρ (by positivity)
    have h6 : τ * ampConst A ϱ H₀ * (2 * A ^ 2) ≤ τ * ampConst A ϱ H₀ * (3 * hbd A ϱ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg A]) (by positivity)
    linarith

open StableTraining in
/-- The three inequalities on one data set. -/
theorem tables_of_bounded_time (hS : S.PlainGD A) (hT : S.BoundedTime T H₀) (hK : 2 ≤ K) (hb : 1 ≤ b) {x : Pt K b → Z}
    (hx : S.BoundedStack ϱ x) (hτ : 1 ≤ τ) (hρ : ρ ≤ τ) (hr : ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b))
    (hsm : 40800 * hbd A ϱ ^ 16 * ampConst A ϱ H₀ ^ 6 * τ ^ 2 ≤ √((K : ℝ) * b)) :
    (∀ (p j : Pt K b), p.1 ≠ j.1 → |(S.toCV T).loss x p ∅ - (S.toCV T).loss x p {j}|
        ≤ 30000000 * hbd A ϱ ^ 30 * ampConst A ϱ H₀ ^ 11 * τ ^ 6 / √((K : ℝ) * b)) ∧
    (∀ (k : Fin K) (c : Pt K b → ℝ), ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k),
          c r * ((S.toCV T).loss x (k, i) ∅ - (S.toCV T).loss x (k, i) {r})) ^ 2
        ≤ (30000000 * hbd A ϱ ^ 30 * ampConst A ϱ H₀ ^ 11 * τ ^ 6) ^ 2
          * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2) ∧
    (∀ (k : Fin K) (c : Pt K b → ℝ), ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : Pt K b => q.1 ≠ k),
          (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k ∧ r ≠ q), c r * (S.toCV T).del2 x (k, i) q r) ^ 2
        ≤ (30000000 * hbd A ϱ ^ 30 * ampConst A ϱ H₀ ^ 11 * τ ^ 6) ^ 2
          * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2) := by
  have hH := one_le_hbd A ϱ
  have hΛ : 1 ≤ ampConst A ϱ H₀ := le_max_left _ _
  refine ⟨fun p j hpj => ?_, fun k c => ?_, fun k c => ?_⟩
  · obtain ⟨w, C⟩ := ctl_of_bounded_time hS hT hK hb hx hτ hρ hr hsm p.1
    have Q := farRead_of_bounded_time hS hT hK hb hx hτ hρ hr p.1
    have hj : j ∈ (foldRuns hS x p.1).J \ ∅ := by
      show j ∈ GDSpec.trainPts p.1 ∅ \ ∅
      simp [GDSpec.trainPts, Ne.symm hpj]
    refine (eval_entry C Q (D := ∅) (by simp) (i := p) (by simp) hj).trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have := mono_le hH hΛ hτ (c := 3) (c' := 30000000) (by norm_num) (by norm_num)
      (show 3 ≤ 30 by norm_num) (show 1 ≤ 11 by norm_num) (show 1 ≤ 6 by norm_num)
    simpa only [pow_one] using this
  · obtain ⟨w, C⟩ := ctl_of_bounded_time hS hT hK hb hx hτ hρ hr hsm k
    have Q := farRead_of_bounded_time hS hT hK hb hx hτ hρ hr k
    have h1 := eval_first C Q c
    rw [sum_fold] at h1
    rw [filter_ne_fold]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact mono_le hH hΛ hτ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · obtain ⟨w, C⟩ := ctl_of_bounded_time hS hT hK hb hx hτ hρ hr hsm k
    have Q := farRead_of_bounded_time hS hT hK hb hx hτ hρ hr k
    have h1 := eval_second C Q c (C.grouped_pairs c le_rfl)
    rw [sum_fold] at h1
    simp only [filter_ne_fold, filter_ne_fold_ne]
    exact h1

end

end BlkD

/-- **Any number of gradient steps over a bounded learning time satisfies the interface of the two-fit theorem for every number of
deletions**, with `ℓ = κ √(log (e n))`. The event is the same for all removed sets: the data matrix has operator norm at most
`ϱ √n`, and the squared operator norm of every single readout is at most `ρ √n`. -/
theorem tablesUpTo_of_bounded_time (A ϱ ρ H₀ : ℝ) : ∃ C₀ κ : ℝ, 1 ≤ κ ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (K b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Cω c₀ : ℝ), 2 ≤ K → 2 ≤ b →
        S.PlainGD A → S.BoundedTime T H₀ →
        (sampleLaw K b P).real {x | ¬ (S.BoundedStack ϱ x ∧ ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b))}
          ≤ Cω / ((K : ℝ) * b) ^ 8 →
        c₀ ≤ (S.toCV T).s2 P → C₀ ≤ √((K : ℝ) * b) → ∀ M : ℕ,
        Nonempty (DeletionTablesUpTo (S.toCV T) P A c₀ Cω (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) M) := by
  obtain ⟨τ, hτd⟩ : ∃ τ : ℝ, τ = max 1 ρ := ⟨_, rfl⟩
  have hτ : 1 ≤ τ := by rw [hτd]; exact le_max_left _ _
  have hρ : ρ ≤ τ := by rw [hτd]; exact le_max_right _ _
  have hH := StableTraining.one_le_hbd A ϱ
  have hΛ : 1 ≤ BlkD.ampConst A ϱ H₀ := le_max_left _ _
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 30000000 * StableTraining.hbd A ϱ ^ 30 * BlkD.ampConst A ϱ H₀ ^ 11 * τ ^ 6 := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by
    have h1 := one_le_pow₀ hH (n := 30)
    have h2 := one_le_pow₀ hΛ (n := 11)
    have h3 := one_le_pow₀ hτ (n := 6)
    rw [hκ]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) h2) h3
  refine ⟨40800 * StableTraining.hbd A ϱ ^ 16 * BlkD.ampConst A ϱ H₀ ^ 6 * τ ^ 2, κ, hκ1, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ K b S T Cω c₀ hK hb hS hT hbad hs2 hsm M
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
  have key := fun x hx B => BlkD.tables_of_bounded_time (S := BlkD.muteGD S B) (H₀ := H₀) (T := T) (ρ := ρ) (τ := τ) (x := x)
    (BlkD.plainGD_muteGD hS (hS.nonneg (x (⟨0, by omega⟩, ⟨0, by omega⟩))) B) ⟨hT.keep_le, hT.sum_lr⟩ hK (by omega)
    (hgood x hx).1 hτ hρ (hgood x hx).2 hsm
  rw [← hκ] at key
  simp only [CVArray.del2, BlkD.loss_muteGD, Finset.empty_union, Finset.singleton_union, Finset.insert_union] at key
  exact ⟨{
    good := (toMeasurable μ bad)ᶜ
    measurable_good := (measurableSet_toMeasurable _ _).compl
    bdd := fun x k B ζ => hS.abs_score_le ζ _
    prob := by
      rw [compl_compl, measureReal_def, measure_toMeasurable]
      exact hbad
    entry := fun x hx p j B hpj _ =>
      ((key x hx B).1 p j hpj).trans (div_le_div_of_nonneg_right hκℓ (Real.sqrt_nonneg _))
    first := fun x hx k B _ c => ((key x hx B).2.1 k c).trans
      (mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    second := fun x hx k B _ c => ((key x hx B).2.2 k c).trans
      (mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    one_le := hκ1.trans hκℓ
    log_le := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hκ1)
    nondeg := hs2 }⟩

end EchoFit
