import Secret.RecGrad
/-! # The released record is one public function of the raw data and the final output weights -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot measurable_dot₂)
open scoped ENNReal NNReal

namespace Secret
variable {K b d : ℕ}

/-- The trajectory written out: the first block grows linearly in time, the output block is zero
up to step `tstar` and constant afterwards. -/
noncomputable def path (tstar : ℕ) (x : Pt K b → Raw d) (W : Fin K → Fin d → ℝ) (k : Fin K) (t : ℕ) : Par d :=
  mkP (fun j => (t : ℝ) / tstar * avec x k j) (if t ≤ tstar then 0 else W k)

theorem par_sum_apply {ι : Type*} (s : Finset ι) (g : ι → Par d) (i : Fin d ⊕ Fin d) : (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) g s

theorem par_step_apply {ι : Type*} (s : Finset ι) (g : ι → Par d) (θ : Par d) (c : ℝ) (i : Fin d ⊕ Fin d) :
    (θ - c • ∑ a ∈ s, g a) i = θ i - c * ∑ a ∈ s, g a i := by
  rw [← par_sum_apply]; rfl

theorem dim_cast {K κ : ℕ} (hK : 2 ≤ K) : ((dim K b κ : ℕ) : ℝ) = κ * (((K : ℝ) - 1) * b) := by
  unfold dim
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]

/-- One public step moves the first block by `A_k / tstar`. -/
theorem step_avec {tstar κ : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : (d : ℝ) = κ * (((K : ℝ) - 1) * b))
    (x : Pt K b → Raw d) (k : Fin K) (j : Fin d) :
    (((K : ℝ) - 1) * b)⁻¹ * ∑ s ∈ GDSpec.trainPts k ∅, -((√(κ : ℝ) * tstar)⁻¹ * (x s).1 j) = -((tstar : ℝ)⁻¹ * avec x k j) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hL : 0 < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
  unfold avec
  rw [hd]
  generalize ((K : ℝ) - 1) * b = L at hL ⊢
  rw [show L * (κ * L) = κ * (L * L) by ring, Real.sqrt_mul (Nat.cast_nonneg κ), Real.sqrt_mul_self hL.le,
    Finset.sum_neg_distrib, ← Finset.mul_sum]
  simp only [mul_inv]
  ring

section Traj
variable {tstar κ : ℕ}

theorem traj_eq (hK : 2 ≤ K) (hs : 1 ≤ tstar) (hb : 1 ≤ b) (hd : (d : ℝ) = κ * (((K : ℝ) - 1) * b)) (hard : Bool) (e0 : ℝ)
    (h : Secrets K d) (x : Pt K b → Raw d) (k : Fin K) (t : ℕ) :
    traj (member hard tstar e0 κ h) x k t = path tstar x (wvec hard e0 κ h x) k t := by
  have hs' : (tstar : ℝ) ≠ 0 := by exact_mod_cast (by omega : tstar ≠ 0)
  induction t with
  | zero => exact par_ext (fun i => by simp [traj, path]) fun i => by simp [traj, path]
  | succ t ih =>
    have e : traj (member hard tstar e0 κ h) x k (t + 1) = path tstar x (wvec hard e0 κ h x) k t - (((K : ℝ) - 1) * b)⁻¹ •
        ∑ s ∈ GDSpec.trainPts k ∅, gradient ((member hard tstar e0 κ h).obj t (x s)) (path tstar x (wvec hard e0 κ h x) k t) := by
      rw [← ih]; rfl
    rw [e]
    by_cases ht : t = tstar
    · subst ht
      have hp : path t x (wvec hard e0 κ h x) k t = mkP (avec x k) 0 := by
        unfold path
        rw [ite_eq_left le_rfl]
        congr 1
        funext j
        rw [div_self hs', one_mul]
      rw [hp, Finset.sum_congr rfl fun s _ => gradient_secret hard t e0 κ h (x s) (avec x k)]
      refine par_ext (fun i => ?_) fun i => ?_
      · rw [par_step_apply]
        simp only [mkP_inl, path]
        rw [step_avec hK hb hd]
        push_cast
        field_simp
        ring
      · rw [par_step_apply]
        simp only [mkP_inr, path, Pi.zero_apply, ite_eq_right (by omega : ¬ t + 1 ≤ t)]
        rw [Finset.sum_neg_distrib]
        unfold wvec
        ring
    · rw [Finset.sum_congr rfl fun s _ => congrFun (gradient_public hard tstar e0 κ h (x s) ht) _]
      refine par_ext (fun i => ?_) fun i => ?_
      · rw [par_step_apply]
        simp only [mkP_inl, path]
        rw [step_avec hK hb hd]
        push_cast
        field_simp
        ring
      · rw [par_step_apply]
        simp only [mkP_inr, path, Pi.zero_apply, Finset.sum_const_zero, mul_zero, sub_zero]
        by_cases h1 : t ≤ tstar
        · rw [ite_eq_left h1, ite_eq_left (by omega)]
        · rw [ite_eq_right h1, ite_eq_right (by omega)]

/-- The training objective along the path carries no information on the hidden constants. -/
theorem obj_path (hard : Bool) (e0 : ℝ) (h : Secrets K d) (x : Pt K b → Raw d) (W : Fin K → Fin d → ℝ) (k : Fin K) (t : ℕ) (z : Raw d) :
    (member hard tstar e0 κ h).obj t z (path tstar x W k t)
      = -((√(κ : ℝ) * tstar)⁻¹ * dot z.1 (fstP (path tstar x W k t))) := by
  have e : (if t = tstar then sec hard e0 κ h z (fstP (path tstar x W k t)) (sndP (path tstar x W k t)) else 0) = 0 := by
    split_ifs with ht
    · have hw : sndP (path tstar x W k t) = 0 := by
        unfold path
        rw [sndP_mkP, ite_eq_left ht.le]
      rw [hw]
      exact (lin_sec hard e0 κ h z _).zero
    · rfl
  change _ - (if t = tstar then _ else _) = _
  rw [e, sub_zero]

end Traj

theorem continuous_sndP : Continuous (sndP (d := d)) := by
  unfold sndP; fun_prop

theorem measurable_path (tstar : ℕ) (k : Fin K) (t : ℕ) :
    Measurable fun q : (Pt K b → Raw d) × (Fin K → Fin d → ℝ) => path tstar q.1 q.2 k t := by
  unfold path
  refine measurable_mkP (Measurable.of_eval fun j => ?_) ?_
  · exact ((measurable_pi_apply j).comp ((measurable_avec k).comp measurable_fst)).const_mul _
  · split_ifs
    · exact measurable_const
    · exact (measurable_pi_apply k).comp measurable_snd

/-- The public function that rebuilds the whole record. -/
noncomputable def rebuild (φ : ℝ → ℝ) (T tstar κ : ℕ) (q : (Pt K b → Raw d) × (Fin K → Fin d → ℝ)) : Rec K b T d :=
  (q.1, fun k t => path tstar q.1 q.2 k t, fun k t p => evalLoss φ (q.1 p) (path tstar q.1 q.2 k t),
    fun k t p => -((√(κ : ℝ) * tstar)⁻¹ * dot (q.1 p).1 (fstP (path tstar q.1 q.2 k t))),
    fun _ t p => if (t : ℕ) ∈ ({tstar} : Finset ℕ) then 0 else mkP (fun j => -((√(κ : ℝ) * tstar)⁻¹ * (q.1 p).1 j)) 0,
    fun _ _ _ => 0)

theorem measurable_rebuild {φ : ℝ → ℝ} (hφ : Measurable φ) (T tstar κ : ℕ) :
    Measurable (rebuild (K := K) (b := b) (d := d) φ T tstar κ) := by
  have hx : ∀ p : Pt K b, Measurable fun q : (Pt K b → Raw d) × (Fin K → Fin d → ℝ) => (q.1 p).1 := fun p =>
    measurable_fst.comp ((measurable_pi_apply p).comp measurable_fst)
  unfold rebuild
  refine Measurable.prodMk measurable_fst (Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_
    (Measurable.prodMk ?_ measurable_const))))
  · exact Measurable.of_eval fun k => Measurable.of_eval fun t => measurable_path tstar k t
  · refine Measurable.of_eval fun k => Measurable.of_eval fun t => Measurable.of_eval fun p => ?_
    unfold evalLoss
    exact hφ.comp (measurable_dot₂ (hx p) (continuous_sndP.measurable.comp (measurable_path tstar k t)))
  · refine Measurable.of_eval fun k => Measurable.of_eval fun t => Measurable.of_eval fun p => ?_
    exact ((measurable_dot₂ (hx p) (continuous_fstP.measurable.comp (measurable_path tstar k t))).const_mul _).neg
  · refine Measurable.of_eval fun k => Measurable.of_eval fun t => Measurable.of_eval fun p => ?_
    split_ifs
    · exact measurable_const
    · exact measurable_mkP (Measurable.of_eval fun j => (((measurable_pi_apply j).comp (hx p)).const_mul _).neg) measurable_const

/-- **Record block.** Everything that is released is a public measurable function of the raw data
and the final output weights; the two families differ only through the latter. -/
theorem recordBlock {Φ : ℕ → ℝ → ℝ} (hΦ : ∀ κ, Measurable (Φ κ)) : RecordBlock Φ := by
  intro K T tstar κ b hK h1 h2 _ hb
  refine ⟨rebuild (Φ κ) T tstar κ, measurable_rebuild (hΦ κ) T tstar κ, fun hard e0 h x => ?_⟩
  have ht := traj_eq (κ := κ) hK h1 hb (dim_cast hK) hard e0 h x
  refine ⟨?_, ?_⟩
  · unfold record rebuild
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · funext k t
      exact ht k t
    · funext k t p
      change evalLoss _ _ (traj _ x k t) = _
      rw [ht k t]
    · funext k t p
      change (member hard tstar e0 κ h).obj t (x p) (traj _ x k t) = _
      rw [ht k t]
      exact obj_path hard e0 h x _ k t (x p)
    · funext k t p
      change (if (t : ℕ) ∈ ({tstar} : Finset ℕ) then _ else _) = if (t : ℕ) ∈ ({tstar} : Finset ℕ) then _ else _
      split_ifs with hm
      · rfl
      · exact congrFun (gradient_public hard tstar e0 κ h (x p) fun he => hm (Finset.mem_singleton.2 he)) _
    · funext k t p
      change (if (t : ℕ) ∈ ({tstar} : Finset ℕ) then _ else _) = _
      split_ifs with hm
      · rfl
      · rw [gradient_public hard tstar e0 κ h (x p) fun he => hm (Finset.mem_singleton.2 he)]
        exact fderiv_const_apply _
  · funext k
    unfold foldW
    rw [ht k T]
    unfold path
    rw [sndP_mkP, ite_eq_right (by omega)]

end Secret
