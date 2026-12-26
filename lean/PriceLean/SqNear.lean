import PriceLean.SqMap
/-! # Convergence in total variation, and of `D` and `C` -/
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

lemma Tame.at_zero {ι κ : Type*} [Fintype ι] [Fintype κ] {F : ℝ → (ι → κ → ℝ) → ℝ} (hF : Tame F) :
    Tame fun (_ : ℝ) ω => F 0 ω := by
  obtain ⟨H, h1, h2⟩ := hF.dom
  exact ⟨hF.smooth.comp (contDiff_const.prodMk contDiff_snd), H, h1, fun _ _ ω => h2 0 (by simp) ω⟩

section T
variable (π : RPar) (m : ℕ)

attribute [local irreducible] sqTab sqTar

/-- Overall translation of `u`. -/
noncomputable def sqc (ε : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) : ℝ := (sqTar π m 0 ω - sqTar π m ε ω) / π.κ

/-- Translates only `u`. -/
noncomputable def sqSh (ε : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) : Pt K b → Option (Option (Fin m)) → ℝ :=
  fun q c => match c with
    | none => ω q none + sqc π m ε ω
    | some c' => ω q (some c')

/-- A small change of the coordinates. -/
noncomputable def sqT (ε : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) : Pt K b → Option (Option (Fin m)) → ℝ :=
  fun q c => match c with
    | none => ω q none + sqc π m ε ω
    | some none => ω q (some none) + (sqTab π m ε ω q - sqTab π m 0 (sqSh π m ε ω) q) / π.r0
    | some (some j) => ω q (some (some j))

lemma smooth_sqc : ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => sqc π m q.1 q.2 :=
  ((tame_tar π m).at_zero.smooth.sub (tame_tar π m).smooth).div_const _

lemma smooth_sqSh : ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => sqSh π m q.1 q.2 := by
  refine contDiff_pi.2 fun p => contDiff_pi.2 fun c => ?_
  cases c with
  | none =>
    exact (Tame.coord p none).smooth.add
      (smooth_sqc π m)
  | some c' => exact (Tame.coord p (some c')).smooth

lemma smooth_sqT : ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => sqT π m q.1 q.2 := by
  refine contDiff_pi.2 fun p => contDiff_pi.2 fun c => ?_
  cases c with
  | none =>
    exact (Tame.coord p none).smooth.add
      (smooth_sqc π m)
  | some c' =>
    cases c' with
    | none =>
      have h1 : ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => sqTab π m 0 (sqSh π m q.1 q.2) p :=
        ContDiff.comp (g := fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => sqTab π m q.1 q.2 p)
          (f := fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => ((0 : ℝ), sqSh π m q.1 q.2))
          (tame_tab π m p).smooth (contDiff_const.prodMk (smooth_sqSh π m))
      show ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) =>
        q.2 p (some none) + (sqTab π m q.1 q.2 p - sqTab π m 0 (sqSh π m q.1 q.2) p) / π.r0
      exact (Tame.coord p (some none)).smooth.add
        (((tame_tab π m p).smooth.sub h1).div_const _)
    | some j =>
      show ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => q.2 p (some (some j))
      exact (Tame.coord p (some (some j))).smooth

lemma sqSh_zero (ω : Pt K b → Option (Option (Fin m)) → ℝ) : sqSh π m 0 ω = ω := by
  funext q c
  cases c with
  | none => simp [sqSh, sqc]
  | some c' => rfl

lemma sqT_zero (ω : Pt K b → Option (Option (Fin m)) → ℝ) : sqT π m 0 ω = ω := by
  funext q c
  cases c with
  | none => simp [sqT, sqc]
  | some c' => cases c' with
    | none => simp [sqT, sqSh_zero]
    | some j => rfl

variable {π m}

lemma sqTab_xi (hK : 2 ≤ K) (hb : 1 ≤ b) (hτ : π.τ ≠ 0) (hlam : 0 ≤ π.lam)
    {ω ω' : Pt K b → Option (Option (Fin m)) → ℝ} (h1 : ∀ q, ω q none = ω' q none)
    (h2 : ∀ q j, ω q (some (some j)) = ω' q (some (some j))) (p : Pt K b) :
    sqTab π m 0 ω p = sqTab π m 0 ω' p + π.r0 * (ω p (some none) - ω' p (some none)) := by
  rw [sqTab_zero, sqTab_zero, rtable hK hb π hτ hlam m, rtable hK hb π hτ hlam m]
  have e1 : (fun q => ω q none) = fun q => ω' q none := funext h1
  have e2 : ∀ j, (fun q => ω q (some (some j))) = fun q => ω' q (some (some j)) := fun j => funext fun q => h2 q j
  simp only [e1, e2]
  ring

lemma sqTab_T (hK : 2 ≤ K) (hb : 1 ≤ b) (hτ : π.τ ≠ 0) (hlam : 0 ≤ π.lam) (hr : π.r0 ≠ 0) (ε : ℝ)
    (ω : Pt K b → Option (Option (Fin m)) → ℝ) (p : Pt K b) : sqTab π m 0 (sqT π m ε ω) p = sqTab π m ε ω p := by
  rw [sqTab_xi hK hb hτ hlam (ω := sqT π m ε ω) (ω' := sqSh π m ε ω) (fun _ => rfl) (fun _ _ => rfl) p]
  simp only [sqT]
  have : sqSh π m ε ω p (some none) = ω p (some none) := rfl
  rw [this]
  field_simp
  ring

lemma sqTar_T (hK : 2 ≤ K) (hb : 1 ≤ b) (hτ : π.τ ≠ 0) (hκ : π.κ ≠ 0) (ε : ℝ)
    (ω : Pt K b → Option (Option (Fin m)) → ℝ) : sqTar π m 0 (sqT π m ε ω) = sqTar π m ε ω := by
  have hn : (K : ℝ) * b ≠ 0 := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  have h0 : ∀ ω : Pt K b → Option (Option (Fin m)) → ℝ, sqTar π m 0 ω = rtarget K b π fun q => ω q none := fun ω => by
    rw [sqTar_zero, rRbar hK hb π hτ m]
  have h1 : rtarget K b π (fun q => sqT π m ε ω q none) = rtarget K b π (fun q => ω q none) - π.κ * sqc π m ε ω := by
    unfold rtarget
    simp only [sqT]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [h0, h1, ← h0, sqc]
  field_simp
  ring

/-- Joint law of (table, target) in the squared-loss model after subtracting the common constant. -/
noncomputable def sqLaw (K b : ℕ) (π : RPar) (m : ℕ) (ε : ℝ) : Measure ((Pt K b → ℝ) × ℝ) :=
  (gaussCoord (Pt K b) (Option (Option (Fin m)))).map fun ω => (sqTab π m ε ω, sqTar π m ε ω)

lemma measurable_sqPair (ε : ℝ) : Measurable fun ω : Pt K b → Option (Option (Fin m)) → ℝ =>
    ((sqTab π m ε ω, sqTar π m ε ω) : (Pt K b → ℝ) × ℝ) :=
  (Measurable.of_eval fun p => ((tame_tab π m p).continuous ε).measurable).prodMk ((tame_tar π m).continuous ε).measurable

lemma sqLaw_zero : sqLaw K b π m 0 = jointLaw K b (ridge _) (rpop π m) := by
  unfold jointLaw
  have m1 : Measurable fun x : Pt K b → ℝ × (Option (Fin m) → ℝ) =>
      (lossTable (ridge _) x, Rbar (ridge _) (rpop π m) x) := by
    have h : ∀ k, Measurable fun x : Pt K b → ℝ × (Option (Fin m) → ℝ) => foldRisk (ridge _) (rpop π m) x k := by
      intro k
      simp only [ridge_foldRisk (rpop_ridgeSq π m)]
      fun_prop
    refine measurable_ridge_table.prodMk ?_
    unfold Rbar
    fun_prop
  have m2 : Measurable fun (ω : Pt K b → Option (Option (Fin m)) → ℝ) p => rpoint π m (ω p) :=
    Measurable.of_eval fun p => (measurable_rpoint π m).comp (measurable_pi_apply p)
  rw [sampleLaw_rpop, Measure.map_map m1 m2]
  unfold sqLaw
  congr 1
  funext ω
  refine Prod.ext (funext fun p => ?_) ?_
  · exact sqTab_zero π m ω p
  · exact sqTar_zero π m ω

theorem sq_near (hK : 2 ≤ K) (hb : 1 ≤ b) (hτ : π.τ ≠ 0) (hlam : 0 ≤ π.lam) (hr : π.r0 ≠ 0) (hκ : π.κ ≠ 0) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ ε in 𝓝 (0 : ℝ), TVLe (sqLaw K b π m ε) (jointLaw K b (ridge _) (rpop π m)) η := by
  have hp := perturb_gauss (ι := Pt K b) (κ := Option (Option (Fin m))) (T := sqT π m) (smooth_sqT π m) (sqT_zero π m) hη
  refine hp.mono fun ε h => ?_
  have h' := h.map (measurable_sqPair (K := K) (b := b) (π := π) (m := m) 0)
  have cT : Continuous (sqT (K := K) (b := b) π m ε) :=
    (smooth_sqT π m).continuous.comp (by fun_prop : Continuous fun ω : Pt K b → Option (Option (Fin m)) → ℝ => (ε, ω))
  rw [Measure.map_map (measurable_sqPair 0) cT.measurable] at h'
  have e : (fun ω : Pt K b → Option (Option (Fin m)) → ℝ => ((sqTab π m 0 ω, sqTar π m 0 ω) : (Pt K b → ℝ) × ℝ))
      ∘ sqT π m ε = fun ω => (sqTab π m ε ω, sqTar π m ε ω) := by
    funext ω
    refine Prod.ext (funext fun p => ?_) ?_
    · exact sqTab_T hK hb hτ hlam hr ε ω p
    · exact sqTar_T hK hb hτ hκ ε ω
  rw [e] at h'
  rw [← sqLaw_zero]
  exact h'

end T

end PriceOfTable
