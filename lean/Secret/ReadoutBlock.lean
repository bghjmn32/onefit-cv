import Secret.RecGrad
import Secret.Main
/-! # The tangent table of the interval theorem is one measurable function of the record -/

open MeasureTheory ProbabilityTheory Finset InnerProductSpace
open CVNet (Pt sampleLaw GDSpec LSpec)
open NetPrice (gs dot measurable_dot₂)
open scoped ENNReal NNReal

namespace Secret
variable {K b d T : ℕ}

/-- Gradient of the evaluation loss with respect to all parameters. -/
noncomputable def lossGrad (φ : ℝ → ℝ) (z : Raw d) (θ : Par d) : Par d := mkP 0 fun j => deriv φ (dot z.1 (sndP θ)) * z.1 j

theorem gradient_evalLoss {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (z : Raw d) (θ : Par d) : gradient (evalLoss φ z) θ = lossGrad φ z θ := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have e : evalLoss φ z = φ ∘ fun θ : Par d => (InnerProductSpace.toDual ℝ (Par d) (mkP 0 z.1)) θ := by
    funext θ
    have h1 : (InnerProductSpace.toDual ℝ (Par d) (mkP 0 z.1)) θ = dot z.1 (sndP θ) := by
      rw [InnerProductSpace.toDual_apply_apply, inner_mkP]
      simp [dot]
    simp only [Function.comp, h1, evalLoss]
  have h2 : (InnerProductSpace.toDual ℝ (Par d) (mkP 0 z.1)) θ = dot z.1 (sndP θ) := by
    rw [InnerProductSpace.toDual_apply_apply, inner_mkP]
    simp [dot]
  rw [e]
  have h3 := (hφ ((InnerProductSpace.toDual ℝ (Par d) (mkP 0 z.1)) θ)).hasDerivAt.comp_hasFDerivAt θ
    (InnerProductSpace.toDual ℝ (Par d) (mkP 0 z.1)).hasFDerivAt
  refine h3.congr_fderiv ?_
  ext η
  have h4 : (deriv φ ((InnerProductSpace.toDual ℝ (Par d) (mkP 0 z.1)) θ) • (InnerProductSpace.toDual ℝ (Par d) (mkP 0 z.1))) η
      = deriv φ (dot z.1 (sndP θ)) * dot z.1 (sndP η) := by
    rw [h2]
    change _ * (InnerProductSpace.toDual ℝ (Par d) (mkP 0 z.1)) η = _
    rw [InnerProductSpace.toDual_apply_apply, inner_mkP]
    simp [dot]
  rw [h4, InnerProductSpace.toDual_apply_apply, lossGrad, inner_mkP]
  unfold dot
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The tangent recursion of plain gradient descent, computed from recorded per-example gradients
`Gr` and Hessians `He`. -/
noncomputable def tg (Gr : Fin K → Fin T → Pt K b → Par d) (He : Fin K → Fin T → Pt K b → Par d →L[ℝ] Par d) (k : Fin K)
    (R : Finset (Pt K b)) (j : Pt K b) : ℕ → Par d
  | 0 => 0
  | t + 1 => if ht : t < T then tg Gr He k R j t - (((K : ℝ) - 1) * b)⁻¹ • (Gr k ⟨t, ht⟩ j
      + ∑ s ∈ GDSpec.trainPts k R, He k ⟨t, ht⟩ s (tg Gr He k R j t)) else 0

/-- The table read off from a record. -/
noncomputable def readTable (φ : ℝ → ℝ) (r : Rec K b T d) (a : Fin K → Finset (Fin b)) (i j : Pt K b) : ℝ :=
  if i.1 = j.1 then 0 else
    ⟪lossGrad φ (r.1 i) (r.2.1 i.1 (Fin.last T)),
      tg r.2.2.2.2.1 r.2.2.2.2.2 i.1 (univ.filter fun p : Pt K b => p.1 = j.1 ∧ p.2 ∈ a j.1) j T⟫_ℝ

theorem measurable_tg {A : Type*} [MeasurableSpace A] {Gr : A → Fin K → Fin T → Pt K b → Par d}
    {He : A → Fin K → Fin T → Pt K b → Par d →L[ℝ] Par d} (hG : ∀ k t p, Measurable fun q => Gr q k t p)
    (hH : ∀ k t p, Measurable fun q => He q k t p) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) (t : ℕ) :
    Measurable fun q => tg (Gr q) (He q) k R j t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    unfold tg
    split_ifs with ht
    · refine ih.sub ((measurable_const_smul ((((K : ℝ) - 1) * b)⁻¹)).comp ((hG k ⟨t, ht⟩ j).add (Finset.measurable_fun_sum _ fun s _ => ?_)))
      exact (ContinuousLinearMap.measurable_apply₂ (𝕜 := ℝ) (E := Par d) (F := Par d)).comp ((hH k ⟨t, ht⟩ s).prodMk ih)
    · exact measurable_const

theorem measurable_sndP : Measurable (sndP (d := d)) := by
  have h : Continuous (sndP (d := d)) := by unfold sndP; fun_prop
  exact h.measurable

theorem measurable_lossGrad {A : Type*} [MeasurableSpace A] (φ : ℝ → ℝ) {z : A → Raw d} {θ : A → Par d} (hz : Measurable z)
    (hθ : Measurable θ) : Measurable fun q => lossGrad φ (z q) (θ q) := by
  unfold lossGrad
  refine measurable_mkP measurable_const (Measurable.of_eval fun j => ?_)
  exact ((measurable_deriv φ).comp (measurable_dot₂ (measurable_fst.comp hz) (measurable_sndP.comp hθ))).mul
    ((measurable_pi_apply j).comp (measurable_fst.comp hz))

theorem measurable_readTable (φ : ℝ → ℝ) (a : Fin K → Finset (Fin b)) (i j : Pt K b) :
    Measurable fun r : Rec K b T d => readTable φ r a i j := by
  unfold readTable
  split_ifs
  · exact measurable_const
  · have m1 : Measurable fun r : Rec K b T d => r.2.2.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have m2 : Measurable fun r : Rec K b T d => r.2.2.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    refine Measurable.inner (measurable_lossGrad φ ((measurable_pi_apply i).comp measurable_fst) ?_) (measurable_tg ?_ ?_ _ _ _ _)
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
    · exact fun k t p => (measurable_pi_apply p).comp ((measurable_pi_apply t).comp ((measurable_pi_apply k).comp m1))
    · exact fun k t p => (measurable_pi_apply p).comp ((measurable_pi_apply t).comp ((measurable_pi_apply k).comp m2))

section Equal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {φ : ℝ → ℝ} {S : LSpec (Raw d) (Par d) E K b} {M : Member d}

theorem Realises.query_eq (h : Realises φ S M) (x : Pt K b → Raw d) (k : Fin K) (t : ℕ) : S.query x k ∅ t = traj M x k t := by
  unfold LSpec.query
  rw [Finset.sum_eq_single t]
  · rw [h.γ, ite_eq_left rfl, one_smul, h.theta_eq]
  · intro u _ hu
    rw [h.γ, ite_eq_right hu, zero_smul]
  · intro hn
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self t)) hn

theorem Realises.tan_eq (h : Realises φ S M) (x : Pt K b → Raw d) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) (t : ℕ) (ht : t ≤ T) :
    S.tan x k R j t = tg (fun k (t : Fin T) p => gradient (M.obj t (x p)) (traj M x k t))
      (fun k (t : Fin T) p => fderiv ℝ (gradient (M.obj t (x p))) (traj M x k t)) k R j t := by
  induction t with
  | zero => rw [S.tan_zero]; rfl
  | succ t ih =>
    have ht' : t < T := ht
    have ih' := ih ht'.le
    have hp : ∀ z, S.pgrad t z = gradient (M.obj t z) := fun z => funext fun θ => h.obj t z θ
    have hα : ∑ r ∈ range (t + 1), S.α t r • S.tan x k R j r = S.tan x k R j t := by
      rw [Finset.sum_eq_single t]
      · rw [h.α, ite_eq_left rfl, one_smul]
      · intro u _ hu; rw [h.α, ite_eq_right hu, zero_smul]
      · intro hn; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self t)) hn
    have hγ : ∑ r ∈ range (t + 1), S.γ t r • S.tan x k R j r = S.tan x k R j t := by
      rw [Finset.sum_eq_single t]
      · rw [h.γ, ite_eq_left rfl, one_smul]
      · intro u _ hu; rw [h.γ, ite_eq_right hu, zero_smul]
      · intro hn; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self t)) hn
    rw [S.tan_succ, hα, Finset.sum_eq_single t]
    · rw [hγ, h.β, ite_eq_left rfl, one_div, h.wt, one_smul, h.query_eq, hp, ih', tg, dite_eq_left ht']
      congr 2
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h.wt, one_smul]
      unfold LSpec.hess
      rw [hp]
    · intro u _ hu
      rw [h.β, ite_eq_right hu, zero_div, zero_smul]
    · intro hn; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self t)) hn

theorem Realises.dfold_eq (hφ : Differentiable ℝ φ) (h : Realises φ S M) (x : Pt K b → Raw d) (a : Fin K → Finset (Fin b)) :
    S.dfold T x a = readTable φ (record φ T ∅ M x) a := by
  funext i j
  unfold LSpec.dfold readTable
  split_ifs with hij
  · rfl
  · have h1 : S.loss (x i) = evalLoss φ (x i) := funext fun θ => h.loss (x i) θ
    rw [h1, h.theta_eq, gradient_evalLoss hφ, h.tan_eq x i.1 _ j T le_rfl]
    congr 1

end Equal

/-- **Readout block**, for every family of differentiable links. -/
theorem readoutBlock {Φ : ℕ → ℝ → ℝ} (hΦ : ∀ κ, Differentiable ℝ (Φ κ)) : ReadoutBlock Φ := by
  intro κ K b T d
  refine ⟨readTable (Φ κ), measurable_readTable (Φ κ), ?_⟩
  intro E _ _ _ _ _ S M h x a
  exact Realises.dfold_eq (hΦ κ) h x a

end Secret
