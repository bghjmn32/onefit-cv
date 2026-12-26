import Secret.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
/-! # Gradient of the training objective at a point whose output block is zero -/

open MeasureTheory ProbabilityTheory Finset InnerProductSpace
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot)
open scoped ENNReal NNReal Topology

namespace Secret
variable {K b d : ℕ}

/-- The parameter with blocks `a` and `w`. -/
noncomputable def mkP (a w : Fin d → ℝ) : Par d := WithLp.toLp 2 (Sum.elim a w)

@[simp] theorem mkP_inl (a w : Fin d → ℝ) (i : Fin d) : mkP a w (Sum.inl i) = a i := rfl
@[simp] theorem mkP_inr (a w : Fin d → ℝ) (i : Fin d) : mkP a w (Sum.inr i) = w i := rfl
@[simp] theorem fstP_mkP (a w : Fin d → ℝ) : fstP (mkP a w) = a := rfl
@[simp] theorem sndP_mkP (a w : Fin d → ℝ) : sndP (mkP a w) = w := rfl

theorem par_ext {θ η : Par d} (h1 : ∀ i, θ (Sum.inl i) = η (Sum.inl i)) (h2 : ∀ i, θ (Sum.inr i) = η (Sum.inr i)) : θ = η := by
  ext i
  rcases i with i | i
  · exact h1 i
  · exact h2 i

theorem measurable_mkP {A : Type*} [MeasurableSpace A] {f g : A → Fin d → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun q => mkP (f q) (g q) := by
  unfold mkP
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => ?_)
  rcases i with i | i
  · exact (measurable_pi_apply i).comp hf
  · exact (measurable_pi_apply i).comp hg

/-- A function of a vector that is determined linearly by its values on the coordinate vectors. -/
def Lin (f : (Fin d → ℝ) → ℝ) : Prop := ∀ w, f w = ∑ j, w j * f (Pi.single j 1)

theorem lin_coord (i : Fin d) : Lin fun w : Fin d → ℝ => w i := by
  intro w; simp [Pi.single_apply]

theorem Lin.const_mul {f : (Fin d → ℝ) → ℝ} (hf : Lin f) (c : ℝ) : Lin fun w => c * f w := by
  intro w
  simp only
  rw [hf w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Lin.mul_const {f : (Fin d → ℝ) → ℝ} (hf : Lin f) (c : ℝ) : Lin fun w => f w * c := by
  intro w
  simp only
  rw [hf w, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Lin.add {f g : (Fin d → ℝ) → ℝ} (hf : Lin f) (hg : Lin g) : Lin fun w => f w + g w := by
  intro w
  simp only
  rw [hf w, hg w, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem lin_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin d → ℝ) → ℝ} (hf : ∀ i, Lin (f i)) : Lin fun w => ∑ i ∈ s, f i w := by
  intro w
  simp only
  rw [Finset.sum_congr rfl fun i _ => hf i w, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]

theorem Lin.zero {f : (Fin d → ℝ) → ℝ} (hf : Lin f) : f 0 = 0 := by rw [hf 0]; simp

theorem lin_dot (a : Fin d → ℝ) : Lin fun w => dot a w := by
  unfold dot
  exact lin_sum _ fun i => (lin_coord i).const_mul _

theorem lin_ten (a : Fin d → ℝ) (s : Fin K) (J : Fin K → Fin d) : Lin fun w => ten (slot a w s) J := by
  have h : ∀ w : Fin d → ℝ, ten (slot a w s) J = w (J s) * ∏ m ∈ Finset.univ.erase s, a (J m) := by
    intro w
    unfold ten
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
    congr 1
    · rw [slot_apply, ite_eq_left rfl]
    · refine Finset.prod_congr rfl fun m hm => ?_
      rw [slot_apply, ite_eq_right (Finset.ne_of_mem_erase hm)]
  simp only [h]
  exact (lin_coord (J s)).mul_const _

/-- The secret term is linear in the output block. -/
theorem lin_sec (hard : Bool) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (z : Raw d) (a : Fin d → ℝ) : Lin fun w => sec hard e0 κ h z a w := by
  unfold sec tform form0
  refine Lin.add (Lin.add (Lin.add ?_ ?_) ?_) ?_
  · exact ((lin_sum _ fun s => (lin_sum _ fun J => (lin_ten a s J).const_mul _).const_mul _).const_mul _).const_mul _
  · exact ((lin_sum _ fun i => lin_sum _ fun j => ((lin_coord i).mul_const _).const_mul _).const_mul _).const_mul _
  · exact ((lin_dot z.1).const_mul _).const_mul _
  · exact ((lin_dot _).const_mul _).const_mul _

theorem continuous_slot (w : Fin d → ℝ) (s m : Fin K) (i : Fin d) : Continuous fun a : Fin d → ℝ => slot a w s m i := by
  simp only [slot_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_apply i

/-- The secret term is continuous in the first block. -/
theorem continuous_sec (hard : Bool) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (z : Raw d) (w : Fin d → ℝ) :
    Continuous fun a => sec hard e0 κ h z a w := by
  have h1 : ∀ s : Fin K, Continuous fun a : Fin d → ℝ => tform h.1 (tagOf hard s) (slot a w s) := by
    intro s
    unfold tform ten
    refine continuous_const.mul (continuous_finsetSum _ fun J _ => continuous_const.mul ?_)
    change Continuous fun a : Fin d → ℝ => ∏ m, slot a w s m (J m)
    exact continuous_finsetProd Finset.univ fun m _ => continuous_slot w s m (J m)
  have h2 : Continuous fun a : Fin d → ℝ => form0 h.1 w a := by unfold form0; fun_prop
  have h3 : Continuous fun a : Fin d → ℝ => form1 h.1 z.2 a := by unfold form1; fun_prop
  have h4 : Continuous fun a : Fin d → ℝ => dot (sig h.1) a := by unfold dot; fun_prop
  unfold sec
  exact (((continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun s _ => h1 s))).add
    (continuous_const.mul h2)).add (continuous_const.mul (h3.mul continuous_const))).add
    (continuous_const.mul (h4.mul continuous_const))

/-- Product of a linear functional that vanishes at `x` and a function continuous at `x`. -/
theorem hasFDerivAt_mul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (l : E →L[ℝ] ℝ) (g : E → ℝ) (x : E) (h0 : l x = 0)
    (hg : ContinuousAt g x) : HasFDerivAt (fun y => l y * g y) (g x • l) x := by
  rw [hasFDerivAt_iff_isLittleO]
  have e : (fun y => l y * g y - l x * g x - (g x • l) (y - x)) = fun y => l (y - x) * (g y - g x) := by
    funext y
    have e1 : (g x • l) (y - x) = g x * l (y - x) := rfl
    rw [e1, map_sub, h0]
    ring
  rw [e]
  have h1 : (fun y => l (y - x)) =O[𝓝 x] fun y => y - x := l.isBigO_sub _ x
  have h2 : (fun y => g y - g x) =o[𝓝 x] fun _ => (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]
    have h := hg.tendsto.sub_const (g x)
    rwa [sub_self] at h
  simpa using (h1.norm_right.mul_isLittleO h2)

theorem inner_mkP (a w : Fin d → ℝ) (θ : Par d) : ⟪mkP a w, θ⟫_ℝ = dot a (fstP θ) + dot w (sndP θ) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  unfold dot
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by simp [fstP, sndP, mul_comm]

theorem continuous_fstP : Continuous (fstP (d := d)) := by
  unfold fstP; fun_prop

/-- The secret term as a function of all parameters: gradient at a point with zero output block. -/
theorem hasGradientAt_sec (hard : Bool) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (z : Raw d) (a : Fin d → ℝ) :
    HasGradientAt (fun θ : Par d => sec hard e0 κ h z (fstP θ) (sndP θ))
      (mkP 0 fun j => sec hard e0 κ h z a (Pi.single j 1)) (mkP a 0) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have e : (fun θ : Par d => sec hard e0 κ h z (fstP θ) (sndP θ))
      = fun θ => ∑ j, (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j : Fin d ⊕ Fin d)) θ * sec hard e0 κ h z (fstP θ) (Pi.single j 1) := by
    funext θ
    exact lin_sec hard e0 κ h z (fstP θ) (sndP θ)
  rw [e]
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (x := (mkP a 0 : Par d)) fun (j : Fin d) _ =>
    hasFDerivAt_mul_zero (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j : Fin d ⊕ Fin d)) (fun θ : Par d => sec hard e0 κ h z (fstP θ) (Pi.single j 1))
      (mkP a 0) (by simp) ((continuous_sec hard e0 κ h z _).comp continuous_fstP).continuousAt
  refine hs.congr_fderiv ?_
  ext θ
  rw [InnerProductSpace.toDual_apply_apply, inner_mkP]
  simp [dot, sndP]

/-- The public linear term has a constant gradient. -/
theorem hasGradientAt_linear (c : ℝ) (y : Fin d → ℝ) (θ : Par d) :
    HasGradientAt (fun θ : Par d => -(c * dot y (fstP θ))) (mkP (fun j => -(c * y j)) 0) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have e : (fun θ : Par d => -(c * dot y (fstP θ))) = fun θ => (InnerProductSpace.toDual ℝ (Par d) (mkP (fun j => -(c * y j)) 0)) θ := by
    funext θ
    rw [InnerProductSpace.toDual_apply_apply, inner_mkP]
    unfold dot
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact ContinuousLinearMap.hasFDerivAt _

variable (hard : Bool) (tstar : ℕ) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (z : Raw d)

/-- Away from step `tstar` the per-example gradient is a constant vector. -/
theorem gradient_public {t : ℕ} (ht : t ≠ tstar) :
    gradient ((member hard tstar e0 κ h).obj t z) = fun _ => mkP (fun j => -((√(κ : ℝ) * tstar)⁻¹ * z.1 j)) 0 := by
  funext θ
  have e : (member hard tstar e0 κ h).obj t z = fun θ => -((√(κ : ℝ) * tstar)⁻¹ * dot z.1 (fstP θ)) := by
    funext θ
    simp only [member, ite_eq_right ht, sub_zero]
  rw [e]
  exact (hasGradientAt_linear _ _ θ).gradient

/-- At step `tstar` and a point with zero output block. -/
theorem gradient_secret (a : Fin d → ℝ) :
    gradient ((member hard tstar e0 κ h).obj tstar z) (mkP a 0)
      = mkP (fun j => -((√(κ : ℝ) * tstar)⁻¹ * z.1 j)) fun j => -sec hard e0 κ h z a (Pi.single j 1) := by
  have e : (member hard tstar e0 κ h).obj tstar z
      = fun θ => -((√(κ : ℝ) * tstar)⁻¹ * dot z.1 (fstP θ)) - sec hard e0 κ h z (fstP θ) (sndP θ) := by
    funext θ
    simp only [member, ite_true]
  rw [e]
  have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_linear (√(κ : ℝ) * tstar)⁻¹ z.1 (mkP a 0))).sub
    (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_sec hard e0 κ h z a))
  rw [← map_sub] at h1
  have h2 := (hasGradientAt_iff_hasFDerivAt.2 h1).gradient
  refine Eq.trans h2 (par_ext (fun i => ?_) fun i => ?_) <;> simp

end Secret
