import PolyPrice.LeafE
/-! # The variance identity: common part -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

lemma vr_dot0 {ι : Type*} [Fintype ι] (u : ι → ℝ) : ∫ x, dot u x ∂gs ι = 0 := by
  unfold NetPrice.dot
  rw [integral_finsetSum _ fun i _ => ((mo_gs i).cmul _).int]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : ∫ x : ι → ℝ, x i ∂gs ι = 0 :=
    (mp_int (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i) mo_gauss.aes).trans integral_id_gaussianReal
  rw [integral_const_mul, h, mul_zero]

section
variable {K b m r d : ℕ}

lemma vr_tk (hK : 2 ≤ K) (hb : 1 ≤ b) (e : Pt K b → ℝ) : mn (fun p : Pt K b => tk p.1 e) = mn e := by
  have hb0 : (b : ℝ) ≠ 0 := by
    have : (0 : ℝ) < b := by exact_mod_cast hb
    exact this.ne'
  have hK0 : (K : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  rw [← mean_tk hK hb e]
  unfold mn
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  field_simp

lemma vr_red (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : Bool) (tau lam kap : ℝ) (f : Fl K b m r d) :
    ((K : ℝ) * b) * (mn (tab hd tau lam kap f) - tgt lam kap f) ^ 2
      = ((K : ℝ) * b)⁻¹ * (∑ p, (ctr f p + leaf hd f p) + tau * ∑ p, f.2.2.1 p) ^ 2 := by
  have hn := (nr_pos hK hb).ne'
  have h1 : mn (tab hd tau lam kap f) = ((K : ℝ) * b)⁻¹ * (∑ p, (ctr f p + leaf hd f p) + tau * ∑ p, f.2.2.1 p)
      + lam * mn (fun p : Pt K b => tk p.1 (rh kap f)) := by
    unfold mn
    simp only [tab_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [h1, vr_tk hK hb, tgt, add_sub_cancel_right]
  field_simp

/-- Law of `(A, (B, B'))`. -/
noncomputable def vrF (K b m r d : ℕ) : Measure (Ft K b m r d × (Ft K b m r d × Ft K b m r d)) :=
  (ftM K b m r d).prod ((ftM K b m r d).prod (ftM K b m r d))

/-- Law of `(g, (ξ, ζ))`. -/
noncomputable def vrN (K b m : ℕ) : Measure ((Fin m → Pt K b → ℝ) × ((Pt K b → ℝ) × (Pt K b → ℝ))) :=
  (gaussCoord (Fin m) (Pt K b)).prod ((gs (Pt K b)).prod (gs (Pt K b)))

instance : IsProbabilityMeasure (vrF K b m r d) := by unfold vrF; infer_instance
instance : IsProbabilityMeasure (vrN K b m) := by unfold vrN; infer_instance

lemma vr_split : flM K b m r d = (vrF K b m r d).prod (vrN K b m) := rfl

lemma vr_lin (c : Fin m → Pt K b → ℝ) (tau : ℝ) :
    ∫ z, (∑ h, ∑ a, c h a * z.1 h a + tau * ∑ p, z.2.1 p) ^ 2 ∂vrN K b m
      = ∑ h, ∑ a, c h a ^ 2 + tau ^ 2 * ((K : ℝ) * b) := by
  have mX : Mo (gaussCoord (Fin m) (Pt K b)) (lin c) := Mo.sum _ fun h => Mo.sum _ fun a => (mo_gc h a).cmul _
  have mY : Mo ((gs (Pt K b)).prod (gs (Pt K b))) (fun y => dot (fun _ => (1 : ℝ)) y.1) := (mo_dot _).fst
  have e : ∀ z : (Fin m → Pt K b → ℝ) × ((Pt K b → ℝ) × (Pt K b → ℝ)),
      (∑ h, ∑ a, c h a * z.1 h a + tau * ∑ p, z.2.1 p) ^ 2
        = lin c z.1 ^ 2 + (2 * tau * (lin c z.1 * dot (fun _ => (1 : ℝ)) z.2.1)
          + tau ^ 2 * dot (fun _ => (1 : ℝ)) z.2.1 ^ 2) := by
    intro z
    have : dot (fun _ => (1 : ℝ)) z.2.1 = ∑ p, z.2.1 p := by simp [NetPrice.dot]
    rw [this]; unfold lin; ring
  have m1 : Mo (vrN K b m) (fun z => lin c z.1 ^ 2) := (mX.pow 2).fst
  have m2 : Mo (vrN K b m) (fun z => lin c z.1 * dot (fun _ => (1 : ℝ)) z.2.1) := mX.fst.mul mY.snd
  have m3 : Mo (vrN K b m) (fun z => dot (fun _ => (1 : ℝ)) z.2.1 ^ 2) := (mY.pow 2).snd
  simp only [e]
  rw [integral_add m1.int ((m2.cmul _).add (m3.cmul _)).int, integral_add (m2.cmul _).int (m3.cmul _).int,
    integral_const_mul, integral_const_mul]
  have h1 : ∫ z, lin c z.1 ^ 2 ∂vrN K b m = ∑ h, ∑ a, c h a ^ 2 := by
    refine (mp_int measurePreserving_fst (mX.pow 2).aes).trans ((integral_lin_sq c).trans ?_)
    unfold ip; simp only [sq]
  have h2 : ∫ z, lin c z.1 * dot (fun _ => (1 : ℝ)) z.2.1 ∂vrN K b m = 0 := by
    unfold vrN
    rw [integral_prod_mul (lin c) fun y : (Pt K b → ℝ) × (Pt K b → ℝ) => dot (fun _ => (1 : ℝ)) y.1, integral_lin,
      zero_mul]
  have h3 : ∫ z, dot (fun _ => (1 : ℝ)) z.2.1 ^ 2 ∂vrN K b m = (K : ℝ) * b := by
    refine (mp_int measurePreserving_snd (mY.pow 2).aes).trans ?_
    refine (mp_int measurePreserving_fst ((mo_dot fun _ : Pt K b => (1 : ℝ)).pow 2).aes).trans ?_
    rw [integral_dot_sq]; simp [NetPrice.dot, Pt]
  rw [h1, h2, h3]; ring

lemma vr_G {M : Fin m → Pt K b → Ft K b m r d × (Ft K b m r d × Ft K b m r d) → ℝ}
    (hM : ∀ h a, Mo (vrF K b m r d) (M h a)) (tau : ℝ) :
    ∫ f, (∑ h, ∑ a, M h a f.1 * f.2.1 h a + tau * ∑ p, f.2.2.1 p) ^ 2 ∂flM K b m r d
      = ∑ h, ∑ a, ∫ x, M h a x ^ 2 ∂vrF K b m r d + tau ^ 2 * ((K : ℝ) * b) := by
  have hg : ∀ h a, Mo (vrN K b m) (fun z => z.1 h a) := fun h a => (mo_gc h a).fst
  have hx : ∀ p, Mo (vrN K b m) (fun z => z.2.1 p) := fun p => ((mo_gs p).fst (ν := gs (Pt K b))).snd
  have hmo : Mo ((vrF K b m r d).prod (vrN K b m))
      (fun f => (∑ h, ∑ a, M h a f.1 * f.2.1 h a + tau * ∑ p, f.2.2.1 p) ^ 2) :=
    ((Mo.sum _ fun h => Mo.sum _ fun a => (hM h a).fst.mul (hg h a).snd).add
      ((Mo.sum _ fun p => (hx p).snd).cmul tau)).pow 2
  have m2 : ∀ h a, Mo (vrF K b m r d) (fun x => M h a x ^ 2) := fun h a => (hM h a).pow 2
  rw [vr_split, integral_prod _ hmo.int]
  simp only [vr_lin]
  rw [integral_add (Mo.sum _ fun h => Mo.sum _ fun a => m2 h a).int (integrable_const _),
    integral_finsetSum _ fun h _ => (Mo.sum _ fun a => m2 h a).int]
  congr 1
  · exact Finset.sum_congr rfl fun h _ => integral_finsetSum _ fun a _ => (m2 h a).int
  · simp

end
end PolyPrice
