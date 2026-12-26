import PolyPrice.VarG
/-! # The variance identity on the easy side -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

section
variable {K b m r d : ℕ}

lemma vr_inner (v : Sl m r → Fin K → Fin d → ℝ) (S : ℝ) :
    ∫ X, (S + ∑ p, lY v X p) ^ 2 ∂ftM K b m r d = S ^ 2 + ∑ p : Pt K b, nu2 v p.1 := by
  have mF : Measurable fun y : Pt K b → ℝ => (S + ∑ p, y p) ^ 2 := by fun_prop
  have mS : Measurable fun (N : Pt K b → ℝ) (p : Pt K b) => √(nu2 v p.1) * N p := by fun_prop
  have h1 : ∫ X, (S + ∑ p, lY v X p) ^ 2 ∂ftM K b m r d
      = ∫ N : Pt K b → ℝ, (S + ∑ p, √(nu2 v p.1) * N p) ^ 2 ∂gs (Pt K b) := by
    rw [← integral_map (φ := lY v) (f := fun y : Pt K b → ℝ => (S + ∑ p, y p) ^ 2) (measurable_lY v).aemeasurable
      mF.aestronglyMeasurable, map_lY, integral_map mS.aemeasurable mF.aestronglyMeasurable]
  rw [h1]
  set u : Pt K b → ℝ := fun p => √(nu2 v p.1) with hu
  have e : ∀ N : Pt K b → ℝ, (S + ∑ p, √(nu2 v p.1) * N p) ^ 2 = S ^ 2 + (2 * S * dot u N + dot u N ^ 2) := by
    intro N
    have : ∑ p, √(nu2 v p.1) * N p = dot u N := rfl
    rw [this]; ring
  simp only [e]
  rw [integral_add (integrable_const _) (((mo_dot u).cmul _).add ((mo_dot u).pow 2)).int,
    integral_add ((mo_dot u).cmul _).int ((mo_dot u).pow 2).int, integral_const_mul, vr_dot0, integral_dot_sq]
  have h2 : dot u u = ∑ p : Pt K b, nu2 v p.1 := by
    unfold NetPrice.dot
    exact Finset.sum_congr rfl fun p _ => Real.mul_self_sqrt (nu2_nonneg v p.1)
  rw [h2]; simp

/-- `|v|²` in the coordinates of one group. -/
noncomputable def gl (k : Fin K) (s : Fin r) (ω : GB K b d r) : ℝ := dot (gv ω s k) (gv ω s k)

lemma nu2_gl (f : Fl K b m r d) (k : Fin K) :
    nu2 (vF f) k = (((r : ℝ) + 1) * m)⁻¹ * ∑ h, ∑ s, gl k s (gr (prB f) h) := rfl

lemma mo_gl (k : Fin K) (h : Fin m) (s : Fin r) : Mo (flM K b m r d) (fun f => gl k s (gr (prB f) h)) := by
  have h1 : Mo (gpB K b d r) (gl k s) := mo_gvl s k
  exact h1.comp (mp_grp h)

lemma int_gl (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (k : Fin K) (h : Fin m) (s : Fin r) :
    ∫ f, gl k s (gr (prB f) h) ∂flM K b m r d = 1 := by
  have h1 : Mo (gpB K b d r) (gl k s) := mo_gvl s k
  have h2 : ∫ ω, gl k s ω ∂gpB K b d r = 1 := (len_grp hK hb hd s k).1
  exact (mp_int (mp_grp h) h1.aes).trans h2

lemma vr_nu (hK : 2 ≤ K) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : 0 < d) (k : Fin K) :
    Mo (flM K b m r d) (fun f => nu2 (vF f) k) ∧ ∫ f, nu2 (vF f) k ∂flM K b m r d = (r : ℝ) / ((r : ℝ) + 1) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [nu2_gl]
  refine ⟨(Mo.sum _ fun h => Mo.sum _ fun s => mo_gl k h s).cmul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun h _ => (Mo.sum _ fun s => mo_gl k h s).int]
  have h3 : ∀ h : Fin m, ∫ f, ∑ s, gl k s (gr (prB f) h) ∂flM K b m r d = r := by
    intro h
    rw [integral_finsetSum _ fun s _ => (mo_gl k h s).int]
    simp only [int_gl hK hb hd]
    simp
  simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma vr_PP (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (k : Fin K) (a : Pt K b) :
    Mo (gpB K b d r) (fun ω => ∏ s, yB k a (ω.1.1 s, ω.1.2 s)) ∧
      ∫ ω, (∏ s, yB k a (ω.1.1 s, ω.1.2 s)) ^ 2 ∂gpB K b d r = 1 := by
  refine ⟨Mo.prod _ fun s => (mo_yB k a).comp (mp_slot s), ?_⟩
  have m2 : Mo ((Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)).prod
      (Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d))) (fun q => ∏ s, yB k a (q.1 s, q.2 s) ^ 2) :=
    Mo.prod _ fun s => ((mo_yB k a).pow 2).comp
      ((measurePreserving_eval (fun _ : Fin r => gaussCoord (Pt K b) (Fin d)) s).prod
        (measurePreserving_eval (fun _ : Fin r => gaussCoord (Pt K b) (Fin d)) s))
  simp only [← Finset.prod_pow]
  unfold gpB gpM
  refine (mp_int measurePreserving_fst m2.aes).trans ?_
  rw [integral_slots _ _ (fun _ x => yB k a x ^ 2) fun _ => (measurable_yB k a).pow_const 2]
  have h1 : ∫ x, yB k a x ^ 2 ∂((gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))) = 1 :=
    yB_sq hK hb hd k a
  simp [h1]

/-- Coefficient of the central term. -/
noncomputable def cM (h : Fin m) (a : Pt K b) (x : Ft K b m r d × (Ft K b m r d × Ft K b m r d)) : ℝ :=
  (√(((r : ℝ) + 1) * m))⁻¹ * ∏ s, yB a.1 a (x.1 (h, s), x.2.1 (h, s))

lemma sum_ctr (f : Fl K b m r d) : ∑ p, ctr f p = ∑ h, ∑ a, cM h a f.1 * f.2.1 h a := by
  unfold ctr cM
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have : ∏ s, yy f h s p.1 p = ∏ s, yB p.1 p (f.1.1 (h, s), f.1.2.1 (h, s)) := rfl
  rw [this]; ring

lemma vr_cM (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (h : Fin m) (a : Pt K b) :
    Mo (vrF K b m r d) (cM h a) ∧ ∫ x, cM h a x ^ 2 ∂vrF K b m r d = (((r : ℝ) + 1) * m)⁻¹ := by
  obtain ⟨h1, h2⟩ := vr_PP (r := r) hK hb hd a.1 a
  have m0 : Mo (vrF K b m r d) (cM h a) := by
    refine Mo.cmul _ (Mo.prod _ fun s => (mo_yB a.1 a).comp ?_)
    have e1 : MeasurePreserving (Prod.fst : Ft K b m r d × Ft K b m r d → _) ((ftM K b m r d).prod (ftM K b m r d))
      (ftM K b m r d) := measurePreserving_fst
    have e2 : MeasurePreserving (fun X : Ft K b m r d => X (h, s)) (ftM K b m r d) (gaussCoord (Pt K b) (Fin d)) :=
      measurePreserving_eval (fun _ : Sl m r => gaussCoord (Pt K b) (Fin d)) (h, s)
    exact e2.prod (e2.comp e1)
  refine ⟨m0, ?_⟩
  have e3 : ∫ x, cM h a x ^ 2 ∂vrF K b m r d = ∫ f, cM h a f.1 ^ 2 ∂flM K b m r d :=
    (mp_int (measurePreserving_fst (μ := vrF K b m r d) (ν := vrN K b m)) (m0.pow 2).aes).symm
  have e4 : ∫ f, cM h a f.1 ^ 2 ∂flM K b m r d
      = ∫ ω, ((√(((r : ℝ) + 1) * m))⁻¹ * ∏ s, yB a.1 a (ω.1.1 s, ω.1.2 s)) ^ 2 ∂gpB K b d r :=
    mp_int (mp_grp h) ((h1.cmul _).pow 2).aes
  rw [e3, e4]
  simp only [mul_pow]
  rw [integral_const_mul, h2, mul_one, sq, lf_a0]

theorem var_easy (hK : 2 ≤ K) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : 0 < d) (tau : ℝ) :
    ∫ f, (∑ p, (ctr f p + leaf false f p) + tau * ∑ p, f.2.2.1 p) ^ 2 ∂flM K b m r d
      = ((K : ℝ) * b) * (1 + tau ^ 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hM := fun h a => vr_cM (r := r) (d := d) hK hb hd (m := m) h a
  have hx : ∀ p, Mo (flM K b m r d) (fun f => f.2.2.1 p) := fun p =>
    ((((mo_gs p).fst (ν := gs (Pt K b))).snd (μ := gaussCoord (Fin m) (Pt K b))).snd (μ := vrF K b m r d))
  have hS : Mo (flM K b m r d) (fun f => ∑ p, ctr f p + tau * ∑ p, f.2.2.1 p) := by
    simp only [sum_ctr]
    have hg : ∀ h a, Mo (flM K b m r d) (fun f => f.2.1 h a) := fun h a =>
      ((mo_gc h a).fst (ν := (gs (Pt K b)).prod (gs (Pt K b)))).snd (μ := vrF K b m r d)
    have hc : ∀ h a, Mo (flM K b m r d) (fun f => cM h a f.1) := fun h a => (hM h a).1.fst (ν := vrN K b m)
    exact (Mo.sum _ fun h => Mo.sum _ fun a => (hc h a).mul (hg h a)).add ((Mo.sum _ hx).cmul tau)
  have mT : Measurable fun f : Fl K b m r d => (∑ p, (ctr f p + leaf false f p) + tau * ∑ p, f.2.2.1 p) ^ 2 := by
    have h1 := fun p : Pt K b => measurable_ctr (m := m) (r := r) (d := d) p
    have h2 := fun p : Pt K b => measurable_leaf (m := m) (r := r) (d := d) false p
    fun_prop
  rw [← mp_int (mp_nwE (K := K) (b := b) (m := m) (r := r) (d := d)) mT.aestronglyMeasurable]
  have e : ∀ q : Fl K b m r d × Ft K b m r d,
      (∑ p, (ctr (nwE q) p + leaf false (nwE q) p) + tau * ∑ p, (nwE q).2.2.1 p) ^ 2
        = ((∑ p, ctr q.1 p + tau * ∑ p, q.1.2.2.1 p) + ∑ p, lY (vF q.1) q.2 p) ^ 2 := by
    intro q
    have h1 : ∀ p, ctr (nwE q) p = ctr q.1 p := fun p => rfl
    have h2 : ∀ p, leaf false (nwE q) p = lY (vF q.1) q.2 p := fun p => rfl
    have h3 : ∀ p, (nwE q).2.2.1 p = q.1.2.2.1 p := fun p => rfl
    simp only [h1, h2, h3, Finset.sum_add_distrib]
    ring
  simp only [e]
  have hv := fun p : Pt K b => vr_nu (r := r) hK hm hb hd p.1
  have mG : Measurable fun q : Fl K b m r d × Ft K b m r d =>
      ((∑ p, ctr q.1 p + tau * ∑ p, q.1.2.2.1 p) + ∑ p, lY (vF q.1) q.2 p) ^ 2 := by
    have h1 := mT.comp (mp_nwE (K := K) (b := b) (m := m) (r := r) (d := d)).measurable
    have h2 : ((fun f : Fl K b m r d => (∑ p, (ctr f p + leaf false f p) + tau * ∑ p, f.2.2.1 p) ^ 2) ∘ nwE)
        = fun q => ((∑ p, ctr q.1 p + tau * ∑ p, q.1.2.2.1 p) + ∑ p, lY (vF q.1) q.2 p) ^ 2 := funext e
    rwa [h2] at h1
  have hin : ∀ f : Fl K b m r d, Integrable (fun X : Ft K b m r d =>
      ((∑ p, ctr f p + tau * ∑ p, f.2.2.1 p) + ∑ p, lY (vF f) X p) ^ 2) (ftM K b m r d) := by
    intro f
    have h1 : ∀ p, Mo (ftM K b m r d) (fun X => lY (vF f) X p) := fun p => by
      unfold lY NetPrice.dot
      refine (Mo.sum _ fun h => Mo.sum _ fun s => Mo.sum _ fun j => Mo.cmul _ ?_).cmul _
      exact (mo_gc p j).pi (h, s)
    exact (((Mo.const _).add (Mo.sum _ h1)).pow 2).int
  have hI : Integrable (fun q : Fl K b m r d × Ft K b m r d =>
      ((∑ p, ctr q.1 p + tau * ∑ p, q.1.2.2.1 p) + ∑ p, lY (vF q.1) q.2 p) ^ 2)
        ((flM K b m r d).prod (ftM K b m r d)) := by
    rw [integrable_prod_iff mG.aestronglyMeasurable]
    refine ⟨ae_of_all _ hin, ?_⟩
    simp only [Real.norm_eq_abs, abs_pow, sq_abs, vr_inner]
    exact ((hS.pow 2).add (Mo.sum _ fun p => (hv p).1)).int
  rw [integral_prod _ hI]
  simp only [vr_inner]
  rw [integral_add (hS.pow 2).int (Mo.sum _ fun p => (hv p).1).int, integral_finsetSum _ fun p _ => (hv p).1.int]
  simp only [fun p : Pt K b => (hv p).2, sum_ctr]
  rw [vr_G (fun h a => (hM h a).1) tau]
  simp only [fun h a => (hM h a).2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  field_simp
  ring

end
end PolyPrice
