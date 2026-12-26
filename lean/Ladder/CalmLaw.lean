import PolyPrice.LeafE
import PolyPrice.Fluc
import PolyPrice.TrainLaw
/-! # A loss table made of label noise, next to the loss table of networks that have learned something

`tabS`: at every observation the same random polynomial as in the table of the easy population, but built from the observation's own
numbers, with no trained weight in it. `tv_calm`: its law is within `C/√m` in total variation of the reference law `tabE` of
`PolyPrice.Split`, uniformly in the sample size. The only difference between the two is that `tabE` carries the lengths of the trained
weights; given everything but the group signs and the leaf noise both are centred Gaussian, and the variances differ by an average of `m`
independent centred terms of size `1/√d`. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Ladder.Calm
open PriceOfTable NetPrice CVNet PolyPrice

/-! ## Rearranging independent coordinates -/

section
variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
  (a : Measure α) (b : Measure β) (c : Measure γ) (e : Measure δ) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
  [IsProbabilityMeasure c] [IsProbabilityMeasure e]

/-- `((x, y), (z, w)) ↦ ((x, z), (y, w))`. -/
lemma mp4 : MeasurePreserving (fun q : (α × β) × (γ × δ) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
    ((a.prod b).prod (c.prod e)) ((a.prod c).prod (b.prod e)) := by
  have h1 := (measurePreserving_prodAssoc (a.prod b) c e).symm
  have h2 := (mp_x a b c).prod (MeasurePreserving.id e)
  have h3 := measurePreserving_prodAssoc (a.prod c) b e
  exact h3.comp (h2.comp h1)

end

section
variable {K b m r d : ℕ}

/-- Law of the chaos variables. -/
noncomputable def pN (K b m r : ℕ) : Measure (Sl m r → Pt K b → ℝ) := Measure.pi fun _ : Sl m r => gs (Pt K b)

/-- Law of the group variables and the leaf noise. -/
noncomputable def pG (K b m : ℕ) : Measure ((Fin m → Pt K b → ℝ) × (Pt K b → ℝ)) :=
  (Measure.pi fun _ : Fin m => gs (Pt K b)).prod (gs (Pt K b))

instance : IsProbabilityMeasure (pN K b m r) := by unfold pN; infer_instance
instance : IsProbabilityMeasure (pG K b m) := by unfold pG; infer_instance

/-- The table as a function of the noise `X = (ξ, ζ)`, the chaos variables `N`, the group variables and the leaf noise `G`. -/
noncomputable def mixT (tau lam kap : ℝ) (X : (Pt K b → ℝ) × (Pt K b → ℝ)) (N : Sl m r → Pt K b → ℝ)
    (G : (Fin m → Pt K b → ℝ) × (Pt K b → ℝ)) (p : Pt K b) : ℝ :=
  (√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, G.1 h p * ∏ s, N (h, s) p + rr r * G.2 p + tau * X.1 p
    + lam * tk p.1 (fun q => kap * X.1 q + √(1 - kap ^ 2) * X.2 q)

/-- Scores of the trained weights: `⟨w_k^σ(B), A_p^σ⟩`. -/
noncomputable def yA (B A : Ft K b m r d) (σ : Sl m r) (p : Pt K b) : ℝ := dot (wv (cw K b d) (B σ) p.1) (A σ p)

/-- The same numbers with the length of the weights pulled out. -/
noncomputable def yN (B : Ft K b m r d) (N : Sl m r → Pt K b → ℝ) (σ : Sl m r) (p : Pt K b) : ℝ := √(wl K b d p.1 (B σ)) * N σ p

/-- **The table of label noise**: coordinate `j₀` of the features `A`, the group variables, one coordinate of the independent copy. -/
noncomputable def tabS (tau lam kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) (f : Fl K b m r d) (p : Pt K b) : ℝ :=
  mixT tau lam kap f.2.2 (fun σ q => f.1.1 σ q j₀) (f.2.1, fun q => f.1.2.2 i₀ q j₀) p

lemma measurable_mixT (tau lam kap : ℝ) : Measurable fun q : ((Pt K b → ℝ) × (Pt K b → ℝ)) × ((Sl m r → Pt K b → ℝ)
    × ((Fin m → Pt K b → ℝ) × (Pt K b → ℝ))) => mixT tau lam kap q.1 q.2.1 q.2.2 := by
  refine Measurable.of_eval fun p => ?_
  unfold mixT tk; fun_prop

lemma measurable_yA : Measurable fun q : Ft K b m r d × Ft K b m r d => yA q.1 q.2 := by
  refine Measurable.of_eval fun σ => Measurable.of_eval fun p => ?_
  unfold yA dot wv; fun_prop

lemma measurable_wl (k : Fin K) : Measurable (wl K b d k) := measurable_dot₂ (measurable_wv _ k) (measurable_wv _ k)

lemma measurable_yN : Measurable fun q : Ft K b m r d × (Sl m r → Pt K b → ℝ) => yN q.1 q.2 := by
  refine Measurable.of_eval fun σ => Measurable.of_eval fun p => ?_
  unfold yN
  have h1 : Measurable fun q : Ft K b m r d × (Sl m r → Pt K b → ℝ) => wl K b d p.1 (q.1 σ) :=
    (measurable_wl p.1).comp (by fun_prop)
  exact (Real.continuous_sqrt.measurable.comp h1).mul (by fun_prop)

lemma measurable_tabS (tau lam kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) :
    Measurable (tabS tau lam kap i₀ j₀ : Fl K b m r d → Pt K b → ℝ) := by
  refine Measurable.of_eval fun p => ?_
  unfold tabS mixT tk; fun_prop

/-! ## Two measure-preserving maps to common coordinates -/

lemma mp_toE : MeasurePreserving (fun q : Fl K b m r d × (Pt K b → ℝ) => ((q.1.1.2.1, q.1.2.2), (q.1.1.1, (q.1.2.1, q.2))))
    ((flM K b m r d).prod (gs (Pt K b)))
    (((ftM K b m r d).prod ((gs (Pt K b)).prod (gs (Pt K b)))).prod ((ftM K b m r d).prod (pG K b m))) := by
  let A := ftM K b m r d
  let X := (gs (Pt K b)).prod (gs (Pt K b))
  let g := Measure.pi fun _ : Fin m => gs (Pt K b)
  have h1 : MeasurePreserving (fun q : Ft K b m r d × (Ft K b m r d × Ft K b m r d) => (q.1, q.2.1)) (A.prod (A.prod A)) (A.prod A) :=
    (MeasurePreserving.id A).prod measurePreserving_fst
  have h2 := (h1.prod (MeasurePreserving.id (g.prod X))).prod (MeasurePreserving.id (gs (Pt K b)))
  have h3 := (mp4 A A g X).prod (MeasurePreserving.id (gs (Pt K b)))
  have h4 := mp_x (A.prod g) (A.prod X) (gs (Pt K b))
  have h5 := (measurePreserving_prodAssoc A g (gs (Pt K b))).prod (MeasurePreserving.id (A.prod X))
  have h6 := Measure.measurePreserving_swap (μ := A.prod (g.prod (gs (Pt K b)))) (ν := A.prod X)
  exact h6.comp (h5.comp (h4.comp (h3.comp h2)))

lemma mp_col (j₀ : Fin d) : MeasurePreserving (fun (Y : Pt K b → Fin d → ℝ) q => Y q j₀) (gaussCoord (Pt K b) (Fin d)) (gs (Pt K b)) :=
  measurePreserving_pi (fun _ : Pt K b => gs (Fin d)) (fun _ : Pt K b => gaussianReal 0 1)
    fun _ => measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j₀

lemma mp_toS (i₀ : Sl m r) (j₀ : Fin d) : MeasurePreserving (fun f : Fl K b m r d =>
      ((f.1.2.1, f.2.2), ((fun (σ : Sl m r) (q : Pt K b) => f.1.1 σ q j₀), (f.2.1, fun q : Pt K b => f.1.2.2 i₀ q j₀))))
    (flM K b m r d) (((ftM K b m r d).prod ((gs (Pt K b)).prod (gs (Pt K b)))).prod ((pN K b m r).prod (pG K b m))) := by
  let A := ftM K b m r d
  let X := (gs (Pt K b)).prod (gs (Pt K b))
  let g := Measure.pi fun _ : Fin m => gs (Pt K b)
  let N := pN K b m r
  let η := gs (Pt K b)
  have c1 : MeasurePreserving (fun (Y : Ft K b m r d) (σ : Sl m r) (q : Pt K b) => Y σ q j₀) A N :=
    measurePreserving_pi (fun _ : Sl m r => gaussCoord (Pt K b) (Fin d)) (fun _ : Sl m r => gs (Pt K b)) fun _ => mp_col j₀
  have c2 : MeasurePreserving (fun (Y : Ft K b m r d) (q : Pt K b) => Y i₀ q j₀) A η :=
    (mp_col j₀).comp (measurePreserving_eval (fun _ : Sl m r => gaussCoord (Pt K b) (Fin d)) i₀)
  have h1 := (c1.prod ((MeasurePreserving.id A).prod c2)).prod (MeasurePreserving.id (g.prod X))
  have h2 := ((mp_x N A η).comp (measurePreserving_prodAssoc N A η).symm).prod (MeasurePreserving.id (g.prod X))
  have h3 := mp4 (N.prod η) A g X
  have h4 := ((measurePreserving_prodAssoc N g η).comp (mp_x N η g)).prod (MeasurePreserving.id (A.prod X))
  have h5 := Measure.measurePreserving_swap (μ := N.prod (g.prod η)) (ν := A.prod X)
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-! ## The scores of the trained weights, weights fixed -/

lemma map_yA (B : Ft K b m r d) : (ftM K b m r d).map (yA B) = (pN K b m r).map (yN B) := by
  have h2 : ∀ σ : Sl m r, Measurable fun (Y : Pt K b → Fin d → ℝ) (p : Pt K b) => dot (wv (cw K b d) (B σ) p.1) (Y p) := fun σ => by
    unfold dot; fun_prop
  have h3 : ∀ σ : Sl m r, Measurable fun (N : Pt K b → ℝ) (p : Pt K b) => √(wl K b d p.1 (B σ)) * N p := fun σ => by fun_prop
  have s1 : ∀ σ : Sl m r, SigmaFinite ((gaussCoord (Pt K b) (Fin d)).map
      fun (Y : Pt K b → Fin d → ℝ) (p : Pt K b) => dot (wv (cw K b d) (B σ) p.1) (Y p)) := fun σ => by
    have := (Measure.isProbabilityMeasure_map_iff (μ := gaussCoord (Pt K b) (Fin d)) (h2 σ).aemeasurable).2 inferInstance
    infer_instance
  have s2 : ∀ σ : Sl m r, SigmaFinite ((gs (Pt K b)).map fun (N : Pt K b → ℝ) (p : Pt K b) => √(wl K b d p.1 (B σ)) * N p) := fun σ => by
    have := (Measure.isProbabilityMeasure_map_iff (μ := gs (Pt K b)) (h3 σ).aemeasurable).2 inferInstance
    infer_instance
  have e1 := Measure.pi_map_pi (μ := fun _ : Sl m r => gaussCoord (Pt K b) (Fin d))
    (f := fun σ (Y : Pt K b → Fin d → ℝ) (p : Pt K b) => dot (wv (cw K b d) (B σ) p.1) (Y p)) fun σ => (h2 σ).aemeasurable
  have e2 := Measure.pi_map_pi (μ := fun _ : Sl m r => gs (Pt K b))
    (f := fun σ (N : Pt K b → ℝ) (p : Pt K b) => √(wl K b d p.1 (B σ)) * N p) fun σ => (h3 σ).aemeasurable
  have e3 : (ftM K b m r d).map (yA B) = Measure.pi fun σ : Sl m r => (gaussCoord (Pt K b) (Fin d)).map
      fun (Y : Pt K b → Fin d → ℝ) (p : Pt K b) => dot (wv (cw K b d) (B σ) p.1) (Y p) := e1
  have e4 : (pN K b m r).map (yN B) = Measure.pi fun σ : Sl m r => (gs (Pt K b)).map
      fun (N : Pt K b → ℝ) (p : Pt K b) => √(wl K b d p.1 (B σ)) * N p := e2
  rw [e3, e4]
  congr 1
  funext σ
  exact map_rowdot (τ := Pt K b) (κ := Fin d) fun p => wv (cw K b d) (B σ) p.1

/-! ## Mixing over the group variables and the leaf noise -/

lemma mp_toG : MeasurePreserving (fun Y : Pt K b → Fin m ⊕ Unit → ℝ => ((fun (h : Fin m) (p : Pt K b) => Y p (.inl h)), fun p => Y p (.inr ())))
    (gaussCoord (Pt K b) (Fin m ⊕ Unit)) (pG K b m) := by
  have h1 := Train.mp_swap (ι := Pt K b) (κ := Fin m ⊕ Unit) (gaussianReal 0 1)
  have h2 := measurePreserving_sumPiEquivProdPi (ι := Fin m) (ι' := Unit) fun _ : Fin m ⊕ Unit => gs (Pt K b)
  have h3 := (MeasurePreserving.id (Measure.pi fun _ : Fin m => gs (Pt K b))).prod
    (measurePreserving_eval (fun _ : Unit => gs (Pt K b)) ())
  exact h3.comp (h2.comp h1)

/-- Coefficients fixed: independent centred Gaussians, variance `a² ∑_h c_h² + ρ²`. -/
lemma map_mix (c : Fin m → Pt K b → ℝ) (a ρ : ℝ) :
    (pG K b m).map (fun G p => a * ∑ h, G.1 h p * c h p + ρ * G.2 p)
      = (gs (Pt K b)).map fun M p => √(a ^ 2 * ∑ h, c h p ^ 2 + ρ ^ 2) * M p := by
  have mF : Measurable fun (G : (Fin m → Pt K b → ℝ) × (Pt K b → ℝ)) (p : Pt K b) => a * ∑ h, G.1 h p * c h p + ρ * G.2 p := by fun_prop
  rw [← (mp_toG (K := K) (b := b) (m := m)).map_eq, Measure.map_map mF mp_toG.measurable]
  have h := map_rowdot (τ := Pt K b) (κ := Fin m ⊕ Unit) fun p => Sum.elim (fun h => a * c h p) fun _ => ρ
  have e1 : ∀ p : Pt K b, dot (Sum.elim (fun h => a * c h p) fun _ : Unit => ρ) (Sum.elim (fun h => a * c h p) fun _ => ρ)
      = a ^ 2 * ∑ h, c h p ^ 2 + ρ ^ 2 := fun p => by
    unfold NetPrice.dot
    rw [Fintype.sum_sum_type, Finset.mul_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    congr 1
    · exact Finset.sum_congr rfl fun h _ => by ring
    · ring
  simp only [e1] at h
  rw [← h]
  congr 1
  funext Y p
  simp only [Function.comp, NetPrice.dot]
  rw [Fintype.sum_sum_type, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
  congr 1
  exact Finset.sum_congr rfl fun h _ => by ring

/-- Two families of independent centred Gaussians. -/
lemma tv_two {ι : Type*} [Fintype ι] (v v' : ι → ℝ) (h0 : ∀ i, 0 ≤ v i) (h1 : ∀ i, 0 < v' i) :
    TVLe ((gs ι).map fun M i => √(v i) * M i) ((gs ι).map fun M i => √(v' i) * M i) (√(2 * ∑ i, (v i / v' i - 1) ^ 2)) := by
  have h := (tvLe_scale (fun i => √(v i / v' i)) fun i => Real.sqrt_nonneg _).map (f := fun (M : ι → ℝ) i => √(v' i) * M i) (by fun_prop)
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
  have e1 : ((fun (M : ι → ℝ) i => √(v' i) * M i) ∘ fun (x : ι → ℝ) i => √(v i / v' i) * x i) = fun M i => √(v i) * M i := by
    funext M i
    simp only [Function.comp]
    rw [← mul_assoc, ← Real.sqrt_mul (h1 i).le, mul_div_cancel₀ _ (h1 i).ne']
  have e2 : ∀ i, √(v i / v' i) ^ 2 = v i / v' i := fun i => Real.sq_sqrt (div_nonneg (h0 i) (h1 i).le)
  rw [e1] at h
  simp only [e2] at h
  exact h

/-! ## The error of one group of slots -/

/-- One group's contribution to the relative difference of the variances at a point of fold `k`. -/
noncomputable def oneR (k : Fin K) (p : Pt K b) (q : (Fin r → Pt K b → Fin d → ℝ) × (Fin r → Pt K b → ℝ)) : ℝ :=
  (r : ℝ)⁻¹ * (((∏ s, wl K b d k (q.1 s)) - 1) * ∏ s, q.2 s p ^ 2)

/-- The constant of `tv_calm`. -/
noncomputable def cS (r : ℕ) : ℝ := ((1 + c4) ^ r - 1) * m4 ^ r

lemma cS_nonneg (r : ℕ) : 0 ≤ cS r := by
  have h1 : (0 : ℝ) ≤ c4 := c4_nonneg
  have h2 := one_le_m4
  unfold cS
  exact mul_nonneg (sub_nonneg.2 (one_le_pow₀ (by linarith))) (by positivity)

lemma oneR_mom (hK : 2 ≤ K) (hr : 1 ≤ r) (hb : 1 ≤ b) (hd : 0 < d) (k : Fin K) (p : Pt K b) :
    Mo ((Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)).prod (Measure.pi fun _ : Fin r => gs (Pt K b))) (oneR k p) ∧
      ∫ q, oneR (d := d) (r := r) k p q ∂((Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)).prod
        (Measure.pi fun _ : Fin r => gs (Pt K b))) = 0 ∧
      ∫ q, oneR (d := d) (r := r) k p q ^ 2 ∂((Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)).prod
        (Measure.pi fun _ : Fin r => gs (Pt K b))) ≤ cS r / d := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : (0 : ℝ) ≤ c4 := c4_nonneg
  have hm4 := one_le_m4
  obtain ⟨w1, w2⟩ := integral_wl hK hb hd k
  have m1 : Mo (Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)) fun B => ∏ s, wl K b d k (B s) :=
    Mo.prod _ fun s => (mo_wl k).pi s
  have m2 : Mo (Measure.pi fun _ : Fin r => gs (Pt K b)) fun N => ∏ s, N s p ^ 2 :=
    Mo.prod _ fun s => ((mo_gs p).pow 2).pi s
  have m3 := m1.sub (Mo.const (1 : ℝ))
  have hR : Mo ((Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)).prod (Measure.pi fun _ : Fin r => gs (Pt K b))) (oneR (d := d) (r := r) k p) :=
    ((m3.fst (ν := Measure.pi fun _ : Fin r => gs (Pt K b))).mul (m2.snd (μ := Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)))).cmul _
  have i1 : ∫ B, ∏ s, wl K b d k (B s) ∂(Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)) = 1 := by
    have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (_ : Fin r) B => wl K b d k B) (μ := fun _ : Fin r => gaussCoord (Pt K b) (Fin d))
    refine h.trans ?_
    simp only [w1, Finset.prod_const_one]
  have i2 : ∫ B, (∏ s, wl K b d k (B s)) ^ 2 ∂(Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)) = (1 + c4 / d) ^ r := by
    have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (_ : Fin r) B => wl K b d k B ^ 2) (μ := fun _ : Fin r => gaussCoord (Pt K b) (Fin d))
    simp only [← Finset.prod_pow]
    refine h.trans ?_
    simp only [w2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have i3 : ∫ B, ((∏ s, wl K b d k (B s)) - 1) ^ 2 ∂(Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)) = (1 + c4 / d) ^ r - 1 := by
    have e : ∀ B : Fin r → Pt K b → Fin d → ℝ, ((∏ s, wl K b d k (B s)) - 1) ^ 2
        = (∏ s, wl K b d k (B s)) ^ 2 + (-2 * ∏ s, wl K b d k (B s)) + 1 := fun B => by ring
    simp only [e]
    have j1 : Integrable (fun B : Fin r → Pt K b → Fin d → ℝ => (∏ s, wl K b d k (B s)) ^ 2)
        (Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)) := (m1.pow 2).int
    have j2 : Integrable (fun B : Fin r → Pt K b → Fin d → ℝ => -2 * ∏ s, wl K b d k (B s))
        (Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)) := m1.int.const_mul _
    have j3 : Integrable (fun B : Fin r → Pt K b → Fin d → ℝ => (∏ s, wl K b d k (B s)) ^ 2 + (-2 * ∏ s, wl K b d k (B s)))
        (Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)) := j1.add j2
    rw [integral_add j3 (integrable_const _), integral_add j1 j2, integral_const_mul, i1, i2, integral_const, probReal_univ, one_smul]
    ring
  have i4 : ∫ N, (∏ s, N s p ^ 2) ^ 2 ∂(Measure.pi fun _ : Fin r => gs (Pt K b)) = m4 ^ r := by
    have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (_ : Fin r) (N : Pt K b → ℝ) => N p ^ 2 * N p ^ 2) (μ := fun _ : Fin r => gs (Pt K b))
    have e : ∀ N : Fin r → Pt K b → ℝ, (∏ s, N s p ^ 2) ^ 2 = ∏ s, N s p ^ 2 * N s p ^ 2 := fun N => by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun s _ => by ring
    simp only [e]
    refine h.trans ?_
    simp only [gsum_four, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨hR, ?_, ?_⟩
  · unfold oneR
    rw [integral_const_mul, integral_prod_mul (fun B : Fin r → Pt K b → Fin d → ℝ => (∏ s, wl K b d k (B s)) - 1)
      fun N : Fin r → Pt K b → ℝ => ∏ s, N s p ^ 2, integral_sub m1.int (integrable_const _), i1]
    simp
  · have e : ∀ q : (Fin r → Pt K b → Fin d → ℝ) × (Fin r → Pt K b → ℝ), oneR k p q ^ 2
        = ((r : ℝ)⁻¹) ^ 2 * (((∏ s, wl K b d k (q.1 s)) - 1) ^ 2 * (∏ s, q.2 s p ^ 2) ^ 2) := fun q => by unfold oneR; ring
    simp only [e]
    rw [integral_const_mul, integral_prod_mul (fun B : Fin r → Pt K b → Fin d → ℝ => ((∏ s, wl K b d k (B s)) - 1) ^ 2)
      fun N : Fin r → Pt K b → ℝ => (∏ s, N s p ^ 2) ^ 2, i3, i4]
    have hx : (1 + c4 / d) ^ r - 1 ≤ ((1 + c4) ^ r - 1) * (d : ℝ)⁻¹ := by
      have := bern r h4 (x := (d : ℝ)⁻¹) (by positivity) (inv_le_one_of_one_le₀ hd1)
      rw [div_eq_mul_inv]; linarith
    have hq : 0 ≤ c4 / d := by positivity
    have hx0 : 0 ≤ (1 + c4 / d) ^ r - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
    have hi : ((r : ℝ)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr1)
    calc ((r : ℝ)⁻¹) ^ 2 * (((1 + c4 / d) ^ r - 1) * m4 ^ r) ≤ 1 * (((1 + c4 / d) ^ r - 1) * m4 ^ r) :=
          mul_le_mul_of_nonneg_right hi (mul_nonneg hx0 (by positivity))
      _ ≤ 1 * ((((1 + c4) ^ r - 1) * (d : ℝ)⁻¹) * m4 ^ r) := by gcongr
      _ = cS r / d := by unfold cS; ring

/-- The conditional error of `tv_calm`. -/
noncomputable def errS (q : (Ft K b m r d × ((Pt K b → ℝ) × (Pt K b → ℝ))) × (Sl m r → Pt K b → ℝ)) : ℝ :=
  √(2 * ∑ p : Pt K b, ((m : ℝ)⁻¹ * ∑ h, oneR p.1 p (gr2 (q.1.1, q.2) h)) ^ 2)

lemma errS_int (hK : 2 ≤ K) (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : (K - 1) * b ≤ d) :
    Integrable (errS (K := K) (b := b) (m := m) (r := r) (d := d))
        (((ftM K b m r d).prod ((gs (Pt K b)).prod (gs (Pt K b)))).prod (pN K b m r)) ∧
      ∫ q, errS (K := K) (b := b) (m := m) (r := r) (d := d) q
        ∂((ftM K b m r d).prod ((gs (Pt K b)).prod (gs (Pt K b)))).prod (pN K b m r) ≤ √(4 * cS r) / √m := by
  have hd0 := lf_dpos hK hb hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hL := Lr_pos hK hb
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hC := cS_nonneg r
  have mp1 : MeasurePreserving (fun q : (Ft K b m r d × ((Pt K b → ℝ) × (Pt K b → ℝ))) × (Sl m r → Pt K b → ℝ) => (q.1.1, q.2))
      (((ftM K b m r d).prod ((gs (Pt K b)).prod (gs (Pt K b)))).prod (pN K b m r)) ((ftM K b m r d).prod (pN K b m r)) :=
    measurePreserving_fst.prod (MeasurePreserving.id _)
  have key : ∀ p : Pt K b, Mo (((ftM K b m r d).prod ((gs (Pt K b)).prod (gs (Pt K b)))).prod (pN K b m r))
        (fun q => ((m : ℝ)⁻¹ * ∑ h, oneR p.1 p (gr2 (q.1.1, q.2) h)) ^ 2) ∧
      ∫ q, ((m : ℝ)⁻¹ * ∑ h, oneR p.1 p (gr2 (q.1.1, q.2) h)) ^ 2
        ∂((ftM K b m r d).prod ((gs (Pt K b)).prod (gs (Pt K b)))).prod (pN K b m r) ≤ cS r / d / m := by
    intro p
    obtain ⟨o1, o2, o3⟩ := oneR_mom (r := r) hK hr hb hd0 p.1 p
    obtain ⟨g1, g2⟩ := avg_sq_gr2 (gaussCoord (Pt K b) (Fin d)) (gs (Pt K b)) hm o1 o2 o3
    have g1' : Mo ((ftM K b m r d).prod (pN K b m r)) fun x => ((m : ℝ)⁻¹ * ∑ h, oneR p.1 p (gr2 x h)) ^ 2 := g1.pow 2
    exact ⟨g1'.comp mp1, (mp_int mp1 g1'.aes).trans_le g2⟩
  have hi : Mo (((ftM K b m r d).prod ((gs (Pt K b)).prod (gs (Pt K b)))).prod (pN K b m r))
      fun q => 2 * ∑ p : Pt K b, ((m : ℝ)⁻¹ * ∑ h, oneR p.1 p (gr2 (q.1.1, q.2) h)) ^ 2 := (Mo.sum _ fun p => (key p).1).cmul 2
  obtain ⟨h1, h2⟩ := integral_sqrt_le _ hi.int fun q => mul_nonneg zero_le_two (Finset.sum_nonneg fun p _ => sq_nonneg _)
  refine ⟨h1, h2.trans ?_⟩
  rw [← Real.sqrt_div (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [integral_const_mul, integral_finsetSum _ fun p _ => (key p).1.int]
  calc 2 * ∑ p : Pt K b, ∫ q, ((m : ℝ)⁻¹ * ∑ h, oneR p.1 p (gr2 (q.1.1, q.2) h)) ^ 2
        ∂((ftM K b m r d).prod ((gs (Pt K b)).prod (gs (Pt K b)))).prod (pN K b m r)
      ≤ 2 * ∑ _p : Pt K b, cS r / d / m := by gcongr with p _; exact (key p).2
    _ = 2 * cS r * ((K : ℝ) * b * (d : ℝ)⁻¹) / m := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        ring
    _ ≤ 2 * cS r * 2 / m := by
        have h3 : (K : ℝ) * b * (d : ℝ)⁻¹ ≤ 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hd']
          have := lf_dL hK hd
          unfold Lr at this
          nlinarith
        gcongr
    _ = 4 * cS r / m := by ring

/-! ## The comparison -/

/-- Weights, noise and chaos variables fixed. -/
lemma tv_inner (hr : 1 ≤ r) (hm : 1 ≤ m) (tau lam kap : ℝ) (B : Ft K b m r d) (X : (Pt K b → ℝ) × (Pt K b → ℝ)) (N : Sl m r → Pt K b → ℝ) :
    TVLe ((pG K b m).map fun G => mixT tau lam kap X (yN B N) G) ((pG K b m).map fun G => mixT tau lam kap X N G)
      (errS ((B, X), N)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨a, ha⟩ : ∃ a, a = (√(((r : ℝ) + 1) * m))⁻¹ := ⟨_, rfl⟩
  have ha2 : a ^ 2 = (((r : ℝ) + 1) * m)⁻¹ := by rw [ha, sq, lf_a0]
  have hrr := rr_pos hr
  let v : Pt K b → ℝ := fun p => a ^ 2 * ∑ h, (∏ s, yN B N (h, s) p) ^ 2 + rr r ^ 2
  let v' : Pt K b → ℝ := fun p => a ^ 2 * ∑ h, (∏ s, N (h, s) p) ^ 2 + rr r ^ 2
  have hv : ∀ p, 0 ≤ v p := fun p => by
    have : 0 ≤ ∑ h, (∏ s, yN B N (h, s) p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [v]; positivity
  have hv' : ∀ p, rr r ^ 2 ≤ v' p := fun p => by
    have : 0 ≤ ∑ h, (∏ s, N (h, s) p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [v']; nlinarith [mul_nonneg (sq_nonneg a) this]
  have hv0 : ∀ p, 0 < v' p := fun p => lt_of_lt_of_le (by positivity) (hv' p)
  let S : (Pt K b → ℝ) → Pt K b → ℝ := fun y p => y p + (tau * X.1 p + lam * tk p.1 (fun q => kap * X.1 q + √(1 - kap ^ 2) * X.2 q))
  have mS : Measurable S := by simp only [S]; fun_prop
  have e : ∀ N' : Sl m r → Pt K b → ℝ, (pG K b m).map (fun G => mixT tau lam kap X N' G)
      = ((gs (Pt K b)).map fun M p => √(a ^ 2 * ∑ h, (∏ s, N' (h, s) p) ^ 2 + rr r ^ 2) * M p).map S := by
    intro N'
    rw [← map_mix (fun h p => ∏ s, N' (h, s) p) a (rr r), Measure.map_map mS (by fun_prop)]
    congr 1
    funext G p
    simp only [Function.comp, S, mixT, ← ha]
    ring
  rw [e, e]
  refine ((tv_two v v' hv hv0).map mS).mono ?_
  unfold errS
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) zero_le_two)
  have hw : ∀ s h, (yN B N (h, s) p) ^ 2 = wl K b d p.1 (B (h, s)) * N (h, s) p ^ 2 := fun s h => by
    unfold yN; rw [mul_pow, Real.sq_sqrt (wl_nonneg _ _)]
  have h1 : v p - v' p = rr r ^ 2 * ((m : ℝ)⁻¹ * ∑ h, oneR p.1 p (gr2 (B, N) h)) := by
    have h2 : ∀ h : Fin m, oneR p.1 p (gr2 (B, N) h) = (r : ℝ)⁻¹ * ((∏ s, yN B N (h, s) p) ^ 2 - (∏ s, N (h, s) p) ^ 2) := fun h => by
      unfold oneR gr2
      simp only
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      simp only [hw]
      rw [Finset.prod_mul_distrib]; ring
    simp only [h2, v, v']
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, rr_sq, ha2]
    field_simp
    ring
  have h3 : v p / v' p - 1 = (v p - v' p) / v' p := by rw [sub_div, div_self (hv0 p).ne']
  rw [h3, h1, div_pow, mul_pow]
  have h4 : (rr r ^ 2) ^ 2 ≤ v' p ^ 2 := pow_le_pow_left₀ (by positivity) (hv' p) 2
  rw [div_le_iff₀ (by have := hv0 p; positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)

/-- Base coordinates: the weights' data and the noise. -/
abbrev Bs (K b m r d : ℕ) := Ft K b m r d × ((Pt K b → ℝ) × (Pt K b → ℝ))

/-- Law of the base coordinates. -/
noncomputable def pB (K b m r d : ℕ) : Measure (Bs K b m r d) := (ftM K b m r d).prod ((gs (Pt K b)).prod (gs (Pt K b)))

instance : IsProbabilityMeasure (pB K b m r d) := by unfold pB; infer_instance

/-- The reference table in common coordinates. -/
noncomputable def thE (tau lam kap : ℝ) (q : Bs K b m r d × (Ft K b m r d × ((Fin m → Pt K b → ℝ) × (Pt K b → ℝ)))) : Pt K b → ℝ :=
  mixT tau lam kap q.1.2 (yA q.1.1 q.2.1) q.2.2

/-- The same with fresh chaos variables, lengths of the weights kept. -/
noncomputable def thW (tau lam kap : ℝ) (q : Bs K b m r d × ((Sl m r → Pt K b → ℝ) × ((Fin m → Pt K b → ℝ) × (Pt K b → ℝ)))) : Pt K b → ℝ :=
  mixT tau lam kap q.1.2 (yN q.1.1 q.2.1) q.2.2

/-- The same without the lengths. -/
noncomputable def thN (tau lam kap : ℝ) (q : Bs K b m r d × ((Sl m r → Pt K b → ℝ) × ((Fin m → Pt K b → ℝ) × (Pt K b → ℝ)))) : Pt K b → ℝ :=
  mixT tau lam kap q.1.2 q.2.1 q.2.2

lemma measurable_thE (tau lam kap : ℝ) : Measurable (thE tau lam kap : Bs K b m r d × (Ft K b m r d × _) → _) := by
  have h : Measurable fun q : Bs K b m r d × (Ft K b m r d × ((Fin m → Pt K b → ℝ) × (Pt K b → ℝ))) => (q.1.2, (yA q.1.1 q.2.1, q.2.2)) :=
    (measurable_snd.comp measurable_fst).prodMk ((measurable_yA.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
  have h2 := (measurable_mixT tau lam kap).comp h
  exact h2

lemma measurable_thW (tau lam kap : ℝ) : Measurable (thW tau lam kap : Bs K b m r d × _ → _) := by
  have h : Measurable fun q : Bs K b m r d × ((Sl m r → Pt K b → ℝ) × ((Fin m → Pt K b → ℝ) × (Pt K b → ℝ))) => (q.1.2, (yN q.1.1 q.2.1, q.2.2)) :=
    (measurable_snd.comp measurable_fst).prodMk ((measurable_yN.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
  have h2 := (measurable_mixT tau lam kap).comp h
  exact h2

lemma measurable_thN (tau lam kap : ℝ) : Measurable (thN tau lam kap : Bs K b m r d × _ → _) := by
  have h : Measurable fun q : Bs K b m r d × ((Sl m r → Pt K b → ℝ) × ((Fin m → Pt K b → ℝ) × (Pt K b → ℝ))) => (q.1.2, q.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h2 := (measurable_mixT tau lam kap).comp h
  exact h2

/-- The table with the noise fixed, as a function of the chaos variables, the group variables and the leaf noise. -/
noncomputable def thX (tau lam kap : ℝ) (X : (Pt K b → ℝ) × (Pt K b → ℝ))
    (q : (Sl m r → Pt K b → ℝ) × ((Fin m → Pt K b → ℝ) × (Pt K b → ℝ))) : Pt K b → ℝ := mixT tau lam kap X q.1 q.2

lemma measurable_thX (tau lam kap : ℝ) (X : (Pt K b → ℝ) × (Pt K b → ℝ)) :
    Measurable (thX tau lam kap X : (Sl m r → Pt K b → ℝ) × _ → _) := by
  refine Measurable.of_eval fun p => ?_
  unfold thX mixT tk; fun_prop

lemma measurable_yA_right (B : Ft K b m r d) : Measurable (yA B : Ft K b m r d → Sl m r → Pt K b → ℝ) := by
  refine Measurable.of_eval fun σ => Measurable.of_eval fun p => ?_
  unfold yA dot wv; fun_prop

lemma measurable_yN_right (B : Ft K b m r d) : Measurable (yN B : (Sl m r → Pt K b → ℝ) → Sl m r → Pt K b → ℝ) := by
  refine Measurable.of_eval fun σ => Measurable.of_eval fun p => ?_
  unfold yN
  exact measurable_const.mul ((measurable_pi_apply p).comp (measurable_pi_apply σ))

/-- Weights and noise fixed, reference table. -/
lemma fixE (tau lam kap : ℝ) (B : Ft K b m r d) (X : (Pt K b → ℝ) × (Pt K b → ℝ)) :
    ((ftM K b m r d).prod (pG K b m)).map (fun q => mixT tau lam kap X (yA B q.1) q.2)
      = (((ftM K b m r d).map (yA B)).prod (pG K b m)).map (thX tau lam kap X) := by
  have mA := measurable_yA_right B
  have h1 : ((ftM K b m r d).map (yA B)).prod (pG K b m) = ((ftM K b m r d).prod (pG K b m)).map (Prod.map (yA B) id) := by
    rw [← Measure.map_prod_map _ _ mA measurable_id, Measure.map_id]
  rw [h1, Measure.map_map (measurable_thX tau lam kap X) (mA.prodMap measurable_id)]
  rfl

/-- Weights and noise fixed, lengths pulled out. -/
lemma fixW (tau lam kap : ℝ) (B : Ft K b m r d) (X : (Pt K b → ℝ) × (Pt K b → ℝ)) :
    ((pN K b m r).prod (pG K b m)).map (fun q => mixT tau lam kap X (yN B q.1) q.2)
      = (((pN K b m r).map (yN B)).prod (pG K b m)).map (thX tau lam kap X) := by
  have mN := measurable_yN_right B
  have h1 : ((pN K b m r).map (yN B)).prod (pG K b m) = ((pN K b m r).prod (pG K b m)).map (Prod.map (yN B) id) := by
    rw [← Measure.map_prod_map _ _ mN measurable_id, Measure.map_id]
  rw [h1, Measure.map_map (measurable_thX tau lam kap X) (mN.prodMap measurable_id)]
  rfl

/-- Step 1: the weights only enter through their lengths. -/
lemma tv_one (tau lam kap : ℝ) : TVLe (((pB K b m r d).prod ((ftM K b m r d).prod (pG K b m))).map (thE tau lam kap))
    (((pB K b m r d).prod ((pN K b m r).prod (pG K b m))).map (thW tau lam kap)) 0 := by
  have key : ∀ a : Bs K b m r d, TVLe (((ftM K b m r d).prod (pG K b m)).map fun q => thE tau lam kap (a, q))
      (((pN K b m r).prod (pG K b m)).map fun q => thW tau lam kap (a, q)) 0 := by
    intro a
    have e1 : ((ftM K b m r d).prod (pG K b m)).map (fun q => thE tau lam kap (a, q))
        = (((ftM K b m r d).map (yA a.1)).prod (pG K b m)).map (thX tau lam kap a.2) := fixE tau lam kap a.1 a.2
    have e2 : ((pN K b m r).prod (pG K b m)).map (fun q => thW tau lam kap (a, q))
        = (((pN K b m r).map (yN a.1)).prod (pG K b m)).map (thX tau lam kap a.2) := fixW tau lam kap a.1 a.2
    rw [e1, e2, map_yA]
    exact TVLe.refl _ le_rfl
  have h := tvLe_kernel (pB K b m r d) ((ftM K b m r d).prod (pG K b m)) ((pN K b m r).prod (pG K b m)) (measurable_thE tau lam kap)
    (measurable_thW tau lam kap) (e := fun _ => 0) (integrable_const _) key
  rwa [integral_zero] at h

/-- Step 2: mixing over the group variables and the leaf noise. -/
lemma tv_step2 (hK : 2 ≤ K) (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : (K - 1) * b ≤ d) (tau lam kap : ℝ) :
    TVLe (((pB K b m r d).prod ((pN K b m r).prod (pG K b m))).map (thW tau lam kap))
      (((pB K b m r d).prod ((pN K b m r).prod (pG K b m))).map (thN tau lam kap)) (√(4 * cS r) / √m) := by
  obtain ⟨i2, l2⟩ := errS_int (K := K) (b := b) (m := m) (r := r) (d := d) hK hr hm hb hd
  have as := measurePreserving_prodAssoc (pB K b m r d) (pN K b m r) (pG K b m)
  have mW := (measurable_thW (K := K) (b := b) (m := m) (r := r) (d := d) tau lam kap).comp as.measurable
  have mN := (measurable_thN (K := K) (b := b) (m := m) (r := r) (d := d) tau lam kap).comp as.measurable
  have t2 := tvLe_kernel ((pB K b m r d).prod (pN K b m r)) (pG K b m) (pG K b m) mW mN i2
    fun a => tv_inner hr hm tau lam kap a.1.1 a.1.2 a.2
  rw [← Measure.map_map (measurable_thW tau lam kap) as.measurable, ← Measure.map_map (measurable_thN tau lam kap) as.measurable,
    as.map_eq] at t2
  exact t2.mono l2

lemma tabE_eq (tau lam kap : ℝ) (q : Fl K b m r d × (Pt K b → ℝ)) :
    tabE tau lam kap q = thE tau lam kap ((q.1.1.2.1, q.1.2.2), (q.1.1.1, (q.1.2.1, q.2))) := by
  funext p
  simp only [tabE, ctr, thE, mixT, yA, yy]
  rfl

/-- **The table of label noise is as good as the reference table**, uniformly in `b` and `d ≥ (K-1) b`. -/
theorem tv_calm (hK : 2 ≤ K) (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : (K - 1) * b ≤ d) (tau lam kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) :
    TVLe (((flM K b m r d).prod (gs (Pt K b))).map fun q => tabE tau lam kap q) ((flM K b m r d).map (tabS tau lam kap i₀ j₀))
      (√(4 * cS r) / √m) := by
  have eE : ((flM K b m r d).prod (gs (Pt K b))).map (fun q => tabE tau lam kap q)
      = ((pB K b m r d).prod ((ftM K b m r d).prod (pG K b m))).map (thE tau lam kap) := by
    have h := (mp_toE (K := K) (b := b) (m := m) (r := r) (d := d)).map_eq
    have h0 : pB K b m r d = (ftM K b m r d).prod ((gs (Pt K b)).prod (gs (Pt K b))) := rfl
    have e : (fun q : Fl K b m r d × (Pt K b → ℝ) => tabE tau lam kap q)
        = thE tau lam kap ∘ fun q => ((q.1.1.2.1, q.1.2.2), (q.1.1.1, (q.1.2.1, q.2))) := funext (tabE_eq tau lam kap)
    rw [h0, ← h, Measure.map_map (measurable_thE tau lam kap) mp_toE.measurable, e]
  have eS : (flM K b m r d).map (tabS tau lam kap i₀ j₀) = ((pB K b m r d).prod ((pN K b m r).prod (pG K b m))).map (thN tau lam kap) := by
    have h := (mp_toS (K := K) (b := b) i₀ j₀).map_eq
    have h0 : pB K b m r d = (ftM K b m r d).prod ((gs (Pt K b)).prod (gs (Pt K b))) := rfl
    have e : (tabS tau lam kap i₀ j₀ : Fl K b m r d → _) = thN tau lam kap ∘ fun f =>
        ((f.1.2.1, f.2.2), ((fun (σ : Sl m r) (q : Pt K b) => f.1.1 σ q j₀), (f.2.1, fun q : Pt K b => f.1.2.2 i₀ q j₀))) := rfl
    rw [h0, ← h, Measure.map_map (measurable_thN tau lam kap) (mp_toS i₀ j₀).measurable, e]
  rw [eE, eS]
  exact ((tv_one tau lam kap).trans (tv_step2 hK hr hm hb hd tau lam kap)).mono (by rw [zero_add])

end
end Ladder.Calm
