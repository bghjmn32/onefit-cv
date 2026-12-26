import PolyPrice.VarE
import PolyPrice.LeafH
/-! # The star-shaped pair in flat coordinates: tables, identities, moments of lengths -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Asym
open PriceOfTable NetPrice CVNet PolyPrice

section
variable {S T X : Type*} [Fintype S] [Fintype T] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

lemma mp_inj (e : S → T) (he : Function.Injective e) : MeasurePreserving (fun (x : T → X) (s : S) => x (e s))
    (Measure.pi fun _ : T => μ) (Measure.pi fun _ : S => μ) := by
  classical
  have hm : Measurable (fun (x : T → X) (s : S) => x (e s)) := by fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h1 : (fun (x : T → X) (i : S) => x (e i)) ⁻¹' (Set.univ.pi s)
      = Set.univ.pi fun t => if h : ∃ i, e i = t then s h.choose else Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff]
    constructor
    · intro h t
      by_cases ht : ∃ i, e i = t
      · rw [dite_eq_left ht]; have := h ht.choose; rwa [ht.choose_spec] at this
      · rw [dite_eq_right ht]; trivial
    · intro h i
      have h2 : ∃ j, e j = e i := ⟨i, rfl⟩
      have h3 := h (e i)
      rw [dite_eq_left h2] at h3
      rwa [he h2.choose_spec] at h3
  rw [h1, Measure.pi_pi]
  refine (Fintype.prod_of_injective e he (fun i => μ (s i)) _ (fun t ht => ?_) fun i => ?_).symm
  · rw [dite_eq_right (by simpa using ht), measure_univ]
  · have h2 : ∃ j, e j = e i := ⟨i, rfl⟩
    rw [dite_eq_left h2, he h2.choose_spec]

end

section
variable {m r d b : ℕ}

/-- Embeds two folds into `r + 1` folds: fold `1` goes to `k`, fold `0` to `k'`. -/
def two (k k' : Fin (r + 1)) (p : Pt 2 b) : Pt (r + 1) b := (if p.1 = 1 then k else k', p.2)

lemma two_inj {k k' : Fin (r + 1)} (h : k ≠ k') : Function.Injective (two (b := b) k k') := by
  rintro ⟨i, u⟩ ⟨j, v⟩ hh
  unfold two at hh
  simp only [Prod.mk.injEq] at hh
  obtain ⟨h1, h2⟩ := hh
  subst h2
  refine Prod.ext ?_ rfl
  show i = j
  have h' : k' ≠ k := fun e => h e.symm
  fin_cases i <;> fin_cases j <;> simp_all

/-- Coordinates of two folds: `A` and `g` from the central fold placed at fold `1`; `B` in slot
`s` from the leaf fold `s + 1` placed at fold `1`. -/
def pj (f : Fl (r + 1) b m r d) : Fl 2 b m r d :=
  (((fun σ p => f.1.1 σ (two 0 (Fin.last r) p)),
      ((fun σ p => f.1.2.1 σ (two σ.2.succ 0 p)), fun σ p => f.1.2.2 σ (two 0 (Fin.last r) p))),
    ((fun h p => f.2.1 h (two 0 (Fin.last r) p)),
      ((fun p => f.2.2.1 (two 0 (Fin.last r) p)), fun p => f.2.2.2 (two 0 (Fin.last r) p))))

lemma mp_pj (hr : 1 ≤ r) : MeasurePreserving (pj : Fl (r + 1) b m r d → _) (flM (r + 1) b m r d) (flM 2 b m r d) := by
  have h0 : (0 : Fin (r + 1)) ≠ Fin.last r := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have a1 : MeasurePreserving (fun (X : Ft (r + 1) b m r d) σ p => X σ (two 0 (Fin.last r) p)) (ftM (r + 1) b m r d)
      (ftM 2 b m r d) :=
    measurePreserving_pi (fun _ : Sl m r => gaussCoord (Pt (r + 1) b) (Fin d)) (fun _ => gaussCoord (Pt 2 b) (Fin d))
      fun _ => mp_inj (gs (Fin d)) _ (two_inj h0)
  have a2 : MeasurePreserving (fun (X : Ft (r + 1) b m r d) σ p => X σ (two σ.2.succ 0 p)) (ftM (r + 1) b m r d)
      (ftM 2 b m r d) :=
    measurePreserving_pi (fun _ : Sl m r => gaussCoord (Pt (r + 1) b) (Fin d)) (fun _ => gaussCoord (Pt 2 b) (Fin d))
      fun σ => mp_inj (gs (Fin d)) _ (two_inj (Fin.succ_ne_zero σ.2))
  have a4 : MeasurePreserving (fun (x : Pt (r + 1) b → ℝ) p => x (two 0 (Fin.last r) p)) (gs (Pt (r + 1) b)) (gs (Pt 2 b)) :=
    mp_inj (gaussianReal 0 1) _ (two_inj h0)
  have a3 : MeasurePreserving (fun (g : Fin m → Pt (r + 1) b → ℝ) h p => g h (two 0 (Fin.last r) p))
      (Measure.pi fun _ : Fin m => gs (Pt (r + 1) b)) (Measure.pi fun _ : Fin m => gs (Pt 2 b)) :=
    measurePreserving_pi _ _ fun _ => a4
  exact (a1.prod (a2.prod a1)).prod (a3.prod (a4.prod a4))

/-- The feature part `(A, (B, B'))`. -/
abbrev Xf (b m r d : ℕ) := Ft (r + 1) b m r d × (Ft (r + 1) b m r d × Ft (r + 1) b m r d)

/-- `W^{hs}`: the sum of `B^{hs}` over the leaf fold `s + 1`, times `c`. -/
noncomputable def Ws (x : Xf b m r d) (σ : Sl m r) : Fin d → ℝ := fun j => cw 2 b d * ∑ i, x.2.1 σ (σ.2.succ, i) j

/-- `⟨W^{hs}, A^{hs}_{(0,u)}⟩`. -/
noncomputable def yS (x : Xf b m r d) (h : Fin m) (s : Fin r) (u : Fin b) : ℝ := dot (Ws x (h, s)) (x.1 (h, s) (0, u))

/-- `∏_s ⟨W^{hs}, A^{hs}_{(0,u)}⟩`. -/
noncomputable def PS (x : Xf b m r d) (h : Fin m) (u : Fin b) : ℝ := ∏ s, yS x h s u

/-- `v^{hs}`: the sum of `g^h (∏_{s'≠s} y) A^{hs}` over the central fold, times `c`. -/
noncomputable def VS (f : Fl (r + 1) b m r d) (σ : Sl m r) : Fin d → ℝ := fun j =>
  cw 2 b d * ∑ u, (f.2.1 σ.1 (0, u) * ∏ s' ∈ univ.erase σ.2, yS f.1 σ.1 s' u) * f.1.1 σ (0, u) j

/-- Score in the central fold. -/
noncomputable def TcS (f : Fl (r + 1) b m r d) (u : Fin b) : ℝ := (√(m : ℝ))⁻¹ * ∑ h, f.2.1 h (0, u) * PS f.1 h u

/-- Coefficients of the scores in the leaf folds: fold `s + 1` uses slot `s` only. The factor
`√(r+1)` cancels the normalisation inside `lY`. -/
noncomputable def vS (f : Fl (r + 1) b m r d) : Sl m r → Fin (r + 1) → Fin d → ℝ := fun σ k =>
  if k = σ.2.succ then (fun j => √((r : ℝ) + 1) * VS f σ j) else 0

/-- The score: `TcS` in the central fold, `lY (vS f)` in the leaf folds; the evaluation features
are chosen by `bev` (hard: training features, easy: an independent copy). -/
noncomputable def TS (hd : Bool) (f : Fl (r + 1) b m r d) (p : Pt (r + 1) b) : ℝ :=
  (if p.1 = 0 then TcS f p.2 else 0) + lY (vS f) (bev hd f) p

/-- The loss table before squashing. -/
noncomputable def tabS (hd : Bool) (tau lam kap : ℝ) (f : Fl (r + 1) b m r d) (p : Pt (r + 1) b) : ℝ :=
  TS hd f p + tau * f.2.2.1 p + lam * tk p.1 (rh kap f)

lemma sum_two (F : Pt 2 b → ℝ) : ∑ a ∈ univ.filter (fun a : Pt 2 b => a.1 ≠ 0), F a = ∑ u, F (1, u) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp

lemma yS_pj (f : Fl (r + 1) b m r d) (h : Fin m) (s : Fin r) (u : Fin b) : yS f.1 h s u = yy (pj f) h s 0 (1, u) := by
  have e : Ws f.1 (h, s) = wv (cw 2 b d) ((pj f).1.2.1 (h, s)) 0 := by
    funext j
    unfold Ws wv
    rw [sum_two fun a => (pj f).1.2.1 (h, s) a j]
    rfl
  unfold yS yy
  rw [e]; rfl

lemma VS_pj (f : Fl (r + 1) b m r d) (σ : Sl m r) : VS f σ = vv (pj f) σ.1 σ.2 0 := by
  funext j
  unfold VS vv
  rw [sum_two fun a => (pj f).2.1 σ.1 a * (∏ s' ∈ univ.erase σ.2, yy (pj f) σ.1 s' 0 a) * (pj f).1.1 (σ.1, σ.2) a j]
  simp only [yS_pj]
  rfl

lemma PS_pj (f : Fl (r + 1) b m r d) (h : Fin m) (u : Fin b) :
    PS f.1 h u = ∏ s, yB 0 (1, u) ((gr (prB (pj f)) h).1.1 s, (gr (prB (pj f)) h).1.2 s) := by
  unfold PS
  exact Finset.prod_congr rfl fun s _ => yS_pj f h s u

lemma measurable_Ws (σ : Sl m r) : Measurable fun x : Xf b m r d => Ws x σ := by
  unfold Ws; fun_prop

lemma measurable_yS (h : Fin m) (s : Fin r) (u : Fin b) : Measurable fun x : Xf b m r d => yS x h s u :=
  measurable_dot₂ (measurable_Ws (h, s)) (by fun_prop)

lemma measurable_PS (h : Fin m) (u : Fin b) : Measurable fun x : Xf b m r d => PS x h u :=
  Finset.measurable_fun_prod _ fun s _ => measurable_yS h s u

lemma measurable_VS (σ : Sl m r) : Measurable fun f : Fl (r + 1) b m r d => VS f σ := by
  refine Measurable.of_eval fun j => ?_
  unfold VS
  have h0 : Measurable (Prod.fst : Fl (r + 1) b m r d → Xf b m r d) := measurable_fst
  have h1 := fun (s' : Fin r) (u : Fin b) => (measurable_yS (b := b) (d := d) σ.1 s' u).comp h0
  have h2 : ∀ u : Fin b, Measurable fun f : Fl (r + 1) b m r d => ∏ s' ∈ univ.erase σ.2, yS f.1 σ.1 s' u := fun u =>
    Finset.measurable_fun_prod (univ.erase σ.2) fun s' _ => h1 s' u
  exact (Finset.measurable_fun_sum _ fun u _ => Measurable.mul (Measurable.mul (by fun_prop) (h2 u)) (by fun_prop)).const_mul _

lemma measurable_TcS (u : Fin b) : Measurable fun f : Fl (r + 1) b m r d => TcS f u := by
  unfold TcS
  refine (Finset.measurable_fun_sum _ fun h _ => Measurable.mul (by fun_prop) ?_).const_mul _
  exact (measurable_PS h u).comp measurable_fst

lemma measurable_vS : Measurable fun f : Fl (r + 1) b m r d => vS f := by
  refine Measurable.of_eval fun σ => Measurable.of_eval fun k => Measurable.of_eval fun j => ?_
  unfold vS
  by_cases h : k = σ.2.succ
  · simp only [h, ite_true]
    exact ((measurable_pi_apply j).comp (measurable_VS σ)).const_mul _
  · simp only [h, ite_false]
    exact measurable_const

lemma measurable_lYs : Measurable fun q : Fl (r + 1) b m r d × Ft (r + 1) b m r d => lY (vS q.1) q.2 := by
  refine Measurable.of_eval fun p => ?_
  unfold lY
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun h _ => Finset.measurable_fun_sum _ fun s _ => ?_) _
  have h1 : Measurable fun q : Fl (r + 1) b m r d × Ft (r + 1) b m r d => vS q.1 (h, s) p.1 :=
    (measurable_pi_apply p.1).comp ((measurable_pi_apply (h, s)).comp (measurable_vS.comp measurable_fst))
  have h2 : Measurable fun q : Fl (r + 1) b m r d × Ft (r + 1) b m r d => q.2 (h, s) p := by fun_prop
  exact measurable_dot₂ h1 h2

lemma measurable_bev (hd : Bool) : Measurable fun f : Fl (r + 1) b m r d => bev hd f := by
  cases hd <;> simp only [bev, ite_true, Bool.false_eq_true, ite_false] <;> fun_prop

lemma measurable_cen (p : Pt (r + 1) b) :
    Measurable fun f : Fl (r + 1) b m r d => if p.1 = 0 then TcS f p.2 else 0 := by
  by_cases h : p.1 = 0
  · simp only [h, ite_true]; exact measurable_TcS _
  · simp only [h, ite_false]; exact measurable_const

lemma measurable_TS (hd : Bool) (p : Pt (r + 1) b) : Measurable fun f : Fl (r + 1) b m r d => TS hd f p :=
  (measurable_cen p).add ((measurable_pi_apply p).comp (measurable_lYs.comp (measurable_id.prodMk (measurable_bev hd))))

lemma measurable_tabS (hd : Bool) (tau lam kap : ℝ) : Measurable fun f : Fl (r + 1) b m r d => tabS hd tau lam kap f := by
  refine Measurable.of_eval fun p => ?_
  unfold tabS
  exact ((measurable_TS hd p).add (by fun_prop)).add ((measurable_tkrh kap p.1).const_mul _)

lemma sq_aux (m r : ℕ) : (√(((r : ℝ) + 1) * m))⁻¹ * √((r : ℝ) + 1) = (√(m : ℝ))⁻¹ := by
  have h : √((r : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [Real.sqrt_mul (by positivity), mul_inv]
  field_simp

lemma lYs_zero (f : Fl (r + 1) b m r d) (X : Ft (r + 1) b m r d) (u : Fin b) : lY (vS f) X (0, u) = 0 := by
  unfold lY vS
  rw [Finset.sum_eq_zero, mul_zero]
  intro h _
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [ite_eq_right (Fin.succ_ne_zero s).symm]
  simp [NetPrice.dot]

lemma lYs_succ (f : Fl (r + 1) b m r d) (X : Ft (r + 1) b m r d) (s : Fin r) (i : Fin b) :
    lY (vS f) X (s.succ, i) = (√(m : ℝ))⁻¹ * ∑ h, dot (VS f (h, s)) (X (h, s) (s.succ, i)) := by
  have h1 : ∀ h : Fin m, ∑ s', dot (vS f (h, s') s.succ) (X (h, s') (s.succ, i))
      = √((r : ℝ) + 1) * dot (VS f (h, s)) (X (h, s) (s.succ, i)) := by
    intro h
    rw [Finset.sum_eq_single s]
    · unfold vS; rw [ite_eq_left rfl, dot_smul_left]
    · intro s' _ hs'
      unfold vS
      rw [ite_eq_right fun h => hs' (Fin.succ_injective _ h).symm]
      simp [NetPrice.dot]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  unfold lY
  simp only [h1]
  rw [← Finset.mul_sum, ← mul_assoc, sq_aux]

/-- Conditional variance in a leaf fold, `ν_s² = m⁻¹ ∑_h |v^{hs}|²`. -/
noncomputable def nuS (f : Fl (r + 1) b m r d) (s : Fin r) : ℝ := (m : ℝ)⁻¹ * ∑ h, dot (VS f (h, s)) (VS f (h, s))

lemma nu2_zero (f : Fl (r + 1) b m r d) : nu2 (vS f) 0 = 0 := by
  unfold nu2 vS
  rw [Finset.sum_eq_zero, mul_zero]
  intro h _
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [ite_eq_right (Fin.succ_ne_zero s).symm]
  simp [NetPrice.dot]

lemma nu2_succ (f : Fl (r + 1) b m r d) (s : Fin r) : nu2 (vS f) s.succ = nuS f s := by
  have hr : ((r : ℝ) + 1) ≠ 0 := by positivity
  have hr0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
  have h1 : ∀ h : Fin m, ∑ s', dot (vS f (h, s') s.succ) (vS f (h, s') s.succ)
      = ((r : ℝ) + 1) * dot (VS f (h, s)) (VS f (h, s)) := by
    intro h
    rw [Finset.sum_eq_single s]
    · unfold vS; rw [ite_eq_left rfl, dot_smul_left, dot_smul_right, ← mul_assoc, Real.mul_self_sqrt hr0]
    · intro s' _ hs'
      unfold vS
      rw [ite_eq_right fun h => hs' (Fin.succ_injective _ h).symm]
      simp [NetPrice.dot]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  unfold nu2 nuS
  simp only [h1]
  rw [← Finset.mul_sum, mul_inv, ← mul_assoc, mul_comm ((r : ℝ) + 1)⁻¹, mul_assoc ((m : ℝ)⁻¹), inv_mul_cancel₀ hr, mul_one]

lemma cw2_pos (hb : 1 ≤ b) (hd : 0 < d) : 0 < cw 2 b d := by
  have h1 := Lr_pos (le_refl 2) hb
  have h2 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold cw; positivity

lemma fm_leaf (hb : 1 ≤ b) (hd : 0 < d) (f : Fl (r + 1) b m r d) (s : Fin r) :
    fm (lY (vS f) f.1.2.1) s.succ = (b : ℝ)⁻¹ * ∑ u, TcS f u := by
  have hc := (cw2_pos hb hd).ne'
  unfold fm TcS
  simp only [lYs_succ]
  congr 1
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (Fin b)))]
  refine Finset.sum_congr rfl fun h _ => ?_
  have h1 : ∑ i, dot (VS f (h, s)) (f.1.2.1 (h, s) (s.succ, i)) = (cw 2 b d)⁻¹ * dot (VS f (h, s)) (Ws f.1 (h, s)) := by
    unfold Ws
    rw [dot_smul_right, dot_sum_right, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have e : VS f (h, s) = fun j => cw 2 b d * ∑ u, (f.2.1 h (0, u) * ∏ s' ∈ univ.erase s, yS f.1 h s' u) * f.1.1 (h, s) (0, u) j := rfl
  rw [h1, e, dot_smul_left, dot_sum_left, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [dot_smul_left, mul_assoc]
  congr 1
  unfold PS
  rw [← Finset.mul_prod_erase univ (fun s' => yS f.1 h s' u) (Finset.mem_univ s), mul_comm]
  congr 1
  unfold yS
  rw [dot_comm]

lemma Ws_nwH (hb : 1 ≤ b) (f : Fl (r + 1) b m r d) (X : Ft (r + 1) b m r d) (σ : Sl m r) :
    Ws (nwH (f, X)).1 σ = Ws f.1 σ := by
  funext j
  show cw 2 b d * ∑ i, rf (f.1.2.1 σ) (X σ) (σ.2.succ, i) j = _
  rw [rf_sum hb]; rfl

lemma yS_nwH (hb : 1 ≤ b) (f : Fl (r + 1) b m r d) (X : Ft (r + 1) b m r d) (h : Fin m) (s : Fin r) (u : Fin b) :
    yS (nwH (f, X)).1 h s u = yS f.1 h s u := by
  unfold yS
  rw [Ws_nwH hb]; rfl

lemma VS_nwH (hb : 1 ≤ b) (f : Fl (r + 1) b m r d) (X : Ft (r + 1) b m r d) (σ : Sl m r) :
    VS (nwH (f, X)) σ = VS f σ := by
  unfold VS
  simp only [yS_nwH hb]; rfl

lemma vS_nwH (hb : 1 ≤ b) (f : Fl (r + 1) b m r d) (X : Ft (r + 1) b m r d) : vS (nwH (f, X)) = vS f := by
  unfold vS
  simp only [VS_nwH hb]

lemma TcS_nwH (hb : 1 ≤ b) (f : Fl (r + 1) b m r d) (X : Ft (r + 1) b m r d) (u : Fin b) :
    TcS (nwH (f, X)) u = TcS f u := by
  unfold TcS PS
  simp only [yS_nwH hb]; rfl

lemma lY_rf {K : ℕ} (v : Sl m r → Fin K → Fin d → ℝ) (B X : Ft K b m r d) (p : Pt K b) :
    lY v (fun σ => rf (B σ) (X σ)) p = fm (lY v B) p.1 + (lY v X p - fm (lY v X) p.1) := by
  rw [fm_lY, fm_lY]
  unfold lY
  rw [← mul_sub, ← mul_add]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e3 : rf (B (h, s)) (X (h, s)) p = fun j => (b : ℝ)⁻¹ * ∑ i, B (h, s) (p.1, i) j
      + (X (h, s) p j + (-1) * ((b : ℝ)⁻¹ * ∑ i, X (h, s) (p.1, i) j)) := by
    funext j; unfold rf; ring
  show dot (v (h, s) p.1) (rf (B (h, s)) (X (h, s)) p) = _
  rw [e3, dot_add_right, dot_add_right, dot_smul_right (-1)]
  ring

lemma Lr_two (b : ℕ) : Lr 2 b = b := by unfold Lr; norm_num

lemma nuS_mom (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hbd : b ≤ d) (s : Fin r) :
    Mo (flM (r + 1) b m r d) (fun f => nuS f s) ∧ ∫ f, nuS f s ∂flM (r + 1) b m r d = 1 ∧
      ∫ f, (nuS f s - 1) ^ 2 ∂flM (r + 1) b m r d ≤ 2 * lenC r * (b : ℝ)⁻¹ / m := by
  have hd0 : 0 < d := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨h2, h3⟩ := len_grp (r := r) (le_refl 2) hb hd0 s 0
  have m0 : Mo (gpB 2 b d r) (fun ω => dot (gv ω s 0) (gv ω s 0)) := mo_gvl s 0
  have m1 : Mo (gpB 2 b d r) (fun ω => dot (gv ω s 0) (gv ω s 0) - 1) := m0.sub (Mo.const 1)
  have h2' : ∫ ω, (dot (gv ω s 0) (gv ω s 0) - 1) ∂gpB 2 b d r = 0 := by
    rw [integral_sub m0.int (integrable_const _), h2]; simp
  have h4 : lenC r * ((Lr 2 b)⁻¹ + (d : ℝ)⁻¹) ≤ 2 * lenC r * (b : ℝ)⁻¹ := by
    rw [Lr_two]
    have h5 : (d : ℝ)⁻¹ ≤ (b : ℝ)⁻¹ := inv_anti₀ hb0 (by exact_mod_cast hbd)
    have := mul_le_mul_of_nonneg_left h5 (lenC_nonneg r)
    linarith
  obtain ⟨h6, h7⟩ := avg_sq_gr (gaussCoord (Pt 2 b) (Fin d)) (gaussCoord (Pt 2 b) (Fin d)) (gs (Pt 2 b)) hm m1 h2'
    (h3.trans h4)
  have mp := (mp_prB (K := 2) (b := b) (m := m) (r := r) (d := d)).comp (mp_pj hr)
  have e : ∀ f : Fl (r + 1) b m r d, nuS f s - 1
      = (m : ℝ)⁻¹ * ∑ h, (dot (gv (gr (prB (pj f)) h) s 0) (gv (gr (prB (pj f)) h) s 0) - 1) := by
    intro f
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [mul_sub, inv_mul_cancel₀ hm0.ne']
    unfold nuS
    simp only [VS_pj]
    rfl
  have m2 : Mo (flM (r + 1) b m r d) (fun f => nuS f s - 1) := by
    simp only [e]; exact h6.comp mp
  have m3 : Mo (flM (r + 1) b m r d) (fun f => nuS f s) := by
    have := m2.add (Mo.const 1)
    simpa using this
  refine ⟨m3, ?_, ?_⟩
  · have e1 : ∀ f : Fl (r + 1) b m r d, nuS f s
        = (m : ℝ)⁻¹ * ∑ h, dot (gv (gr (prB (pj f)) h) s 0) (gv (gr (prB (pj f)) h) s 0) := by
      intro f; unfold nuS; simp only [VS_pj]; rfl
    simp only [e1]
    have m4 : ∀ h : Fin m, Mo (flM (r + 1) b m r d)
        (fun f => dot (gv (gr (prB (pj f)) h) s 0) (gv (gr (prB (pj f)) h) s 0)) := fun h =>
      (m0.comp (mp_grp h)).comp (mp_pj hr)
    have i1 : ∀ h : Fin m, ∫ f, dot (gv (gr (prB (pj f)) h) s 0) (gv (gr (prB (pj f)) h) s 0) ∂flM (r + 1) b m r d = 1 :=
      fun h => (mp_int ((mp_grp h).comp (mp_pj hr)) m0.aes).trans h2
    rw [integral_const_mul, integral_finsetSum _ fun h _ => (m4 h).int]
    simp only [i1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hm0.ne'
  · simp only [e]
    exact (mp_int mp (h6.pow 2).aes).trans_le h7

/-- Conditional variance in the central fold, `V_u = m⁻¹ ∑_h (∏_s y)²`. -/
noncomputable def VV (x : Xf b m r d) (u : Fin b) : ℝ := (m : ℝ)⁻¹ * ∑ h, PS x h u ^ 2

lemma measurable_VV (u : Fin b) : Measurable fun x : Xf b m r d => VV x u := by
  unfold VV
  exact (Finset.measurable_fun_sum _ fun h _ => (measurable_PS h u).pow_const 2).const_mul _

lemma PP_four (hb : 1 ≤ b) (hd : 0 < d) (a : Pt 2 b) :
    ∫ ω, ((∏ s, yB 0 a (ω.1.1 s, ω.1.2 s)) ^ 2) ^ 2 ∂gpB 2 b d r ≤ (m4 * (1 + c4)) ^ r := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have e : ∀ ω : GB 2 b d r, ((∏ s, yB 0 a (ω.1.1 s, ω.1.2 s)) ^ 2) ^ 2 = ∏ s, yB 0 a (ω.1.1 s, ω.1.2 s) ^ 4 := by
    intro ω; rw [← pow_mul, ← Finset.prod_pow]
  have m2 : Mo ((Measure.pi fun _ : Fin r => gaussCoord (Pt 2 b) (Fin d)).prod
      (Measure.pi fun _ : Fin r => gaussCoord (Pt 2 b) (Fin d))) (fun q => ∏ s, yB 0 a (q.1 s, q.2 s) ^ 4) :=
    Mo.prod _ fun s => ((mo_yB 0 a).pow 4).comp
      ((measurePreserving_eval (fun _ : Fin r => gaussCoord (Pt 2 b) (Fin d)) s).prod
        (measurePreserving_eval (fun _ : Fin r => gaussCoord (Pt 2 b) (Fin d)) s))
  simp only [e]
  unfold gpB gpM
  refine (mp_int measurePreserving_fst m2.aes).trans_le ?_
  rw [integral_slots _ _ (fun _ x => yB 0 a x ^ 4) fun _ => (measurable_yB 0 a).pow_const 4]
  have h1 : ∫ x, yB 0 a x ^ 4 ∂((gaussCoord (Pt 2 b) (Fin d)).prod (gaussCoord (Pt 2 b) (Fin d))) = m4 * (1 + c4 / d) :=
    yB_four (le_refl 2) hb hd 0 a
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 := c4_nonneg
  have h3 := one_le_m4
  have h4 : c4 / d ≤ c4 := div_le_self h2 hd1
  have h5 : 0 ≤ c4 / d := by positivity
  gcongr

lemma VV_mom (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : 0 < d) (u : Fin b) :
    Mo (flM (r + 1) b m r d) (fun f => VV f.1 u) ∧ ∫ f, VV f.1 u ∂flM (r + 1) b m r d = 1 ∧
      ∫ f, (VV f.1 u - 1) ^ 2 ∂flM (r + 1) b m r d ≤ (m4 * (1 + c4)) ^ r / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨p1, p2⟩ := vr_PP (r := r) (le_refl 2) hb hd 0 (1, u)
  have m0 := p1.pow 2
  have m1 := m0.sub (Mo.const (μ := gpB 2 b d r) 1)
  have h2' : ∫ ω, ((∏ s, yB 0 (1, u) (ω.1.1 s, ω.1.2 s)) ^ 2 - 1) ∂gpB 2 b d r = 0 := by
    rw [integral_sub m0.int (integrable_const _), p2]; simp
  have h3 : ∫ ω, ((∏ s, yB 0 (1, u) (ω.1.1 s, ω.1.2 s)) ^ 2 - 1) ^ 2 ∂gpB 2 b d r ≤ (m4 * (1 + c4)) ^ r := by
    refine le_trans ?_ (PP_four (r := r) hb hd (1, u))
    have e : ∀ ω : GB 2 b d r, ((∏ s, yB 0 (1, u) (ω.1.1 s, ω.1.2 s)) ^ 2 - 1) ^ 2
        = ((∏ s, yB 0 (1, u) (ω.1.1 s, ω.1.2 s)) ^ 2) ^ 2 - (2 * (∏ s, yB 0 (1, u) (ω.1.1 s, ω.1.2 s)) ^ 2 - 1) :=
      fun ω => by ring
    simp only [e]
    rw [integral_sub (m0.pow 2).int ((m0.cmul 2).sub (Mo.const 1)).int, integral_sub (m0.cmul 2).int (integrable_const _),
      integral_const_mul, p2]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    linarith
  obtain ⟨h6, h7⟩ := avg_sq_gr (gaussCoord (Pt 2 b) (Fin d)) (gaussCoord (Pt 2 b) (Fin d)) (gs (Pt 2 b)) hm m1 h2' h3
  have mp := (mp_prB (K := 2) (b := b) (m := m) (r := r) (d := d)).comp (mp_pj hr)
  have e : ∀ f : Fl (r + 1) b m r d, VV f.1 u - 1 = (m : ℝ)⁻¹ * ∑ h,
      ((∏ s, yB 0 (1, u) ((gr (prB (pj f)) h).1.1 s, (gr (prB (pj f)) h).1.2 s)) ^ 2 - 1) := by
    intro f
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [mul_sub, inv_mul_cancel₀ hm0.ne']
    unfold VV
    simp only [PS_pj]
  have m2 : Mo (flM (r + 1) b m r d) (fun f => VV f.1 u - 1) := by
    simp only [e]; exact h6.comp mp
  have m3 : Mo (flM (r + 1) b m r d) (fun f => VV f.1 u) := by
    have := m2.add (Mo.const 1)
    simpa using this
  refine ⟨m3, ?_, ?_⟩
  · have e1 : ∀ f : Fl (r + 1) b m r d, VV f.1 u = (m : ℝ)⁻¹ * ∑ h,
        (∏ s, yB 0 (1, u) ((gr (prB (pj f)) h).1.1 s, (gr (prB (pj f)) h).1.2 s)) ^ 2 := by
      intro f; unfold VV; simp only [PS_pj]
    simp only [e1]
    have m4 : ∀ h : Fin m, Mo (flM (r + 1) b m r d)
        (fun f => (∏ s, yB 0 (1, u) ((gr (prB (pj f)) h).1.1 s, (gr (prB (pj f)) h).1.2 s)) ^ 2) := fun h =>
      (m0.comp (mp_grp h)).comp (mp_pj hr)
    have i1 : ∀ h : Fin m, ∫ f, (∏ s, yB 0 (1, u) ((gr (prB (pj f)) h).1.1 s, (gr (prB (pj f)) h).1.2 s)) ^ 2
        ∂flM (r + 1) b m r d = 1 := fun h => (mp_int ((mp_grp h).comp (mp_pj hr)) m0.aes).trans p2
    rw [integral_const_mul, integral_finsetSum _ fun h _ => (m4 h).int]
    simp only [i1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hm0.ne'
  · simp only [e]
    exact (mp_int mp (h6.pow 2).aes).trans_le h7

lemma mo_of_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : α → ℝ} (hF : Measurable F) (h : Mo (μ.prod ν) fun q => F q.1) :
    Mo μ F := by
  intro p
  have h1 := (measurePreserving_fst (μ := μ) (ν := ν)).map_eq
  rw [← h1, memLp_map_measure_iff hF.aestronglyMeasurable measurable_fst.aemeasurable]
  exact h p

end
end PolyPrice.Asym
