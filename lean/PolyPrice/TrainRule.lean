import PolyPrice.Defs
import CVNet.NonemptyClass
import CVNet.TemperateGrowth
/-! # The training rule of the hard pair -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet

/-- The slot features inside one sample. -/
abbrev Fs (m r d : ℕ) := Sl m r → Fin d → ℝ
/-- A sample: features `A, B`, evaluation features `Bᵉ`, scalars `g`, noise `ξ`, label variable
`ρ`. -/
abbrev Zp (m r d : ℕ) := (Fs m r d × (Fs m r d × Fs m r d)) × ((Fin m → ℝ) × (ℝ × ℝ))

/-- Parameter indices: `w`, `v` (slot × feature dimension), `q` (group), `p`. -/
abbrev Ix (m r d : ℕ) := (Sl m r × Fin d) ⊕ ((Sl m r × Fin d) ⊕ (Fin m ⊕ Unit))
/-- Parameter space. -/
abbrev Tp (m r d : ℕ) := EuclideanSpace ℝ (Ix m r d)
/-- Readout indices. -/
abbrev Ox (m r : ℕ) := (Sl m r ⊕ Sl m r) ⊕ ((Sl m r ⊕ Sl m r) ⊕ (Fin m ⊕ (Unit ⊕ Unit)))
/-- Readout space, whose dimension does not depend on the sample size. -/
abbrev Ep (m r : ℕ) := EuclideanSpace ℝ (Ox m r)

section
variable {m r d K b : ℕ}

/-- Readout coordinate `⟨A,w⟩`. -/
abbrev oAw (i : Sl m r) : Ox m r := .inl (.inl i)
/-- Readout coordinate `⟨A,v⟩`. -/
abbrev oAv (i : Sl m r) : Ox m r := .inl (.inr i)
/-- Readout coordinate `⟨B,w⟩`. -/
abbrev oBw (i : Sl m r) : Ox m r := .inr (.inl (.inl i))
/-- Readout coordinate `⟨Bᵉ,v⟩`. -/
abbrev oBv (i : Sl m r) : Ox m r := .inr (.inl (.inr i))
/-- Readout coordinate `g·q`. -/
abbrev oGq (h : Fin m) : Ox m r := .inr (.inr (.inl h))
/-- Readout coordinate `ρ·p`. -/
abbrev oRp : Ox m r := .inr (.inr (.inr (.inl ())))
/-- Readout coordinate `p`. -/
abbrev oPp : Ox m r := .inr (.inr (.inr (.inr ())))

/-- The `w` part of the parameters. -/
def pw (θ : Tp m r d) (i : Sl m r) : Fin d → ℝ := fun j => θ.ofLp (.inl (i, j))
/-- The `v` part of the parameters. -/
def pv (θ : Tp m r d) (i : Sl m r) : Fin d → ℝ := fun j => θ.ofLp (.inr (.inl (i, j)))
/-- The `q` part of the parameters. -/
def pq (θ : Tp m r d) (h : Fin m) : ℝ := θ.ofLp (.inr (.inr (.inl h)))
/-- The `p` part of the parameters. -/
def pp (θ : Tp m r d) : ℝ := θ.ofLp (.inr (.inr (.inr ())))

/-- Assembles the parameters from their four parts. -/
noncomputable def mkT (w v : Sl m r → Fin d → ℝ) (q : Fin m → ℝ) (p : ℝ) : Tp m r d :=
  WithLp.toLp 2 (Sum.elim (fun i => w i.1 i.2) (Sum.elim (fun i => v i.1 i.2) (Sum.elim q fun _ => p)))

@[simp] lemma pw_mkT (w v : Sl m r → Fin d → ℝ) (q : Fin m → ℝ) (p : ℝ) (i : Sl m r) : pw (mkT w v q p) i = w i := rfl
@[simp] lemma pv_mkT (w v : Sl m r → Fin d → ℝ) (q : Fin m → ℝ) (p : ℝ) (i : Sl m r) : pv (mkT w v q p) i = v i := rfl
@[simp] lemma pq_mkT (w v : Sl m r → Fin d → ℝ) (q : Fin m → ℝ) (p : ℝ) (h : Fin m) : pq (mkT w v q p) h = q h := rfl
@[simp] lemma pp_mkT (w v : Sl m r → Fin d → ℝ) (q : Fin m → ℝ) (p : ℝ) : pp (mkT w v q p) = p := rfl

lemma ext_parts {θ θ' : Tp m r d} (h1 : ∀ i, pw θ i = pw θ' i) (h2 : ∀ i, pv θ i = pv θ' i)
    (h3 : ∀ h, pq θ h = pq θ' h) (h4 : pp θ = pp θ') : θ = θ' := by
  refine PiLp.ext fun i => ?_
  rcases i with ⟨i, j⟩ | ⟨i, j⟩ | h | u
  · exact congrFun (h1 i) j
  · exact congrFun (h2 i) j
  · exact h3 h
  · exact h4

lemma inner_parts (θ θ' : Tp m r d) : inner ℝ θ θ' = ∑ i, dot (pw θ i) (pw θ' i) + (∑ i, dot (pv θ i) (pv θ' i)
    + (∑ h, pq θ h * pq θ' h + pp θ * pp θ')) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type (f := fun i : Sl m r × Fin d => _)]
  simp [dot, pw, pv, pq, pp, mul_comm]

/-- Coordinates of the readout. -/
noncomputable def rdF (z : Zp m r d) (θ : Tp m r d) : Ox m r → ℝ :=
  Sum.elim (Sum.elim (fun i => dot (z.1.1 i) (pw θ i)) fun i => dot (z.1.1 i) (pv θ i))
    (Sum.elim (Sum.elim (fun i => dot (z.1.2.1 i) (pw θ i)) fun i => dot (z.1.2.2 i) (pv θ i))
      (Sum.elim (fun h => z.2.1 h * pq θ h) (Sum.elim (fun _ => z.2.2.2 * pp θ) fun _ => pp θ)))

/-- The readout map as a linear map. -/
noncomputable def rdM (z : Zp m r d) : Tp m r d →ₗ[ℝ] Ep m r where
  toFun θ := WithLp.toLp 2 (rdF z θ)
  map_add' θ θ' := by
    refine PiLp.ext fun i => ?_
    rcases i with (i | i) | (i | i) | h | u | u <;>
      simp [rdF, dot, pw, pv, pq, pp, mul_add, Finset.sum_add_distrib]
  map_smul' c θ := by
    refine PiLp.ext fun i => ?_
    rcases i with (i | i) | (i | i) | h | u | u <;>
      simp [rdF, dot, pw, pv, pq, pp, Finset.mul_sum, mul_left_comm]

/-- The readout map. -/
noncomputable def rdP (z : Zp m r d) : Tp m r d →L[ℝ] Ep m r := LinearMap.toContinuousLinearMap (rdM z)

lemma rdP_ofLp (z : Zp m r d) (θ : Tp m r d) : (rdP z θ).ofLp = rdF z θ := rfl

lemma measurable_rdP (θ : Tp m r d) : Measurable fun z : Zp m r d => rdP z θ := by
  have hA : Measurable fun z : Zp m r d => z.1.1 := measurable_fst.comp measurable_fst
  have hB : Measurable fun z : Zp m r d => z.1.2.1 := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hB' : Measurable fun z : Zp m r d => z.1.2.2 := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hg : Measurable fun z : Zp m r d => z.2.1 := measurable_fst.comp measurable_snd
  have hr : Measurable fun z : Zp m r d => z.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have h1 : Measurable fun z : Zp m r d => rdF z θ := by
    refine Measurable.of_eval fun i => ?_
    rcases i with (i | i) | (i | i) | h | u | u
    · exact measurable_dot₂ ((measurable_pi_apply i).comp hA) measurable_const
    · exact measurable_dot₂ ((measurable_pi_apply i).comp hA) measurable_const
    · exact measurable_dot₂ ((measurable_pi_apply i).comp hB) measurable_const
    · exact measurable_dot₂ ((measurable_pi_apply i).comp hB') measurable_const
    · exact ((measurable_pi_apply h).comp hg).mul_const _
    · exact hr.mul_const _
    · exact measurable_const
  exact (PiLp.continuous_toLp 2 _).measurable.comp h1

/-- Training loss (one function for all samples, which meets the sample only through the
readout): `Ψ(e) = -∑ e_{Bw} - ∑_h e_{gq}^h ∑_s e_{Av}^{hs} ∏_{s' ≠ s} e_{Aw}^{hs'} - e_{ρp}`. -/
noncomputable def Psi (e : Ep m r) : ℝ :=
  -(∑ i : Sl m r, e.ofLp (oBw i)) - ∑ i : Sl m r, e.ofLp (oGq i.1) * e.ofLp (oAv i)
      * ∏ s' ∈ univ.erase i.2, e.ofLp (oAw (i.1, s')) - e.ofLp oRp

lemma temperate_coord (o : Ox m r) : (fun e : Ep m r => e.ofLp o).HasTemperateGrowth :=
  (EuclideanSpace.proj o : Ep m r →L[ℝ] ℝ).hasTemperateGrowth

lemma temperate_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → E → ℝ}
    (h : ∀ i, (f i).HasTemperateGrowth) : (fun e => ∏ i ∈ s, f i e).HasTemperateGrowth := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Function.HasTemperateGrowth.const (1 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).fun_mul ih

lemma temperate_Psi : (Psi : Ep m r → ℝ).HasTemperateGrowth := by
  unfold Psi
  refine Function.HasTemperateGrowth.fun_sub (Function.HasTemperateGrowth.fun_sub ?_ ?_) (temperate_coord _)
  · exact (Function.HasTemperateGrowth.sum fun i _ => temperate_coord (oBw i)).fun_neg
  · exact Function.HasTemperateGrowth.sum fun i _ =>
      ((temperate_coord _).fun_mul (temperate_coord _)).fun_mul (temperate_prod _ fun s' => temperate_coord _)

/-- Gradient of the training loss with respect to the readout. -/
noncomputable def gradP (e : Ep m r) : Ep m r := gradient Psi e

lemma hasGradientAt_Psi (e : Ep m r) : HasGradientAt Psi (gradP e) e :=
  ((temperate_Psi.1.differentiable (by simp)) e).hasGradientAt

lemma temperate_gradP : (gradP : Ep m r → Ep m r).HasTemperateGrowth := tg_temperate_gradient temperate_Psi

lemma inner_gradP {e : Ep m r} (h0 : ∀ i, e.ofLp (oAv i) = 0) (u : Ep m r) :
    inner ℝ (gradP e) u = -(∑ i : Sl m r, u.ofLp (oBw i)) - ∑ i : Sl m r, e.ofLp (oGq i.1)
      * (∏ s' ∈ univ.erase i.2, e.ofLp (oAw (i.1, s'))) * u.ofLp (oAv i) - u.ofLp oRp := by
  have hc : ∀ o : Ox m r, HasFDerivAt (fun e : Ep m r => e.ofLp o) (EuclideanSpace.proj o : Ep m r →L[ℝ] ℝ) e :=
    fun o => (EuclideanSpace.proj o : Ep m r →L[ℝ] ℝ).hasFDerivAt
  have hP : ∀ i : Sl m r, DifferentiableAt ℝ (fun e : Ep m r => ∏ s' ∈ univ.erase i.2, e.ofLp (oAw (i.1, s'))) e :=
    fun i => (temperate_prod _ fun s' => temperate_coord (oAw (i.1, s'))).1.differentiable (by simp) e
  have h1 : HasFDerivAt (Psi : Ep m r → ℝ) (-(∑ i : Sl m r, (EuclideanSpace.proj (oBw i) : Ep m r →L[ℝ] ℝ))
      - ∑ i : Sl m r, ((e.ofLp (oGq i.1) * e.ofLp (oAv i)) • fderiv ℝ (fun e : Ep m r => ∏ s' ∈ univ.erase i.2,
          e.ofLp (oAw (i.1, s'))) e + (∏ s' ∈ univ.erase i.2, e.ofLp (oAw (i.1, s'))) •
          (e.ofLp (oGq i.1) • (EuclideanSpace.proj (oAv i) : Ep m r →L[ℝ] ℝ)
            + e.ofLp (oAv i) • (EuclideanSpace.proj (oGq i.1) : Ep m r →L[ℝ] ℝ)))
      - (EuclideanSpace.proj oRp : Ep m r →L[ℝ] ℝ)) e :=
    ((HasFDerivAt.fun_sum fun i _ => hc (oBw i)).fun_neg.fun_sub (HasFDerivAt.fun_sum fun i _ =>
      ((hc (oGq i.1)).mul (hc (oAv i))).mul (hP i).hasFDerivAt)).fun_sub (hc oRp)
  have h2 := (hasGradientAt_Psi e).hasFDerivAt.unique h1
  have h3 := congrArg (fun L : Ep m r →L[ℝ] ℝ => L u) h2
  simp only [InnerProductSpace.toDual_apply_apply] at h3
  rw [h3]
  simp only [h0, mul_zero, zero_smul, zero_add, add_zero]
  simp
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Average of `B` over the training set `S`. -/
noncomputable def wS (L : ℝ) (S : Finset (Pt K b)) (x : Pt K b → Zp m r d) (i : Sl m r) : Fin d → ℝ :=
  fun j => L⁻¹ * ∑ a ∈ S, (x a).1.2.1 i j
/-- Average of `ρ` over the training set `S`. -/
noncomputable def pS (L : ℝ) (S : Finset (Pt K b)) (x : Pt K b → Zp m r d) : ℝ := L⁻¹ * ∑ a ∈ S, (x a).2.2.2
/-- Average of `g^h A^{hs} ∏_{s' ≠ s} ⟨A^{hs'}, w^{hs'}⟩` over the training set `S`. -/
noncomputable def vS (L : ℝ) (S : Finset (Pt K b)) (x : Pt K b → Zp m r d) (i : Sl m r) : Fin d → ℝ :=
  fun j => L⁻¹ * ∑ a ∈ S, (x a).2.1 i.1 * (∏ s' ∈ univ.erase i.2, dot ((x a).1.1 (i.1, s')) (wS L S x (i.1, s')))
    * (x a).1.1 i j

/-- Parameters along the run: `w = c·w_S`, `v = c'·v_S`, `q = 1`, `p = c·p_S`. -/
noncomputable def st (L : ℝ) (S : Finset (Pt K b)) (x : Pt K b → Zp m r d) (c c' : ℝ) : Tp m r d :=
  mkT (fun i j => c * wS L S x i j) (fun i j => c' * vS L S x i j) (fun _ => 1) (c * pS L S x)

lemma inner_adj (z : Zp m r d) {θ : Tp m r d} (h0 : ∀ i, pv θ i = 0) (u : Tp m r d) :
    inner ℝ (ContinuousLinearMap.adjoint (rdP z) (gradP (rdP z θ))) u
      = -(∑ i, dot (z.1.2.1 i) (pw u i)) - ∑ i : Sl m r, z.2.1 i.1 * pq θ i.1
        * (∏ s' ∈ univ.erase i.2, dot (z.1.1 (i.1, s')) (pw θ (i.1, s'))) * dot (z.1.1 i) (pv u i)
          - z.2.2.2 * pp u := by
  rw [ContinuousLinearMap.adjoint_inner_left, inner_gradP]
  · rfl
  · intro i
    show dot (z.1.1 i) (pv θ i) = 0
    rw [h0]; simp [dot]

lemma sum_adj (L : ℝ) (S : Finset (Pt K b)) (x : Pt K b → Zp m r d) (c : ℝ) :
    L⁻¹ • ∑ a ∈ S, ContinuousLinearMap.adjoint (rdP (x a)) (gradP (rdP (x a) (st L S x c 0)))
      = -mkT (wS L S x) (fun i j => c ^ (r - 1) * vS L S x i j) (fun _ => 0) (pS L S x) := by
  refine ext_inner_right ℝ fun u => ?_
  have hv : ∀ i, pv (st L S x c 0) i = 0 := fun i => by funext j; simp [st]
  rw [real_inner_smul_left, sum_inner, inner_neg_left, inner_parts]
  simp only [inner_adj _ hv, pw_mkT, pv_mkT, pq_mkT, pp_mkT, zero_mul, Finset.sum_const_zero, zero_add]
  have hpr : ∀ (a : Pt K b) (i : Sl m r), ∏ s' ∈ univ.erase i.2, dot ((x a).1.1 (i.1, s')) (pw (st L S x c 0) (i.1, s'))
      = c ^ (r - 1) * ∏ s' ∈ univ.erase i.2, dot ((x a).1.1 (i.1, s')) (wS L S x (i.1, s')) := by
    intro a i
    have : ∀ s', dot ((x a).1.1 (i.1, s')) (pw (st L S x c 0) (i.1, s'))
        = c * dot ((x a).1.1 (i.1, s')) (wS L S x (i.1, s')) := fun s' => by
      rw [st, pw_mkT, dot_smul_right]
    simp only [this]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  have h1 : ∀ i, dot (wS L S x i) (pw u i) = L⁻¹ * ∑ a ∈ S, dot ((x a).1.2.1 i) (pw u i) := fun i => by
    have : wS L S x i = fun j => L⁻¹ * ∑ a ∈ S, (x a).1.2.1 i j := rfl
    rw [this, dot_smul_left, dot_sum_left]
  have h2 : ∀ i : Sl m r, dot (fun j => c ^ (r - 1) * vS L S x i j) (pv u i) = L⁻¹ * ∑ a ∈ S, (x a).2.1 i.1
      * (c ^ (r - 1) * ∏ s' ∈ univ.erase i.2, dot ((x a).1.1 (i.1, s')) (wS L S x (i.1, s'))) * dot ((x a).1.1 i) (pv u i) := by
    intro i
    have : vS L S x i = fun j => L⁻¹ * ∑ a ∈ S, ((x a).2.1 i.1 * (∏ s' ∈ univ.erase i.2,
        dot ((x a).1.1 (i.1, s')) (wS L S x (i.1, s')))) * (x a).1.1 i j := rfl
    rw [dot_smul_left, this, dot_smul_left, dot_sum_left, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dot_smul_left]; ring
  have h3 : pq (st L S x c 0) = fun _ => 1 := rfl
  simp only [hpr, h1, h2, h3, mul_one, pS]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm (s := univ) (t := S), Finset.sum_comm (s := univ) (t := S),
    mul_assoc, Finset.sum_mul, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← mul_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Number of active steps: one for `r = 1`, two for `r ≥ 2`. -/
def stp (r : ℕ) : ℕ := if r = 1 then 1 else 2

lemma stp_pos (r : ℕ) : 0 < stp r := by unfold stp; split_ifs <;> norm_num
lemma stp_le (r : ℕ) : stp r ≤ 2 := by unfold stp; split_ifs <;> norm_num

/-- Bounded, strictly increasing, odd squashing `H tanh(x/H)`. -/
noncomputable def sq (H x : ℝ) : ℝ := H * Real.tanh (x / H)

lemma measurable_sq (H : ℝ) : Measurable (sq H) := by
  unfold sq
  exact (tg_temperate_tanh.1.continuous.measurable.comp (measurable_id.div_const H)).const_mul H

/-- The score before squashing and without the sample's own noise: a polynomial in the readout.
`c` is the number of steps; `w` and `p` are divided by it when scoring. -/
noncomputable def poly (lam c : ℝ) (e : Ep m r) : ℝ :=
  (√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, (e.ofLp (oGq h) * ∏ s, (c⁻¹ * e.ofLp (oAw (h, s)))
    + ∑ s, e.ofLp (oBv (h, s))) + lam * (c⁻¹ * e.ofLp oPp)

/-- Evaluation score: `H tanh(·/H)` applied to the polynomial of the readout plus `τ ξ`. -/
noncomputable def scoreP (H tau lam : ℝ) (z : Zp m r d) (e : Ep m r) : ℝ :=
  sq H (poly lam (stp r) e + tau * z.2.2.1)

lemma temperate_poly (lam c : ℝ) : (poly lam c : Ep m r → ℝ).HasTemperateGrowth := by
  unfold poly
  refine Function.HasTemperateGrowth.fun_add ((Function.HasTemperateGrowth.const _).fun_mul
    (Function.HasTemperateGrowth.sum fun h _ => Function.HasTemperateGrowth.fun_add ?_ ?_))
    ((Function.HasTemperateGrowth.const _).fun_mul ((Function.HasTemperateGrowth.const _).fun_mul (temperate_coord _)))
  · exact (temperate_coord (oGq h)).fun_mul (temperate_prod _ fun s =>
      (Function.HasTemperateGrowth.const _).fun_mul (temperate_coord (oAw (h, s))))
  · exact Function.HasTemperateGrowth.sum fun s _ => temperate_coord (oBv (h, s))

lemma measurable_scoreP (H tau lam : ℝ) : Measurable (Function.uncurry (scoreP H tau lam : Zp m r d → Ep m r → ℝ)) := by
  have h1 : Measurable fun q : Zp m r d × Ep m r => poly lam (stp r) q.2 :=
    (temperate_poly lam (stp r)).1.continuous.measurable.comp measurable_snd
  have h3 : Measurable fun q : Zp m r d × Ep m r => q.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  exact (measurable_sq H).comp (h1.add (h3.const_mul tau))

/-- Training rule: full-batch gradient descent, one initial value for all folds, no momentum, no
decay. -/
noncomputable def specP (H tau lam : ℝ) (m r d K b : ℕ) : GDSpec (Zp m r d) (Tp m r d) (Ep m r) K b where
  read := rdP
  grad _ := gradP
  score := scoreP H tau lam
  init _ := mkT 0 0 (fun _ => 1) 0
  keep _ := 1
  mom _ := 0
  lr t := if t < stp r then 1 else 0
  ext _ := 0
  wt _ _ _ := 1
  meas_read := measurable_rdP
  meas_grad := temperate_gradP.1.continuous.measurable.comp measurable_snd
  meas_score := measurable_scoreP H tau lam

lemma par_succ (H tau lam : ℝ) (x : Pt K b → Zp m r d) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    (specP H tau lam m r d K b).par x k B (t + 1) = (specP H tau lam m r d K b).par x k B t
      - (if t < stp r then (1 : ℝ) else 0) • ((Lr K b)⁻¹ • ∑ a ∈ GDSpec.trainPts k B,
        ContinuousLinearMap.adjoint (rdP (x a)) (gradP (rdP (x a) ((specP H tau lam m r d K b).par x k B t)))) := by
  simp only [GDSpec.par, GDSpec.run, GDSpec.gsum, specP, one_smul, zero_smul, zero_add, sub_zero, Lr]

lemma st_zero (L : ℝ) (S : Finset (Pt K b)) (x : Pt K b → Zp m r d) : st L S x 0 0 = mkT 0 0 (fun _ => 1) 0 := by
  unfold st
  congr 1
  · funext i j; simp
  · funext i j; simp
  · simp

lemma st_step (L : ℝ) (S : Finset (Pt K b)) (x : Pt K b → Zp m r d) (c : ℝ) :
    st L S x c 0 - (1 : ℝ) • (L⁻¹ • ∑ a ∈ S, ContinuousLinearMap.adjoint (rdP (x a)) (gradP (rdP (x a) (st L S x c 0))))
      = st L S x (c + 1) (c ^ (r - 1)) := by
  rw [one_smul, sum_adj, sub_neg_eq_add]
  refine ext_parts (fun i => ?_) (fun i => ?_) (fun h => ?_) ?_
  · funext j; simp only [pw, st, mkT, PiLp.add_apply, Sum.elim_inl]; ring
  · funext j; simp only [pv, st, mkT, PiLp.add_apply, Sum.elim_inl, Sum.elim_inr]; ring
  · simp only [pq, st, mkT, PiLp.add_apply, Sum.elim_inl, Sum.elim_inr]; ring
  · simp only [pp, st, mkT, PiLp.add_apply, Sum.elim_inr]; ring

theorem par_eq (hr : 1 ≤ r) (H tau lam : ℝ) (x : Pt K b → Zp m r d) (k : Fin K) (B : Finset (Pt K b)) {t : ℕ}
    (ht : stp r ≤ t) : (specP H tau lam m r d K b).par x k B t = st (Lr K b) (GDSpec.trainPts k B) x (stp r) 1 := by
  have h0 : (specP H tau lam m r d K b).par x k B 0 = st (Lr K b) (GDSpec.trainPts k B) x 0 0 := by
    rw [st_zero]; rfl
  have h1 : (specP H tau lam m r d K b).par x k B 1 = st (Lr K b) (GDSpec.trainPts k B) x 1 (0 ^ (r - 1)) := by
    rw [par_succ, ite_eq_left (stp_pos r), h0, st_step, zero_add]
  have h2 : (specP H tau lam m r d K b).par x k B (stp r) = st (Lr K b) (GDSpec.trainPts k B) x (stp r) 1 := by
    by_cases hr1 : r = 1
    · have e : stp r = 1 := by simp [stp, hr1]
      have e0 : (0 : ℝ) ^ (r - 1) = 1 := by rw [show r - 1 = 0 by omega, pow_zero]
      rw [e0] at h1
      rw [e, h1]; norm_num
    · have e : stp r = 2 := by simp [stp, hr1]
      have e0 : (0 : ℝ) ^ (r - 1) = 0 := zero_pow (by omega)
      rw [e0] at h1
      rw [e, par_succ, ite_eq_left (by omega), h1, st_step, one_pow]
      norm_num
  induction t, ht using Nat.le_induction with
  | base => exact h2
  | succ n hn ih => rw [par_succ, ite_eq_right (by omega), zero_smul, sub_zero, ih]

end
end PolyPrice.Train
