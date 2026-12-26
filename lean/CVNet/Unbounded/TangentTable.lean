import CVNet.Unbounded.Refit
import CVNet.Reading.OneSign
/-! # The table of tangent readings under truncation -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace MSpec

theorem read_tan_le (S : MSpec Z Θ E K b) (T : ℕ) (hd : ∀ z, Differentiable ℝ ((S.toGD T (swt T) (swt_meas T)).grad z))
    (hg : ∀ t z, Differentiable ℝ (S.grad t z)) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) (ζ : Z) :
    ‖S.read ζ (S.tan x k G j T)‖
      ≤ 2 ^ T * ‖(S.toGD T (swt T) (swt_meas T)).read ζ ((S.toGD T (swt T) (swt_meas T)).tan 1 x k G j T).1‖ := by
  have h2 : (2 : ℝ) ^ T ≠ 0 := by positivity
  have h3 : (Blk.proj ((2 : ℝ) ^ T) (Fin.last T) : Blk (T + 1) E →L[ℝ] E)
      ((S.toGD T (swt T) (swt_meas T)).read ζ ((S.toGD T (swt T) (swt_meas T)).tan 1 x k G j T).1) = S.read ζ (S.tan x k G j T) := by
    rw [S.toGD_tan (swt_meas T) (swt_switch T) hd hg x k G j le_rfl]
    show (2 : ℝ) ^ T • S.read ζ (((2 : ℝ) ^ T)⁻¹ • S.accD x k G j T T) = _
    rw [map_smul, smul_smul, mul_inv_cancel₀ h2, one_smul]; rfl
  rw [← h3]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (Blk.norm_proj_le _ _).trans (le_of_eq (abs_of_pos (by positivity)))

theorem cut_dfold (S : MSpec Z Θ E K b) (T : ℕ) (hs : ∀ z, Differentiable ℝ (S.score z)) {m : ℝ} (hm : 0 < m) (x : Pt K b → Z)
    (a : Fin K → Finset (Fin b)) (i j : Pt K b) :
    m * (S.cut m).dfold T x a i j = deriv cutφ (S.phi T x i.1 ∅ (x i) / m) * S.dfold T x a i j := by
  unfold dfold
  by_cases hij : i.1 = j.1
  · simp only [hij, ite_true, mul_zero]
  · simp only [hij, ite_false]
    rw [cut_pt, cut_tan]
    have h0 : HasFDerivAt (fun e => S.score (x i) e / m) (m⁻¹ • fderiv ℝ (S.score (x i)) (S.read (x i) (S.pt x i.1 ∅ T)))
        (S.read (x i) (S.pt x i.1 ∅ T)) := by
      have h1 := ((hs (x i)) (S.read (x i) (S.pt x i.1 ∅ T))).hasFDerivAt.const_mul m⁻¹
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun e => ?_)
      show S.score (x i) e / m = m⁻¹ * S.score (x i) e
      rw [div_eq_inv_mul]
    have h2 : HasFDerivAt (fun e => cutφ (S.score (x i) e / m))
        (deriv cutφ (S.score (x i) (S.read (x i) (S.pt x i.1 ∅ T)) / m)
          • (m⁻¹ • fderiv ℝ (S.score (x i)) (S.read (x i) (S.pt x i.1 ∅ T)))) (S.read (x i) (S.pt x i.1 ∅ T)) :=
      (((cutφ_contDiff 1).differentiable (by norm_num)) _).hasDerivAt.comp_hasFDerivAt (S.read (x i) (S.pt x i.1 ∅ T)) h0
    have h3 : fderiv ℝ ((S.cut m).score (x i)) (S.read (x i) (S.pt x i.1 ∅ T)) = _ := h2.fderiv
    show m * fderiv ℝ ((S.cut m).score (x i)) (S.read (x i) (S.pt x i.1 ∅ T)) (S.read (x i) (S.tan x i.1 (remSet false a j.1) j T)) = _
    rw [h3]
    show m * (deriv cutφ (S.score (x i) (S.read (x i) (S.pt x i.1 ∅ T)) / m)
      * (m⁻¹ * fderiv ℝ (S.score (x i)) (S.read (x i) (S.pt x i.1 ∅ T)) (S.read (x i) (S.tan x i.1 (remSet false a j.1) j T)))) = _
    unfold phi
    field_simp

end MSpec
end

section
variable {κ : Const}

/-- Upper bound for one entry of the table of readings: bound for the score gradient times bound
for the tangent readout. -/
noncomputable def tabG (C D : ℝ) (c : ℕ) (I : Inst.{u} κ) (a : Fin κ.K → Finset (Fin I.b)) (i j : Pt κ.K I.b) (x : I.Ω) : ℝ :=
  gro C D c I i.1 ∅ x (x i) * (D * (I.X x * ‖I.S.tan 1 x i.1 (remSet false a j.1) j κ.T‖))

theorem tab_majorant (C D : ℝ) (c : ℕ) : ∃ V : (I : Inst.{u} κ) → Reading.FIx I → I.Ω → ℝ, Dom V 0 ∧ (∀ I q x, 0 ≤ V I q x) ∧
    ∀ (I : Inst.{u} κ) (q : Reading.FIx I) (i j : Pt κ.K I.b) (x : I.Ω), i.1 ≠ j.1 → j.2 ∈ q.a j.1 → |tabG C D c I q.a i j x| ≤ V I q x := by
  have d1 : Dom (ι := fun I : Inst.{u} κ => Pt κ.K I.b × TanIx I) (fun I q x => gro C D c I q.1.1 ∅ x (x q.1)) 0 :=
    (gro_dom C D c).reindex (ι' := fun I : Inst.{u} κ => Pt κ.K I.b × TanIx I) fun I q => (q.1.1, ∅, q.1)
  have d2 : Dom (ι := fun I : Inst.{u} κ => Pt κ.K I.b × TanIx I) (fun I q x => ‖I.S.tan q.2.w x q.2.k q.2.G q.2.j κ.T‖) (-1 / 2) :=
    (tan_dom κ.T le_rfl).reindex (ι' := fun I : Inst.{u} κ => Pt κ.K I.b × TanIx I) fun I q => q.2
  have d3 : Dom (ι := fun I : Inst.{u} κ => Pt κ.K I.b × TanIx I) (fun I q x => I.X x * ‖I.S.tan q.2.w x q.2.k q.2.G q.2.j κ.T‖) 0 :=
    (X_dom'.mul d2).cast (by norm_num)
  have d4 : Dom (ι := fun I : Inst.{u} κ => Pt κ.K I.b × TanIx I)
      (fun I q x => gro C D c I q.1.1 ∅ x (x q.1) * (D * (I.X x * ‖I.S.tan q.2.w x q.2.k q.2.G q.2.j κ.T‖))) 0 :=
    (d1.mul (d3.grp_const_mul D)).cast (by norm_num)
  have h : Dom (ι := fun I : Inst.{u} κ => Reading.FIx I × (Pt κ.K I.b × Pt κ.K I.b))
      (fun I q x => if q.2.1.1 ≠ q.2.2.1 ∧ q.2.2 ∈ srcPts q.1.a then tabG C D c I q.1.a q.2.1 q.2.2 x else 0) 0 := by
    refine CondsAux.dom_of_cases d4 ?_
    rintro I ⟨q, i, j⟩
    by_cases hcc : i.1 ≠ j.1 ∧ j ∈ srcPts q.a
    · right
      refine ⟨(i, tbl_tanIx q.src i j hcc.1 hcc.2), fun x => ?_⟩
      simp only [ite_eq_left hcc]
      exact le_rfl
    · left
      intro x
      simp only [ite_eq_right hcc]
  obtain ⟨V, hV, h0, hle⟩ := Dom.exists_max (F := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b) 2 1 (fun I => CondsAux.card_le_two I)
    (X := fun I (q : Reading.FIx I) (p : Pt κ.K I.b × Pt κ.K I.b) x =>
      if p.1.1 ≠ p.2.1 ∧ p.2 ∈ srcPts q.a then tabG C D c I q.a p.1 p.2 x else 0) h
  refine ⟨V, hV, h0, fun I q i j x hij hj => ?_⟩
  have h1 := hle I q (i, j) x
  simp only [ite_eq_left (show i.1 ≠ j.1 ∧ j ∈ srcPts q.a from ⟨hij, tbl_mem_srcPts.2 hj⟩)] at h1
  exact h1

end

namespace MInstP
variable {κ : ConstP} (I : MInstP.{u} κ)

theorem abs_dfold_le (x : I.Ω) (a : Fin κ.K → Finset (Fin I.b)) {i j : Pt κ.K I.b} (hij : i.1 ≠ j.1) :
    |I.S.dfold κ.T x a i j| ≤ tabG κ.C (2 ^ κ.T) κ.c I.J1 a i j x := by
  have hC := κ.one_le_C
  have h1 := I.hyp.score_le (x i) (I.S.read (x i) (I.S.pt x i.1 ∅ κ.T)) 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at h1
  have h2 := (I.S.cut 1).read_pt_le κ.T x i.1 ∅ (x i)
  rw [MSpec.cut_pt] at h2
  have h3 : ‖I.S.read (x i) (I.S.tan x i.1 (remSet false a j.1) j κ.T)‖
      ≤ 2 ^ κ.T * (I.J1.X x * ‖I.J1.S.tan 1 x i.1 (remSet false a j.1) j κ.T‖) := by
    have h := (I.S.cut 1).read_tan_le κ.T
      (fun z => ((MSpec.toGD_hyp κ.cut (I.cut 1 le_rfl).hyp).grad_smooth z).differentiable (by norm_num))
      (fun t z => (I.hyp.grad_smooth t z).differentiable (by norm_num)) x i.1 (remSet false a j.1) j (x i)
    rw [MSpec.cut_tan] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (I.J1.read_le x i (I.J1.S.tan 1 x i.1 (remSet false a j.1) j κ.T).1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (I.J1.S.tan 1 x i.1 (remSet false a j.1) j κ.T)) (I.J1.X_nonneg x))
  have h4 : |I.S.dfold κ.T x a i j| = |fderiv ℝ (I.S.score (x i)) (I.S.read (x i) (I.S.pt x i.1 ∅ κ.T))
      (I.S.read (x i) (I.S.tan x i.1 (remSet false a j.1) j κ.T))| := by unfold MSpec.dfold; rw [ite_eq_right hij]
  rw [h4]
  refine (ContinuousLinearMap.le_opNorm (fderiv ℝ (I.S.score (x i)) (I.S.read (x i) (I.S.pt x i.1 ∅ κ.T))) _).trans ?_
  unfold tabG gro
  refine mul_le_mul (h1.trans ?_) h3 (norm_nonneg _) (by positivity)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by linarith)
  exact add_le_add le_rfl h2

theorem measurable_cut_dfold (m : ℝ) (hm : 1 ≤ m) (a : Fin κ.K → Finset (Fin I.b)) (i j : Pt κ.K I.b) :
    Measurable fun x : I.Ω => (I.S.cut m).dfold κ.T x a i j := by
  have h := Reading.measurable_dfold (I.cut m hm).toInst a i j
  have e : (fun x : I.Ω => (I.S.cut m).dfold κ.T x a i j) = fun x => (I.cut m hm).toInst.S.dfold κ.cut.multi.T x a i j := by
    funext x
    exact (congrFun (congrFun (congrFun (congrFun (I.cut m hm).toInst_dfold x) a) i) j).symm
  rw [e]; exact h

theorem measurable_dfold (a : Fin κ.K → Finset (Fin I.b)) (i j : Pt κ.K I.b) : Measurable fun x : I.Ω => I.S.dfold κ.T x a i j := by
  have hs : ∀ z, Differentiable ℝ (I.S.score z) := fun z => (I.hyp.score_smooth z).differentiable (by norm_num)
  have h1 : ∀ N : ℕ, Measurable fun x : I.Ω => ((N : ℝ) + 1) * (I.S.cut ((N : ℝ) + 1)).dfold κ.T x a i j := fun N =>
    (I.measurable_cut_dfold ((N : ℝ) + 1) (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) a i j).const_mul _
  refine measurable_of_tendsto_metrizable h1 ?_
  rw [tendsto_pi_nhds]
  intro x
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt |I.S.phi κ.T x i.1 ∅ (x i)|
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  have hN' : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [I.S.cut_dfold κ.T hs hp x a i j, deriv_cutφ_eq_one, one_mul]
  rw [abs_div, abs_of_pos hp, div_lt_one hp]
  linarith

end MInstP

end CVNet
