import NetPrice.One
import NetPrice.HS
import NetPrice.Pairs
/-! # One training step: `C ≤ D + O(n^{-1/2+ε})` -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace NetPrice
open CVNet
universe u
variable {κ : Const}

theorem gam_sq (hT : κ.T = 1) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (k : Fin κ.K)
    (q : Pt κ.K I.b), Integrable (fun z => ‖gam I k q z‖ ^ 2) I.P ∧
      ∫ z, ‖gam I k q z‖ ^ 2 ∂I.P ≤ C * I.n ^ (ε - 1) := by
  obtain ⟨C, hC⟩ := gam_dom.{u} (κ := κ) hT 2 ε hε
  refine ⟨C, C.coe_nonneg, fun I k q => ?_⟩
  obtain ⟨Y, hY, hb, hI⟩ := hC I (k, q)
  have hn : 0 ≤ I.n ^ (ε - 1) := Real.rpow_nonneg I.n_pos.le _
  refine one_pt I.P q (measurable_gam I k q).norm hb (mul_nonneg C.coe_nonneg hn) (hI.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  congr 3; push_cast; ring

theorem gam_dir_sq (hT : κ.T = 1) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ (I : Inst.{u} κ) (k : Fin κ.K)
    (q : Pt κ.K I.b) (ϑ : I.Θ), ∫ z, ⟪ϑ, gam I k q z⟫ ^ 2 ∂I.P ≤ C * I.n ^ (ε - 2) * ‖ϑ‖ ^ 2 := by
  obtain ⟨C, hC⟩ := gam_dir_dom.{u} (κ := κ) hT 2 ε hε
  refine ⟨C + 1, by positivity, fun I k q ϑ => ?_⟩
  have hn : 0 < I.n ^ (ε - 2) := Real.rpow_pos_of_pos I.n_pos _
  rcases eq_or_ne ϑ 0 with h0 | h0
  · subst h0; simp
  have hpos : 0 < ‖ϑ‖ := norm_pos_iff.2 h0
  have hw : ‖‖ϑ‖⁻¹ • ϑ‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  obtain ⟨Y, hY, hb, hI⟩ := hC I ((k, q), ⟨‖ϑ‖⁻¹ • ϑ, hw⟩)
  have hm : Measurable fun z => ⟪‖ϑ‖⁻¹ • ϑ, gam I k q z⟫ := measurable_const.inner (measurable_gam I k q)
  have h1 := (one_pt I.P q hm hb (mul_nonneg C.coe_nonneg hn.le) (hI.trans (le_of_eq (by
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    congr 3; push_cast; ring)))).2
  have h2 : ∀ z, ⟪ϑ, gam I k q z⟫ ^ 2 = ‖ϑ‖ ^ 2 * ⟪‖ϑ‖⁻¹ • ϑ, gam I k q z⟫ ^ 2 := by
    intro z; rw [real_inner_smul_left]; field_simp
  simp only [h2]
  rw [integral_const_mul]
  have h3 : (C : ℝ) * I.n ^ (ε - 2) ≤ (C + 1) * I.n ^ (ε - 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hn.le
  calc _ ≤ ‖ϑ‖ ^ 2 * ((C + 1) * I.n ^ (ε - 2)) := mul_le_mul_of_nonneg_left (h1.trans h3) (sq_nonneg _)
    _ = _ := by ring

/-- Bound for the second difference. -/
noncomputable def E2 (I : Inst.{u} κ) (i j q : Pt κ.K I.b) (x : I.Ω) : ℝ :=
  Qp I i x * (rg I i q x * rg I i j x)
/-- Bound for the third-order remainder. -/
noncomputable def E3 (I : Inst.{u} κ) (i j q : Pt κ.K I.b) (x : I.Ω) : ℝ :=
  2 * Qp I i x * (rg I i q x + rg I i j x) * (rg I i q x * rg I i j x)
/-- Bound for the linear functional. -/
noncomputable def E1 (I : Inst.{u} κ) (i j : Pt κ.K I.b) (x : I.Ω) : ℝ := Qp I i x * rg I i j x

theorem E1_nonneg (I : Inst.{u} κ) (i j : Pt κ.K I.b) (x : I.Ω) : 0 ≤ E1 I i j x :=
  mul_nonneg (Qp_nonneg I i x) (rg_nonneg I i j x)
theorem E2_nonneg (I : Inst.{u} κ) (i j q : Pt κ.K I.b) (x : I.Ω) : 0 ≤ E2 I i j q x :=
  mul_nonneg (Qp_nonneg I i x) (mul_nonneg (rg_nonneg I i q x) (rg_nonneg I i j x))
theorem E3_nonneg (I : Inst.{u} κ) (i j q : Pt κ.K I.b) (x : I.Ω) : 0 ≤ E3 I i j q x := by
  have h1 := Qp_nonneg I i x
  have h2 := rg_nonneg I i q x
  have h3 := rg_nonneg I i j x
  unfold E3; positivity

theorem bm_lsd (I : Inst.{u} κ) (i j q : Pt κ.K I.b) : BM (lsd I i j q) := by
  have h : ∀ B, BM fun x : I.Ω => I.ls x i.1 (x i) B := fun B =>
    ⟨CondsAux.meas_ls_pt I i.1 B i, κ.M, fun x => CondsAux.abs_ls_le I x i.1 (x i) B⟩
  exact ((h ∅).sub (h (insert j ∅))).sub ((h (insert q ∅)).sub (h (insert j (insert q ∅))))

theorem lsd_at (hT : κ.T = 1) (I : Inst.{u} κ) {i j q : Pt κ.K I.b} (hqi : q ≠ i) (hqj : q ≠ j) (U : I.Ω) (ζ : I.Z) :
    |lsd I i j q (Function.update U q ζ) - lin I i j q U (I.S.read (U i) (gam I i.1 q ζ))|
        ≤ E3 I i j q (Function.update U q ζ) ∧
      |lin I i j q U (I.S.read (U i) (gam I i.1 q ζ))| ≤ E2 I i j q (Function.update U q ζ) := by
  have h := lsd_approx hT I (i := i) hqj (Function.update U q ζ)
  have e1 : (Function.update U q ζ) i = U i := Function.update_of_ne hqi.symm _ _
  have e2 : (Function.update U q ζ) q = ζ := Function.update_self _ _ _
  have h2 := (lin I i j q (Function.update U q ζ)).le_opNorm
    (I.S.read ((Function.update U q ζ) i) (gam I i.1 q ((Function.update U q ζ) q)))
  have h3 := lin_le I i j q (Function.update U q ζ)
  have r : rg I i q (Function.update U q ζ)
      = ‖I.S.read ((Function.update U q ζ) i) (gam I i.1 q ((Function.update U q ζ) q))‖ := rfl
  have h4 : |lin I i j q (Function.update U q ζ)
      (I.S.read ((Function.update U q ζ) i) (gam I i.1 q ((Function.update U q ζ) q)))|
      ≤ E2 I i j q (Function.update U q ζ) := by
    rw [← Real.norm_eq_abs]
    refine h2.trans ?_
    rw [← r]
    refine (mul_le_mul_of_nonneg_right h3 (rg_nonneg _ _ _ _)).trans (le_of_eq ?_)
    unfold E2; ring
  rw [e1, e2, lin_free I hqi hqj] at h h4
  exact ⟨h, h4⟩

/-- Cross-covariance kernel of the single-point contributions of both sides when `q` is
resampled. -/
noncomputable def KK (I : Inst.{u} κ) (i j q : Pt κ.K I.b) (A S : Finset (Pt κ.K I.b)) (z z' : I.Z) : ℝ :=
  K2 (I.P.prod I.P) I.S.read (fun w : I.Z × I.Z => gam I i.1 q (if q ∈ A then w.2 else w.1))
    (fun w : I.Z × I.Z => gam I j.1 q (if q ∈ S then w.2 else w.1)) z z'

theorem sq_gam (I : Inst.{u} κ) (k : Fin κ.K) (q : Pt κ.K I.b) (c : Prop) [Decidable c]
    (h : Integrable (fun z => ‖gam I k q z‖ ^ 2) I.P) :
    Sq (I.P.prod I.P) fun w : I.Z × I.Z => gam I k q (if c then w.2 else w.1) := by
  have hm := mp_pc I.P c
  refine ⟨((measurable_gam I k q).comp hm.measurable).aestronglyMeasurable, ?_⟩
  exact hm.integrable_comp_of_integrable h

theorem swap_inner_le (hT : κ.T = 1) (I : Inst.{u} κ) {i j q : Pt κ.K I.b} (hqi : q ≠ i) (hqj : q ≠ j)
    (A S : Finset (Pt κ.K I.b)) (hu : Integrable (fun z => ‖gam I i.1 q z‖ ^ 2) I.P)
    (hv : Integrable (fun z => ‖gam I j.1 q z‖ ^ 2) I.P) {Y2 Y2' Y3 Y3' : I.Ω → ℝ≥0∞}
    (h2 : ∀ x, ENNReal.ofReal (E2 I i j q x) ≤ Y2 x) (h2' : ∀ x, ENNReal.ofReal (E2 I j i q x) ≤ Y2' x)
    (h3 : ∀ x, ENNReal.ofReal (E3 I i j q x) ≤ Y3 x) (h3' : ∀ x, ENNReal.ofReal (E3 I j i q x) ≤ Y3' x)
    (U V : I.Ω) :
    ENNReal.ofReal |∫ w : I.Z × I.Z, lsd I i j q (Function.update U q (if q ∈ A then w.2 else w.1))
        * lsd I j i q (Function.update V q (if q ∈ S then w.2 else w.1)) ∂(I.P.prod I.P)|
      ≤ ENNReal.ofReal (E1 I i j U * E1 I j i V * √(KK I i j q A S (U i) (V j)))
        + ∫⁻ w : I.Z × I.Z, (Y3 (Function.update U q (if q ∈ A then w.2 else w.1))
              * Y2' (Function.update V q (if q ∈ S then w.2 else w.1))
            + Y2 (Function.update U q (if q ∈ A then w.2 else w.1))
              * Y3' (Function.update V q (if q ∈ S then w.2 else w.1))) ∂(I.P.prod I.P) := by
  have mA := (mp_pc I.P (q ∈ A)).measurable
  have mS := (mp_pc I.P (q ∈ S)).measurable
  have su := sq_gam I i.1 q (q ∈ A) hu
  have sv := sq_gam I j.1 q (q ∈ S) hv
  set a := lin I i j q U with ha
  set b := lin I j i q V with hb
  set f : I.Z × I.Z → ℝ := fun w => lsd I i j q (Function.update U q (if q ∈ A then w.2 else w.1))
        * lsd I j i q (Function.update V q (if q ∈ S then w.2 else w.1)) with hf
  set g : I.Z × I.Z → ℝ := fun w => a (I.S.read (U i) (gam I i.1 q (if q ∈ A then w.2 else w.1)))
        * b (I.S.read (V j) (gam I j.1 q (if q ∈ S then w.2 else w.1))) with hg
  have jf : Integrable f (I.P.prod I.P) :=
    (((bm_lsd I i j q).comp ((measurable_update U).comp mA)).mul
      ((bm_lsd I j i q).comp ((measurable_update V).comp mS))).integrable
  have jg : Integrable g (I.P.prod I.P) :=
    (su.clm (a.comp (I.S.read (U i)))).mul (sv.clm (b.comp (I.S.read (V j))))
  have e : ∫ w, f w ∂(I.P.prod I.P) = ∫ w, g w ∂(I.P.prod I.P) + ∫ w, (f w - g w) ∂(I.P.prod I.P) := by
    rw [integral_sub jf jg]; ring
  have k1 : |∫ w, g w ∂(I.P.prod I.P)| ≤ E1 I i j U * E1 I j i V * √(KK I i j q A S (U i) (V j)) := by
    refine (cross_le su sv (U i) (V j) a b).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact mul_le_mul (lin_le I i j q U) (lin_le I j i q V) (norm_nonneg _) (E1_nonneg I i j U)
  have k2 : ∀ w, ENNReal.ofReal |f w - g w|
      ≤ Y3 (Function.update U q (if q ∈ A then w.2 else w.1)) * Y2' (Function.update V q (if q ∈ S then w.2 else w.1))
        + Y2 (Function.update U q (if q ∈ A then w.2 else w.1))
          * Y3' (Function.update V q (if q ∈ S then w.2 else w.1)) := by
    intro w
    simp only [hf, hg]
    generalize (if q ∈ A then w.2 else w.1) = ζ
    generalize (if q ∈ S then w.2 else w.1) = ζ'
    obtain ⟨p1, p2⟩ := lsd_at hT I hqi hqj U ζ
    obtain ⟨p3, -⟩ := lsd_at hT I hqj hqi V ζ'
    have p4 : |lsd I j i q (Function.update V q ζ')| ≤ E2 I j i q (Function.update V q ζ') :=
      lsd_le hT I hqi _
    rw [← ha] at p1 p2
    rw [← hb] at p3
    set x' := Function.update U q ζ
    set y' := Function.update V q ζ'
    set a0 := a (I.S.read (U i) (gam I i.1 q ζ))
    set b0 := b (I.S.read (V j) (gam I j.1 q ζ'))
    have key : |lsd I i j q x' * lsd I j i q y' - a0 * b0|
        ≤ E3 I i j q x' * E2 I j i q y' + E2 I i j q x' * E3 I j i q y' := by
      have e0 : lsd I i j q x' * lsd I j i q y' - a0 * b0
          = (lsd I i j q x' - a0) * lsd I j i q y' + a0 * (lsd I j i q y' - b0) := by ring
      rw [e0]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul p1 p4 (abs_nonneg _) (E3_nonneg _ _ _ _ _))
        (mul_le_mul p2 p3 (abs_nonneg _) (E2_nonneg _ _ _ _ _))
    refine (ENNReal.ofReal_le_ofReal key).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg (E3_nonneg _ _ _ _ _) (E2_nonneg _ _ _ _ _))
      (mul_nonneg (E2_nonneg _ _ _ _ _) (E3_nonneg _ _ _ _ _)), ENNReal.ofReal_mul (E3_nonneg _ _ _ _ _),
      ENNReal.ofReal_mul (E2_nonneg _ _ _ _ _)]
    exact add_le_add (mul_le_mul' (h3 _) (h2' _)) (mul_le_mul' (h2 _) (h3' _))
  rw [e]
  calc ENNReal.ofReal |∫ w, g w ∂(I.P.prod I.P) + ∫ w, (f w - g w) ∂(I.P.prod I.P)|
      ≤ ENNReal.ofReal (|∫ w, g w ∂(I.P.prod I.P)| + |∫ w, (f w - g w) ∂(I.P.prod I.P)|) :=
        ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = ENNReal.ofReal |∫ w, g w ∂(I.P.prod I.P)| + ENNReal.ofReal |∫ w, (f w - g w) ∂(I.P.prod I.P)| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add (ENNReal.ofReal_le_ofReal k1) ((ofReal_abs_int_le _).trans (lintegral_mono k2))

theorem measurable_KK (I : Inst.{u} κ) (i j q : Pt κ.K I.b) (A S : Finset (Pt κ.K I.b)) :
    Measurable fun r : I.Z × I.Z => KK I i j q A S r.1 r.2 :=
  measurable_K2 I.measurable_read ((measurable_gam I i.1 q).comp (mp_pc I.P (q ∈ A)).measurable)
    ((measurable_gam I j.1 q).comp (mp_pc I.P (q ∈ S)).measurable)

theorem KK_nonneg (I : Inst.{u} κ) (i j q : Pt κ.K I.b) (A S : Finset (Pt κ.K I.b)) (z z' : I.Z) :
    0 ≤ KK I i j q A S z z' := K2_nonneg _ _ _ _ _ _

theorem br_lsd_step (hT : κ.T = 1) (I : Inst.{u} κ) {i j q : Pt κ.K I.b} (hqi : q ≠ i) (hqj : q ≠ j)
    (A S : Finset (Pt κ.K I.b)) (hu : Integrable (fun z => ‖gam I i.1 q z‖ ^ 2) I.P)
    (hv : Integrable (fun z => ‖gam I j.1 q z‖ ^ 2) I.P) {Y1 Y1' Y2 Y2' Y3 Y3' : I.Ω → ℝ≥0∞}
    (h1 : ∀ x, ENNReal.ofReal (E1 I i j x) ≤ Y1 x) (h1' : ∀ x, ENNReal.ofReal (E1 I j i x) ≤ Y1' x)
    (h2 : ∀ x, ENNReal.ofReal (E2 I i j q x) ≤ Y2 x) (h2' : ∀ x, ENNReal.ofReal (E2 I j i q x) ≤ Y2' x)
    (h3 : ∀ x, ENNReal.ofReal (E3 I i j q x) ≤ Y3 x) (h3' : ∀ x, ENNReal.ofReal (E3 I j i q x) ≤ Y3' x) :
    ENNReal.ofReal |br I.P A S (lsd I i j q) (lsd I j i q)|
      ≤ ∫⁻ p : I.Ω × I.Ω, ((Y1 (mix A p.1 p.2) * Y1' (mix S p.1 p.2))
            * ENNReal.ofReal (KK I i j q A S (mix A p.1 p.2 i) (mix S p.1 p.2 j)) ^ (1 / 2 : ℝ)
          + ∫⁻ w : I.Z × I.Z, (Y3 (Function.update (mix A p.1 p.2) q (if q ∈ A then w.2 else w.1))
              * Y2' (Function.update (mix S p.1 p.2) q (if q ∈ S then w.2 else w.1))
            + Y2 (Function.update (mix A p.1 p.2) q (if q ∈ A then w.2 else w.1))
              * Y3' (Function.update (mix S p.1 p.2) q (if q ∈ S then w.2 else w.1))) ∂(I.P.prod I.P))
          ∂(I.law.prod I.law) := by
  unfold br
  rw [int_up I.P q (br_bm (bm_lsd I i j q) (bm_lsd I j i q))]
  refine (ofReal_abs_int_le _).trans (lintegral_mono fun p => ?_)
  simp only [mix_update]
  refine (swap_inner_le hT I hqi hqj A S hu hv h2 h2' h3 h3' (mix A p.1 p.2) (mix S p.1 p.2)).trans ?_
  refine add_le_add ?_ le_rfl
  rw [ENNReal.ofReal_mul (mul_nonneg (E1_nonneg _ _ _ _) (E1_nonneg _ _ _ _)),
    ENNReal.ofReal_mul (E1_nonneg _ _ _ _), ofReal_sqrt (KK_nonneg I i j q A S _ _)]
  exact mul_le_mul' (mul_le_mul' (h1 _) (h1' _)) le_rfl

theorem br_lsd_le (hT : κ.T = 1) (I : Inst.{u} κ) {i j q : Pt κ.K I.b} (hij : i ≠ j) (hqi : q ≠ i) (hqj : q ≠ j)
    (A S : Finset (Pt κ.K I.b)) (hu : Integrable (fun z => ‖gam I i.1 q z‖ ^ 2) I.P)
    (hv : Integrable (fun z => ‖gam I j.1 q z‖ ^ 2) I.P) {Y1 Y1' Y2 Y2' Y3 Y3' : I.Ω → ℝ≥0∞}
    (m1 : Measurable Y1) (m1' : Measurable Y1') (m2 : Measurable Y2) (m2' : Measurable Y2')
    (m3 : Measurable Y3) (m3' : Measurable Y3')
    (h1 : ∀ x, ENNReal.ofReal (E1 I i j x) ≤ Y1 x) (h1' : ∀ x, ENNReal.ofReal (E1 I j i x) ≤ Y1' x)
    (h2 : ∀ x, ENNReal.ofReal (E2 I i j q x) ≤ Y2 x) (h2' : ∀ x, ENNReal.ofReal (E2 I j i q x) ≤ Y2' x)
    (h3 : ∀ x, ENNReal.ofReal (E3 I i j q x) ≤ Y3 x) (h3' : ∀ x, ENNReal.ofReal (E3 I j i q x) ≤ Y3' x)
    {B1 B1' B2 B2' B3 B3' BK : ℝ≥0∞}
    (i1 : ∫⁻ x, Y1 x ^ 4 ∂I.law ≤ B1) (i1' : ∫⁻ x, Y1' x ^ 4 ∂I.law ≤ B1')
    (i2 : ∫⁻ x, Y2 x ^ 2 ∂I.law ≤ B2) (i2' : ∫⁻ x, Y2' x ^ 2 ∂I.law ≤ B2')
    (i3 : ∫⁻ x, Y3 x ^ 2 ∂I.law ≤ B3) (i3' : ∫⁻ x, Y3' x ^ 2 ∂I.law ≤ B3')
    (iK : ∫⁻ z', ∫⁻ z, ENNReal.ofReal (KK I i j q A S z z') ∂I.P ∂I.P ≤ BK) :
    ENNReal.ofReal |br I.P A S (lsd I i j q) (lsd I j i q)|
      ≤ ((B1 * B1') ^ (1 / 2 : ℝ) * BK) ^ (1 / 2 : ℝ) + ((B3 * B2') ^ (1 / 2 : ℝ) + (B2 * B3') ^ (1 / 2 : ℝ)) := by
  have mK : Measurable fun r : I.Z × I.Z => ENNReal.ofReal (KK I i j q A S r.1 r.2) :=
    (measurable_KK I i j q A S).ennreal_ofReal
  have st := br_lsd_step hT I hqi hqj A S hu hv h1 h1' h2 h2' h3 h3'
  have ou := outer_all I.P hij q A S m1 m1' m2 m2' m3 m3'
    (fun r : I.Z × I.Z => ENNReal.ofReal (KK I i j q A S r.1 r.2)) mK i1 i1' i2 i2' i3 i3' iK
  exact st.trans ou

theorem KK_mean (I : Inst.{u} κ) (i j q : Pt κ.K I.b) (A S : Finset (Pt κ.K I.b)) {cn cd : ℝ} (hcd : 0 < cd)
    (hu : Integrable (fun z => ‖gam I i.1 q z‖ ^ 2) I.P) (hv : Integrable (fun z => ‖gam I j.1 q z‖ ^ 2) I.P)
    (hn : ∫ z, ‖gam I i.1 q z‖ ^ 2 ∂I.P ≤ cn)
    (hd : ∀ ϑ : I.Θ, ∫ z, ⟪ϑ, gam I j.1 q z⟫ ^ 2 ∂I.P ≤ cd * ‖ϑ‖ ^ 2) :
    ∫⁻ z', ∫⁻ z, ENNReal.ofReal (KK I i j q A S z z') ∂I.P ∂I.P ≤ ENNReal.ofReal (κ.Cp 2 ^ 2 * (cn * cd)) := by
  have hc : 0 ≤ κ.Cp 2 := by linarith [κ.one_le_Cp 2]
  refine K2_mean (ν := I.P.prod I.P) I.P (sq_gam I i.1 q (q ∈ A) hu) (sq_gam I j.1 q (q ∈ S) hv) hc hcd
    (I.hyp.dir_int 2) (I.hyp.dir_mom 2) ?_ ?_
  · rw [int_marg (q ∈ A) fun z => ‖gam I i.1 q z‖ ^ 2]; exact hn
  · intro ϑ
    rw [int_marg (q ∈ S) fun z => ⟪ϑ, gam I j.1 q z⟫ ^ 2]; exact hd ϑ

theorem pair_core (hT : κ.T = 1) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (i j q : Pt κ.K I.b),
    i ≠ j → q ≠ i → q ≠ j → ∀ A S : Finset (Pt κ.K I.b),
      |br I.P A S (lsd I i j q) (lsd I j i q)| ≤ C * I.n ^ (-(5 / 2) + ε) := by
  have he : 0 < ε / 2 := by linarith
  obtain ⟨C1, h1⟩ := d1_dom.{u} (κ := κ) hT 4 (ε / 2) he
  obtain ⟨C2, h2⟩ := d2_dom.{u} (κ := κ) hT 2 (ε / 2) he
  obtain ⟨C3, h3⟩ := d3_dom.{u} (κ := κ) hT 2 (ε / 2) he
  obtain ⟨Cn, hCn, hn⟩ := gam_sq.{u} (κ := κ) hT he
  obtain ⟨Cd, hCd, hd⟩ := gam_dir_sq.{u} (κ := κ) hT he
  set Ck : ℝ≥0 := (κ.Cp 2 ^ 2 * (Cn * Cd)).toNNReal with hCk
  set D : ℝ≥0 := ((C1 * C1) ^ (1 / 2 : ℝ) * Ck) ^ (1 / 2 : ℝ) + ((C3 * C2) ^ (1 / 2 : ℝ) + (C2 * C3) ^ (1 / 2 : ℝ))
    with hD
  refine ⟨D, D.coe_nonneg, fun I i j q hij hqi hqj A S => ?_⟩
  have hnp := I.n_pos
  obtain ⟨Y1, m1, b1, i1⟩ := h1 I (i, j)
  obtain ⟨Y1', m1', b1', i1'⟩ := h1 I (j, i)
  obtain ⟨Y2, m2, b2, i2⟩ := h2 I (i, j, q)
  obtain ⟨Y2', m2', b2', i2'⟩ := h2 I (j, i, q)
  obtain ⟨Y3, m3, b3, i3⟩ := h3 I (i, j, q)
  obtain ⟨Y3', m3', b3', i3'⟩ := h3 I (j, i, q)
  obtain ⟨u1, u2⟩ := hn I i.1 q
  obtain ⟨v1, -⟩ := hn I j.1 q
  have hKn : 0 ≤ κ.Cp 2 ^ 2 * (Cn * Cd) := by positivity
  have iK := KK_mean I i j q A S (mul_pos hCd (Real.rpow_pos_of_pos hnp (ε / 2 - 2))) u1 v1 u2 (hd I j.1 q)
  have iK' : ENNReal.ofReal (κ.Cp 2 ^ 2 * ((Cn * I.n ^ (ε / 2 - 1)) * (Cd * I.n ^ (ε / 2 - 2))))
      = (Ck : ℝ≥0∞) * ENNReal.ofReal (I.n ^ (ε - 3)) := by
    have e0 : κ.Cp 2 ^ 2 * ((Cn * I.n ^ (ε / 2 - 1)) * (Cd * I.n ^ (ε / 2 - 2)))
        = κ.Cp 2 ^ 2 * (Cn * Cd) * I.n ^ (ε - 3) := by
      rw [show ε - 3 = (ε / 2 - 1) + (ε / 2 - 2) by ring, Real.rpow_add hnp]; ring
    rw [e0, ENNReal.ofReal_mul hKn]; rfl
  rw [iK'] at iK
  have main := br_lsd_le hT I hij hqi hqj A S u1 v1 m1 m1' m2 m2' m3 m3'
    (fun x => (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (b1 x))
    (fun x => (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (b1' x))
    (fun x => (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (b2 x))
    (fun x => (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (b2' x))
    (fun x => (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (b3 x))
    (fun x => (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (b3' x)) i1 i1' i2 i2' i3 i3' iK
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [I.bd_mul, I.bd_rpow _ _ half, I.bd_mul, I.bd_rpow _ _ half, I.bd_mul, I.bd_rpow _ _ half, I.bd_mul,
    I.bd_rpow _ _ half] at main
  have fin : ENNReal.ofReal |br I.P A S (lsd I i j q) (lsd I j i q)|
      ≤ (D : ℝ≥0∞) * ENNReal.ofReal (I.n ^ (-(5 / 2) + ε)) := by
    refine main.trans ?_
    have eD : (D : ℝ≥0∞) * ENNReal.ofReal (I.n ^ (-(5 / 2) + ε))
        = ((((C1 * C1) ^ (1 / 2 : ℝ) * Ck) ^ (1 / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (I.n ^ (-(5 / 2) + ε))
          + ((((C3 * C2) ^ (1 / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (I.n ^ (-(5 / 2) + ε))
            + (((C2 * C3) ^ (1 / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (I.n ^ (-(5 / 2) + ε))) := by
      rw [hD, ENNReal.coe_add, ENNReal.coe_add]; ring
    rw [eD]
    refine add_le_add (I.bd_mono _ ?_) (add_le_add (I.bd_mono _ ?_) (I.bd_mono _ ?_))
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
  have hr : 0 ≤ I.n ^ (-(5 / 2) + ε) := Real.rpow_nonneg hnp.le _
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul D.coe_nonneg] at fin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg D.coe_nonneg hr)).1 fin

theorem ddJ_lsd (I : Inst.{u} κ) (i j q : Pt κ.K I.b) (x : I.Ω) :
    I.cv.ddJ I.P x i q j ∅ = lsd I i j q x - avg I.P i (lsd I i j q) x := by
  rw [CondsAux.ddJ_eq_del, CondsAux.del_del_J, CondsAux.del_del_risk]
  have h : ∀ (ζ : I.Z) (B : Finset (Pt κ.K I.b)),
      I.ls (Function.update x i ζ) i.1 ((Function.update x i ζ) i) B = I.ls x i.1 ζ B := by
    intro ζ B
    rw [Function.update_self, CondsAux.ls_update I x i.1 ζ B i (Or.inl rfl) ζ]
  have h2 : ∀ ζ : I.Z, lsd I i j q (Function.update x i ζ) = del q (del j (I.ls x i.1 ζ)) ∅ := by
    intro ζ
    unfold lsd
    simp only [del, h]
  unfold avg
  simp only [h2]
  rfl

theorem pairT_eq (I : Inst.{u} κ) {i j q : Pt κ.K I.b} (hij : i ≠ j) {S : Finset (Pt κ.K I.b)} (hi : i ∉ S) :
    pairT I.cv I.P i j q S
      = (br I.P ∅ S (lsd I i j q) (lsd I j i q) - br I.P (insert i ∅) S (lsd I i j q) (lsd I j i q))
        - (br I.P ∅ (insert j S) (lsd I i j q) (lsd I j i q)
          - br I.P (insert i ∅) (insert j S) (lsd I i j q) (lsd I j i q)) := by
  have bF := bm_lsd I i j q
  have bG := bm_lsd I j i q
  have bF' : BM (avg I.P i (lsd I i j q)) := bm_avg bF
  have bG' : BM (avg I.P j (lsd I j i q)) := bm_avg bG
  have e1 : (fun x => I.cv.ddJ I.P x i q j ∅) = fun x => lsd I i j q x - avg I.P i (lsd I i j q) x :=
    funext fun x => ddJ_lsd I i j q x
  have e2 : (fun x => I.cv.ddJ I.P x j q i ∅) = fun x => lsd I j i q x - avg I.P j (lsd I j i q) x :=
    funext fun x => ddJ_lsd I j i q x
  unfold pairT
  rw [e1, e2, br_sub_right (bF.sub bF') bG bG', br_sub_left bF bF' bG, br_sub_left bF bF' bG',
    br_ghost_left bF bG hi, br_ghost_right bF bG (Finset.notMem_empty j), br_ghost_left bF bG' hi,
    br_ghost_right bF bG (by simp [hij.symm])]

theorem one_step_cn (hT : κ.T = 1) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Inst.{u} κ,
    I.cv.Cn I.P ≤ I.cv.Dn I.P + C * I.n ^ (-(1 / 2) + ε) := by
  obtain ⟨C, hC, h⟩ := pair_core.{u} (κ := κ) hT hε
  refine ⟨8 * C, by positivity, fun I => ?_⟩
  have hnp := I.n_pos
  have hr : 0 ≤ I.n ^ (-(5 / 2) + ε) := Real.rpow_nonneg hnp.le _
  have h1 := Cn_le_of_pair I.cv I.P (cond_bdd κ I) κ.two_le_K (Nat.le_of_succ_le I.two_le_b)
    (τ := 4 * (C * I.n ^ (-(5 / 2) + ε))) (by positivity) fun i j q hij hqi hqj S hi hj => by
      have hne : i ≠ j := fun e => hij (congrArg Prod.fst e)
      rw [pairT_eq I hne hi]
      have a1 := abs_le.1 (h I i j q hne hqi hqj ∅ S)
      have a2 := abs_le.1 (h I i j q hne hqi hqj (insert i ∅) S)
      have a3 := abs_le.1 (h I i j q hne hqi hqj ∅ (insert j S))
      have a4 := abs_le.1 (h I i j q hne hqi hqj (insert i ∅) (insert j S))
      exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2, a4.1], by linarith [a1.2, a2.1, a3.1, a4.2]⟩
  refine h1.trans (le_of_eq ?_)
  have e : I.n ^ (-(1 / 2) + ε) = I.n ^ 2 * I.n ^ (-(5 / 2) + ε) := by
    rw [← Real.rpow_two, ← Real.rpow_add hnp]; congr 1; ring
  rw [e]
  change I.cv.Dn I.P + 2 * I.n ^ 2 * (4 * (C * I.n ^ (-(5 / 2) + ε))) = _
  ring

end NetPrice
