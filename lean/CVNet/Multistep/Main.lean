import CVNet.Multistep.Hyp
/-! # Main theorem for linear multistep methods -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

/-- Enlarged structural constants: `K, T, c, A, M` unchanged, `C₀ ↦ (T+1) C₀ + 1`, `C ↦ multiC`,
`Cp q ↦ (T+2)^{q+1} Cp q`. -/
noncomputable def Const.multi (κ : Const) : Const :=
  have hs := one_le_swC κ.T
  have hA := κ.one_le_A
  have hC := κ.one_le_C
  have hT : (0 : ℝ) ≤ κ.T := Nat.cast_nonneg _
  { K := κ.K
    T := κ.T
    c := κ.c
    A := κ.A
    C₀ := (κ.T + 1) * κ.C₀ + 1
    C := multiC κ.T κ.c κ.A κ.C
    M := κ.M
    Cp := fun q => ((κ.T : ℝ) + 2) ^ (q + 1) * κ.Cp q
    two_le_K := κ.two_le_K
    one_le_A := κ.one_le_A
    one_le_C₀ := by have h := κ.one_le_C₀; nlinarith
    one_le_C := by
      have h1 : (0 : ℝ) ≤ κ.T * ((κ.T + 1) * κ.A * (8 * swC κ.T)) := by positivity
      have h2 : (1 : ℝ) ≤ 2 ^ κ.T := one_le_pow₀ (by norm_num)
      refine one_le_mul_of_one_le_of_one_le (by linarith) ?_
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) (one_le_pow₀ h2)) hC
    one_le_M := κ.one_le_M
    one_le_Cp := fun q => one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (κ.one_le_Cp q) }

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace MSpec

/-- The `K`-fold procedure of a linear multistep method. -/
noncomputable def toCV (S : MSpec Z Θ E K b) (T : ℕ) : CVArray Z K b where
  φ := S.phi T
  reads := by
    have h : ((S.toGD T (swt T) (swt_meas T)).toCV T).φ = S.phi T := by
      funext x k B ζ; exact S.toGD_phi (swt_meas T) (swt_switch T) x k B ζ
    rw [← h]
    exact ((S.toGD T (swt T) (swt_meas T)).toCV T).reads
  meas := by
    have h : ((S.toGD T (swt T) (swt_meas T)).toCV T).φ = S.phi T := by
      funext x k B ζ; exact S.toGD_phi (swt_meas T) (swt_switch T) x k B ζ
    rw [← h]
    exact ((S.toGD T (swt T) (swt_meas T)).toCV T).meas

theorem toGD_toCV (S : MSpec Z Θ E K b) (T : ℕ) : (S.toGD T (swt T) (swt_meas T)).toCV T = S.toCV T :=
  CVArray.ext_phi fun x k B ζ => S.toGD_phi (swt_meas T) (swt_switch T) x k B ζ

theorem toGD_hyp (κ : Const) {S : MSpec Z Θ E K b} {P : Measure Z} [IsProbabilityMeasure P]
    (h : MHyp S P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp) :
    GDHyp (S.toGD κ.T (swt κ.T) (swt_meas κ.T)) P κ.multi.T κ.multi.A κ.multi.C₀ κ.multi.C κ.multi.M κ.multi.c κ.multi.Cp := by
  have hA := κ.one_le_A
  have hA0 : 0 ≤ κ.A := by linarith
  have hC0 : 0 ≤ κ.C := by linarith [κ.one_le_C]
  have hT : (0 : ℝ) ≤ κ.T := Nat.cast_nonneg _
  have hN1 : (1 : ℝ) ≤ (κ.T : ℝ) + 2 := by linarith
  have hdom : ∀ (q : ℕ) (a : Blk (κ.T + 1) Θ), Integrable
      (fun z => ((κ.T : ℝ) + 2) ^ q * ((∑ j, ‖S.read z (a.fst j)‖ ^ q) + |a.snd| ^ q)) P := fun q a =>
    ((integrable_finsetSum _ fun j _ => h.dir_int q (a.fst j)).add (integrable_const _)).const_mul _
  have hdint : ∀ (q : ℕ) (a : Blk (κ.T + 1) Θ),
      Integrable (fun z => ‖(S.toGD κ.T (swt κ.T) (swt_meas κ.T)).read z a‖ ^ q) P := fun q a => by
    refine (hdom q a).mono' (((S.toGD κ.T (swt κ.T) (swt_meas κ.T)).meas_read a).norm.pow_const q).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact toGD_read_pow_le S κ.T q z a
  have hmX : Measurable fun x : Pt K b → Z => stackNorm (S.toGD κ.T (swt κ.T) (swt_meas κ.T)).read x :=
    measurable_stackNorm_of _ fun a => ((S.toGD κ.T (swt κ.T) (swt_meas κ.T)).meas_read a).norm
  have hopt : ∀ (q : ℕ) (x : Pt K b → Z), stackNorm (S.toGD κ.T (swt κ.T) (swt_meas κ.T)).read x ^ q
      ≤ 2 ^ q * (stackNorm S.read x ^ q + √((K : ℝ) * b) ^ q) := fun q x =>
    (pow_le_pow_left₀ (stackNorm_nonneg _ _) (toGD_stackNorm_le S κ.T x) q).trans
      (add_pow_le_two _ _ (stackNorm_nonneg _ _) (Real.sqrt_nonneg _) q)
  have hodom : ∀ q : ℕ, Integrable (fun x : Pt K b → Z => 2 ^ q * (stackNorm S.read x ^ q + √((K : ℝ) * b) ^ q))
      (sampleLaw K b P) := fun q => ((h.op_int q).add (integrable_const _)).const_mul _
  have hoint : ∀ q : ℕ, Integrable (fun x : Pt K b → Z => stackNorm (S.toGD κ.T (swt κ.T) (swt_meas κ.T)).read x ^ q)
      (sampleLaw K b P) := fun q => by
    refine (hodom q).mono' (hmX.pow_const q).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (stackNorm_nonneg _ _) q)]
    exact hopt q x
  have hsm : ∀ z, ContDiff ℝ 3 ((S.toGD κ.T (swt κ.T) (swt_meas κ.T)).grad z) := by
    intro z
    have h1 : ∀ r : Fin κ.T, ContDiff ℝ 3 (fun e : Blk (κ.T + 1) E => (Blk.spread (S.cf κ.T r) : E →L[ℝ] Blk (κ.T + 1) E)
        (swt κ.T r (Blk.clk (κ.T + 1) E e) • S.grad r z (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc e))) := fun r =>
      (Blk.spread (S.cf κ.T r) : E →L[ℝ] Blk (κ.T + 1) E).contDiff.comp
        (((swt_smooth κ.T r).comp (Blk.clk (κ.T + 1) E).contDiff).smul
          ((h.grad_smooth r z).comp (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc : Blk (κ.T + 1) E →L[ℝ] E).contDiff))
    have h2 : ContDiff ℝ 3 (fun e : Blk (κ.T + 1) E => ∑ r : Fin κ.T, (Blk.spread (S.cf κ.T r) : E →L[ℝ] Blk (κ.T + 1) E)
        (swt κ.T r (Blk.clk (κ.T + 1) E e) • S.grad r z (Blk.proj ((2 : ℝ) ^ (r : ℕ)) r.castSucc e))) :=
      ContDiff.sum (s := univ) fun r _ => h1 r
    exact h2
  exact
    { init_le := fun k => by
        have h1 : ‖(S.toGD κ.T (swt κ.T) (swt_meas κ.T)).init k‖ ≤ (∑ j : Fin (κ.T + 1), ‖S.base k j‖) + |(1 : ℝ)| :=
          Blk.norm_le_sum _
        refine h1.trans ?_
        rw [abs_one]
        have h2 : ∑ j : Fin (κ.T + 1), ‖S.base k j‖ ≤ ∑ _j : Fin (κ.T + 1), κ.C₀ :=
          sum_le_sum fun j _ => h.base_le k j (Nat.lt_succ_iff.mp j.isLt)
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
        push_cast at h2
        exact add_le_add h2 le_rfl
      keep_le := fun t _ => by
        show |(1 / 2 : ℝ)| ≤ κ.A
        rw [abs_of_pos (by norm_num)]; linarith
      mom_le := fun t _ => by show |(0 : ℝ)| ≤ κ.A; simpa using hA0
      lr_le := fun t _ => by show |(1 : ℝ)| ≤ κ.A; simpa using hA
      ext_le := fun t _ => by show |(0 : ℝ)| ≤ κ.A; simpa using hA0
      wt_le := h.wt_le
      grad_smooth := hsm
      grad_le := fun z e i hi => toGD_grad_le hA0 hC0 h z e hi
      score_smooth := fun z => (h.score_smooth z).comp
        (Blk.proj ((2 : ℝ) ^ κ.T) (Fin.last κ.T) : Blk (κ.T + 1) E →L[ℝ] E).contDiff
      score_le := fun z e i hi => toGD_score_le hA0 hC0 h z e hi
      score_bdd := fun z e => h.score_bdd z _
      dir_int := hdint
      dir_mom := fun q a => by
        have hCp : 0 ≤ κ.Cp q := zero_le_one.trans (κ.one_le_Cp q)
        refine (integral_mono (hdint q a) (hdom q a) fun z => toGD_read_pow_le S κ.T q z a).trans ?_
        rw [integral_const_mul, integral_add (integrable_finsetSum _ fun j _ => h.dir_int q (a.fst j)) (integrable_const _),
          integral_finsetSum _ fun j _ => h.dir_int q (a.fst j), integral_const, probReal_univ, one_smul]
        have h1 : ∑ j, ∫ z, ‖S.read z (a.fst j)‖ ^ q ∂P ≤ ∑ _j : Fin (κ.T + 1), κ.Cp q * ‖a‖ ^ q :=
          sum_le_sum fun j _ => (h.dir_mom q (a.fst j)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (Blk.norm_fst_le a j) q) hCp)
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        push_cast at h1
        have h2 : |a.snd| ^ q ≤ κ.Cp q * ‖a‖ ^ q :=
          (pow_le_pow_left₀ (abs_nonneg _) (Blk.abs_snd_le a) q).trans
            (le_mul_of_one_le_left (by positivity) (κ.one_le_Cp q))
        calc ((κ.T : ℝ) + 2) ^ q * ((∑ j, ∫ z, ‖S.read z (a.fst j)‖ ^ q ∂P) + |a.snd| ^ q)
            ≤ ((κ.T : ℝ) + 2) ^ q * (((κ.T : ℝ) + 1) * (κ.Cp q * ‖a‖ ^ q) + κ.Cp q * ‖a‖ ^ q) :=
              mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
          _ = ((κ.T : ℝ) + 2) ^ (q + 1) * κ.Cp q * ‖a‖ ^ q := by ring
      op_int := hoint
      op_mom := fun q => by
        have hCp : 1 ≤ κ.Cp q := κ.one_le_Cp q
        refine (integral_mono (hoint q) (hodom q) (hopt q)).trans ?_
        rw [integral_const_mul, integral_add (h.op_int q) (integrable_const _), integral_const, probReal_univ, one_smul]
        have h1 := h.op_mom q
        set R : ℝ := √((K : ℝ) * b) ^ q with hR
        have hR0 : 0 ≤ R := by positivity
        have h2 : (∫ x, stackNorm S.read x ^ q ∂sampleLaw K b P) + R ≤ 2 * (κ.Cp q * R) := by nlinarith
        have h3 : (2 : ℝ) ^ q ≤ ((κ.T : ℝ) + 2) ^ q := pow_le_pow_left₀ (by norm_num) (by linarith) q
        calc (2 : ℝ) ^ q * ((∫ x, stackNorm S.read x ^ q ∂sampleLaw K b P) + R)
            ≤ ((κ.T : ℝ) + 2) ^ q * (((κ.T : ℝ) + 2) * (κ.Cp q * R)) := by
              refine mul_le_mul h3 (h2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) ?_ (by positivity)
              exact add_nonneg (integral_nonneg fun x => pow_nonneg (stackNorm_nonneg _ _) q) hR0
          _ = ((κ.T : ℝ) + 2) ^ (q + 1) * κ.Cp q * R := by ring }

end MSpec
end

/-- A problem instance for linear multistep methods; all instances share the constants `κ`. -/
structure MInst (κ : Const) : Type (u + 1) where
  b : ℕ
  two_le_b : 2 ≤ b
  Z : Type u
  Θ : Type u
  E : Type u
  [mZ : MeasurableSpace Z]
  [nΘ : NormedAddCommGroup Θ]
  [iΘ : InnerProductSpace ℝ Θ]
  [fΘ : FiniteDimensional ℝ Θ]
  [mΘ : MeasurableSpace Θ]
  [bΘ : BorelSpace Θ]
  [nE : NormedAddCommGroup E]
  [iE : InnerProductSpace ℝ E]
  [fE : FiniteDimensional ℝ E]
  [mE : MeasurableSpace E]
  [bE : BorelSpace E]
  P : Measure Z
  [hP : IsProbabilityMeasure P]
  S : MSpec Z Θ E κ.K b
  hyp : MHyp S P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp

attribute [instance] MInst.mZ MInst.nΘ MInst.iΘ MInst.fΘ MInst.mΘ MInst.bΘ MInst.nE MInst.iE MInst.fE MInst.mE
  MInst.bE MInst.hP

namespace MInst
variable {κ : Const} (I : MInst.{u} κ)

/-- Law of the sample. -/
noncomputable abbrev law : Measure (Pt κ.K I.b → I.Z) := sampleLaw κ.K I.b I.P
/-- `n = K b`. -/
noncomputable def n : ℝ := (κ.K : ℝ) * I.b
/-- The `K`-fold procedure. -/
noncomputable def cv : CVArray I.Z κ.K I.b := I.S.toCV κ.T

/-- Embeds the instance into the training format of the main theorem. -/
noncomputable def toInst : Inst.{u} κ.multi where
  b := I.b
  two_le_b := I.two_le_b
  Z := I.Z
  Θ := Blk (κ.T + 1) I.Θ
  E := Blk (κ.T + 1) I.E
  P := I.P
  S := I.S.toGD κ.T (swt κ.T) (swt_meas κ.T)
  hyp := MSpec.toGD_hyp κ I.hyp

theorem toInst_cv : I.toInst.cv = I.cv := I.S.toGD_toCV κ.T
end MInst

theorem linear_multistep_network (κ : Const) :
    (∀ I : MInst.{u} κ, I.cv.s2 I.P = I.cv.Dn I.P + I.cv.Cn I.P ∧ I.cv.s2 I.P ≤ κ.K * I.cv.Dn I.P) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ I : MInst.{u} κ,
      ∫ x, |I.cv.Vhat x - I.cv.s2 I.P| ∂I.law ≤ C * I.n ^ (-(1 / 2 : ℝ) + ε)) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ I : MInst.{u} κ,
      N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
        |I.law.real {x | I.cv.Rbar I.P x ∈ I.cv.ci z x} - (1 - α)| ≤ η) := by
  obtain ⟨h1, h2, h3⟩ := multistep_network.{u} κ.multi
  refine ⟨fun I => ?_, fun ε hε => ?_, fun σ hσ z α hz η hη => ?_⟩
  · have h := h1 I.toInst
    rw [I.toInst_cv] at h
    exact h
  · obtain ⟨C, hC⟩ := h2 ε hε
    refine ⟨C, fun I => ?_⟩
    have h := hC I.toInst
    rw [I.toInst_cv] at h
    exact h
  · obtain ⟨N, hN⟩ := h3 σ hσ z α hz η hη
    refine ⟨N, fun I hb hs => ?_⟩
    have h := hN I.toInst hb (by rw [I.toInst_cv]; exact hs)
    rw [I.toInst_cv] at h
    have hn : 0 < (κ.K : ℝ) * I.b := by
      have h4 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
      have h5 : (2 : ℝ) ≤ I.b := by exact_mod_cast I.two_le_b
      nlinarith
    rw [← show I.cv.cover I.P z = I.law.real {x | I.cv.Rbar I.P x ∈ I.cv.ci z x} from I.cv.cover_eq_ci I.P hn z]
    exact h

end CVNet
