import CVNet.NonemptyClass
import CVNet.Multistep.Main
import CVNet.Compare.PairHyp
/-! # Comparing two training runs -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- Difference of two `K`-fold procedures: the losses are subtracted pointwise. -/
def CVArray.sub (A B : CVArray Z K b) : CVArray Z K b where
  φ x k D ζ := A.φ x k D ζ - B.φ x k D ζ
  reads k D D' x x' h h' := by rw [A.reads k D D' x x' h h', B.reads k D D' x x' h h']
  meas k D := (A.meas k D).sub (B.meas k D)

variable (A B : CVArray Z K b)

theorem CVArray.sub_loss (x : Pt K b → Z) (p : Pt K b) (D : Finset (Pt K b)) :
    (A.sub B).loss x p D = A.loss x p D - B.loss x p D := rfl

theorem CVArray.sub_Rhat (x : Pt K b → Z) : (A.sub B).Rhat x = A.Rhat x - B.Rhat x := by
  unfold Rhat
  simp only [CVArray.sub_loss, sum_sub_distrib, sub_div]

theorem CVArray.sub_delTable (x : Pt K b → Z) (p q : Pt K b) :
    (A.sub B).delTable x p q = A.delTable x p q - B.delTable x p q := by
  unfold delTable
  split_ifs
  · simp
  · simp only [CVArray.sub_loss]; ring

theorem CVArray.sub_Rbar (P : Measure Z) [IsProbabilityMeasure P] {M M' : ℝ} (hA : ∀ x k D ζ, |A.φ x k D ζ| ≤ M)
    (hB : ∀ x k D ζ, |B.φ x k D ζ| ≤ M') (x : Pt K b → Z) :
    (A.sub B).Rbar P x = A.Rbar P x - B.Rbar P x := by
  have h : ∀ k, (A.sub B).risk P x k ∅ = A.risk P x k ∅ - B.risk P x k ∅ := fun k =>
    integral_sub (A.bm_phi hA x k ∅).integrable (B.bm_phi hB x k ∅).integrable
  unfold Rbar
  simp only [h, sum_sub_distrib, sub_div]
end

/-- Two training rules compared on the same data. The first is `toInst` with constants `κ₁`; the
second is `S'` with its own parameter and readout spaces, satisfying the hypotheses with
constants `κ₂` (the number of folds in `κ₂` is not used; both sides use `κ₁.K` folds). Sample
space, law and fold size are shared. -/
structure Duel (κ₁ κ₂ : Const) : Type (u + 1) extends Inst.{u} κ₁ where
  Θ' : Type u
  E' : Type u
  [nΘ' : NormedAddCommGroup Θ']
  [iΘ' : InnerProductSpace ℝ Θ']
  [fΘ' : FiniteDimensional ℝ Θ']
  [mΘ' : MeasurableSpace Θ']
  [bΘ' : BorelSpace Θ']
  [nE' : NormedAddCommGroup E']
  [iE' : InnerProductSpace ℝ E']
  [fE' : FiniteDimensional ℝ E']
  [mE' : MeasurableSpace E']
  [bE' : BorelSpace E']
  S' : GDSpec Z Θ' E' κ₁.K b
  hyp' : GDHyp S' P κ₂.T κ₂.A κ₂.C₀ κ₂.C κ₂.M κ₂.c κ₂.Cp

attribute [instance] Duel.nΘ' Duel.iΘ' Duel.fΘ' Duel.mΘ' Duel.bΘ' Duel.nE' Duel.iE' Duel.fE' Duel.mE' Duel.bE'

namespace Duel
variable {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂)

/-- The `K`-fold procedure of the first rule (`κ₁.T` steps). -/
noncomputable def cvA : CVArray J.Z κ₁.K J.b := J.S.toCV κ₁.T
/-- The `K`-fold procedure of the second rule (`κ₂.T` steps). -/
noncomputable def cvB : CVArray J.Z κ₁.K J.b := J.S'.toCV κ₂.T
/-- The difference of the two sides: loss tables and deletion-retraining tables are subtracted
entry by entry. -/
noncomputable def diff : CVArray J.Z κ₁.K J.b := J.cvA.sub J.cvB

/-- The `K`-fold procedure of the joint score `H`: both sides are trained separately and then
scored by `H`. -/
noncomputable def joint (H : J.Z → WithLp 2 (J.E × J.E') → ℝ) {CH MH : ℝ} {cH : ℕ} (hH : ScoreHyp H CH MH cH) :
    CVArray J.Z κ₁.K J.b := (pairM J.S J.S' κ₁.T H hH.meas).toCV (κ₁.T + κ₂.T)

theorem joint_phi (H : J.Z → WithLp 2 (J.E × J.E') → ℝ) {CH MH : ℝ} {cH : ℕ} (hH : ScoreHyp H CH MH cH)
    (x : Pt κ₁.K J.b → J.Z) (k : Fin κ₁.K) (B : Finset (Pt κ₁.K J.b)) (ζ : J.Z) :
    (J.joint H hH).φ x k B ζ
      = H ζ (WithLp.toLp 2 (J.S.read ζ (J.S.par x k B κ₁.T), J.S'.read ζ (J.S'.par x k B κ₂.T))) :=
  pairM_phi J.S J.S' κ₁.T H hH.meas x k B κ₂.T ζ

/-- The corresponding instance of a linear multistep method. -/
noncomputable def toMInst (H : J.Z → WithLp 2 (J.E × J.E') → ℝ) {CH MH : ℝ} {cH : ℕ} (hC : 1 ≤ CH) (hM : 1 ≤ MH)
    (hH : ScoreHyp H CH MH cH) : MInst.{u} (κ₁.pair κ₂ CH MH cH hC hM) where
  b := J.b
  two_le_b := J.two_le_b
  Z := J.Z
  Θ := WithLp 2 (J.Θ × J.Θ')
  E := WithLp 2 (J.E × J.E')
  P := J.P
  S := pairM J.S J.S' κ₁.T H hH.meas
  hyp := pairM_hyp J.hyp J.hyp' hC hM hH

/-- The score of the difference: first score minus second score. -/
noncomputable def subScore (z : J.Z) (e : WithLp 2 (J.E × J.E')) : ℝ := J.S.score z e.fst - J.S'.score z e.snd

theorem subScore_hyp : ScoreHyp J.subScore (κ₁.C + κ₂.C) (κ₁.M + κ₂.M) (max κ₁.c κ₂.c) := by
  have hC1 := κ₁.one_le_C
  have hC2 := κ₂.one_le_C
  have h1 : ∀ z, ContDiff ℝ 3 fun e : WithLp 2 (J.E × J.E') => J.S.score z (Two.fstL J.E J.E' e) := fun z =>
    (J.hyp.score_smooth z).comp (Two.fstL J.E J.E').contDiff
  have h2 : ∀ z, ContDiff ℝ 3 fun e : WithLp 2 (J.E × J.E') => J.S'.score z (Two.sndL J.E J.E' e) := fun z =>
    (J.hyp'.score_smooth z).comp (Two.sndL J.E J.E').contDiff
  exact
    { meas := (J.S.meas_score.comp (measurable_fst.prodMk ((Two.fstL J.E J.E').continuous.measurable.comp measurable_snd))).sub
        (J.S'.meas_score.comp (measurable_fst.prodMk ((Two.sndL J.E J.E').continuous.measurable.comp measurable_snd)))
      smooth := fun z => (h1 z).sub (h2 z)
      le := fun z e i hi => by
        have h3 := poly_comp_right (J.hyp.score_smooth z) (by linarith) (J.hyp.score_le z) (Two.fstL J.E J.E') le_rfl
          Two.opNorm_fstL_le hi e
        have h4 := poly_comp_right (J.hyp'.score_smooth z) (by linarith) (J.hyp'.score_le z) (Two.sndL J.E J.E') le_rfl
          Two.opNorm_sndL_le hi e
        have h5 : iteratedFDeriv ℝ i (J.subScore z) e
            = iteratedFDeriv ℝ i (fun e : WithLp 2 (J.E × J.E') => J.S.score z (Two.fstL J.E J.E' e)) e
              - iteratedFDeriv ℝ i (fun e : WithLp 2 (J.E × J.E') => J.S'.score z (Two.sndL J.E J.E' e)) e :=
          iteratedFDeriv_sub_apply (((h1 z).of_le (by exact_mod_cast hi)).contDiffAt)
            (((h2 z).of_le (by exact_mod_cast hi)).contDiffAt)
        rw [h5]
        refine (norm_sub_le _ _).trans ?_
        have h6 : κ₁.C * (1 + ‖e‖) ^ κ₁.c ≤ κ₁.C * (1 + ‖e‖) ^ max κ₁.c κ₂.c :=
          poly_mono (by linarith) le_rfl (le_max_left _ _) (norm_nonneg e)
        have h7 : κ₂.C * (1 + ‖e‖) ^ κ₂.c ≤ κ₂.C * (1 + ‖e‖) ^ max κ₁.c κ₂.c :=
          poly_mono (by linarith) le_rfl (le_max_right _ _) (norm_nonneg e)
        simp only [one_pow, one_mul] at h3 h4
        linarith
      bdd := fun z e => (abs_sub _ _).trans (add_le_add (J.hyp.score_bdd z _) (J.hyp'.score_bdd z _)) }

theorem joint_subScore : J.joint J.subScore J.subScore_hyp = J.diff :=
  CVArray.ext_phi fun x k B ζ => J.joint_phi J.subScore J.subScore_hyp x k B ζ

theorem bdd_A : ∀ x k B ζ, |J.cvA.φ x k B ζ| ≤ κ₁.M := fun _ _ _ ζ => J.hyp.score_bdd ζ _
theorem bdd_B : ∀ x k B ζ, |J.cvB.φ x k B ζ| ≤ κ₂.M := fun _ _ _ ζ => J.hyp'.score_bdd ζ _

theorem diff_Rhat (x : Pt κ₁.K J.b → J.Z) : J.diff.Rhat x = J.cvA.Rhat x - J.cvB.Rhat x := CVArray.sub_Rhat _ _ x
theorem diff_Rbar (x : Pt κ₁.K J.b → J.Z) : J.diff.Rbar J.P x = J.cvA.Rbar J.P x - J.cvB.Rbar J.P x :=
  CVArray.sub_Rbar _ _ J.P J.bdd_A J.bdd_B x
end Duel

/-- The combined constants of the two rules: first side by side (`Const.pair`), then embedded
into the training format of the main theorem (`Const.multi`). Explicit formulas are in
`Const.duel_*`. -/
noncomputable def Const.duel (κ₁ κ₂ : Const) : Const :=
  (κ₁.pair κ₂ (κ₁.C + κ₂.C) (κ₁.M + κ₂.M) (max κ₁.c κ₂.c) (by linarith [κ₁.one_le_C, κ₂.one_le_C])
    (by linarith [κ₁.one_le_M, κ₂.one_le_M])).multi

section
variable (κ₁ κ₂ : Const)
theorem Const.duel_K : (κ₁.duel κ₂).K = κ₁.K := rfl
theorem Const.duel_T : (κ₁.duel κ₂).T = κ₁.T + κ₂.T := rfl
theorem Const.duel_c : (κ₁.duel κ₂).c = max κ₁.c κ₂.c := max_self _
theorem Const.duel_A : (κ₁.duel κ₂).A = (4 * κ₁.A) ^ (2 * κ₁.T + 1) + (4 * κ₂.A) ^ (2 * κ₂.T + 1) := rfl
theorem Const.duel_C₀ : (κ₁.duel κ₂).C₀
    = (((κ₁.T + κ₂.T : ℕ) : ℝ) + 1) * (κ₁.A ^ κ₁.T * κ₁.C₀ + κ₂.A ^ κ₂.T * κ₂.C₀) + 1 := rfl
theorem Const.duel_M : (κ₁.duel κ₂).M = κ₁.M + κ₂.M := rfl
theorem Const.duel_Cp (q : ℕ) : (κ₁.duel κ₂).Cp q
    = (((κ₁.T + κ₂.T : ℕ) : ℝ) + 2) ^ (q + 1) * (2 ^ q * (κ₁.Cp q + κ₂.Cp q)) := rfl
theorem Const.duel_C : (κ₁.duel κ₂).C
    = multiC (κ₁.T + κ₂.T) (max κ₁.c κ₂.c) ((4 * κ₁.A) ^ (2 * κ₁.T + 1) + (4 * κ₂.A) ^ (2 * κ₂.T + 1)) (κ₁.C + κ₂.C) := by
  have h1 := κ₁.one_le_C
  have h2 := κ₂.one_le_C
  have h3 : max (max κ₁.C κ₂.C) (κ₁.C + κ₂.C) = κ₁.C + κ₂.C :=
    max_eq_right (max_le (by linarith) (by linarith))
  show multiC (κ₁.T + κ₂.T) (max (max κ₁.c κ₂.c) (max κ₁.c κ₂.c)) _ (max (max κ₁.C κ₂.C) (κ₁.C + κ₂.C)) = _
  rw [h3, max_self]
  rfl
end

/-- The difference of two training rules is again an instance of the main theorem: the parameter
space is `T + 1` copies of the product of both parameter spaces plus a scalar clock, the score is
the difference of the two scores, sample space, law and folds are unchanged, and `GDHyp` holds
with constants `κ₁.duel κ₂`. -/
noncomputable def Duel.toInstDiff {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂) : Inst.{u} (κ₁.duel κ₂) :=
  (J.toMInst J.subScore _ _ J.subScore_hyp).toInst

theorem Duel.toInstDiff_cv {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂) : J.toInstDiff.cv = J.diff :=
  (J.toMInst J.subScore _ _ J.subScore_hyp).toInst_cv.trans J.joint_subScore

theorem joint_score_network (κ₁ κ₂ : Const) (CH MH : ℝ) (cH : ℕ) (hC : 1 ≤ CH) (hM : 1 ≤ MH) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (J : Duel.{u} κ₁ κ₂) (H : J.Z → WithLp 2 (J.E × J.E') → ℝ) (hH : ScoreHyp H CH MH cH),
      ∫ x, |(J.joint H hH).Vhat x - (J.joint H hH).s2 J.P| ∂J.law ≤ C * J.n ^ (-(1 / 2 : ℝ) + ε)) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (J : Duel.{u} κ₁ κ₂)
      (H : J.Z → WithLp 2 (J.E × J.E') → ℝ) (hH : ScoreHyp H CH MH cH), N ≤ J.b → σ ^ 2 ≤ (J.joint H hH).s2 J.P →
        |J.law.real {x : J.Ω | (J.joint H hH).Rbar J.P x ∈ (J.joint H hH).ci z x} - (1 - α)| ≤ η) := by
  obtain ⟨-, h2, h3⟩ := linear_multistep_network.{u} (κ₁.pair κ₂ CH MH cH hC hM)
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz η hη => ?_⟩
  · obtain ⟨C, h⟩ := h2 ε hε
    exact ⟨C, fun J H hH => h (J.toMInst H hC hM hH)⟩
  · obtain ⟨N, h⟩ := h3 σ hσ z α hz η hη
    exact ⟨N, fun J H hH hb hs => h (J.toMInst H hC hM hH) hb hs⟩

theorem compare_two_procedures (κ₁ κ₂ : Const) :
    (∀ J : Duel.{u} κ₁ κ₂, J.diff.s2 J.P = J.diff.Dn J.P + J.diff.Cn J.P ∧ J.diff.s2 J.P ≤ κ₁.K * J.diff.Dn J.P) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ J : Duel.{u} κ₁ κ₂,
      ∫ x, |J.diff.Vhat x - J.diff.s2 J.P| ∂J.law ≤ C * J.n ^ (-(1 / 2 : ℝ) + ε)) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ J : Duel.{u} κ₁ κ₂,
      N ≤ J.b → σ ^ 2 ≤ J.diff.s2 J.P →
        |J.law.real {x : J.Ω | J.cvA.Rbar J.P x - J.cvB.Rbar J.P x ∈
          Set.Icc (J.cvA.Rhat x - J.cvB.Rhat x - z * √(max (J.diff.Vhat x) 0 / J.n))
            (J.cvA.Rhat x - J.cvB.Rhat x + z * √(max (J.diff.Vhat x) 0 / J.n))} - (1 - α)| ≤ η) := by
  have hC : 1 ≤ κ₁.C + κ₂.C := by linarith [κ₁.one_le_C, κ₂.one_le_C]
  have hM : 1 ≤ κ₁.M + κ₂.M := by linarith [κ₁.one_le_M, κ₂.one_le_M]
  obtain ⟨h1, -, -⟩ := linear_multistep_network.{u} (κ₁.pair κ₂ (κ₁.C + κ₂.C) (κ₁.M + κ₂.M) (max κ₁.c κ₂.c) hC hM)
  obtain ⟨h2, h3⟩ := joint_score_network.{u} κ₁ κ₂ (κ₁.C + κ₂.C) (κ₁.M + κ₂.M) (max κ₁.c κ₂.c) hC hM
  refine ⟨fun J => ?_, fun ε hε => ?_, fun σ hσ z α hz η hη => ?_⟩
  · have h := h1 (J.toMInst J.subScore hC hM J.subScore_hyp)
    have hcv : (J.toMInst J.subScore hC hM J.subScore_hyp).cv = J.diff := J.joint_subScore
    rw [hcv] at h
    exact h
  · obtain ⟨C, h⟩ := h2 ε hε
    refine ⟨C, fun J => ?_⟩
    have h4 := h J J.subScore J.subScore_hyp
    rwa [J.joint_subScore] at h4
  · obtain ⟨N, h⟩ := h3 σ hσ z α hz η hη
    refine ⟨N, fun J hb hs => ?_⟩
    have h4 := h J J.subScore J.subScore_hyp hb (by rw [J.joint_subScore]; exact hs)
    rw [J.joint_subScore] at h4
    simp only [CVArray.ci, J.diff_Rhat, J.diff_Rbar] at h4
    exact h4

/-- Checkpoint `t` against checkpoint `t'`. -/
def Inst.duel {κ : Const} (I : Inst.{u} κ) (t t' : ℕ) : Duel.{u} κ κ :=
  { I.stop t with
    Θ' := I.Θ
    E' := I.E
    S' := I.S.stop t'
    hyp' := GDSpec.stop_hyp t' κ.one_le_A I.hyp }

theorem compare_checkpoints (κ : Const) (σ : ℝ) (hσ : 0 < σ) (z α : ℝ) (hz : IsTwoSided z α) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ (I : Inst.{u} κ) (t t' : ℕ), t ≤ κ.T → t' ≤ κ.T → N ≤ I.b →
      σ ^ 2 ≤ ((I.cvAt t).sub (I.cvAt t')).s2 I.P →
        |I.law.real {x : I.Ω | (I.cvAt t).Rbar I.P x - (I.cvAt t').Rbar I.P x ∈
          Set.Icc ((I.cvAt t).Rhat x - (I.cvAt t').Rhat x - z * √(max (((I.cvAt t).sub (I.cvAt t')).Vhat x) 0 / I.n))
            ((I.cvAt t).Rhat x - (I.cvAt t').Rhat x + z * √(max (((I.cvAt t).sub (I.cvAt t')).Vhat x) 0 / I.n))}
          - (1 - α)| ≤ η := by
  obtain ⟨N, h⟩ := (compare_two_procedures.{u} κ κ).2.2 σ hσ z α hz η hη
  refine ⟨N, fun I t t' ht ht' hb hs => ?_⟩
  have hA : (I.duel t t').cvA = I.cvAt t := I.S.stop_toCV t ht
  have hB : (I.duel t t').cvB = I.cvAt t' := I.S.stop_toCV t' ht'
  have hD : (I.duel t t').diff = (I.cvAt t).sub (I.cvAt t') := by unfold Duel.diff; rw [hA, hB]; rfl
  have h4 := h (I.duel t t') hb (by rw [hD]; exact hs)
  rw [hA, hB, hD] at h4
  exact h4

end CVNet
