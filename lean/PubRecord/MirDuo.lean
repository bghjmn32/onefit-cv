import PubRecord.MirLaw
import PubRecord.Widen
import PubRecord.PathTv
/-! # The mirrored rule as a hard pair -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {K b : ℕ}

theorem hyp_mp {S : GDSpec Z Θ E K b} {P P' : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ψ : Z → Z}
    (hψ : MeasurePreserving ψ P P') (hn : ∀ z ϑ, ‖S.read (ψ z) ϑ‖ = ‖S.read z ϑ‖) {T : ℕ} {A C₀ C M : ℝ} {c : ℕ} {Cp : ℕ → ℝ}
    (h : GDHyp S P T A C₀ C M c Cp) : GDHyp S P' T A C₀ C M c Cp := by
  have e2 : ∀ x : Pt K b → Z, stackNorm S.read (fun p => ψ (x p)) = stackNorm S.read x := fun x => by
    unfold stackNorm
    simp only [hn]
  have m1 : ∀ (q : ℕ) (ϑ : Θ), Measurable fun z => ‖S.read z ϑ‖ ^ q := fun q ϑ => ((S.meas_read ϑ).norm).pow_const q
  have m2 : ∀ q : ℕ, Measurable fun x : Pt K b → Z => stackNorm S.read x ^ q := fun q =>
    (measurable_stackNorm_of _ fun a => (S.meas_read a).norm).pow_const q
  have hS := mp_sample hψ K b
  exact
    { init_le := h.init_le
      keep_le := h.keep_le
      mom_le := h.mom_le
      lr_le := h.lr_le
      ext_le := h.ext_le
      wt_le := h.wt_le
      grad_smooth := h.grad_smooth
      grad_le := h.grad_le
      score_smooth := h.score_smooth
      score_le := h.score_le
      score_bdd := h.score_bdd
      dir_int := fun q ϑ => by
        refine (hψ.integrable_comp (m1 q ϑ).aestronglyMeasurable).1 ?_
        have e : ((fun z => ‖S.read z ϑ‖ ^ q) ∘ ψ) = fun z => ‖S.read z ϑ‖ ^ q := funext fun z => by
          show ‖S.read (ψ z) ϑ‖ ^ q = _
          rw [hn]
        rw [e]; exact h.dir_int q ϑ
      dir_mom := fun q ϑ => by
        rw [← mp_integral hψ (m1 q ϑ)]
        simp only [hn]
        exact h.dir_mom q ϑ
      op_int := fun q => by
        refine (hS.integrable_comp (m2 q).aestronglyMeasurable).1 ?_
        have e : ((fun x : Pt K b → Z => stackNorm S.read x ^ q) ∘ fun x p => ψ (x p)) = fun x => stackNorm S.read x ^ q :=
          funext fun x => by
            show stackNorm S.read (fun p => ψ (x p)) ^ q = _
            rw [e2]
        rw [e]; exact h.op_int q
      op_mom := fun q => by
        rw [← mp_integral hS (m2 q)]
        simp only [e2]
        exact h.op_mom q }

end

section
variable {m r d K b T : ℕ}

lemma eq_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := (pow_left_inj₀ ha hb two_ne_zero).1 h

lemma norm_rdP_flipB (z : Zp m r d) (θ : Tp m r d) : ‖rdP (flipB z) θ‖ = ‖rdP z θ‖ := by
  refine eq_of_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [normsq_rdP, normsq_rdP]
  simp only [flipB, dot_neg_left, neg_sq]

/-- Samples with noise: changes the sign of the evaluation features only. -/
def flipC (z : Zc m r d T) : Zc m r d T := (flipB z.1, z.2)

lemma norm_rdC_flipC (z : Zc m r d T) (θ : Tc m r d) : ‖rdC (flipC z) θ‖ = ‖rdC z θ‖ := by
  refine eq_of_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [normsq_xl, normsq_xl, rdC_app, rdC_app, drp_app, drp_app, clk_app, clk_app]
  show ‖rdP (flipB z.1) (drp θ)‖ ^ 2 + _ = _
  rw [norm_rdP_flipB]

/-- The mirrored population with `T` further independent standard normals attached to every
sample. -/
noncomputable def popMC (kap : ℝ) (m r d T : ℕ) : Measure (Zc m r d T) := (popM kap m r d).prod (gs (Fin T))

instance (kap : ℝ) : IsProbabilityMeasure (popMC kap m r d T) := by unfold popMC; infer_instance

lemma mp_flipC (kap : ℝ) : MeasurePreserving (flipC : Zc m r d T → Zc m r d T) (popC true kap m r d T) (popMC kap m r d T) :=
  (mp_flipB kap).prod (MeasurePreserving.id _)

lemma path_lawQ (hK : 2 ≤ K) (hb : 1 ≤ b) (H tau lam : ℝ) (Q : Measure (Zp m r d)) [IsProbabilityMeasure Q] :
    (sampleLaw K b (Q.prod (gs (Fin T)))).map (fun x (t : Fin (T + 1)) p => ((specC H tau lam m r d K b T).toCV t).loss x p ∅)
      = ((((sampleLaw K b Q).map fun x p => ((specP H tau lam m r d K b).toCV T).loss x p ∅).prod
          (Measure.pi fun _ : Pt K b => gs (Fin T))).map
        fun q : (Pt K b → ℝ) × (Pt K b → Fin T → ℝ) => (asm H (q.1, (q.2, ()))).1) := by
  have mt := measurable_tblx (K := K) (b := b) ((specP H tau lam m r d K b).toCV T)
  have mz := mp_unzip (ι := Pt K b) Q (gs (Fin T))
  have mF : Measurable fun q : (Pt K b → ℝ) × (Pt K b → Fin T → ℝ) => (asm (𝒰 := Unit) H (q.1, (q.2, ()))).1 :=
    measurable_fst.comp ((measurable_asm (𝒰 := Unit) H).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have hp : IsProbabilityMeasure ((sampleLaw K b Q).map fun x p => ((specP H tau lam m r d K b).toCV T).loss x p ∅) :=
    (Measure.isProbabilityMeasure_map_iff mt.aemeasurable).2 inferInstance
  have m1 : MeasurePreserving (Prod.map (fun x p => ((specP H tau lam m r d K b).toCV T).loss x p ∅) id)
      ((sampleLaw K b Q).prod (Measure.pi fun _ : Pt K b => gs (Fin T))) _ :=
    (⟨mt, rfl⟩ : MeasurePreserving _ (sampleLaw K b Q) _).prod (MeasurePreserving.id _)
  rw [← m1.map_eq, Measure.map_map mF m1.measurable]
  have m2 : (sampleLaw K b Q).prod (Measure.pi fun _ : Pt K b => gs (Fin T))
      = (sampleLaw K b (Q.prod (gs (Fin T)))).map fun G => ((fun i => (G i).1), fun i => (G i).2) := mz.map_eq.symm
  rw [m2, Measure.map_map (mF.comp m1.measurable) mz.measurable]
  refine congrArg (fun g => Measure.map g _) (funext fun x => ?_)
  exact congrArg Prod.fst (path_eq (𝒰 := Unit) hK hb H tau lam x ())

theorem path_tvQ (hK : 2 ≤ K) (hb : 1 ≤ b) (H tau lam : ℝ) (Q Q' : Measure (Zp m r d)) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    {e : ℝ} (h : TVLe ((sampleLaw K b Q).map fun x p => ((specP H tau lam m r d K b).toCV T).loss x p ∅)
      ((sampleLaw K b Q').map fun x p => ((specP H tau lam m r d K b).toCV T).loss x p ∅) e) :
    TVLe ((sampleLaw K b (Q.prod (gs (Fin T)))).map fun x (t : Fin (T + 1)) p => ((specC H tau lam m r d K b T).toCV t).loss x p ∅)
      ((sampleLaw K b (Q'.prod (gs (Fin T)))).map fun x (t : Fin (T + 1)) p => ((specC H tau lam m r d K b T).toCV t).loss x p ∅) e := by
  have mt := measurable_tblx (K := K) (b := b) ((specP H tau lam m r d K b).toCV T)
  have p1 : IsProbabilityMeasure ((sampleLaw K b Q).map fun x p => ((specP H tau lam m r d K b).toCV T).loss x p ∅) :=
    (Measure.isProbabilityMeasure_map_iff mt.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure ((sampleLaw K b Q').map fun x p => ((specP H tau lam m r d K b).toCV T).loss x p ∅) :=
    (Measure.isProbabilityMeasure_map_iff mt.aemeasurable).2 inferInstance
  have mF : Measurable fun q : (Pt K b → ℝ) × (Pt K b → Fin T → ℝ) => (asm (𝒰 := Unit) H (q.1, (q.2, ()))).1 :=
    measurable_fst.comp ((measurable_asm (𝒰 := Unit) H).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  rw [path_lawQ hK hb H tau lam Q, path_lawQ hK hb H tau lam Q']
  exact (tv_prod_left (Measure.pi fun _ : Pt K b => gs (Fin T)) h).map mF

end

/-- The mirrored hard example: one product layer, step size constantly 1; the hard population is
the mirrored one, the easy population is flat. -/
noncomputable def duoM {K : ℕ} (hK : 2 ≤ K) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) (T m : ℕ) {b : ℕ} (hb : 2 ≤ b) :
    Duo (tabC K T m 1 hK hH lam) b where
  two_le_b := hb
  Z := Zc m 1 ((K - 1) * b) T
  Θ := Tc m 1 ((K - 1) * b)
  E := Ec m 1
  S := specC H tau lam m 1 ((K - 1) * b) K b T
  PH := popMC (1 / 2) m 1 ((K - 1) * b) T
  PE := popC false (1 / 4) m 1 ((K - 1) * b) T
  hypH := hyp_mp (mp_flipC (1 / 2)) norm_rdC_flipC (hyp_allC hK (by omega) hH tau lam true (by norm_num) T m 1
    (by exact_mod_cast Nat.mul_le_mul_right b (Nat.sub_le K 1)))
  hypE := hyp_allC hK (by omega) hH tau lam false (by norm_num) T m 1
    (by exact_mod_cast Nat.mul_le_mul_right b (Nat.sub_le K 1))
  trainLoss := fun _ => PsiC
  isGrad := fun _ e => hasGradientAt_PsiC e
  fullBatch := fun _ _ _ => rfl
  sameInit := fun _ _ => rfl
  noMomentum := fun _ => rfl
  noDecay := fun _ => ⟨rfl, rfl⟩

section
variable {K : ℕ} (hK : 2 ≤ K) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) (T m : ℕ) {b : ℕ} (hb : 2 ≤ b)

lemma duoM_s2H : (duoM hK hH tau lam T m hb).s2H
    = ((specP H tau lam m 1 ((K - 1) * b) K b).toCV T).s2 (popM (1 / 2) m 1 ((K - 1) * b)) :=
  lift_s2 _ _ (measurePreserving_fst (μ := popM (1 / 2) m 1 ((K - 1) * b)) (ν := gs (Fin T))) (phiC_last hK (show 1 ≤ b by omega) H tau lam)
lemma duoM_s2E : (duoM hK hH tau lam T m hb).s2E
    = ((specP H tau lam m 1 ((K - 1) * b) K b).toCV T).s2 (popP false (1 / 4) m 1 ((K - 1) * b)) :=
  lift_s2 _ _ (mp_fstC false (1 / 4)) (phiC_last hK (show 1 ≤ b by omega) H tau lam)
lemma duoM_dH : (duoM hK hH tau lam T m hb).dH
    = ((specP H tau lam m 1 ((K - 1) * b) K b).toCV T).Dn (popM (1 / 2) m 1 ((K - 1) * b)) :=
  lift_Dn _ _ (measurePreserving_fst (μ := popM (1 / 2) m 1 ((K - 1) * b)) (ν := gs (Fin T))) (phiC_last hK (show 1 ≤ b by omega) H tau lam)
lemma duoM_dE : (duoM hK hH tau lam T m hb).dE
    = ((specP H tau lam m 1 ((K - 1) * b) K b).toCV T).Dn (popP false (1 / 4) m 1 ((K - 1) * b)) :=
  lift_Dn _ _ (mp_fstC false (1 / 4)) (phiC_last hK (show 1 ≤ b by omega) H tau lam)

end

/-- The four numbers of the mirrored example: `s² ≈ 0` for the mirrored population, `s² ≈ 1` for
the flat one, `D ≈ 1` for both. -/
structure Mirr {κ : Const} {b : ℕ} (D : Duo κ b) (e : ℝ) : Prop where
  s2H : |D.s2H| ≤ e
  s2E : |D.s2E - 1| ≤ e
  dH : |D.dH - 1| ≤ e
  dE : |D.dE - 1| ≤ e

theorem mir_params (var : VarStmt) (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {e η : ℝ} (he : 0 < e) (hη : 0 < η) :
    ∃ (m : ℕ) (H : ℝ) (hH : 0 < H) (tau lam : ℝ), ∀ b (hb : 2 ≤ b),
      Mirr (duoM hK hH tau lam T m hb) e ∧
      TVLe ((duoM hK hH tau lam T m hb).hard.law.map (pathTbl (duoM hK hH tau lam T m hb).hard))
        ((duoM hK hH tau lam T m hb).easy.law.map (pathTbl (duoM hK hH tau lam T m hb).easy)) η := by
  obtain ⟨tau, htd⟩ : ∃ tau, tau = min 1 (e / 2) := ⟨_, rfl⟩
  have ht0 : 0 < tau := by rw [htd]; positivity
  have ht1 : tau ≤ 1 := htd ▸ min_le_left _ _
  have ht2 : tau ≤ e / 2 := htd ▸ min_le_right _ _
  have hts : tau ^ 2 ≤ tau := by nlinarith
  have hts1 : tau ^ 2 ≤ 1 := hts.trans ht1
  have hts0 := sq_nonneg tau
  obtain ⟨C, hC0, hC⟩ := mir_tables hK
  obtain ⟨n, hn⟩ := exists_nat_ge ((C / η) ^ 2)
  obtain ⟨m, hmd⟩ : ∃ m, m = max 1 n := ⟨_, rfl⟩
  have hm : 1 ≤ m := hmd ▸ le_max_left _ _
  have hmn : (n : ℝ) ≤ m := by exact_mod_cast hmd ▸ le_max_right 1 n
  have hCm : C / √m ≤ η := by
    have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    have h1 : C / η ≤ √(m : ℝ) := Real.le_sqrt_of_sq_le (hn.trans hmn)
    rw [div_le_iff₀ hη] at h1
    rw [div_le_iff₀ hs]
    linarith
  obtain ⟨C₁, hC₁, h₁⟩ := stat_mir hK hm hts1 (2 / tau) (kap := 1 / 2) (by norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ := stat_all var hK (r := 1) le_rfl hm hts1 (2 / tau)
  have hstp : stp 1 ≤ T := by unfold stp; rw [ite_eq_left rfl]; exact hT
  have hKC₁ : 0 ≤ 32 * (K : ℝ) * C₁ := by positivity
  have hKC₂ : 0 ≤ 32 * (K : ℝ) * C₂ := by positivity
  obtain ⟨M, hM⟩ : ∃ M, M = (1 + tau ^ 2) + 32 * K * C₁ + 32 * C₁ + 32 * K * C₂ + 32 * C₂ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨H, hH1, hHy⟩ := exists_H hM0 (half_pos he)
  have hH0 : 0 < H := by linarith
  have b1 : (tau ^ 2 + 32 * K * C₁) / H ≤ e / 2 := (div_le_div_of_nonneg_right (by rw [hM]; linarith) hH0.le).trans hHy
  have b2 : (1 + tau ^ 2 + 32 * C₁) / H ≤ e / 2 := (div_le_div_of_nonneg_right (by rw [hM]; linarith) hH0.le).trans hHy
  have sF : sTar false K 1 tau = 1 + tau ^ 2 := by unfold sTar; rw [ite_eq_right (by simp), add_zero]
  have b3 : (sTar false K 1 tau + 32 * K * C₂) / H ≤ e / 2 :=
    (div_le_div_of_nonneg_right (by rw [hM, sF]; linarith) hH0.le).trans hHy
  have b4 : (1 + tau ^ 2 + 32 * C₂) / H ≤ e / 2 := (div_le_div_of_nonneg_right (by rw [hM]; linarith) hH0.le).trans hHy
  refine ⟨m, H, hH0, tau, 2 / tau, fun b hb => ⟨?_, ?_⟩⟩
  · have hb1 : 1 ≤ b := by omega
    obtain ⟨p1, p2⟩ := h₁ b T hb1 hstp H hH1
    obtain ⟨q1, q2, -, -⟩ := h₂ b T hb1 hstp false (1 / 4) (by norm_num) (by norm_num) H hH1
    have p1' := abs_le.1 (p1.trans b1)
    have p2' := abs_le.1 (p2.trans b2)
    have q1' := abs_le.1 (q1.trans b3)
    have q2' := abs_le.1 (q2.trans b4)
    rw [sF] at q1'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [duoM_s2H, abs_le]; constructor <;> linarith [p1'.1, p1'.2]
    · rw [duoM_s2E, abs_le]; constructor <;> linarith [q1'.1, q1'.2]
    · rw [duoM_dH, abs_le]; constructor <;> linarith [p2'.1, p2'.2]
    · rw [duoM_dE, abs_le]; constructor <;> linarith [q2'.1, q2'.2]
  · have hb1 : 1 ≤ b := by omega
    have h := path_tvQ hK hb1 H tau (2 / tau) _ _ (hC tau ht0 m b T hm hb1 hstp H)
    exact fun s hs => (h s hs).trans hCm

end PubRecord
