import PolyPrice.PathHyp
import PolyPrice.Path
import PolyPrice.Lift
import PolyPrice.TrainLower
/-! # Lower bound when the loss table of every step is kept -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet
universe v

/-- The hard example with step size constantly 1: feature dimension `(K-1) b`, correlation `1/2`
on the hard side and `κE` on the easy side; every sample carries `T` independent noises. -/
noncomputable def duoC {K : ℕ} (hK : 2 ≤ K) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) {κE : ℝ} (hκ : κE ^ 2 ≤ 1) (T m r : ℕ)
    {b : ℕ} (hb : 2 ≤ b) : Duo (tabC K T m r hK hH lam) b where
  two_le_b := hb
  Z := Zc m r ((K - 1) * b) T
  Θ := Tc m r ((K - 1) * b)
  E := Ec m r
  S := specC H tau lam m r ((K - 1) * b) K b T
  PH := popC true (1 / 2) m r ((K - 1) * b) T
  PE := popC false κE m r ((K - 1) * b) T
  hypH := hyp_allC hK (by omega) hH tau lam true (by norm_num) T m r
    (by exact_mod_cast Nat.mul_le_mul_right b (Nat.sub_le K 1))
  hypE := hyp_allC hK (by omega) hH tau lam false hκ T m r
    (by exact_mod_cast Nat.mul_le_mul_right b (Nat.sub_le K 1))
  trainLoss := fun _ => PsiC
  isGrad := fun _ e => hasGradientAt_PsiC e
  fullBatch := fun _ _ _ => rfl
  sameInit := fun _ _ => rfl
  noMomentum := fun _ => rfl
  noDecay := fun _ => ⟨rfl, rfl⟩

section
variable {K m r d b T : ℕ} {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- Assembles `T` noise tables `f_H(ξ^{(t)})` and one loss table into `T+1` tables. -/
noncomputable def asm (H : ℝ) (q : (Pt K b → ℝ) × ((Pt K b → Fin T → ℝ) × 𝒰)) : (Fin (T + 1) → Pt K b → ℝ) × 𝒰 :=
  (fun t p => if h : (t : ℕ) < T then sq H (q.2.1 p ⟨t, h⟩) else q.1 p, q.2.2)

lemma measurable_asm (H : ℝ) : Measurable (asm H : (Pt K b → ℝ) × ((Pt K b → Fin T → ℝ) × 𝒰) → _) := by
  refine Measurable.prodMk (Measurable.of_eval fun t => Measurable.of_eval fun p => ?_) (measurable_snd.comp measurable_snd)
  by_cases h : (t : ℕ) < T
  · simp only [h, dite_true]
    have h1 : Measurable fun q : (Pt K b → ℝ) × ((Pt K b → Fin T → ℝ) × 𝒰) => q.2.1 p ⟨t, h⟩ := by fun_prop
    exact (measurable_sq H).comp h1
  · simp only [h, dite_false]; fun_prop

/-- Splits a sample into (original sample, noise); the noise is moved into the seed. -/
def unzC (q : (Pt K b → Zc m r d T) × 𝒰) : (Pt K b → Zp m r d) × ((Pt K b → Fin T → ℝ) × 𝒰) :=
  (fun p => (q.1 p).1, (fun p => (q.1 p).2, q.2))

lemma mp_unzC (hd : Bool) (kap : ℝ) (ν : Measure 𝒰) [IsProbabilityMeasure ν] :
    MeasurePreserving (unzC : (Pt K b → Zc m r d T) × 𝒰 → _) ((sampleLaw K b (popC hd kap m r d T)).prod ν)
      ((sampleLaw K b (popP hd kap m r d)).prod ((Measure.pi fun _ : Pt K b => gs (Fin T)).prod ν)) := by
  have h1 := (mp_unzip (ι := Pt K b) (popP hd kap m r d) (gs (Fin T))).prod (MeasurePreserving.id ν)
  have h2 := measurePreserving_prodAssoc (Measure.pi fun _ : Pt K b => popP hd kap m r d) (Measure.pi fun _ : Pt K b => gs (Fin T)) ν
  exact h2.comp h1

omit [MeasurableSpace 𝒰] in
lemma path_eq (hK : 2 ≤ K) (hb : 1 ≤ b) (H tau lam : ℝ) (x : Pt K b → Zc m r d T) (u : 𝒰) :
    ((fun (t : Fin (T + 1)) p => ((specC H tau lam m r d K b T).toCV t).loss x p ∅), u)
      = asm H ((fun p => ((specP H tau lam m r d K b).toCV T).loss (fun p => (x p).1) p ∅), (fun p => (x p).2, u)) := by
  unfold asm
  refine Prod.ext (funext fun t => funext fun p => ?_) rfl
  by_cases h : (t : ℕ) < T
  · simp only [h, dite_true]
    exact phiC_early hK hb H tau lam x p.1 (x p) ⟨t, h⟩
  · have e : (t : ℕ) = T := by have := t.2; omega
    simp only [h, dite_false]
    rw [e]
    exact phiC_last hK hb H tau lam x p.1 (x p)

lemma Rbar_C (hK : 2 ≤ K) (hb : 1 ≤ b) (H tau lam : ℝ) (hd : Bool) (kap : ℝ) (x : Pt K b → Zc m r d T) :
    ((specC H tau lam m r d K b T).toCV T).Rbar (popC hd kap m r d T) x
      = ((specP H tau lam m r d K b).toCV T).Rbar (popP hd kap m r d) fun p => (x p).1 :=
  lift_Rbar _ _ (mp_fstC hd kap) (phiC_last hK hb H tau lam) x

lemma measurable_path (H tau lam : ℝ) : Measurable fun q : (Pt K b → Zp m r d) × ((Pt K b → Fin T → ℝ) × 𝒰) =>
    asm H ((fun p => ((specP H tau lam m r d K b).toCV T).loss q.1 p ∅), q.2) :=
  (measurable_asm H).comp (((measurable_tblx ((specP H tau lam m r d K b).toCV T)).comp measurable_fst).prodMk measurable_snd)

lemma cover_path (hK : 2 ≤ K) (hb : 1 ≤ b) (H tau lam : ℝ) (hd : Bool) (kap : ℝ) (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set (((Fin (T + 1) → Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    ((sampleLaw K b (popC hd kap m r d T)).prod ν).real
        {q | (((fun (t : Fin (T + 1)) p => ((specC H tau lam m r d K b T).toCV t).loss q.1 p ∅), q.2),
              ((specC H tau lam m r d K b T).toCV T).Rbar (popC hd kap m r d T) q.1) ∈ C}
      = ((sampleLaw K b (popP hd kap m r d)).prod ((Measure.pi fun _ : Pt K b => gs (Fin T)).prod ν)).real
        {q | (asm H ((fun p => ((specP H tau lam m r d K b).toCV T).loss q.1 p ∅), q.2),
              ((specP H tau lam m r d K b).toCV T).Rbar (popP hd kap m r d) q.1) ∈ C} := by
  have mT := measurable_path (K := K) (b := b) (m := m) (r := r) (d := d) (T := T) (𝒰 := 𝒰) H tau lam
  have mR : Measurable fun q : (Pt K b → Zp m r d) × ((Pt K b → Fin T → ℝ) × 𝒰) =>
      ((specP H tau lam m r d K b).toCV T).Rbar (popP hd kap m r d) q.1 := (measurable_Rbarx _ _).comp measurable_fst
  have mS := (mT.prodMk mR) hC
  have h1 := (mp_unzC (K := K) (b := b) (m := m) (r := r) (d := d) (T := T) hd kap ν).measureReal_preimage mS.nullMeasurableSet
  refine Eq.trans ?_ h1
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq]
  rw [path_eq hK hb H tau lam q.1 q.2, Rbar_C hK hb H tau lam hd kap q.1]
  rfl

lemma width_path (hK : 2 ≤ K) (hb : 1 ≤ b) (H tau lam : ℝ) (hd : Bool) (kap : ℝ) (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set (((Fin (T + 1) → Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    ∫⁻ q, volume {s : ℝ | (((fun (t : Fin (T + 1)) p => ((specC H tau lam m r d K b T).toCV t).loss q.1 p ∅), q.2), s) ∈ C}
          ∂(sampleLaw K b (popC hd kap m r d T)).prod ν
      = ∫⁻ q, volume {s : ℝ | (asm H ((fun p => ((specP H tau lam m r d K b).toCV T).loss q.1 p ∅), q.2), s) ∈ C}
          ∂(sampleLaw K b (popP hd kap m r d)).prod ((Measure.pi fun _ : Pt K b => gs (Fin T)).prod ν) := by
  have mT := measurable_path (K := K) (b := b) (m := m) (r := r) (d := d) (T := T) (𝒰 := 𝒰) H tau lam
  have mW : Measurable fun q : (Pt K b → Zp m r d) × ((Pt K b → Fin T → ℝ) × 𝒰) =>
      volume {s : ℝ | (asm H ((fun p => ((specP H tau lam m r d K b).toCV T).loss q.1 p ∅), q.2), s) ∈ C} :=
    (measurable_measure_prodMk_left hC).comp mT
  have h1 := (mp_unzC (K := K) (b := b) (m := m) (r := r) (d := d) (T := T) hd kap ν).lintegral_comp mW
  refine Eq.trans (lintegral_congr fun q => ?_) h1
  rw [path_eq hK hb H tau lam q.1 q.2]
  rfl

end

section
variable {K : ℕ} (hK : 2 ≤ K) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) {κE : ℝ} (hκ : κE ^ 2 ≤ 1) (T m r : ℕ) {b : ℕ} (hb : 2 ≤ b)

lemma duoC_s2H : (duoC hK hH tau lam hκ T m r hb).s2H = (duoP hK hH tau lam hκ T m r hb).s2H :=
  lift_s2 _ _ (mp_fstC true (1 / 2)) (phiC_last hK (show 1 ≤ b by omega) H tau lam)
lemma duoC_s2E : (duoC hK hH tau lam hκ T m r hb).s2E = (duoP hK hH tau lam hκ T m r hb).s2E :=
  lift_s2 _ _ (mp_fstC false κE) (phiC_last hK (show 1 ≤ b by omega) H tau lam)
lemma duoC_dH : (duoC hK hH tau lam hκ T m r hb).dH = (duoP hK hH tau lam hκ T m r hb).dH :=
  lift_Dn _ _ (mp_fstC true (1 / 2)) (phiC_last hK (show 1 ≤ b by omega) H tau lam)
lemma duoC_dE : (duoC hK hH tau lam hκ T m r hb).dE = (duoP hK hH tau lam hκ T m r hb).dE :=
  lift_Dn _ _ (mp_fstC false κE) (phiC_last hK (show 1 ≤ b by omega) H tau lam)

lemma near_C {c ε : ℝ} (h : (duoP hK hH tau lam hκ T m r hb).Near c ε) : (duoC hK hH tau lam hκ T m r hb).Near c ε := by
  constructor
  · rw [duoC_dH, duoC_dE]; exact h.dH_eq
  · rw [duoC_dH]; exact h.dH
  · rw [duoC_dE]; exact h.dE
  · rw [duoC_s2H]; exact h.s2H
  · rw [duoC_s2E]; exact h.s2E
  · rw [duoC_s2E, duoC_dE]; exact h.s2E_dE
  · rw [duoC_s2H]; exact h.s2H_ge
  · rw [duoC_s2E]; exact h.s2E_ge
  · rw [duoC_dE]; exact h.dE_ge

theorem path_of_table {α δ q : ℝ} (h : TablePays.{v} (duoP hK hH tau lam hκ T m r hb) α δ q) :
    PathPays.{v} (duoC hK hH tau lam hκ T m r hb) α δ q := by
  intro 𝒰 _ ν _ C hC hc
  have hb1 : 1 ≤ b := by omega
  have mC : MeasurableSet {w : ((Pt K b → ℝ) × ((Pt K b → Fin T → ℝ) × 𝒰)) × ℝ | (asm H w.1, w.2) ∈ C} :=
    (((measurable_asm H).comp measurable_fst).prodMk measurable_snd) hC
  have e1 := cover_path (m := m) (r := r) (d := (K - 1) * b) hK hb1 H tau lam true (1 / 2) ν hC
  have e2 := width_path (m := m) (r := r) (d := (K - 1) * b) hK hb1 H tau lam false κE ν hC
  have key := h ((Pt K b → Fin T → ℝ) × 𝒰) ((Measure.pi fun _ : Pt K b => gs (Fin T)).prod ν)
    {w | (asm H w.1, w.2) ∈ C} mC (hc.trans_eq e1)
  rw [duoC_dE]
  exact key.trans_eq e2.symm

theorem alike_of_table {ε : ℝ} (h : TableAlike.{v} (duoP hK hH tau lam hκ T m r hb) ε) :
    PathAlike.{v} (duoC hK hH tau lam hκ T m r hb) ε := by
  intro 𝒰 _ ν _ W hW
  have hb1 : 1 ≤ b := by omega
  have e1 := cover_path (m := m) (r := r) (d := (K - 1) * b) hK hb1 H tau lam true (1 / 2) ν (C := Prod.fst ⁻¹' W) (measurable_fst hW)
  have e2 := cover_path (m := m) (r := r) (d := (K - 1) * b) hK hb1 H tau lam false κE ν (C := Prod.fst ⁻¹' W) (measurable_fst hW)
  have key := h ((Pt K b → Fin T → ℝ) × 𝒰) ((Measure.pi fun _ : Pt K b => gs (Fin T)).prod ν) {q | asm H q ∈ W} (measurable_asm H hW)
  refine le_trans (le_of_eq ?_) key
  exact congrArg₂ (fun u w : ℝ => |u - w|) e1 e2

end
end PolyPrice.Train
