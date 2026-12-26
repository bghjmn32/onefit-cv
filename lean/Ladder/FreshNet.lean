import Ladder.FreshCore
import PolyPrice.TrainStat
/-! # The losses of the final models at fresh points, for the pair of populations of the lower bound

`fresh_near`: the losses of the `K` final models at `q` labelled fresh points, jointly with the whole training sample, are within
`√(q C / m) + O(q |λ| / √n)` in total variation of a law under which they are independent of the sample; the law of the losses is the same
one on the hard and on the easy population. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

namespace Ladder.Fresh
open PriceOfTable
open NetPrice CVNet PolyPrice PolyPrice.Train

section
variable {K b m r d q : ℕ}

/-- What the scores at the fresh points read, rebuilt from fresh features, label noise and noise. -/
def rb (s : ((Fin q → Sl m r → Fin d → ℝ) × (Fin q → ℝ)) × (Fin q × Nz m r d → ℝ)) (j : Fin q) : Rd m r d :=
  (s.1.1 j, ((fun σ i => s.2 (j, Sum.inr (σ, i))), ((fun h => s.2 (j, Sum.inl h)), s.1.2 j)))

lemma mp_rb : MeasurePreserving (rb : ((Fin q → Sl m r → Fin d → ℝ) × (Fin q → ℝ)) × (Fin q × Nz m r d → ℝ) → Fin q → Rd m r d)
    (((Measure.pi fun _ : Fin q => frA m r d).prod (gs (Fin q))).prod (gs (Fin q × Nz m r d)))
    (Measure.pi fun _ : Fin q => (FM m r d).prod (ncM m r d)) := by
  have b0 := measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ (Sl m r × Fin d) => gaussianReal 0 1)
  have b1 : MeasurePreserving (fun y : Nz m r d → ℝ => ((fun (σ : Sl m r) (i : Fin d) => y (Sum.inr (σ, i))), fun h => y (Sum.inl h)))
      (gs (Nz m r d)) ((FM m r d).prod (gs (Fin m))) :=
    ((mp_curry (ι := Sl m r) (κ := Fin d) (gaussianReal 0 1)).prod (MeasurePreserving.id (gs (Fin m)))).comp (Measure.measurePreserving_swap.comp b0)
  have c1 := mp_curry (ι := Fin q) (κ := Nz m r d) (gaussianReal 0 1)
  have c2 := (measurePreserving_pi (fun _ : Fin q => gs (Nz m r d)) (fun _ => (FM m r d).prod (gs (Fin m))) fun _ => b1).comp c1
  have z1 := mp_zip (S := Fin q) (frA m r d) (gaussianReal 0 1)
  have z2 := (mp_zip (S := Fin q) ((frA m r d).prod (gaussianReal 0 1)) ((FM m r d).prod (gs (Fin m)))).comp (z1.prod c2)
  have a1 := measurePreserving_prodAssoc (frA m r d) (gaussianReal 0 1) ((FM m r d).prod (gs (Fin m)))
  have a2 := (measurePreserving_prodAssoc (FM m r d) (gs (Fin m)) (gaussianReal 0 1)).comp
    (Measure.measurePreserving_swap (μ := gaussianReal 0 1) (ν := (FM m r d).prod (gs (Fin m))))
  have a3 := ((MeasurePreserving.id (frA m r d)).prod a2).comp a1
  exact (measurePreserving_pi (fun _ : Fin q => ((frA m r d).prod (gaussianReal 0 1)).prod ((FM m r d).prod (gs (Fin m))))
    (fun _ => (FM m r d).prod (ncM m r d)) fun _ => a3).comp z2

/-- The training sample and the fresh points, as the scores read them. -/
lemma mp_core (hd : Bool) (kap : ℝ) : MeasurePreserving
    (fun s : Bs K b m r d q × (Fin q × Nz m r d → ℝ) => (smp hd kap s.1.1, rb (s.1.2, s.2)))
    ((bsM K b m r d q).prod (gs (Fin q × Nz m r d)))
    ((CVNet.sampleLaw K b (popP hd kap m r d)).prod (Measure.pi fun _ : Fin q => (FM m r d).prod (ncM m r d))) :=
  ((mp_smp hd kap).prod mp_rb).comp (measurePreserving_prodAssoc _ _ _)

/-- The losses at the fresh points, as functions of the sample and of what the scores read. -/
noncomputable def lossR (H tau lam : ℝ) (s : (Pt K b → Zp m r d) × (Fin q → Rd m r d)) (k : Fin K) (j : Fin q) : ℝ :=
  sq H (Yc tau (Wx k s.1) (Vx k s.1) (s.2 j) + tx lam k s.1)

/-- The score of model `k` at the fresh point `j` is the linear form of `cfN` plus label noise plus the shift. -/
lemma score_eq (hcw : cw K b d = (Lr K b)⁻¹) (hd : Bool) (kap tau : ℝ) (x : Bs K b m r d q) (y : Fin q × Nz m r d → ℝ) (k : Fin K) (j : Fin q) :
    Yc tau (Wx k (smp hd kap x.1)) (Vx k (smp hd kap x.1)) (rb (x.2, y) j) = dot (blk (cfN x) (k, j)) y + tau * x.2.2 j := by
  rw [Wx_smp hcw, Vx_smp hcw, dot_blk]
  unfold Yc
  congr 1
  rw [Fintype.sum_sum_type]
  unfold cfN rb an
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun h _ => ?_
    show _ * (_ * ∏ s, dot (wv (cw K b d) (x.1.1.2.1 (h, s)) k) (x.2.1 j (h, s))) = _
    ring
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    show _ * dot (vv x.1 h s k) _ = _
    unfold NetPrice.dot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma measurable_YcR (tau : ℝ) (k : Fin K) (j : Fin q) :
    Measurable fun s : (Pt K b → Zp m r d) × (Fin q → Rd m r d) => Yc tau (Wx k s.1) (Vx k s.1) (s.2 j) := by
  have mW : ∀ i, Measurable fun s : (Pt K b → Zp m r d) × (Fin q → Rd m r d) => Wx k s.1 i := fun i =>
    (measurable_pi_apply i).comp ((measurable_Wx k).comp measurable_fst)
  have mV : ∀ i, Measurable fun s : (Pt K b → Zp m r d) × (Fin q → Rd m r d) => Vx k s.1 i := fun i =>
    (measurable_pi_apply i).comp ((measurable_Vx k).comp measurable_fst)
  have mj : Measurable fun s : (Pt K b → Zp m r d) × (Fin q → Rd m r d) => s.2 j := (measurable_pi_apply j).comp measurable_snd
  have mA : ∀ i, Measurable fun s : (Pt K b → Zp m r d) × (Fin q → Rd m r d) => (s.2 j).1 i := fun i => (measurable_pi_apply i).comp (measurable_fst.comp mj)
  have mB : ∀ i, Measurable fun s : (Pt K b → Zp m r d) × (Fin q → Rd m r d) => (s.2 j).2.1 i := fun i =>
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp mj))
  have mg : ∀ h, Measurable fun s : (Pt K b → Zp m r d) × (Fin q → Rd m r d) => (s.2 j).2.2.1 h := fun h =>
    (measurable_pi_apply h).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp mj)))
  have mx : Measurable fun s : (Pt K b → Zp m r d) × (Fin q → Rd m r d) => (s.2 j).2.2.2 := measurable_snd.comp (measurable_snd.comp (measurable_snd.comp mj))
  have m5 : Measurable fun s : (Pt K b → Zp m r d) × (Fin q → Rd m r d) => ∑ h, ((s.2 j).2.2.1 h * ∏ u, dot (Wx k s.1 (h, u)) ((s.2 j).1 (h, u))
      + ∑ u, dot (Vx k s.1 (h, u)) ((s.2 j).2.1 (h, u))) := Finset.measurable_fun_sum _ fun h _ =>
    ((mg h).mul (Finset.measurable_fun_prod _ fun u _ => measurable_dot₂ (mW _) (mA _))).add
      (Finset.measurable_fun_sum _ fun u _ => measurable_dot₂ (mV _) (mB _))
  exact (m5.const_mul _).add (mx.const_mul _)

lemma measurable_lossR (H tau lam : ℝ) :
    Measurable fun s : (Pt K b → Zp m r d) × (Fin q → Rd m r d) => lossR (K := K) (b := b) (q := q) H tau lam s :=
  Measurable.of_eval fun k => Measurable.of_eval fun j =>
    (measurable_sq H).comp ((measurable_YcR tau k j).add ((measurable_tx lam k).comp measurable_fst))

lemma phi_lossR (hr : 1 ≤ r) (H tau lam : ℝ) {T : ℕ} (hT : stp r ≤ T) (x : Pt K b → Zp m r d) (z : Fin q → Zp m r d) (k : Fin K) (j : Fin q) :
    ((specP H tau lam m r d K b).toCV T).φ x k ∅ (z j) = lossR H tau lam (x, fun j => prj (z j)) k j := by
  rw [phi_x hr H tau lam hT]
  unfold lossR Yx
  rw [Yf_eq]

/-- The shift that the training labels cause. -/
noncomputable def shT (lam : ℝ) (hd : Bool) (kap : ℝ) (x : Bs K b m r d q) (k : Fin K) : ℝ := tx lam k (smp hd kap x.1)

/-- Add the label noise, squash, and rebuild the training sample. -/
noncomputable def sqG (H tau : ℝ) (hd : Bool) (kap : ℝ) (s : Bs K b m r d q × (Fin K × Fin q → ℝ)) : (Pt K b → Zp m r d) × (Fin K → Fin q → ℝ) :=
  (smp hd kap s.1.1, fun k j => sq H (s.2 (k, j) + tau * s.1.2.2 j))

lemma measurable_shT (lam : ℝ) (hd : Bool) (kap : ℝ) : Measurable (shT lam hd kap : Bs K b m r d q → Fin K → ℝ) :=
  Measurable.of_eval fun k => (measurable_tx lam k).comp ((measurable_smp hd kap).comp measurable_fst)

lemma measurable_sqG (H tau : ℝ) (hd : Bool) (kap : ℝ) :
    Measurable (sqG H tau hd kap : Bs K b m r d q × (Fin K × Fin q → ℝ) → (Pt K b → Zp m r d) × (Fin K → Fin q → ℝ)) := by
  refine ((measurable_smp hd kap).comp (measurable_fst.comp measurable_fst)).prodMk (Measurable.of_eval fun k => Measurable.of_eval fun j => ?_)
  exact (measurable_sq H).comp (((measurable_pi_apply (k, j)).comp measurable_snd).add
    (((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).const_mul _))

lemma core_lossR (hcw : cw K b d = (Lr K b)⁻¹) (H tau lam : ℝ) (hd : Bool) (kap : ℝ) (x : Bs K b m r d q) (y : Fin q × Nz m r d → ℝ) :
    sqG H tau hd kap (x, fun a : Fin K × Fin q => dot (blk (cfN x) a) y + shT lam hd kap x a.1)
      = (smp hd kap x.1, lossR H tau lam (smp hd kap x.1, rb (x.2, y))) := by
  unfold sqG
  refine Prod.ext rfl (funext fun k => funext fun j => ?_)
  show sq H (dot (blk (cfN x) (k, j)) y + shT lam hd kap x k + tau * x.2.2 j) = lossR H tau lam (smp hd kap x.1, rb (x.2, y)) k j
  unfold lossR
  rw [score_eq hcw]
  unfold shT
  congr 1; ring

/-- The law of (training sample, losses at the fresh points). -/
lemma law_actual (hr : 1 ≤ r) (hcw : cw K b d = (Lr K b)⁻¹) (H tau lam : ℝ) {T : ℕ} (hT : stp r ≤ T) (hd : Bool) (kap : ℝ) :
    ((CVNet.sampleLaw K b (popP hd kap m r d)).prod (Measure.pi fun _ : Fin q => popP hd kap m r d)).map
      (fun s => (s.1, fun k j => ((specP H tau lam m r d K b).toCV T).φ s.1 k ∅ (s.2 j)))
      = ((bsM K b m r d q).prod (gs (Fin q × Nz m r d))).map
        fun s => sqG H tau hd kap (s.1, fun a : Fin K × Fin q => dot (blk (cfN s.1) a) s.2 + shT lam hd kap s.1 a.1) := by
  have mL : Measurable fun s : (Pt K b → Zp m r d) × (Fin q → Rd m r d) => (s.1, lossR (K := K) (b := b) (q := q) H tau lam s) :=
    measurable_fst.prodMk (measurable_lossR H tau lam)
  have mp1 : MeasurePreserving (fun s : (Pt K b → Zp m r d) × (Fin q → Zp m r d) => (s.1, fun j => prj (s.2 j)))
      ((CVNet.sampleLaw K b (popP hd kap m r d)).prod (Measure.pi fun _ : Fin q => popP hd kap m r d))
      ((CVNet.sampleLaw K b (popP hd kap m r d)).prod (Measure.pi fun _ : Fin q => (FM m r d).prod (ncM m r d))) :=
    (MeasurePreserving.id _).prod (measurePreserving_pi _ _ fun _ => mp_prj hd kap)
  have e1 : (fun s : (Pt K b → Zp m r d) × (Fin q → Zp m r d) => (s.1, fun k j => ((specP H tau lam m r d K b).toCV T).φ s.1 k ∅ (s.2 j)))
      = (fun s => (s.1, lossR (K := K) (b := b) (q := q) H tau lam s)) ∘ fun s => (s.1, fun j => prj (s.2 j)) :=
    funext fun s => Prod.ext rfl (funext fun k => funext fun j => phi_lossR hr H tau lam hT s.1 s.2 k j)
  have e2 : (fun s : Bs K b m r d q × (Fin q × Nz m r d → ℝ) =>
        sqG H tau hd kap (s.1, fun a : Fin K × Fin q => dot (blk (cfN s.1) a) s.2 + shT lam hd kap s.1 a.1))
      = (fun s => (s.1, lossR (K := K) (b := b) (q := q) H tau lam s)) ∘ fun s => (smp hd kap s.1.1, rb (s.1.2, s.2)) :=
    funext fun s => core_lossR hcw H tau lam hd kap s.1 s.2
  rw [e1, e2, ← Measure.map_map mL mp1.measurable, ← Measure.map_map mL (mp_core hd kap).measurable, mp1.map_eq, (mp_core hd kap).map_eq]

/-- The reference losses. -/
noncomputable def rhoR {n : ℕ} (w : ℝ) (B : Fin n → Fin K → ℝ) (H tau : ℝ) (s : (Fin q → ℝ) × (Fin q × (Fin K ⊕ Fin n) → ℝ)) (k : Fin K) (j : Fin q) : ℝ :=
  sq H (dot (blk (refC w B) (k, j)) s.2 + tau * s.1 j)

lemma measurable_rhoR {n : ℕ} (w : ℝ) (B : Fin n → Fin K → ℝ) (H tau : ℝ) :
    Measurable (rhoR w B H tau : (Fin q → ℝ) × (Fin q × (Fin K ⊕ Fin n) → ℝ) → Fin K → Fin q → ℝ) :=
  Measurable.of_eval fun _k => Measurable.of_eval fun j => (measurable_sq H).comp
    (((measurable_dot _).comp measurable_snd).add (((measurable_pi_apply j).comp measurable_fst).const_mul _))

lemma law_ref {n : ℕ} (w : ℝ) (B : Fin n → Fin K → ℝ) (H tau : ℝ) (hd : Bool) (kap : ℝ) :
    (CVNet.sampleLaw K b (popP hd kap m r d)).prod (((gs (Fin q)).prod (gs (Fin q × (Fin K ⊕ Fin n)))).map (rhoR w B H tau))
      = ((bsM K b m r d q).prod (gs (Fin q × (Fin K ⊕ Fin n)))).map
        fun s => sqG H tau hd kap (s.1, fun a : Fin K × Fin q => dot (blk (refC w B) a) s.2) := by
  have mp2 : MeasurePreserving (fun s : Bs K b m r d q × (Fin q × (Fin K ⊕ Fin n) → ℝ) => (smp hd kap s.1.1, (s.1.2.2, s.2)))
      ((bsM K b m r d q).prod (gs (Fin q × (Fin K ⊕ Fin n))))
      ((CVNet.sampleLaw K b (popP hd kap m r d)).prod ((gs (Fin q)).prod (gs (Fin q × (Fin K ⊕ Fin n))))) :=
    ((mp_smp hd kap).prod ((measurePreserving_snd (μ := Measure.pi fun _ : Fin q => frA m r d) (ν := gs (Fin q))).prod
      (MeasurePreserving.id _))).comp (measurePreserving_prodAssoc _ _ _)
  have e3 : (fun s : Bs K b m r d q × (Fin q × (Fin K ⊕ Fin n) → ℝ) => sqG H tau hd kap (s.1, fun a : Fin K × Fin q => dot (blk (refC w B) a) s.2))
      = (Prod.map id (rhoR w B H tau)) ∘ fun s => (smp hd kap s.1.1, (s.1.2.2, s.2)) := funext fun s => rfl
  rw [e3, ← Measure.map_map (measurable_id.prodMap (measurable_rhoR w B H tau)) mp2.measurable, mp2.map_eq,
    ← Measure.map_prod_map _ _ measurable_id (measurable_rhoR w B H tau), Measure.map_id]

/-- **The losses of the final models at fresh points are nearly independent of the training sample**, with the same reference law on the
hard and on the easy population. -/
theorem fresh_near (hK : 2 ≤ K) (hr : 1 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m b : ℕ, 1 ≤ m → 1 ≤ b → ∀ (q : ℕ) (H tau lam : ℝ) (T : ℕ), stp r ≤ T →
    ∃ R : Measure (Fin K → Fin q → ℝ), IsProbabilityMeasure R ∧ ∀ (hd : Bool) (kap : ℝ), kap ^ 2 ≤ 1 →
      TVLe (((CVNet.sampleLaw K b (popP hd kap m r ((K - 1) * b))).prod (Measure.pi fun _ : Fin q => popP hd kap m r ((K - 1) * b))).map
          fun s => (s.1, fun k j => ((specP H tau lam m r ((K - 1) * b) K b).toCV T).φ s.1 k ∅ (s.2 j)))
        ((CVNet.sampleLaw K b (popP hd kap m r ((K - 1) * b))).prod R)
        (√(q * C / m) + q * ((√(wLow K r))⁻¹ * (K * √(2 * lam ^ 2 / ((K : ℝ) * b))))) := by
  obtain ⟨C, hC0, hC⟩ := near_ref (K := K) (r := r) hK hr
  refine ⟨C, hC0, fun m b hm hb q H tau lam T hT => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (K - 1) * b := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by
    have : 1 ≤ K - 1 := by omega
    rw [hd]; exact Nat.mul_pos this hb
  have hcw : cw K b d = (Lr K b)⁻¹ := by rw [hd]; exact cw_eq hK hb
  rw [← hd]
  obtain ⟨n, B, hB⟩ := hC m b d hm hb hd1 q
  have hn := nr_pos hK hb
  refine ⟨((gs (Fin q)).prod (gs (Fin q × (Fin K ⊕ Fin n)))).map (rhoR (wLow K r) B H tau),
    (Measure.isProbabilityMeasure_map_iff (measurable_rhoR _ B H tau).aemeasurable).2 inferInstance, fun hh kap hkap => ?_⟩
  have mpt : MeasurePreserving (fun x : Bs K b m r d q => smp hh kap x.1) (bsM K b m r d q) (CVNet.sampleLaw K b (popP hh kap m r d)) :=
    (mp_smp hh kap).comp measurePreserving_fst
  have moT : ∀ k, Mo (bsM K b m r d q) (fun x => shT lam hh kap x k) := fun k => (mo_tx hkap lam k).comp mpt
  have hT1 : ∀ k, ∫ x, |shT lam hh kap x k| ∂bsM K b m r d q ≤ √(2 * lam ^ 2 / ((K : ℝ) * b)) := by
    intro k
    have h1 := (tx_mom (m := m) (r := r) (d := d) (hd := hh) hK hb hkap lam k).1
    have h2 : ∫ x, shT lam hh kap x k ^ 2 ∂bsM K b m r d q = ∫ x, tx lam k x ^ 2 ∂CVNet.sampleLaw K b (popP hh kap m r d) :=
      mp_int mpt ((mo_tx hkap lam k).pow 2).aes
    have h3 := (integral_sqrt_le (bsM K b m r d q) ((moT k).pow 2).int fun x => sq_nonneg _).2
    simp only [Real.sqrt_sq_eq_abs] at h3
    refine h3.trans (Real.sqrt_le_sqrt ?_)
    rw [h2, le_div_iff₀ hn, mul_comm]
    exact h1
  have mU : Measurable fun s : Bs K b m r d q × (Fin q × Nz m r d → ℝ) =>
      (s.1, fun a : Fin K × Fin q => dot (blk (cfN s.1) a) s.2 + shT lam hh kap s.1 a.1) :=
    measurable_fst.prodMk (Measurable.of_eval fun a => ((measurable_pi_apply a).comp (measurable_snd.comp (measurable_blkN (K := K)))).add
      ((measurable_pi_apply a.1).comp ((measurable_shT lam hh kap).comp measurable_fst)))
  have key := (hB (shT lam hh kap) (measurable_shT lam hh kap) fun k => (moT k).int).map (measurable_sqG H tau hh kap)
  rw [Measure.map_map (measurable_sqG H tau hh kap) mU, Measure.map_map (measurable_sqG H tau hh kap) (measurable_blkR _ B)] at key
  rw [law_actual hr hcw H tau lam hT hh kap, law_ref (wLow K r) B H tau hh kap]
  refine key.mono (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)))
  refine (Finset.sum_le_sum fun k _ => hT1 k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end
end Ladder.Fresh
