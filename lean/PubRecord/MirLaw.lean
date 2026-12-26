import PubRecord.MirCov
import PubRecord.Stat
import PolyPrice.TrainStat
import PolyPrice.VarH
import PolyPrice.Lift
import PolyPrice.TrainLower
/-! # The mirrored population -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train

/-- The `K`-fold procedure after a pointwise change of coordinates of the sample. -/
def pull {Z Z' : Type*} [MeasurableSpace Z] [MeasurableSpace Z'] {K b : ℕ} (A : CVArray Z K b) {ψ : Z' → Z}
    (hψ : Measurable ψ) : CVArray Z' K b where
  φ x k B ζ := A.φ (fun p => ψ (x p)) k B (ψ ζ)
  reads k B B' x x' h h' := by
    funext ζ
    rw [A.reads k B B' (fun p => ψ (x p)) (fun p => ψ (x' p)) h fun p hp hB => congrArg ψ (h' p hp hB)]
  meas k B := (A.meas k B).comp
    ((Measurable.of_eval fun p => hψ.comp ((measurable_pi_apply p).comp measurable_fst)).prodMk (hψ.comp measurable_snd))

section
variable {m r d K b : ℕ}

/-- Changes the sign of the evaluation features and nothing else. -/
def flipB (z : Zp m r d) : Zp m r d := ((z.1.1, (z.1.2.1, fun i j => -z.1.2.2 i j)), z.2)

lemma measurable_flipB : Measurable (flipB : Zp m r d → Zp m r d) := by unfold flipB; fun_prop

/-- The mirrored population: the evaluation features are minus the training features. -/
noncomputable def popM (kap : ℝ) (m r d : ℕ) : Measure (Zp m r d) := (popP true kap m r d).map flipB

instance (kap : ℝ) : IsProbabilityMeasure (popM kap m r d) :=
  (Measure.isProbabilityMeasure_map_iff measurable_flipB.aemeasurable).2 inferInstance

lemma mp_flipB (kap : ℝ) : MeasurePreserving flipB (popP true kap m r d) (popM kap m r d) := ⟨measurable_flipB, rfl⟩

lemma dot_neg_left {ι : Type*} [Fintype ι] (u v : ι → ℝ) : dot (fun i => -u i) v = -dot u v := by simp [NetPrice.dot]

lemma dot_neg_neg {ι : Type*} [Fintype ι] (u v : ι → ℝ) : dot (fun i => -u i) (fun i => -v i) = dot u v := by
  simp [NetPrice.dot]

lemma Yf_flipB (tau : ℝ) (W V : Fs m r d) (z : Zp m r d) : Yf tau W V (flipB z) = Yf tau W (fun i j => -V i j) z := by
  unfold Yf flipB
  simp only [dot_neg_right, dot_neg_left]

lemma SA_neg (tau : ℝ) (W V A : Fs m r d) : SA tau W (fun i j => -V i j) A = SA tau W V A := by
  unfold SA
  simp only [dot_neg_neg]

lemma int_Yf_neg (hd : Bool) (kap tau : ℝ) (W V : Fs m r d) (n : ℕ) :
    ∫ z, Yf tau W (fun i j => -V i j) z ^ n ∂popP hd kap m r d = ∫ z, Yf tau W V z ^ n ∂popP hd kap m r d := by
  rw [int_Yf_pow, int_Yf_pow]
  simp only [SA_neg]

lemma mo_neg {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (h : Mo μ f) : Mo μ fun a => -f a := by
  have h1 := h.cmul (-1)
  simpa only [neg_one_mul] using h1

/-- Score of a fold model on the mirrored population (without `λ p_k`) in the original sample
coordinates. -/
noncomputable def Ym (tau : ℝ) (k : Fin K) (x : Pt K b → Zp m r d) (ζ : Zp m r d) : ℝ := Yx tau k x (flipB ζ)

lemma Ym_eq (tau : ℝ) (k : Fin K) (x : Pt K b → Zp m r d) (ζ : Zp m r d) :
    Ym tau k x ζ = Yf tau (Wx k x) (fun i j => -Vx k x i j) ζ := Yf_flipB _ _ _ _

lemma mo_Ym (kap tau : ℝ) (k : Fin K) : Mo ((sampleLaw K b (popP true kap m r d)).prod (popP true kap m r d))
    fun q => Ym tau k q.1 q.2 := by
  have h : (fun q : (Pt K b → Zp m r d) × Zp m r d => Ym tau k q.1 q.2)
      = fun q => Yf tau (Wx k q.1) (fun i j => -Vx k q.1 i j) q.2 := funext fun q => Ym_eq tau k q.1 q.2
  rw [h]
  exact mo_Yf tau (fun i j => (mo_Wx k i j).fst) (fun i j => (mo_neg (mo_Vx k i j)).fst) (fun i j => (mo_zA i j).snd)
    (fun i j => (mo_zBe i j).snd) (fun h => (mo_zg h).snd) mo_zx.snd

lemma int_Ym (kap tau : ℝ) (k : Fin K) (n : ℕ) :
    ∫ q, Ym tau k q.1 q.2 ^ n ∂((sampleLaw K b (popP true kap m r d)).prod (popP true kap m r d))
      = ∫ q, Yx tau k q.1 q.2 ^ n ∂((sampleLaw K b (popP true kap m r d)).prod (popP true kap m r d)) := by
  rw [integral_prod _ ((mo_Ym kap tau k).pow n).int, integral_prod _ ((mo_Yx tau k).pow n).int]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Ym_eq]
  exact int_Yf_neg true kap tau (Wx k x) (Vx k x) n

lemma Ym_fun (tau : ℝ) (k : Fin K) (x : Pt K b → Zp m r d) : Ym tau k x = Yf tau (Wx k x) (fun i j => -Vx k x i j) :=
  funext fun ζ => Ym_eq tau k x ζ

lemma measurable_comp_snd {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] {F : X → W → ℝ}
    (hF : Measurable fun q : X × W => F q.1 q.2) {ψ : W → W} (hψ : Measurable ψ) :
    Measurable fun q : X × W => F q.1 (ψ q.2) := hF.comp (measurable_fst.prodMk (hψ.comp measurable_snd))

lemma measurable_Ym (tau : ℝ) (k : Fin K) : Measurable fun q : (Pt K b → Zp m r d) × Zp m r d => Ym tau k q.1 q.2 := by
  unfold Ym
  exact measurable_comp_snd (F := Yx tau k) (measurable_Yx tau k) measurable_flipB

lemma loc_Ym (tau : ℝ) (k : Fin K) (x : Pt K b → Zp m r d) (p : Pt K b) (ζ : Zp m r d) (hp : p.1 = k) :
    Ym tau k (Function.update x p ζ) = Ym tau k x := by
  funext z
  unfold Ym
  rw [loc_Yx tau k x p ζ hp]

lemma sym_Ym (kap tau : ℝ) (k : Fin K) (x : Pt K b → Zp m r d) :
    (popP true kap m r d).map (fun ζ => -Ym tau k x ζ) = (popP true kap m r d).map (Ym tau k x) := by
  rw [Ym_fun]
  exact Yf_sym true kap tau _ _

theorem mdl_mir {kap tau lam C₄ ℓ D₀ : ℝ} (M : Mdl (popP true kap m r d) (Yx (K := K) (b := b) tau) (tx lam) C₄ ℓ D₀) :
    Mdl (popP true kap m r d) (Ym (K := K) (b := b) tau) (tx lam) C₄ ℓ D₀ := by
  refine ⟨measurable_Ym tau, M.mt, mo_Ym kap tau, fun k x => ?_, M.ot, loc_Ym tau, sym_Ym kap tau, fun k => ?_, M.t4, M.t2,
    fun k => ?_⟩
  · rw [Ym_fun]; exact mo_Yf_z tau _ _
  · rw [int_Ym]; exact M.Y4 k
  · rw [int_Ym]; exact M.Y2 k

lemma mir_point (hcw : cw K b d = (Lr K b)⁻¹) (tau kap : ℝ) (f : Fl K b m r d) (p : Pt K b) :
    Ym tau p.1 (smp true kap f) (smp true kap f p) = ctr f p - leaf true f p + tau * f.2.2.1 p := by
  rw [Ym_eq, Wx_smp hcw, Vx_smp hcw]
  have e : Yf tau (wk f p.1) (fun i j => -vk f p.1 i j) (smp true kap f p)
      = (√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, (f.2.1 h p * ∏ s, yy f h s p.1 p + ∑ s, -dot (vv f h s p.1) (f.1.2.1 (h, s) p))
        + tau * f.2.2.1 p := by
    unfold Yf
    simp only [dot_neg_left]
    rfl
  rw [e]
  have e2 : leaf true f p = (√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, ∑ s, dot (vv f h s p.1) (f.1.2.1 (h, s) p) := rfl
  have e3 : ctr f p = (√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, f.2.1 h p * ∏ s, yy f h s p.1 p := rfl
  rw [e2, e3]
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, mul_add, mul_neg]
  ring

lemma mir_sum (hb : 1 ≤ b) (f : Fl K b m 1 d) : ∑ p, (ctr f p - leaf true f p) = 0 := by
  have h1 : ∑ p, ctr f p = (√((((1 : ℕ) : ℝ) + 1) * m))⁻¹ * ∑ h, ∑ a, f.2.1 h a * gP (uh f.1 h) a := by
    unfold ctr
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [vr_yy hb]
    rfl
  have h2 : ∑ p, leaf true f p = (√((((1 : ℕ) : ℝ) + 1) * m))⁻¹ * ∑ h, ∑ a,
      f.2.1 h a * ∑ k ∈ univ.filter (fun k : Fin K => k ≠ a.1), gQ (uh f.1 h) a k := by
    unfold leaf
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm, ← vr_leaf2 hb]
    rfl
  have h3 : ∀ (ω : GU K b d 1) (a : Pt K b), gP ω a = ∑ k ∈ univ.filter (fun k : Fin K => k ≠ a.1), gQ ω a k := by
    intro ω a
    simp [gP, gQ, Pp, Qq, ys]
  rw [Finset.sum_sub_distrib, h1, h2]
  simp only [h3, sub_self]

lemma mir_var (hK : 2 ≤ K) (hb : 1 ≤ b) (hcw : cw K b d = (Lr K b)⁻¹) (tau kap : ℝ)
    (hm : MemLp (fun x : Pt K b → Zp m 1 d => ∑ p : Pt K b, Ym tau p.1 x (x p)) 2 (sampleLaw K b (popP true kap m 1 d))) :
    (∫ x, (∑ p : Pt K b, Ym tau p.1 x (x p)) ^ 2 ∂sampleLaw K b (popP true kap m 1 d)) / ((K : ℝ) * b) = tau ^ 2 := by
  have hn := nr_pos hK hb
  have mpS := mp_smp (K := K) (b := b) (m := m) (r := 1) (d := d) true kap
  rw [← PolyPrice.mp_int mpS hm.integrable_sq.aestronglyMeasurable]
  have e : ∀ f : Fl K b m 1 d, ∑ p : Pt K b, Ym tau p.1 (smp true kap f) (smp true kap f p) = tau * ∑ p, f.2.2.1 p := fun f => by
    simp only [mir_point hcw]
    rw [Finset.sum_add_distrib, mir_sum hb f, zero_add, Finset.mul_sum]
  simp only [e]
  have h := vr_G (K := K) (b := b) (m := m) (r := 1) (d := d) (M := fun _ _ _ => 0) (fun _ _ => Mo.const 0) tau
  simp only [zero_mul, Finset.sum_const_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero] at h
  rw [h]
  field_simp

theorem stat_mir (hK : 2 ≤ K) {m : ℕ} (hm : 1 ≤ m) {tau : ℝ} (ht : tau ^ 2 ≤ 1) (lam : ℝ) {kap : ℝ} (hk : kap ^ 2 ≤ 1) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ (b T : ℕ), 1 ≤ b → stp 1 ≤ T → ∀ H : ℝ, 1 ≤ H →
      |((specP H tau lam m 1 ((K - 1) * b) K b).toCV T).s2 (popM kap m 1 ((K - 1) * b)) - tau ^ 2| ≤ (tau ^ 2 + 32 * K * C₄) / H ∧
      |((specP H tau lam m 1 ((K - 1) * b) K b).toCV T).Dn (popM kap m 1 ((K - 1) * b)) - (1 + tau ^ 2)|
        ≤ (1 + tau ^ 2 + 32 * C₄) / H := by
  obtain ⟨C, hC0, hC⟩ := mdl_pop (K := K) (r := 1) hK le_rfl
  have hm4 := one_le_m4
  refine ⟨C4 C lam m 1, by unfold C4; positivity, fun b T hb hT H hH => ?_⟩
  have hH0 : 0 < H := by linarith
  have hd0 : 1 ≤ (K - 1) * b := Nat.mul_pos (by omega) hb
  have hcw := cw_eq hK hb
  have M := mdl_mir (hC m hm tau lam ht b ((K - 1) * b) hb hd0 hcw true kap hk)
  have hφ : ∀ x k ζ, (pull ((specP H tau lam m 1 ((K - 1) * b) K b).toCV T) measurable_flipB).φ x k ∅ ζ
      = sq H (Ym tau k x ζ + tx lam k x) := fun x k ζ => phi_x (K := K) (b := b) (m := m) (d := (K - 1) * b) le_rfl H tau lam hT
        (fun p => flipB (x p)) k (flipB ζ)
  have hM : ∀ x k B ζ, |(pull ((specP H tau lam m 1 ((K - 1) * b) K b).toCV T) measurable_flipB).φ x k B ζ| ≤ H := fun x k B ζ =>
    bdd_x (K := K) (b := b) (m := m) (r := 1) (d := (K - 1) * b) hH0 tau lam T (fun p => flipB (x p)) k B (flipB ζ)
  have h1 := M.s2_near hφ hM hH hK hb
  rw [mir_var hK hb hcw tau kap M.U_L2] at h1
  have h2 := M.Dn_near hφ hM hH hK
  have e1 := lift_s2 ((specP H tau lam m 1 ((K - 1) * b) K b).toCV T)
    (pull ((specP H tau lam m 1 ((K - 1) * b) K b).toCV T) measurable_flipB) (mp_flipB kap) fun _ _ _ => rfl
  have e2 := lift_Dn ((specP H tau lam m 1 ((K - 1) * b) K b).toCV T)
    (pull ((specP H tau lam m 1 ((K - 1) * b) K b).toCV T) measurable_flipB) (mp_flipB kap) fun _ _ _ => rfl
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

lemma mp_smpM (kap : ℝ) : MeasurePreserving (fun (f : Fl K b m r d) p => flipB (smp true kap f p)) (flM K b m r d)
    (sampleLaw K b (popM kap m r d)) := (mp_lift (mp_flipB kap)).comp (mp_smp true kap)

theorem mir_loss_law (hr : 1 ≤ r) (hcw : cw K b d = (Lr K b)⁻¹) (H tau lam kap : ℝ) {T : ℕ} (hT : stp r ≤ T) :
    (sampleLaw K b (popM kap m r d)).map (fun x p => ((specP H tau lam m r d K b).toCV T).loss x p ∅)
      = ((flM K b m r d).map (tabM tau lam kap)).map fun e p => sq H (e p) := by
  rw [← (mp_smpM (K := K) (b := b) (m := m) (r := r) (d := d) kap).map_eq,
    Measure.map_map (measurable_tblx _) (mp_smpM kap).measurable, Measure.map_map (measurable_sqv H) (measurable_tabM tau lam kap)]
  refine congrArg (fun g => Measure.map g _) (funext fun f => funext fun p => ?_)
  show ((specP H tau lam m r d K b).toCV T).φ (fun p => flipB (smp true kap f p)) p.1 ∅ (flipB (smp true kap f p)) = sq H (tabM tau lam kap f p)
  rw [phi_x hr H tau lam hT]
  congr 1
  show Ym tau p.1 (smp true kap f) (smp true kap f p) + tx lam p.1 (smp true kap f) = _
  rw [mir_point hcw, tx_smp]
  rfl

theorem mir_tables {K : ℕ} (hK : 2 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ tau : ℝ, 0 < tau → ∀ m b T : ℕ, 1 ≤ m → 1 ≤ b → stp 1 ≤ T → ∀ H : ℝ,
    TVLe ((sampleLaw K b (popM (1 / 2) m 1 ((K - 1) * b))).map
        fun x p => ((specP H tau (2 / tau) m 1 ((K - 1) * b) K b).toCV T).loss x p ∅)
      ((sampleLaw K b (popP false (1 / 4) m 1 ((K - 1) * b))).map
        fun x p => ((specP H tau (2 / tau) m 1 ((K - 1) * b) K b).toCV T).loss x p ∅) (C / √m) := by
  obtain ⟨C, hC0, hC⟩ := mir_flat hK
  refine ⟨C, hC0, fun tau ht m b T hm hb hT H => ?_⟩
  have hcw := cw_eq (K := K) (b := b) hK hb
  have h := (hC tau ht m b ((K - 1) * b) hm hb le_rfl).map (measurable_sqv H)
  have mt := measurable_tabP (K := K) (m := m) (r := 1) (d := (K - 1) * b) (b := b) false tau (2 / tau) (1 / 4)
  have e2 : (sampleLaw K b (popP false (1 / 4) m 1 ((K - 1) * b))).map
        (fun x p => ((specP H tau (2 / tau) m 1 ((K - 1) * b) K b).toCV T).loss x p ∅)
      = ((flM K b m 1 ((K - 1) * b)).map (tab false tau (2 / tau) (1 / 4))).map fun e p => sq H (e p) := by
    rw [← (mp_smp (K := K) (b := b) (m := m) (r := 1) (d := (K - 1) * b) false (1 / 4)).map_eq,
      Measure.map_map (measurable_tblx _) (measurable_smp false (1 / 4)), Measure.map_map (measurable_sqv H) mt]
    exact congrArg (fun g => Measure.map g _)
      (funext fun f => funext fun p => loss_eq le_rfl hcw H tau (2 / tau) false (1 / 4) hT f p)
  rw [mir_loss_law le_rfl hcw H tau (2 / tau) (1 / 2) hT, e2]
  exact h

end
end PubRecord
