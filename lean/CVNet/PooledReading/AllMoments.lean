import CVNet.PooledReading.Averages
import CVNet.ReadTan
/-! # Integrability of moments of all orders -/

open MeasureTheory Finset

namespace CVNet
universe u v
variable {κ : Const}

namespace Pooled
open ScoreAux

section Gen
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ}

theorem am_of_bm (hf : BM f) : AM μ f := ⟨hf.1, fun q => ((hf.abs).pow q).integrable⟩

theorem am_sub (hf : AM μ f) (hg : AM μ g) : AM μ (fun x => f x - g x) := by
  have h := hf.add (hg.const_mul (-1))
  refine (funext fun x => ?_ : (fun x => f x + -1 * g x) = fun x => f x - g x) ▸ h
  ring

theorem am_div (hf : AM μ f) (c : ℝ) : AM μ (fun x => f x / c) := by
  have h := hf.const_mul c⁻¹
  refine (funext fun x => ?_ : (fun x => c⁻¹ * f x) = fun x => f x / c) ▸ h
  rw [div_eq_inv_mul]

theorem abs_le_of_sq (hf : AM μ f) {s : ℝ} (hs : 0 < s) :
    ∫ x, |f x| ∂μ ≤ (s * ∫ x, f x ^ 2 ∂μ + 1 / s) / 2 := by
  have i2 : Integrable (fun x => s * f x ^ 2) μ := (hf.pow 2).integrable.const_mul s
  have h : ∫ x, |f x| ∂μ ≤ ∫ x, (s * f x ^ 2 + 1 / s) / 2 ∂μ := by
    refine integral_mono hf.abs.integrable ((i2.add (integrable_const _)).div_const 2) fun x => ?_
    show |f x| ≤ (s * f x ^ 2 + 1 / s) / 2
    have h1 : 0 ≤ (s * |f x| - 1) ^ 2 / s := by positivity
    have h2 : (s * |f x| - 1) ^ 2 / s = s * f x ^ 2 + 1 / s - 2 * |f x| := by
      rw [← sq_abs (f x)]; field_simp; ring
    linarith
  rw [integral_div, integral_add i2 (integrable_const _), integral_const_mul] at h
  simpa using h

theorem abs_sum_le {ι : Type*} (s : Finset ι) {F : ι → X → ℝ} (hF : ∀ i ∈ s, AM μ (F i)) :
    ∫ x, |∑ i ∈ s, F i x| ∂μ ≤ ∑ i ∈ s, ∫ x, |F i x| ∂μ := by
  have i1 : ∀ i ∈ s, Integrable (fun x => |F i x|) μ := fun i hi => (hF i hi).abs.integrable
  rw [← integral_finsetSum _ i1]
  exact integral_mono (AM.sum s hF).abs.integrable (integrable_finsetSum _ i1)
    fun x => Finset.abs_sum_le_sum_abs _ _

end Gen

theorem am_of_dom {ι : Inst.{u} κ → Type v} {X : (I : Inst.{u} κ) → ι I → I.Ω → ℝ} {a : ℝ} (h : Dom X a)
    (I : Inst.{u} κ) (i : ι I) (hm : Measurable (X I i)) : AM I.law (X I i) := by
  refine ⟨hm, fun q => ?_⟩
  obtain ⟨C, hC⟩ := h q 1 one_pos
  obtain ⟨W, hW, hb, hI⟩ := hC I i
  refine ⟨((hm.abs).pow_const q).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc ∫⁻ x, ‖|X I i x| ^ q‖ₑ ∂I.law ≤ ∫⁻ x, W x ^ q ∂I.law := by
        refine lintegral_mono fun x => ?_
        rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_pow (abs_nonneg _)]
        exact pow_le_pow_left (hb x) q
    _ ≤ _ := hI
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

variable (I : Inst.{u} κ)

theorem one_le_b_real : (1 : ℝ) ≤ I.b := by exact_mod_cast le_trans one_le_two I.two_le_b

theorem dtil_same (w : ℝ) (all : Bool) (x : I.Ω) (a : Fin κ.K → Finset (Fin I.b)) {i j : Pt κ.K I.b}
    (h : i.1 = j.1) : I.S.dtil κ.T w all x a i j = 0 := by
  unfold GDSpec.dtil; exact ite_eq_left h

theorem am_dtil (q : SrcIx I) {i j : Pt κ.K I.b} (hi : i ∈ srcPts q.a) (hj : j ∈ srcPts q.a) :
    AM I.law fun x : I.Ω => I.S.dtil κ.T q.w q.all x q.a i j := by
  by_cases h : i.1 = j.1
  · have e : (fun x : I.Ω => I.S.dtil κ.T q.w q.all x q.a i j) = fun _ => 0 :=
      funext fun x => dtil_same I q.w q.all x q.a h
    rw [e]; exact AM.const 0
  · exact am_of_dom dtil_dom I ⟨q, ⟨(i, j), h, hi, hj⟩⟩ (measurable_dtil I q.w q.all q.a i j)

theorem am_del (i j : Pt κ.K I.b) : AM I.law fun x : I.Ω => I.cv.delTable x i j :=
  am_of_bm (I.cv.bm_delTable (cond_bdd κ I) i j)

theorem am_Dhat : AM I.law fun x : I.Ω => I.cv.Dhat x := am_of_bm (I.cv.bm_Dhat (cond_bdd κ I))

theorem am_Qform : AM I.law fun x : I.Ω => Qform (I.cv.delTable x) := by
  unfold Qform
  refine am_div (AM.sum _ fun p _ => AM.sum _ fun q _ => ?_) _
  by_cases h : p.1 = q.1
  · simp only [h, ite_true]; exact AM.const 0
  · simp only [h, ite_false]; exact (am_del I p q).mul (am_del I q p)

/-- Sampled version `Q_A(d)` of the two-way product sum of the true differences. -/
noncomputable def QA (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (x : I.Ω) : ℝ :=
  ((I.b : ℝ) / h) ^ 2 * (∑ i ∈ srcPts a, ∑ j ∈ srcPts a,
    if i.1 = j.1 then 0 else I.cv.delTable x i j * I.cv.delTable x j i) / ((κ.K : ℝ) * I.b)

theorem am_QA (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) : AM I.law fun x : I.Ω => QA I h a x := by
  unfold QA
  refine am_div (AM.const_mul (AM.sum _ fun p _ => AM.sum _ fun q _ => ?_) _) _
  by_cases h : p.1 = q.1
  · simp only [h, ite_true]; exact AM.const 0
  · simp only [h, ite_false]; exact (am_del I p q).mul (am_del I q p)

theorem am_Chat (q : SrcIx I) : AM I.law fun x : I.Ω => I.S.Chat κ.T q.h q.w q.all x q.a := by
  unfold GDSpec.Chat
  exact am_div (AM.const_mul (AM.sum _ fun i hi => AM.sum _ fun j hj =>
    (am_dtil I q hi hj).mul (am_dtil I q hj hi)) _) _

theorem am_ChatSign (q : SrcIx I) (e : Pt κ.K I.b → Bool) :
    AM I.law fun x : I.Ω => I.S.ChatSign κ.T q.h q.w q.all x q.a e := by
  unfold GDSpec.ChatSign
  exact am_div (AM.const_mul (AM.sum _ fun i hi =>
    (AM.sum _ fun j hj => (am_dtil I q hi hj).const_mul _).mul
      (AM.sum _ fun j hj => (am_dtil I q hj hi).const_mul _)) _) _

theorem am_Vtr (q : SrcIx I) (e : Pt κ.K I.b → Bool) :
    AM I.law fun x : I.Ω => I.Vtr q.h q.w q.all q.a e x := (am_Dhat I).add (am_ChatSign I q e)

end Pooled
end CVNet
