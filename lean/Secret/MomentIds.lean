import Secret.MomentParts
/-! # Exact formulas for the two variances of the linear margin loss -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_self_nonneg measurable_dot₂)
open scoped ENNReal NNReal

namespace Secret
variable {K b d : ℕ}

theorem measurable_wh0 (hard : Bool) (e0 : ℝ) (κ : ℕ) (k : Fin K) :
    Measurable fun q : Secrets K d × (Pt K b → Raw d) => wh0 hard e0 κ q.1 q.2 k := by
  have h := Measurable.wvec (K := K) (b := b) (d := d) hard e0 κ (h := fun q : Secrets K d × (Pt K b → Raw d) => q.1)
    (x := fun q => shift q.1.2 q.2) measurable_fst measurable_data
  exact measurable_pi_iff.1 h k

theorem measurable_len (hard : Bool) (e0 : ℝ) (κ : ℕ) (k : Fin K) :
    Measurable fun q : Secrets K d × (Pt K b → Raw d) => dot (wh0 hard e0 κ q.1 q.2 k) (wh0 hard e0 κ q.1 q.2 k) :=
  measurable_dot₂ (measurable_wh0 hard e0 κ k) (measurable_wh0 hard e0 κ k)

theorem measurable_xib (k : Fin K) : Measurable fun ξ : Pt K b → Raw d => xib ξ k := by unfold xib; fun_prop

theorem measurable_Yk (hard : Bool) (e0 : ℝ) (κ : ℕ) (k : Fin K) :
    Measurable fun q : Secrets K d × (Pt K b → Raw d) => Yk hard e0 κ q.1 q.2 k :=
  measurable_dot₂ ((measurable_xib k).comp measurable_snd) (measurable_wh0 hard e0 κ k)

section Fixed
variable (hard : Bool) (e0 : ℝ) (κ : ℕ) (h : Secrets K d)

theorem measurable_shift1 (v : Fin d → ℝ) : Measurable fun ξ : Pt K b → Raw d => shift v ξ :=
  measurable_shift.comp (measurable_const.prodMk measurable_id)

theorem measurable_wvec1 : Measurable fun x : Pt K b → Raw d => wvec hard e0 κ h x :=
  Measurable.wvec hard e0 κ (h := fun _ => h) (x := fun x => x) measurable_const measurable_id

theorem DnW_eq : DnW (K := K) (b := b) (fun x => x) (meanOf h.2) (wvec hard e0 κ h)
    = (∑ k, ∫ ξ : Pt K b → Raw d, dot (wh0 hard e0 κ h ξ k) (wh0 hard e0 κ h ξ k) ∂sampleLaw K b (pop 0)) / K := by
  have key : ∀ k : Fin K, ∫ x : Pt K b → Raw d, dot (wvec hard e0 κ h x k) (wvec hard e0 κ h x k) ∂sampleLaw K b (pop (meanOf h.2))
      = ∫ ξ : Pt K b → Raw d, dot (wh0 hard e0 κ h ξ k) (wh0 hard e0 κ h ξ k) ∂sampleLaw K b (pop 0) := fun k => by
    have m0 : Measurable fun x : Pt K b → Raw d => wvec hard e0 κ h x k := measurable_pi_iff.1 (measurable_wvec1 hard e0 κ h) k
    have m1 : Measurable fun x : Pt K b → Raw d => dot (wvec hard e0 κ h x k) (wvec hard e0 κ h x k) := measurable_dot₂ m0 m0
    rw [sampleLaw_eq_map]
    exact integral_map (measurable_shift1 h.2).aemeasurable m1.aestronglyMeasurable
  have e : DnW (K := K) (b := b) (fun x => x) (meanOf h.2) (wvec hard e0 κ h)
      = (∑ k, ∫ x : Pt K b → Raw d, dot (wvec hard e0 κ h x k) (wvec hard e0 κ h x k) ∂sampleLaw K b (pop (meanOf h.2))) / K := by
    unfold DnW
    simp only [var_linear]
  rw [e, Finset.sum_congr rfl fun k _ => key k]

theorem s2W_eq (hb : 0 < (K : ℝ) * b) : s2W (K := K) (b := b) (fun x => x) (meanOf h.2) (wvec hard e0 κ h)
    = ∫ ξ : Pt K b → Raw d, (∑ k, Yk hard e0 κ h ξ k) ^ 2 ∂sampleLaw K b (pop 0) := by
  unfold s2W
  rw [← integral_const_mul]
  have e1 : ∀ x : Pt K b → Raw d, (K : ℝ) * b * (RhatW (fun x => x) x (wvec hard e0 κ h x) - RbarW (fun x => x) (meanOf h.2) (wvec hard e0 κ h x)) ^ 2
      = errW (fun x => x) (meanOf h.2) x (wvec hard e0 κ h x) ^ 2 := fun x => by
    unfold errW
    rw [mul_pow, Real.sq_sqrt hb.le]
  simp only [e1]
  have m1 : Measurable fun x : Pt K b → Raw d => errW (fun x => x) (meanOf h.2) x (wvec hard e0 κ h x) ^ 2 :=
    (Measurable.errW measurable_id measurable_const measurable_id (measurable_wvec1 hard e0 κ h)).pow_const 2
  rw [sampleLaw_eq_map, integral_map (measurable_shift1 h.2).aemeasurable m1.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  beta_reduce
  rw [errW_blocks hb]
  rfl

variable {hard e0 κ h}

theorem CnW_eq (hb : 0 < (K : ℝ) * b) (hm : ∀ k, MemLp (fun ξ : Pt K b → Raw d => Yk hard e0 κ h ξ k) 2 (sampleLaw K b (pop 0)))
    (hd : ∀ k, ∫ ξ : Pt K b → Raw d, Yk hard e0 κ h ξ k ^ 2 ∂sampleLaw K b (pop 0)
      = (∫ ξ : Pt K b → Raw d, dot (wh0 hard e0 κ h ξ k) (wh0 hard e0 κ h ξ k) ∂sampleLaw K b (pop 0)) / K) :
    CnW (K := K) (b := b) (fun x => x) (meanOf h.2) (wvec hard e0 κ h)
      = ∑ k, ∑ l ∈ Finset.univ.erase k, ∫ ξ : Pt K b → Raw d, Yk hard e0 κ h ξ k * Yk hard e0 κ h ξ l ∂sampleLaw K b (pop 0) := by
  have hi : ∀ k l, Integrable (fun ξ : Pt K b → Raw d => Yk hard e0 κ h ξ k * Yk hard e0 κ h ξ l) (sampleLaw K b (pop 0)) :=
    fun k l => (hm k).integrable_mul (hm l)
  unfold CnW
  rw [s2W_eq hard e0 κ h hb, DnW_eq, Finset.sum_div]
  have e : ∀ ξ : Pt K b → Raw d, (∑ k, Yk hard e0 κ h ξ k) ^ 2 = ∑ k, ∑ l, Yk hard e0 κ h ξ k * Yk hard e0 κ h ξ l := fun ξ => by
    rw [sq, Finset.sum_mul_sum]
  simp only [e]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hi k l, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← hd k]
  simp only [← sq]
  ring

end Fixed

end Secret
