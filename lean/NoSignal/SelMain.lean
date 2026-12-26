import NoSignal.PsiPair
import NoSignal.NMBound

/-! Averages over features and labels: variance of the number of errors for a symmetric rule. -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory
open PolyPrice (mp_int)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {fold : ι → κ} {T : κ → (ι → ℝ) → ℝ}

/-- flip the sign of point `i` in all columns -/
noncomputable def flipAt {p : ℕ} (i : ι) (W : Fin p → ι → ℝ) : Fin p → ι → ℝ :=
  fun a => sflip (Function.update (fun _ => true) i false) (W a)

omit [Fintype ι] in
lemma sflip_single (i : ι) (w : ι → ℝ) :
    sflip (Function.update (fun _ => true) i false) w = Function.update w i (-w i) := by
  funext l
  unfold sflip
  by_cases h : l = i
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne h]; simp

lemma mp_flipAt (hν : SymLaw ν) (p : ℕ) (i : ι) :
    MeasurePreserving (flipAt i : (Fin p → ι → ℝ) → Fin p → ι → ℝ) (matLaw ι ν p) (matLaw ι ν p) :=
  measurePreserving_pi (fun _ => colLaw ι ν) (fun _ => colLaw ι ν)
    (f := fun _ => sflip (Function.update (fun _ => true) i false)) fun _ => mp_sflip hν _

variable (hν : SymLaw ν) (hT : SelRule fold ν T) {p : ℕ} {τ : ℝ}
include hT

lemma zs_flip_self (i : ι) (W : Fin p → ι → ℝ) :
    zs fold T (flipAt i W) i = -zs fold T W i := by
  unfold zs flipAt
  have : ∀ a, Ac fold T i (sflip (Function.update (fun _ => true) i false) (W a)) =
      -Ac fold T i (W a) := by
    intro a
    rw [sflip_single]; unfold Ac
    rw [Function.update_self, hT.blind _ _ _ _ rfl]; ring
  simp_rw [this]
  rw [sum_neg_distrib, neg_div]

lemma zs_flip_other {i j : ι} (hij : i ≠ j) (hf : fold i = fold j) (W : Fin p → ι → ℝ) :
    zs fold T (flipAt i W) j = zs fold T W j := by
  unfold zs flipAt
  have : ∀ a, Ac fold T j (sflip (Function.update (fun _ => true) i false) (W a)) =
      Ac fold T j (W a) := by
    intro a
    rw [sflip_single]; unfold Ac
    rw [Function.update_of_ne hij.symm, hT.blind _ _ _ _ hf]
  simp_rw [this]

lemma integrable_prod_z {F G : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G) {c : ℝ}
    (hF1 : ∀ z, |F z| ≤ c) (hG1 : ∀ z, |G z| ≤ c) (i j : ι) :
    Integrable (fun W : Fin p → ι → ℝ => F (zs fold T W i) * G (zs fold T W j)) (matLaw ι ν p) := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hF1 0)
  refine Integrable.of_bound ((hF.comp (measurable_zs hT i)).mul
    (hG.comp (measurable_zs hT j))).aestronglyMeasurable (c * c) (ae_of_all _ fun W => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hF1 _) (hG1 _) (abs_nonneg _) hc

include hν

/-- points of one fold are uncorrelated -/
lemma int_within_z {F G : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hFo : ∀ z, F (-z) = -F z) {i j : ι} (hij : i ≠ j) (hf : fold i = fold j) :
    ∫ W, F (zs fold T W i) * G (zs fold T W j) ∂matLaw ι ν p = 0 := by
  have hm : Measurable fun W : Fin p → ι → ℝ => F (zs fold T W i) * G (zs fold T W j) :=
    (hF.comp (measurable_zs hT i)).mul (hG.comp (measurable_zs hT j))
  have h := mp_int (mp_flipAt hν p i) hm.aestronglyMeasurable
  simp_rw [zs_flip_self hT, zs_flip_other hT hij hf, hFo, neg_mul] at h
  rw [integral_neg] at h
  linarith

lemma int_total_sq {F : ℝ → ℝ} (hF : Measurable F) {c : ℝ} (hF1 : ∀ z, |F z| ≤ c)
    (hFo : ∀ z, F (-z) = -F z) :
    ∫ W, (∑ i, F (zs fold T W i)) ^ 2 ∂matLaw ι ν p =
      ∑ i, ∫ W, F (zs fold T W i) ^ 2 ∂matLaw ι ν p +
        ∑ i, ∑ j, if fold i = fold j then 0 else
          ∫ W, F (zs fold T W i) * F (zs fold T W j) ∂matLaw ι ν p := by
  have hi := fun i j => integrable_prod_z (ν := ν) (p := p) hT hF hF hF1 hF1 i j
  simp_rw [sq, sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j, ← add_sum_erase univ _ (mem_univ i),
    ← add_sum_erase univ (fun j => if fold i = fold j then 0 else
      ∫ W, F (zs fold T W i) * F (zs fold T W j) ∂matLaw ι ν p) (mem_univ i)]
  simp only [ite_true, zero_add]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  split_ifs with hf
  · exact int_within_z hν hT hF hF hFo (mem_erase.1 hj).1.symm hf
  · rfl

lemma int_total_sq_le {F : ℝ → ℝ} (hF : Measurable F) {c : ℝ} (hF1 : ∀ z, |F z| ≤ c)
    (hFo : ∀ z, F (-z) = -F z) :
    ∫ W, (∑ i, F (zs fold T W i)) ^ 2 ∂matLaw ι ν p ≤
      Fintype.card κ * ∑ i, ∫ W, F (zs fold T W i) ^ 2 ∂matLaw ι ν p := by
  have hi := fun i j => integrable_prod_z (ν := ν) (p := p) hT hF hF hF1 hF1 i j
  have hB : ∀ k : κ, ∫ W, (∑ i with fold i = k, F (zs fold T W i)) ^ 2 ∂matLaw ι ν p =
      ∑ i with fold i = k, ∫ W, F (zs fold T W i) ^ 2 ∂matLaw ι ν p := by
    intro k
    simp_rw [sq, sum_mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine sum_congr rfl fun i hik => ?_
    rw [integral_finsetSum _ fun j _ => hi i j, sum_eq_single_of_mem i hik]
    intro j hj hji
    exact int_within_z hν hT hF hF hFo hji.symm ((mem_filter.1 hik).2.trans (mem_filter.1 hj).2.symm)
  have hBi : ∀ k : κ, Integrable (fun W : Fin p → ι → ℝ =>
      (∑ i with fold i = k, F (zs fold T W i)) ^ 2) (matLaw ι ν p) := by
    intro k
    simp_rw [sq, sum_mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  have hAi : Integrable (fun W : Fin p → ι → ℝ => (∑ i, F (zs fold T W i)) ^ 2) (matLaw ι ν p) := by
    simp_rw [sq, sum_mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  calc _ ≤ ∫ W, (Fintype.card κ : ℝ) * ∑ k, (∑ i with fold i = k, F (zs fold T W i)) ^ 2
        ∂matLaw ι ν p := by
        refine integral_mono hAi ((integrable_finsetSum _ fun k _ => hBi k).const_mul _) fun W => ?_
        show (∑ i, F (zs fold T W i)) ^ 2 ≤ _
        rw [← sum_fiberwise univ fold]
        have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset κ))
          (f := fun k => ∑ i with fold i = k, F (zs fold T W i))
        rwa [card_univ] at this
    _ = Fintype.card κ * ∑ k, ∑ i with fold i = k, ∫ W, F (zs fold T W i) ^ 2 ∂matLaw ι ν p := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ => hBi k]
        simp_rw [hB]
    _ = _ := by rw [sum_fiberwise univ fold]

lemma memLp_zs (i : ι) : MemLp (fun W : Fin p → ι → ℝ => zs fold T W i) 2 (matLaw ι ν p) := by
  have h : ∀ a : Fin p, MemLp (fun W : Fin p → ι → ℝ => Ac fold T i (W a)) 2 (matLaw ι ν p) :=
    fun a => (memLp_Ac hν hT i).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin p => colLaw ι ν) a)
  have h2 := (memLp_finsetSum univ fun a _ => h a).const_mul (√(p:ℝ))⁻¹
  refine h2.congr_norm ((measurable_zs hT i).aestronglyMeasurable) (ae_of_all _ fun W => ?_)
  show ‖(√(p:ℝ))⁻¹ * _‖ = ‖zs fold T W i‖
  congr 1
  unfold zs
  rw [div_eq_inv_mul]

end NoSignal
