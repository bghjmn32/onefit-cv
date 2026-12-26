import Stein.Correlation

/-! # The centroid rule with two folds in dimension one -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
namespace SignPair
open Chatterjee
open MomentRule
abbrev Vec (b : ℕ) := Fin b → ℝ
abbrev XY (b : ℕ) := Vec b × Vec b
abbrev Seeds := Fin 2 → Unit
abbrev seeds := Measure.pi fun _ : Fin 2 => Measure.dirac ()
abbrev joint (b : ℕ) := ((Z b).prod (Z b)).prod seeds
abbrev Obs (b : ℕ) := Sample 2 b (Row 1) Seeds
def val (p : XY b) := (MeasurableEquiv.piFinTwo (fun _ => Vec b)).symm p
lemma val0 (p : XY b) : val p 0 = p.1 := rfl
lemma val1 (p : XY b) : val p 1 = p.2 := rfl
def data (p : XY b) : Lattice.Data 2 b 1 := fun t i _ => val p t i
def pack (p : XY b × Seeds) : Obs b := (flatten (data p.1), p.2)
abbrev C (b : ℕ) := (centroid (by decide : 0 < 1)).cv (K := 2) (b := b) (stdRow 1) (Measure.dirac ())
abbrev F (b : ℕ) := Rule.fixed.cv 2 b (by decide : 0 < 1) (e0 (by decide)) (norm_e0 _)

lemma pack_pres : MeasurePreserving pack (joint b) (C b).law := by
  have hp : MeasurePreserving val ((Z b).prod (Z b)) (Measure.pi fun _ : Fin 2 => Z b) :=
    (measurePreserving_piFinTwo (fun _ : Fin 2 => Z b)).symm
  have h : MeasurePreserving (fun x : ℝ => fun _ : Fin 1 => x) G (Lattice.rowLaw 1) :=
    (measurePreserving_piUnique (fun _ : Fin 1 => G)).symm
  have ht : MeasurePreserving (fun z : Vec b => fun i (_ : Fin 1) => z i)
      (Z b) (Measure.pi fun _ => Lattice.rowLaw 1) :=
    measurePreserving_pi _ _ (f := fun _ x _ => x) fun _ => h
  have hd : MeasurePreserving data ((Z b).prod (Z b)) (Lattice.dataLaw 2 b 1) :=
    (measurePreserving_pi (fun _ : Fin 2 => Z b) (fun _ => Measure.pi fun _ : Fin b => Lattice.rowLaw 1)
      (f := fun _ (z : Vec b) i (_ : Fin 1) => z i) fun _ => ht).comp hp
  exact (flatten_pres.comp hd).prod (MeasurePreserving.id seeds)

lemma norm1 (m : Row 1) : ‖m‖ = |m 0| := by
  have h := real_inner_self_eq_norm_sq m
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simp [dotProduct] at h
  nlinarith [sq_abs (m 0), abs_nonneg (m 0), norm_nonneg m]

lemma coord (m : Row 1) : (normalizeOr (e0 (by decide : 0 < 1)) m) 0 = sgn (m 0) := by
  by_cases hm : m = 0
  · subst m; simp [normalizeOr,e0,sgn]
  have hn := norm_pos_iff.mpr hm
  rw [norm1] at hn
  rw [normalizeOr, ite_eq_right hm, PiLp.smul_apply, smul_eq_mul, norm1]
  unfold sgn
  split
  · rename_i h; rw [abs_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ h.ne]
  · rename_i h; rw [abs_of_nonneg (not_lt.mp h), inv_mul_cancel₀ (abs_pos.mp hn)]

lemma train_sign (hb : 0 < b) (p : XY b) (t t' : Fin 2) (h : t ≠ t') :
    sgn ((trainMean (trainSet t) (flatten (data p))) 0) = sgn (avg id (val p t')) := by
  rw [mean_eq]
  have hu : (univ : Finset (Fin 2)).erase t = {t'} := by
    ext j; simp; omega
  change sgn (Lattice.trainMean (data p) t 0) = _
  rw [Lattice.trainMean, hu, sum_singleton]
  simp only [data, avg, id_eq, show (2:ℕ)-1 = 1 by decide, one_mul]
  have hn (a : ℝ) (ha : 0 < a) (x : ℝ) : sgn (a * x) = sgn x := by
    unfold sgn
    by_cases h : x < 0
    · rw [ite_eq_left h, ite_eq_left (mul_neg_of_pos_of_neg ha h)]
    · rw [ite_eq_right h, ite_eq_right (not_lt.mpr (mul_nonneg ha.le (not_lt.mp h)))]
  rw [hn _ (by positivity), hn _ (by positivity)]

lemma err_sign (x y : ℝ) (hx : x ≠ 0) :
    chi (x * sgn y) = (1 - sgn x * sgn y) / 2 := by
  unfold sgn chi
  rcases lt_or_gt_of_ne hx with h|h <;> by_cases hy : y < 0 <;>
    norm_num [h,hy,not_lt.mpr h.le]

lemma count_fold (hb : 0 < b) (p : XY b × Seeds) (t t' : Fin 2) (h : t ≠ t')
    (hz : ∀ i, val p.1 t i ≠ 0) :
    (∑ i, (C b).e (t,i) (pack p)) =
    ((b:ℝ) - (∑ i, sgn (val p.1 t i)) * sgn (avg id (val p.1 t'))) / 2 := by
  have he (i : Fin b) : (C b).e (t,i) (pack p) =
      (1 - sgn (val p.1 t i) * sgn (avg id (val p.1 t'))) / 2 := by
    change chi (inner ℝ (flatten (data p.1) (t,i))
      (normalizeOr (e0 (by decide : 0 < 1)) (trainMean (trainSet t) (flatten (data p.1))))) = _
    rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply, star_trivial, coord, train_sign hb p.1 t t' h]
    exact err_sign _ _ (hz i)
  simp_rw [he]
  rw [← sum_div, sum_sub_distrib, ← sum_mul]
  simp

lemma risk (ω : Obs b) : (C b).RBar ω = 1 / 2 := by
  have he (t : Fin 2) : (C b).R t ω = 1 / 2 :=
    err_mean (normalizeOr (e0 (by decide : 0 < 1)) (trainMean (trainSet t) ω.1))
      (norm_normalizeOr (norm_e0 _) _)
  rw [CVProblem.RBar]
  simp_rw [he]
  norm_num
end SignPair
end CVBasics.Statements.Section02
