import Stein.LogOverlap

/-! # Ridge logistic regression: a formula for the true variance -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
namespace LogPair
open RidgeLogistic MomentRule
open SignPair (Z avg avg_sgn_sq avg_lp sgn sgn_meas sgn_lp)
variable {l : ℝ}

def pr (hd : 0 < d) (l : ℝ) (a : Fin K) (ω : Ω K b d) (i : Fin b) :=
  inner ℝ (flatten ω.1 (a,i)) (dirFold hd l a (flatten ω.1))

lemma direction_constant (hd : 0 < d) (l : ℝ) (a : Fin K)
    (z : Lattice.Data K b d) (x : Fin b → Lattice.Row d) :
    dirFold hd l a (flatten (Function.update z a x)) = dirFold hd l a (flatten z) := by
  apply congrArg (normalizeOr (e0 hd))
  apply ridgeFit_reads
  intro i hi
  have hh : i.1 ≠ a := (mem_filter.mp hi).2
  simp [flatten,hh]

lemma pr_pres (hd : 0 < d) (hl : 0 < l) (a : Fin K) :
    MeasurePreserving (pr hd l a) (law K b d) (Z b) := by
  have hm : Measurable (pr (b:=b) hd l a) := by
    have hu : Measurable (fun z : Slot K b → Row d => dirFold hd l a z) :=
      (measurable_normalizeOr (e0 hd)).comp (measurable_ridgeFit (T:=trainSet a) hl
        convexOn_logLoss lipschitz_logLoss zero_le_one)
    have hh : Measurable (fun ω : Ω K b d => flatten ω.1) :=
      flatten_pres.measurable.comp measurable_fst
    exact Measurable.of_eval fun i => Measurable.inner
      ((measurable_pi_apply (a,i)).comp hh) (hu.comp hh)
  have : IsProbabilityMeasure ((law K b d).map (pr hd l a)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hm, Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.mpr fun s hs => ?_)⟩
  rw [Measure.map_apply hm hs]
  apply Lattice.fullLaw_le_of_section _ (hs.preimage hm) a
  intro z ξ
  let u := dirFold hd l a (flatten z)
  have hu : Lattice.dot u.ofLp u.ofLp = 1 := by
    rw [Lattice.dot_eq_inner]
    change inner ℝ u u = _
    rw [real_inner_self_eq_norm_sq,show ‖u‖ = 1 from norm_normalizeOr (norm_e0 _) _,one_pow]
  have he : (fun x : Fin b → Lattice.Row d => pr hd l a (Function.update z a x,ξ)) =
      fun x i => Lattice.dot (x i) u.ofLp := by
    funext x i
    rw [pr,direction_constant,Lattice.dot_eq_inner,real_inner_comm]
    simp [flatten,u]
  change (Measure.pi fun _ : Fin b => Lattice.rowLaw d)
    ((fun x => pr hd l a (Function.update z a x,ξ)) ⁻¹' s) ≤ _
  rw [he, ← Measure.map_apply (Lattice.measurable_projFold u.ofLp) hs, Lattice.map_projFold hu]

def X (hd : 0 < d) (l : ℝ) (a : Fin K) (ω : Ω K b d) := avg sgn (pr hd l a ω)
lemma X_sq (hd : 0 < d) (hl : 0 < l) (hb : 0 < b) (a : Fin K) :
    (∫ ω, (X hd l a ω)^2 ∂law K b d) = 1 := by
  have hp := pr_pres (b:=b) hd hl a
  have hx : Measurable (fun z : Fin b → ℝ => (avg sgn z)^2) := by
    unfold avg
    apply Measurable.pow_const
    have hsum : Measurable (fun z : Fin b → ℝ => ∑ i, sgn (z i)) := by
      apply Finset.measurable_sum; intro i _; exact sgn_meas.comp (measurable_pi_apply i)
    exact measurable_const.mul hsum
  unfold X
  rw [ ← integral_map hp.measurable.aemeasurable hx.aestronglyMeasurable,
    hp.map_eq, avg_sgn_sq hb]

lemma score (hd : 0 < d) (hl : 0 < l) (hb : 0 < b) (ω : Ω 2 b d) :
    (cv 2 b hd l hl).F (pack ω) ^ 2 =
      ((X hd l 0 ω)^2 + (X hd l 1 ω)^2 + 2 * (X hd l 0 ω * X hd l 1 ω)) / 8 := by
  let Q := cv 2 b hd l hl
  have hr : Q.RBar (pack ω) = 1/2 := by
    have hrt (t : Fin 2) : Q.R t (pack ω) = 1/2 :=
      err_mean (dirFold hd l t (flatten ω.1)) (norm_normalizeOr (norm_e0 hd) _)
    rw [CVProblem.RBar]; simp_rw [hrt]; norm_num
  have he (a : Fin 2) (i : Fin b) : Q.e (a,i) (pack ω) =
      (1 - sgn (pr hd l a ω i)) / 2 := by
    have ht (x : ℝ) : chi x = (1 - sgn x) / 2 := by
      unfold chi sgn; split <;> norm_num
    exact ht (pr hd l a ω i)
  have hc (a : Fin 2) : (∑ i, Q.e (a,i) (pack ω)) =
      ((b:ℝ) - ∑ i, sgn (pr hd l a ω i)) / 2 := by
    simp_rw [he]; rw [← sum_div,sum_sub_distrib]; simp
  change Q.F _ ^ 2 = _
  rw [CVProblem.F, hr,CVProblem.RHat,Fintype.sum_prod_type,Fin.sum_univ_two,
    hc,hc,mul_pow,Real.sq_sqrt (by positivity)]
  have hh : 0 < (b:ℝ) := by exact_mod_cast hb
  unfold X avg
  push_cast
  field_simp
  rw [Real.sq_sqrt hh.le]
  ring

def crossMoment (b : ℕ) (hd : 0 < d) (l : ℝ) :=
  ∫ ω, X hd l 0 ω * X hd l 1 ω ∂law 2 b d

lemma score_avg {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {g h : Y → ℝ}
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (hu : (∫ y, (g y)^2 ∂μ) = 1) (hv : (∫ y, (h y)^2 ∂μ) = 1) :
    (∫ y, ((g y)^2 + (h y)^2 + 2 * (g y * h y)) / 8 ∂μ) - 1/4 =
      (∫ y, g y * h y ∂μ) / 4 := by
  have hi : Integrable (fun y => (g y)^2) μ := hg.integrable_sq
  have hj : Integrable (fun y => (h y)^2) μ := hh.integrable_sq
  erw [integral_div,integral_add (hi.add hj) ((hg.integrable_mul hh).const_mul 2),
    integral_add hi hj,integral_const_mul,hu,hv]
  simp only [Pi.mul_apply]
  ring

lemma X_lp (hd : 0 < d) (hl : 0 < l) (a : Fin K) :
    MemLp (X hd l a) 2 (law K b d) := by
  unfold X
  exact (avg_lp (b:=b) sgn_lp).comp_measurePreserving (pr_pres (b:=b) hd hl a)

lemma score_law (hd : 0 < d) (hl : 0 < l) (hb : 0 < b) :
    (cv 2 b hd l hl).sSq = ∫ ω, ((X hd l 0 ω)^2 + (X hd l 1 ω)^2 +
      2 * (X hd l 0 ω * X hd l 1 ω)) / 8 ∂law 2 b d := by
  have hp := pack_pres (K:=2) (b:=b) hd hl
  have hm := ((cv 2 b hd l hl).measurable_F.pow_const 2).aestronglyMeasurable
    (μ:=(cv 2 b hd l hl).law)
  have he := integral_map (μ:=law 2 b d) hp.measurable.aemeasurable (f:=fun ω => (cv 2 b hd l hl).F ω ^ 2)
  rw [hp.map_eq] at he
  exact (he hm).trans (integral_congr_ae (Eventually.of_forall (score hd hl hb)))

theorem logit_formula (hd : 0 < d) (hl : 0 < l) (hb : 0 < b) :
    (cv 2 b hd l hl).sSq - 1/4 = crossMoment b hd l / 4 := by
  rw [score_law hd hl hb]
  exact score_avg (X_lp (b:=b) hd hl (0 : Fin 2)) (X_lp hd hl 1)
    (X_sq hd hl hb _) (X_sq hd hl hb _)
end LogPair
end CVBasics.Statements.Section02
