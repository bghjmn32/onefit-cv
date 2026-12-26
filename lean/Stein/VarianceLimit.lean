import Stein.Weight

/-! # Limit of the true variance, from local approximation -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
open Histogram

lemma sq_stat (r : MomentRule d Unit) (hK : 2 ≤ K) (hb : 0 < b) :
    (r.cv (K:=K) (b:=b) (stdRow d) (Measure.dirac ())).sSq =
      (∑ s : Grid K b, pm r (Measure.dirac ()) s * sqsum (point s)) / K := by
  let Q := r.cv (K:=K) (b:=b) (stdRow d) (Measure.dirac ())
  have hK' : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hr (ω) : Q.RBar ω = 1 / 2 := by
    have hrt (t : Fin K) : Q.R t ω = 1 / 2 :=
      err_mean (r.dirOn (trainSet t) ω.1 (ω.2 t)) (r.norm_dir _ _ _)
    rw [CVProblem.RBar]; simp_rw [hrt]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have he (ω) : Q.F ω ^ 2 = sqsum (stat (Q.lossTable ω)).ofLp / K := by
    rw [CVProblem.F, hr,CVProblem.RHat, mul_pow, Real.sq_sqrt (by positivity),Nat.cast_mul]
    change _ = (∑ a : Fin K, ((∑ i : Fin b, Q.e (a,i) ω) - b/2) / Real.sqrt b)^2 / K
    rw [← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      div_pow,Real.sq_sqrt hb'.le, Fintype.sum_prod_type]
    field_simp
  change (∫ ω, Q.F ω ^ 2 ∂Q.law) = _
  simp_rw [he]
  rw [integral_div]
  exact congrArg (· / (K:ℝ)) (test_sum (K:=K) (b:=b) r (fun z => sqsum z.ofLp)
    (sqsum_cont.measurable.comp (by fun_prop)))

lemma weighted_limit {d : ℕ → ℕ} (r : ∀ b, MomentRule (d b) Unit)
    (hK : 2 ≤ K) {H : ℝ} (h₀ : 0 ≤ H) (h₁ : |H| ≤ 1) (hl : LocalApprox K r H) :
    Tendsto (fun b => ∑ s : Grid K b, pm (r b) (Measure.dirac ()) s * sqsum (point s))
      atTop (𝓝 ((K:ℝ) * (1/4 + H/(2 * Real.pi)))) := by
  let p := fun b => pm (K:=K) (b:=b) (r b) (Measure.dirac ())
  let q := fun b (s : Grid K b) => p b s * energy (point s)
  let g := gaussDens (GammaH K H)
  let w := fun x => g x * energy x
  let f := fun x : Fin K → ℝ => sqsum x / energy x
  have hp := gamma_psd hK h₀ ((le_abs_self _).trans h₁)
  have hd := gamma_pos hK h₁
  have h1 : (∫ x, w x) = 1 + (K:ℝ)/4 := gauss_energy hp hd
  have hi : Integrable w volume := by
    by_contra hn; rw [integral_undef hn] at h1
    linarith [Nat.cast_nonneg (α:=ℝ) K]
  have hw (x) : 0 ≤ w x := mul_nonneg (by unfold g gaussDens; positivity) (energy_pos x).le
  have hq (b) : ∀ x, 0 ≤ hist (q b) x :=
    hist_nn (fun s => mul_nonneg measureReal_nonneg (energy_pos _).le)
  have ht (x) : Tendsto (fun b => hist (q b) x) atTop (𝓝 (w x)) := by
    refine ((hist_limit p (dens_cont _) hl x).mul (step_lim energy_cont x)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact step_prod hb _ _ _
  have hs := scheffe (f:=fun b => hist (q b)) hi (fun _ => hist_int _) hw h1 hq
    (fun b hb => (hist_mass hb _).trans (pm_energy _ hb)) ht
  have hc : Continuous f := sqsum_cont.div energy_cont (fun x => (energy_pos x).ne')
  have hf := weak_grid q hi hs hc weight_bound
  have hj (x) (y : ℝ) : y * energy x * f x = y * sqsum x := by
    rw [mul_assoc, show energy x * f x = sqsum x from mul_div_cancel₀ _ (energy_pos x).ne']
  have hh : (∫ x, w x * f x) = (K:ℝ) * (1/4 + H/(2 * Real.pi)) := by
    simp_rw [w,hj]
    exact gauss_sum hK hp hd
  rw [hh] at hf
  simpa only [q,hj] using hf

theorem variance_of_local {d : ℕ → ℕ} (r : ∀ b, MomentRule (d b) Unit)
    (hK : 2 ≤ K) {H : ℝ} (h₀ : 0 ≤ H) (h₁ : |H| ≤ 1) (hl : LocalApprox K r H) :
    Tendsto (fun b => ((r b).cv (K:=K) (b:=b) (stdRow (d b)) (Measure.dirac ())).sSq)
      atTop (𝓝 (1/4 + H/(2 * Real.pi))) := by
  have ht := (weighted_limit r hK h₀ h₁ hl).div_const (K:ℝ)
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast (show K ≠ 0 by omega) : (K:ℝ) ≠ 0)] at ht
  exact ht.congr' ((eventually_gt_atTop 0).mono fun b hb => (sq_stat (r b) hK hb).symm)
end CVBasics.Statements.Section02
