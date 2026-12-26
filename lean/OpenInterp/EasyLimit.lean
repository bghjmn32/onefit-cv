import OpenInterp.EasySmooth
import OpenInterp.PerturbLoc
import OpenPrice.LimitTV
/-! # The easy family for many features

`tabE`: the held-out residuals have in the limit the law of `λ₀ - ε (ϑ + √D g_i)` with independent standard normal `g_i`;
`pivE`: the centred losses in their own units have the law of `√D g_i`. Both hold in total variation, uniformly over a bounded
set of locations `ϑ`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
namespace Easy
open PriceOfTable TwoStepNetwork OpenPrice

section Const
variable {π : IPrm} {K b : ℕ}

lemma lam0_pos (hπ : π.Valid K b) : 0 < π.lam0 K b :=
  mul_pos hπ.θ_pos (mul_pos (Real.sinh_pos_iff.2 hπ.s₀_pos) (pow_pos (Real.cosh_pos _) _))

lemma D_pos (hπ : π.Valid K b) : 0 < π.D K b := by
  have h1 : 1 ≤ π.c2 ^ ((K - 1) * b) := one_le_pow₀ (Real.one_le_cosh _)
  have h2 : 0 ≤ π.En K b := by unfold IPrm.En; linarith
  have h3 := hπ.σ₀_pos
  unfold IPrm.D
  positivity

lemma eps_pow_two (p : ℕ) : eps (p ^ 2) = eps p ^ 2 := by
  rw [eps_sq]; unfold eps; push_cast; rw [Real.sqrt_sq (Nat.cast_nonneg p), one_div]

lemma eps_pos {p : ℕ} (hp : 0 < p) : 0 < eps p := by
  have : (0 : ℝ) < p := by exact_mod_cast hp
  unfold eps; positivity

end Const

/-! ## Exact formulas on the good event -/

section Exact
variable {π : IPrm} {K b p : ℕ} {ζ : Fin (p ^ 2) → Pt K b → ℝ}

/-- Right-hand side of the equations of the easy family. -/
noncomputable def rE (π : IPrm) (p : ℕ) (ϑ : ℝ) (g : Pt K b → ℝ) (j : Pt K b) : ℝ :=
  π.lam0 K b - eps p * (ϑ + √(π.D K b) * g j)

lemma sol_easy (hS : SolFacts) (hθ : 0 < π.θ) (hp : 0 < p) (hζ : Good ζ) (ϑ : ℝ) (g : Pt K b → ℝ) (k : Fin K) :
    sol 0 (π.θ / (p : ℝ) ^ 2) ζ (rE π p ϑ g) k = sE π (eps p) (cnt ζ) ϑ g k ∧
      ∀ j : Pt K b, j.1 = k → sE π (eps p) (cnt ζ) ϑ g k j = 0 := by
  have h := sol_eq_solW (A := 0) hS le_rfl hθ (pow_pos hp 2) hζ (rE π p ϑ g) k
  rw [eps_pow_two, Nat.cast_pow] at h
  have e : sol 0 (π.θ / (p : ℝ) ^ 2) ζ (rE π p ϑ g) k = sE π (eps p) (cnt ζ) ϑ g k := h.1
  exact ⟨e, fun j hj => by rw [← e]; exact h.2.1 j hj⟩

/-- The noise of a held-out point is orthogonal to the model. -/
lemma Av_out {s : Pt K b → ℝ} {i : Pt K b} (hs : s i = 0) : Av (fun σ : Typ K b => Real.sinh (dt s (sv σ)) * sv σ i) = 0 := by
  refine Av_flip i (fun x => Real.sinh (dt s x)) fun x x' hx => ?_
  have : dt s x = dt s x' := by
    unfold dt
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · rw [hj, hs, zero_mul, zero_mul]
    · rw [hx j hj]
  simp only [this]

/-- **Held-out residuals of the easy family.** -/
lemma outE_fst (hS : SolFacts) (hθ : 0 < π.θ) (hp : 0 < p) (hζ : Good ζ) (ϑ : ℝ) (g : Pt K b → ℝ) (i : Pt K b) :
    (π.outE ϑ g ζ).1 i = π.lam0 K b - eps p * (ϑ + YE π (eps p) (cnt ζ) ϑ g i) := by
  obtain ⟨h1, h2⟩ := sol_easy hS hθ hp hζ ϑ g i.1
  show rE π p ϑ g i - Phi 0 (π.θ / (p : ℝ) ^ 2) ζ (sol 0 (π.θ / (p : ℝ) ^ 2) ζ (rE π p ϑ g) i.1) i = _
  have e := Phi_eq (pow_pos hp 2) hζ.1 0 π.θ (sE π (eps p) (cnt ζ) ϑ g i.1) i
  rw [eps_pow_two, Nat.cast_pow] at e
  rw [h1, e]
  unfold Psi
  rw [zero_mul, zero_add, sum_shr, Av_out (h2 i rfl), zero_add]
  have e2 : ∑ σ, eps p ^ 2 * cnt ζ σ * (Real.sinh (dt (sE π (eps p) (cnt ζ) ϑ g i.1) (sv σ)) * sv σ i)
      = eps p ^ 2 * ∑ σ, cnt ζ σ * (Real.sinh (dt (sE π (eps p) (cnt ζ) ϑ g i.1) (sv σ)) * sv σ i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => mul_assoc _ _ _
  rw [e2]
  unfold YE rE
  ring

/-- **The target of the easy family.** -/
lemma outE_snd (hS : SolFacts) (hK : 0 < K) (hθ : 0 < π.θ) (hD : 0 ≤ π.D K b) (hp : 0 < p) (hζ : Good ζ) (ϑ : ℝ)
    (g : Pt K b → ℝ) : (π.outE ϑ g ζ).2 = (π.lam0 K b - eps p * ϑ) ^ 2 + eps p ^ 2 * π.D K b
      + eps p ^ 4 * π.θ ^ 2 * WE π (eps p) (cnt ζ) ϑ g := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have ea : π.θ / (p : ℝ) ^ 2 = eps p ^ 4 * π.θ := by
    have : eps p ^ 4 = (eps p ^ 2) ^ 2 := by ring
    rw [this, eps_sq]; ring
  have e : ∀ k : Fin K, meanI 0 (π.θ / (p : ℝ) ^ 2) ζ (rE π p ϑ g) (π.lam0 K b - eps p * ϑ) k ^ 2
      + varI 0 (π.θ / (p : ℝ) ^ 2) ζ (rE π p ϑ g) ((eps p * √(π.D K b)) ^ 2) k
      = ((π.lam0 K b - eps p * ϑ) ^ 2 + eps p ^ 2 * π.D K b) + eps p ^ 4 * π.θ ^ 2
        * ∑ σ, shr (fun σ => eps p ^ 2 * cnt ζ σ) σ * Real.sinh (dt (sE π (eps p) (cnt ζ) ϑ g k) (sv σ)) ^ 2 := fun k => by
    obtain ⟨h1, -⟩ := sol_easy hS hθ hp hζ ϑ g k
    have c := col_sum (pow_pos hp 2) hζ.1 π.θ fun x => Real.sinh (dt (sE π (eps p) (cnt ζ) ϑ g k) x) ^ 2
    rw [eps_pow_two, Nat.cast_pow] at c
    unfold meanI varI
    rw [h1, zero_mul, sub_zero, mul_pow, Real.sq_sqrt hD]
    have c2 : (π.θ / (p : ℝ) ^ 2) ^ 2 * ∑ u, Real.sinh (∑ j, sE π (eps p) (cnt ζ) ϑ g k j * ζ u j) ^ 2
        = (π.θ / (p : ℝ) ^ 2) * (π.θ / (p : ℝ) ^ 2 * ∑ u, Real.sinh (dt (sE π (eps p) (cnt ζ) ϑ g k) (ζ u)) ^ 2) := by
      unfold dt; ring
    rw [c2, c, ea]; ring
  show (∑ k : Fin K, (meanI 0 (π.θ / (p : ℝ) ^ 2) ζ (rE π p ϑ g) (π.lam0 K b - eps p * ϑ) k ^ 2
      + varI 0 (π.θ / (p : ℝ) ^ 2) ζ (rE π p ϑ g) ((eps p * √(π.D K b)) ^ 2) k)) / K = _
  simp only [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold WE
  field_simp

/-- **Losses minus target of the easy family in their own units.** -/
lemma piv_outE (hS : SolFacts) (hK : 0 < K) (hπ : π.Valid K b) (hp : 0 < p) (hζ : Good ζ) (ϑ : ℝ) (g : Pt K b → ℝ)
    (i : Pt K b) :
    π.piv p (π.outE ϑ g ζ) i = ZE π (eps p) (cnt ζ) ϑ g i := by
  have h0 := (lam0_pos hπ).ne'
  have h1 := (eps_pos hp).ne'
  unfold IPrm.piv
  rw [outE_fst hS hπ.θ_pos hp hζ, outE_snd hS hK hπ.θ_pos (D_pos hπ).le hp hζ]
  unfold ZE
  field_simp
  ring

/-! ## Continuity in the normal numbers -/

lemma continuous_sE (hS : SolFacts) (hθ : 0 < π.θ) (hp : 0 < p) (hζ : Good ζ) (ϑ : ℝ) (k : Fin K) (j : Pt K b) :
    Continuous fun g : Pt K b → ℝ => sE π (eps p) (cnt ζ) ϑ g k j := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have c := (hS K b (p ^ 2) (π.θ / (p : ℝ) ^ 2) ζ (by positivity) hζ).2 k
  have m : Continuous fun g : Pt K b → ℝ => ((0 : ℝ), rE π p ϑ g) := by unfold rE; fun_prop
  have h := c.comp_continuous m fun g => ⟨Set.mem_Ici.2 le_rfl, Set.mem_univ _⟩
  have e : (fun g : Pt K b → ℝ => sE π (eps p) (cnt ζ) ϑ g k j)
      = fun g => sol 0 (π.θ / (p : ℝ) ^ 2) ζ (rE π p ϑ g) k j := funext fun g => by
    rw [(sol_easy hS hθ hp hζ ϑ g k).1]
  rw [e]
  exact (continuous_apply j).comp h

lemma continuous_YE (hS : SolFacts) (hθ : 0 < π.θ) (hp : 0 < p) (hζ : Good ζ) (ϑ : ℝ) :
    Continuous fun g : Pt K b → ℝ => YE π (eps p) (cnt ζ) ϑ g := by
  have h := fun k j => continuous_sE hS hθ hp hζ ϑ k j
  refine continuous_pi fun i => ?_
  unfold YE dt
  fun_prop

lemma continuous_ZE (hS : SolFacts) (hθ : 0 < π.θ) (hp : 0 < p) (hζ : Good ζ) (ϑ : ℝ) :
    Continuous fun g : Pt K b → ℝ => ZE π (eps p) (cnt ζ) ϑ g := by
  have h := fun k j => continuous_sE hS hθ hp hζ ϑ k j
  have h1 := continuous_YE hS hθ hp hζ ϑ
  have h2 : Continuous fun g : Pt K b → ℝ => WE π (eps p) (cnt ζ) ϑ g := by unfold WE dt; fun_prop
  refine continuous_pi fun i => ?_
  unfold ZE
  fun_prop

end Exact

/-! ## From one sign matrix to the random draw -/

section Draw
variable {K b : ℕ}

/-- If for every good sign matrix with bounded counts the conditional law is close to a fixed law, so is the unconditional
law. -/
theorem tv_draw {β : Type*} [MeasurableSpace β] [Zero β] {q : ℕ} {f : (Pt K b → ℝ) → (Fin q → Pt K b → ℝ) → β}
    {S : (Pt K b → ℝ) → β} (hf : ∀ ζ, Good ζ → Measurable fun g => f g ζ) (hS : Measurable S) {R δ₁ δ₂ η : ℝ} (hη : 0 ≤ η)
    (h1 : 1 - δ₁ ≤ (Measure.pi fun _ : Fin q => colLaw K b).real {ζ | Good ζ})
    (h2 : (sumLaw (colLaw K b) hits q).real (Metric.closedBall (0 : Typ K b → ℝ) R)ᶜ ≤ δ₂)
    (h : ∀ ζ : Fin q → Pt K b → ℝ, Good ζ → cnt ζ ∈ Metric.closedBall (0 : Typ K b → ℝ) R →
      TVLe ((stdG (Pt K b)).map fun g => f g ζ) ((stdG (Pt K b)).map S) η) :
    TVLe ((drawI K b q).map fun c => gd c.2 (f c.1 c.2)) ((stdG (Pt K b)).map S) (δ₁ + δ₂ + η) := by
  set M := Measure.pi fun _ : Fin q => colLaw K b with hM
  have mF := measurable_gd (X := Pt K b → ℝ) hf
  have mG : MeasurableSet ({ζ : Fin q → Pt K b → ℝ | Good ζ} ∩ cnt ⁻¹' Metric.closedBall (0 : Typ K b → ℝ) R) :=
    (measurableSet_good K b q).inter (measurable_cnt q Metric.isClosed_closedBall.measurableSet)
  have hG : M.real ({ζ : Fin q → Pt K b → ℝ | Good ζ} ∩ cnt ⁻¹' Metric.closedBall (0 : Typ K b → ℝ) R)ᶜ ≤ δ₁ + δ₂ := by
    rw [Set.compl_inter]
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [probReal_compl_eq_one_sub (measurableSet_good K b q)]; linarith
    · rw [sumLaw_eq, map_measureReal_apply (measurable_cnt q) Metric.isClosed_closedBall.measurableSet.compl] at h2
      exact h2
  have t := tvLe_mix M (stdG (Pt K b)) (F := fun c => gd c.1 (f c.2 c.1)) (F' := fun c => S c.2) (mF.comp measurable_swap)
    (hS.comp measurable_snd) mG hη hG fun ζ hζ => by
      have e : (fun g => gd ζ (f g ζ)) = fun g => f g ζ := funext fun g => gd_of hζ.1 _
      simp only [e]
      exact h ζ hζ.1 hζ.2
  have e1 : (drawI K b q).map (fun c => gd c.2 (f c.1 c.2)) = (M.prod (stdG (Pt K b))).map fun c => gd c.1 (f c.2 c.1) := by
    unfold drawI
    rw [← Measure.prod_swap, Measure.map_map mF measurable_swap]; rfl
  have e2 : (M.prod (stdG (Pt K b))).map (fun c => S c.2) = (stdG (Pt K b)).map S := by
    have := Measure.map_map (μ := M.prod (stdG (Pt K b))) hS measurable_snd
    rw [Measure.map_snd_prod, measure_univ, one_smul] at this
    exact this.symm
  rwa [e1, ← e2]

end Draw

/-! ## The limit theorems -/

section Limit
variable {π : IPrm} {K b : ℕ}

/-- A smooth perturbation of `√D g`, for given counts. -/
lemma near_given (hD : 0 < π.D K b) {Φ : ℝ → (Typ K b → ℝ) → ℝ → (Pt K b → ℝ) → Pt K b → ℝ}
    (c0 : ∀ v ϑ g i, Φ 0 v ϑ g i = √(π.D K b) * g i)
    (cs : ∀ v ϑ g i, ContDiffAt ℝ 1 (fun q : Vars K b => Φ q.1.1 q.1.2.1 q.1.2.2 q.2 i) ((0, (v, ϑ)), g))
    (R Λ : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ Metric.closedBall (0 : Typ K b → ℝ) R, ∀ ϑ : ℝ, |ϑ| ≤ Λ →
      Measurable (Φ ε v ϑ) → TVLe ((stdG (Pt K b)).map (Φ ε v ϑ)) ((stdG (Pt K b)).map fun g i => √(π.D K b) * g i) η := by
  have hD' : √(π.D K b) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  have cB : IsCompact (Metric.closedBall (0 : Typ K b → ℝ) R ×ˢ Icc (-Λ) Λ) := (isCompact_closedBall _ _).prod isCompact_Icc
  have h := perturb_loc_unif (T := fun ε (v : (Typ K b → ℝ) × ℝ) g i => (√(π.D K b))⁻¹ * Φ ε v.1 v.2 g i) cB
    (fun v _ x => funext fun i => by rw [c0, inv_mul_cancel_left₀ hD'])
    (fun v _ x => contDiffAt_pi.2 fun i => contDiffAt_const.mul (cs v.1 v.2 x i)) hη
  filter_upwards [h] with ε hε v hv ϑ hϑ mΦ
  have mT : Measurable fun (g : Pt K b → ℝ) i => (√(π.D K b))⁻¹ * Φ ε v ϑ g i := by fun_prop
  have mS : Measurable fun (g : Pt K b → ℝ) i => √(π.D K b) * g i := by fun_prop
  have t := (hε (v, ϑ) ⟨hv, abs_le.1 hϑ⟩ mT.aemeasurable).map mS
  rw [Measure.map_map mS mT] at t
  have e : (fun (g : Pt K b → ℝ) i => √(π.D K b) * g i) ∘ (fun (g : Pt K b → ℝ) i => (√(π.D K b))⁻¹ * Φ ε v ϑ g i)
      = Φ ε v ϑ := by
    funext g i
    exact mul_inv_cancel_left₀ hD' _
  rwa [e] at t

/-- The three small probabilities at once. -/
lemma many (K b : ℕ) {η : ℝ} (hη : 0 < η) : ∃ R : ℝ, ∃ p₀ : ℕ, 0 < p₀ ∧ ∀ p : ℕ, p₀ ≤ p →
    1 - η ≤ (Measure.pi fun _ : Fin (p ^ 2) => colLaw K b).real {ζ | Good ζ} ∧
      (sumLaw (colLaw K b) hits (p ^ 2)).real (Metric.closedBall (0 : Typ K b → ℝ) R)ᶜ ≤ η := by
  obtain ⟨p₁, h₁⟩ := patAll K b η hη
  obtain ⟨R, hR⟩ := counts_tight (K := K) (b := b) hη
  obtain ⟨p₂, h₂⟩ := eventually_atTop.1 hR
  refine ⟨R, max (max p₁ p₂) 1, by positivity, fun p hp => ?_⟩
  have h : p ≤ p ^ 2 := Nat.le_self_pow two_ne_zero p
  have a1 : p₁ ≤ p ^ 2 := ((le_max_left p₁ p₂).trans (le_max_left _ 1)).trans (hp.trans h)
  have a2 : p₂ ≤ p ^ 2 := ((le_max_right p₁ p₂).trans (le_max_left _ 1)).trans (hp.trans h)
  exact ⟨h₁ _ a1, h₂ _ a2⟩

end Limit

end Easy

section Final
open Easy PriceOfTable TwoStepNetwork OpenPrice

set_option linter.unusedVariables false in
/-- **Table of the easy family.** -/
theorem tabE (h : SolFacts) {π : IPrm} {K b : ℕ} (hK : 3 ≤ K) (hb : 1 ≤ b) (hπ : π.Valid K b) : TabE π K b := by
  intro Λ η hη
  obtain ⟨R, p₁, hp₁, h₁⟩ := many K b (η := η / 3) (by linarith)
  have hθ := hπ.θ_pos
  have near := OpenPrice.eps_tendsto.eventually (near_given (D_pos hπ) (Φ := YE π (K := K) (b := b))
    (fun v ϑ g i => YE_zero v ϑ g i) (fun v ϑ g i => smooth_YE hθ v ϑ g i) R Λ (η := η / 3) (by linarith))
  obtain ⟨p₂, h₂⟩ := eventually_atTop.1 near
  refine ⟨max p₁ p₂, fun p hp ϑ hϑ => ?_⟩
  have hp0 : 0 < p := hp₁.trans_le ((le_max_left _ _).trans hp)
  obtain ⟨a1, a2⟩ := h₁ p ((le_max_left _ _).trans hp)
  have a3 := h₂ p ((le_max_right _ _).trans hp)
  have mS : Measurable fun (y : Pt K b → ℝ) i => π.lam0 K b - eps p * (ϑ + y i) := by fun_prop
  have mD : Measurable fun (g : Pt K b → ℝ) i => √(π.D K b) * g i := by fun_prop
  have key : ∀ ζ : Fin (p ^ 2) → Pt K b → ℝ, Good ζ → (fun g => (π.outE ϑ g ζ).1)
      = (fun (y : Pt K b → ℝ) i => π.lam0 K b - eps p * (ϑ + y i)) ∘ YE π (eps p) (cnt ζ) ϑ := fun ζ hζ =>
    funext fun g => funext fun i => outE_fst h hθ hp0 hζ ϑ g i
  have t := tv_draw (K := K) (b := b) (f := fun g ζ => (π.outE ϑ g ζ).1)
    (S := fun g i => π.lam0 K b - eps p * (ϑ + √(π.D K b) * g i))
    (fun ζ hζ => by rw [key ζ hζ]; exact mS.comp (continuous_YE h hθ hp0 hζ ϑ).measurable) (mS.comp mD)
    (η := η / 3) (by linarith) a1 a2 fun ζ hζ hc => by
      have mY := (continuous_YE h hθ hp0 hζ ϑ).measurable
      have t := (a3 (cnt ζ) hc ϑ hϑ mY).map mS
      rw [Measure.map_map mS mY, Measure.map_map mS mD, ← key ζ hζ] at t
      exact t
  exact t.mono (by linarith)

set_option linter.unusedVariables false in
/-- **Centred losses of the easy family.** -/
theorem pivE (h : SolFacts) {π : IPrm} {K b : ℕ} (hK : 3 ≤ K) (hb : 1 ≤ b) (hπ : π.Valid K b) : PivE π K b := by
  intro Λ η hη
  obtain ⟨R, p₁, hp₁, h₁⟩ := many K b (η := η / 3) (by linarith)
  have hθ := hπ.θ_pos
  have near := OpenPrice.eps_tendsto.eventually (near_given (D_pos hπ) (Φ := ZE π (K := K) (b := b))
    (fun v ϑ g i => ZE_zero v ϑ g i) (fun v ϑ g i => smooth_ZE hθ v ϑ g i) R Λ (η := η / 3) (by linarith))
  obtain ⟨p₂, h₂⟩ := eventually_atTop.1 near
  refine ⟨max p₁ p₂, fun p hp ϑ hϑ => ?_⟩
  have hp0 : 0 < p := hp₁.trans_le ((le_max_left _ _).trans hp)
  obtain ⟨a1, a2⟩ := h₁ p ((le_max_left _ _).trans hp)
  have a3 := h₂ p ((le_max_right _ _).trans hp)
  have mD : Measurable fun (g : Pt K b → ℝ) i => √(π.D K b) * g i := by fun_prop
  have key : ∀ ζ : Fin (p ^ 2) → Pt K b → ℝ, Good ζ → (fun g => π.piv p (π.outE ϑ g ζ)) = ZE π (eps p) (cnt ζ) ϑ :=
    fun ζ hζ => funext fun g => funext fun i => piv_outE h (by omega) hπ hp0 hζ ϑ g i
  have t := tv_draw (K := K) (b := b) (f := fun g ζ => π.piv p (π.outE ϑ g ζ)) (S := fun g i => √(π.D K b) * g i)
    (fun ζ hζ => by rw [key ζ hζ]; exact (continuous_ZE h hθ hp0 hζ ϑ).measurable) mD
    (η := η / 3) (by linarith) a1 a2 fun ζ hζ hc => by
      have mY := (continuous_ZE h hθ hp0 hζ ϑ).measurable
      have t := a3 (cnt ζ) hc ϑ hϑ mY
      rw [← key ζ hζ] at t
      exact t
  exact t.mono (by linarith)

end Final

end OpenInterp
