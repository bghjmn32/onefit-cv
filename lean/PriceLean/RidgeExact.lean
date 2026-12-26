import PriceLean.SqPrice
/-! # Ridge penalty with an affine loss: the least factor is exactly `√2` -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

lemma ridgeSq_of_gaussian {ι : Type} [Fintype ι] {P : Measure (ℝ × (ι → ℝ))} (h : IsGaussian P) : RidgeSq P where
  y := by
    have := IsGaussian.memLp_dual P (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)) 2 (by simp)
    exact this
  x i := by
    have := IsGaussian.memLp_dual P ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))) 2 (by simp)
    exact this

/-- The factor `lam` is admissible on the population `P`: whenever the law of the error `R̂-R̄`
is within `ε` of `N(0,(D_n+C_n)/n)` in total variation, the coverage of `R̂ ±
lam·z_{α/2}√(D_n/n)` is at least `1-α-ε`, for every `ε`. -/
def RidgeOk (K b : ℕ) (α lam : ℝ) {ι : Type} [Fintype ι] (P : Measure (ℝ × (ι → ℝ))) : Prop :=
  ∀ ε : ℝ, TVLe ((sampleLaw K b P).map fun x => Rhat (lossTable (ridge ι) x) - Rbar (ridge ι) P x)
      (gaussianReal 0 (Real.toNNReal ((Dn K b (ridge ι) P + Cn K b (ridge ι) P) / ((K : ℝ) * b)))) ε →
    1 - α - ε ≤ (sampleLaw K b P).real {x | |Rhat (lossTable (ridge ι) x) - Rbar (ridge ι) P x|
      ≤ lam * (plainWidth ((K : ℝ) * b) α (Dn K b (ridge ι) P) / 2)}

theorem ridge_widen_suffices (hK : 2 ≤ K) (hb : 1 ≤ b) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {ι : Type} [Fintype ι]
    {P : Measure (ℝ × (ι → ℝ))} [IsProbabilityMeasure P] (h : RidgeSq P) (hD : 0 < Dn K b (ridge ι) P) :
    RidgeOk K b α √2 P := by
  intro ε hε
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := mul_pos hK' hb'
  obtain ⟨c0, c1⟩ := ridge_Cn_mem h hK hb
  have hv : 0 < (Dn K b (ridge ι) P + Cn K b (ridge ι) P) / ((K : ℝ) * b) := div_pos (by linarith) hn
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have mT : Measurable (lossTable (K := K) (b := b) (ridge ι)) := measurable_ridge_table
  refine cover_of_err_near mT (measurable_Rbar_gen hb mT) (by simpa using hv) hα hα1 ?_ hε
  rw [Real.coe_toNNReal _ hv.le]
  have e : √2 * (plainWidth ((K : ℝ) * b) α (Dn K b (ridge ι) P) / 2)
      = √(2 * (Dn K b (ridge ι) P / ((K : ℝ) * b))) * zq (α / 2) := by
    rw [Real.sqrt_mul two_pos.le]; unfold plainWidth; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hz.le
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hn.le

theorem ridge_multiplier_lower (hK : 2 ≤ K) (hb : 1 ≤ b) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (h0 : 0 ≤ lam)
    (h : ∀ (m : ℕ) (P : Measure (ℝ × (Option (Fin m) → ℝ))), IsGaussian P → 0 < Dn K b (ridge _) P →
      RidgeOk K b α lam P) : √2 ≤ lam := by
  by_contra hlt
  have hlt' : lam < √2 := not_le.1 hlt
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := mul_pos hK' hb'
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have c : Tendsto (fun cs : ℝ => √(1 + cs)) (𝓝[<] 1) (𝓝 √2) := by
    have : Continuous fun cs : ℝ => √(1 + cs) := by fun_prop
    have h := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [one_add_one_eq_two] at h
  obtain ⟨cs, hcs, hcs0, hcs1⟩ := ((c.eventually (lt_mem_nhds hlt')).and (Ioo_mem_nhdsLT one_pos)).exists
  have q1 : 0 < √(1 + cs) := Real.sqrt_pos.2 (by linarith)
  have hq : lam * zq (α / 2) / √(1 + cs) < zq (α / 2) := by
    rw [div_lt_iff₀ q1, mul_comm]
    exact mul_lt_mul_of_pos_left hcs hz
  set g := Phi (zq (α / 2)) - Phi (lam * zq (α / 2) / √(1 + cs)) with hg
  have g0 : 0 < g := by linarith [Phi_strictMono hq]
  have hPz : Phi (zq (α / 2)) = 1 - α / 2 := Phi_zq (by linarith) (by linarith)
  obtain ⟨r, hr, Hr⟩ := Metric.eventually_nhds_iff.1 (gauss_var_near (show (0 : ℝ) < 1 + cs by linarith)
    (show 0 < g / 4 by linarith))
  obtain ⟨m, π₀, π₁, δ, δ0, δt, δ1, -, -, -, D1, -, C1, -, -, -, E1, -⟩ :=
    ridge_core hK hb hcs0.le hcs1 (show 0 < g / 4 by linarith) (t' := r / 4) (by linarith)
  have V := Hr (y := 1 + cs + 2 * δ) (by
    rw [Real.dist_eq, show 1 + cs + 2 * δ - (1 + cs) = 2 * δ by ring, abs_of_pos (by linarith)]; linarith) _ hn
  have mT : Measurable (lossTable (K := K) (b := b) (ridge (Option (Fin m)))) := measurable_ridge_table
  have mR : Measurable (Rbar (K := K) (b := b) (ridge (Option (Fin m))) (rpop π₁ m)) := measurable_Rbar_gen hb mT
  rw [jointLaw_err mT mR] at E1
  have H := h m (rpop π₁ m) (isGaussian_rpop _ _) (by rw [D1]; exact one_pos) (g / 4 + g / 4) (by
    rw [D1, C1, show (1 : ℝ) + (cs + 2 * δ) = 1 + cs + 2 * δ by ring]
    exact E1.trans V.symm)
  rw [D1] at H
  have mS : MeasurableSet {x : ℝ | |x| ≤ lam * (plainWidth ((K : ℝ) * b) α 1 / 2)} :=
    measurableSet_le (by fun_prop) measurable_const
  have mE : Measurable fun x : Pt K b → ℝ × (Option (Fin m) → ℝ) =>
      Rhat (lossTable (ridge (Option (Fin m))) x) - Rbar (ridge (Option (Fin m))) (rpop π₁ m) x :=
    (measurable_Rhat.comp mT).sub mR
  have a1 := (abs_le.1 (E1 _ mS)).2
  rw [map_measureReal_apply mE mS] at a1
  have hv : 0 < (1 + cs) / ((K : ℝ) * b) := div_pos (by linarith) hn
  have a2 : (gaussianReal 0 (Real.toNNReal ((1 + cs) / ((K : ℝ) * b)))).real
      {x : ℝ | |x| ≤ lam * (plainWidth ((K : ℝ) * b) α 1 / 2)} = 2 * Phi (lam * zq (α / 2) / √(1 + cs)) - 1 := by
    have k := gauss_abs_scale (v := Real.toNNReal ((1 + cs) / ((K : ℝ) * b))) (by simpa using hv)
      (r := lam * zq (α / 2) / √(1 + cs)) (div_nonneg (mul_nonneg h0 hz.le) q1.le)
    rw [Real.coe_toNNReal _ hv.le] at k
    have e : lam * zq (α / 2) / √(1 + cs) * √((1 + cs) / ((K : ℝ) * b))
        = lam * (plainWidth ((K : ℝ) * b) α 1 / 2) := by
      rw [show (1 + cs) / ((K : ℝ) * b) = (1 + cs) * (1 / ((K : ℝ) * b)) by ring, Real.sqrt_mul (by linarith)]
      unfold plainWidth
      field_simp
    rwa [e] at k
  rw [a2] at a1
  have a3 : (sampleLaw K b (rpop π₁ m)).real ((fun x : Pt K b → ℝ × (Option (Fin m) → ℝ) =>
      Rhat (lossTable (ridge (Option (Fin m))) x) - Rbar (ridge (Option (Fin m))) (rpop π₁ m) x) ⁻¹'
        {x : ℝ | |x| ≤ lam * (plainWidth ((K : ℝ) * b) α 1 / 2)})
      = (sampleLaw K b (rpop π₁ m)).real {x | |Rhat (lossTable (ridge (Option (Fin m))) x)
        - Rbar (ridge (Option (Fin m))) (rpop π₁ m) x| ≤ lam * (plainWidth ((K : ℝ) * b) α 1 / 2)} := rfl
  rw [a3] at a1
  linarith

theorem ridge_multiplier_isLeast (hK : 2 ≤ K) (hb : 1 ≤ b) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    IsLeast {lam : ℝ | 0 ≤ lam ∧ ∀ (ι : Type) (_ : Fintype ι) (P : Measure (ℝ × (ι → ℝ))), IsProbabilityMeasure P →
      RidgeSq P → 0 < Dn K b (ridge ι) P → RidgeOk K b α lam P} √2 := by
  refine ⟨⟨Real.sqrt_nonneg _, fun ι _ P _ h hD => ridge_widen_suffices hK hb hα hα1 h hD⟩, ?_⟩
  rintro lam ⟨h0, h⟩
  refine ridge_multiplier_lower hK hb hα hα1 h0 fun m P hG hD => ?_
  exact h _ inferInstance P inferInstance (ridgeSq_of_gaussian hG) hD

end PriceOfTable
