import PriceLean.PairClass
/-! # From a hard pair to confidence intervals -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

/-- All conclusions for a pair of populations, item by item, for an arbitrary learning rule. -/
structure PairGap (K b : ℕ) {Z : Type*} [MeasurableSpace Z] (ℓ : Rule Z) (α η : ℝ) (P₀ P₁ : Measure Z) : Prop where
  prob₀ : IsProbabilityMeasure P₀
  prob₁ : IsProbabilityMeasure P₁
  meas : Measurable (lossTable (K := K) (b := b) ℓ)
  sq₀ : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P₀)
  sq₁ : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P₁)
  D₀ : |Dn K b ℓ P₀ - 1| ≤ η
  D₁ : |Dn K b ℓ P₁ - 1| ≤ η
  C₀ : |Cn K b ℓ P₀| ≤ η
  C₁ : |Cn K b ℓ P₁ - 1| ≤ η
  /-- the loss table does not separate the two sides -/
  table : TVLe (tableLaw K b ℓ P₀) (tableLaw K b ℓ P₁) η
  /-- the textbook interval (with the true `D_n`) is valid under `P₀` -/
  usual₀ : 1 - α - η ≤ (sampleLaw K b P₀).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P₀ x|
    ≤ zq (α / 2) * √(Dn K b ℓ P₀ / ((K : ℝ) * b))}
  /-- the same interval undercovers under `P₁` -/
  usual₁ : (sampleLaw K b P₁).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P₁ x|
    ≤ zq (α / 2) * √(Dn K b ℓ P₁ / ((K : ℝ) * b))} ≤ 2 * Phi (zq (α / 2) / √2) - 1 + η
  /-- the price: a confidence set that reads only the table and covers well enough under `P₁` has
  expected width at least `√2 - η` times the textbook width under `P₀` -/
  width : ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
    ∀ C : Set (((Pt K b → ℝ) × 𝒰) × ℝ), MeasurableSet C → 1 - α ≤ coverage K b ℓ P₁ ν C →
      ENNReal.ofReal ((√2 - η) * plainWidth ((K : ℝ) * b) α (Dn K b ℓ P₀)) ≤ meanWidth K b ℓ P₀ ν C

theorem gap_of_pair {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ e ≤ η ∧ ∀ (K b : ℕ), 2 ≤ K → 1 ≤ b → ∀ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z) (P₀ P₁ : Measure Z),
      LearnerPair K b ℓ e P₀ P₁ → PairGap K b ℓ α η P₀ P₁ := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hPz : Phi (zq (α / 2)) = 1 - α / 2 := Phi_zq (by linarith) (by linarith)
  set z := zq (α / 2) with hzdef
  have s2 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 two_pos
  have t1 : Tendsto (fun e : ℝ => 2 * Phi (z * √(1 - e)) - 1 - e) (𝓝[>] 0) (𝓝 (1 - α)) := by
    have c : Continuous fun e : ℝ => 2 * Phi (z * √(1 - e)) - 1 - e :=
      ((continuous_const.mul (Phi_continuous.comp (by fun_prop))).sub continuous_const).sub continuous_id
    have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [sub_zero, Real.sqrt_one, mul_one, hPz] at h
    rwa [show 2 * (1 - α / 2) - 1 = 1 - α by ring] at h
  have t2 : Tendsto (fun e : ℝ => 2 * Phi (z * √(1 + e) / √2) - 1 + e) (𝓝[>] 0) (𝓝 (2 * Phi (z / √2) - 1)) := by
    have c : Continuous fun e : ℝ => 2 * Phi (z * √(1 + e) / √2) - 1 + e :=
      ((continuous_const.mul (Phi_continuous.comp (by fun_prop))).sub continuous_const).add continuous_id
    have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [add_zero, Real.sqrt_one, mul_one] using h
  have t3 : Tendsto (fun e : ℝ => √2 * zq (α / 2 + e) - (√2 - η) * z * √(1 + e)) (𝓝[>] 0) (𝓝 (η * z)) := by
    have c1 : ContinuousAt (fun e : ℝ => zq (α / 2 + e)) 0 := by
      have k : ContinuousAt zq (α / 2 + 0) := by rw [add_zero]; exact zq_continuousAt (by linarith) (by linarith)
      exact ContinuousAt.comp (f := fun e : ℝ => α / 2 + e) k (by fun_prop)
    have c : ContinuousAt (fun e : ℝ => √2 * zq (α / 2 + e) - (√2 - η) * z * √(1 + e)) 0 :=
      (continuousAt_const.mul c1).sub (by fun_prop)
    have h := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [add_zero, Real.sqrt_one, mul_one, ← hzdef] at h
    rwa [show √2 * z - (√2 - η) * z = η * z by ring] at h
  obtain ⟨e, h1, h2, h3, he0, he1⟩ := ((t1.eventually (lt_mem_nhds (by linarith : 1 - α - η < 1 - α))).and
    ((t2.eventually (gt_mem_nhds (by linarith : 2 * Phi (z / √2) - 1 < 2 * Phi (z / √2) - 1 + η))).and
    ((t3.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < η * z))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < min η (min (1 / 2) ((1 - α) / 2)) by
        exact lt_min hη (lt_min (by norm_num) (by linarith))))))).exists
  have eη : e < η := he1.trans_le (min_le_left _ _)
  have e2 : e < 1 / 2 := he1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : e < (1 - α) / 2 := he1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨e, he0, eη.le, fun K b hK hb Z _ ℓ P₀ P₁ H => ?_⟩
  have := H.prob₀
  have := H.prob₁
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have mE : ∀ P : Measure Z, IsProbabilityMeasure P → Measurable fun x : Pt K b → Z => Rhat (lossTable ℓ x) - Rbar ℓ P x :=
    fun P _ => (measurable_Rhat.comp H.meas).sub (measurable_Rbar_gen hb H.meas)
  have mS : ∀ r : ℝ, MeasurableSet {x : ℝ | |x| ≤ r} := fun r => measurableSet_le (by fun_prop) measurable_const
  have D0 := abs_le.1 H.D₀
  have D1 := abs_le.1 H.D₁
  have sD : ∀ D : ℝ, 0 ≤ D → √(D / ((K : ℝ) * b)) = √D * √(1 / ((K : ℝ) * b)) := fun D hD => by
    rw [← Real.sqrt_mul hD, mul_one_div]
  have calc0 : ∀ (P : Measure Z) (_ : IsProbabilityMeasure P) (v : ℝ), 0 < v → TVLe ((sampleLaw K b P).map fun x => Rhat (lossTable ℓ x) - Rbar ℓ P x)
      (gaussianReal 0 (Real.toNNReal v)) e → ∀ r : ℝ, 0 ≤ r →
      |(sampleLaw K b P).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P x| ≤ r * √v} - (2 * Phi r - 1)| ≤ e := by
    intro P _ v hv h r hr
    have k := h _ (mS (r * √v))
    rw [map_measureReal_apply (mE P inferInstance) (mS _)] at k
    have g := gauss_abs_scale (v := Real.toNNReal v) (by simpa using hv) hr
    rw [Real.coe_toNNReal _ hv.le] at g
    rw [g] at k
    exact k
  refine
    { prob₀ := H.prob₀
      prob₁ := H.prob₁
      meas := H.meas
      sq₀ := H.sq₀
      sq₁ := H.sq₁
      D₀ := H.D₀.trans eη.le
      D₁ := H.D₁.trans eη.le
      C₀ := H.C₀.trans eη.le
      C₁ := H.C₁.trans eη.le
      table := H.table.symm.mono eη.le
      usual₀ := ?_
      usual₁ := ?_
      width := ?_ }
  · have k := calc0 P₀ inferInstance (1 / ((K : ℝ) * b)) (by positivity) H.err₀ (z * √(Dn K b ℓ P₀)) (by positivity)
    rw [mul_assoc, ← sD _ (by linarith [D0.1])] at k
    have m : Phi (z * √(1 - e)) ≤ Phi (z * √(Dn K b ℓ P₀)) :=
      Phi_strictMono.monotone (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [D0.1])) hz.le)
    linarith [(abs_le.1 k).1]
  · have k := calc0 P₁ inferInstance (2 / ((K : ℝ) * b)) (by positivity) H.err₁ (z * √(Dn K b ℓ P₁) / √2) (by positivity)
    have e4 : z * √(Dn K b ℓ P₁) / √2 * √(2 / ((K : ℝ) * b)) = z * √(Dn K b ℓ P₁ / ((K : ℝ) * b)) := by
      rw [sD 2 two_pos.le, sD (Dn K b ℓ P₁) (by linarith [D1.1])]; field_simp
    rw [e4] at k
    have m : Phi (z * √(Dn K b ℓ P₁) / √2) ≤ Phi (z * √(1 + e) / √2) :=
      Phi_strictMono.monotone (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [D1.2])) hz.le) s2.le)
    linarith [(abs_le.1 k).2]
  · intro 𝒰 m𝒰 ν hν C hC hcov
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (H.width (by omega) hb ν hC hcov)
    have q0 : 0 < zq (α / 2 + e) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
    unfold plainWidth
    rw [← hzdef, sD 2 two_pos.le, sD _ (by linarith [D0.1])]
    set s := √(1 / ((K : ℝ) * b)) with hs
    have s0 : 0 ≤ s := Real.sqrt_nonneg _
    have key : (√2 - η) * z * √(Dn K b ℓ P₀) ≤ √2 * zq (α / 2 + e) := by
      rcases le_or_gt 0 (√2 - η) with h | h
      · have : (√2 - η) * z * √(Dn K b ℓ P₀) ≤ (√2 - η) * z * √(1 + e) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [D0.2])) (mul_nonneg h hz.le)
        linarith
      · have a1 : (√2 - η) * z * √(Dn K b ℓ P₀) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h.le hz.le) (Real.sqrt_nonneg _)
        have a2 : 0 < √2 * zq (α / 2 + e) := mul_pos s2 q0
        linarith
    calc (√2 - η) * (2 * z * (√(Dn K b ℓ P₀) * s)) = 2 * ((√2 - η) * z * √(Dn K b ℓ P₀)) * s := by ring
      _ ≤ 2 * (√2 * zq (α / 2 + e)) * s := mul_le_mul_of_nonneg_right (by linarith) s0
      _ = 2 * zq (α / 2 + e) * (√2 * s) := by ring

end PriceOfTable
