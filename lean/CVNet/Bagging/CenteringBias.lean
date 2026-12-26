import CVNet.Estimable.Variance
/-! # The bias of the variance estimate, for every learner

For every `K`-fold procedure with bounded loss, `s² = D + E Q(Δ)` (`s2_decomp`) and `E D̂ = D`, so the only bias of `V̂ = D̂ + Q(P_b d)` comes from
the leave-one-out centring `P_b`. Here it is bounded by `h_b = 2/√(b-1) + 1/(b-1)` times the energy
`n⁻¹ ∑ E d_{pq}²` of the deletion table (`abs_integral_Vhat_sub_s2_le`). No stability, no smoothness and no symmetry of the learner is used. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

/-- The factor `h_b = 2/√(b-1) + 1/(b-1)` of the centring error. -/
noncomputable def looFactor (b : ℕ) : ℝ := 2 / √((b : ℝ) - 1) + 1 / ((b : ℝ) - 1)

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)

/-- The energy of the deletion table: `n⁻¹ ∑_{p,q} E d_{pq}²`. The integrand is computed from the table itself. -/
noncomputable def tableEnergy : ℝ :=
  (∑ p : Pt K b, ∑ q : Pt K b, ∫ x, A.delTable x p q ^ 2 ∂sampleLaw K b P) / ((K : ℝ) * b)

/-- The energy of the centred table `Δ`. -/
noncomputable def deltaEnergy : ℝ :=
  (∑ p : Pt K b, ∑ q : Pt K b, ∫ x, A.Delta P x p q ^ 2 ∂sampleLaw K b P) / ((K : ℝ) * b)

variable [IsProbabilityMeasure P] {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
include hM

/-- Centring at the risk does not increase the second moment of an entry. -/
theorem integral_Delta_sq_le (p q : Pt K b) :
    ∫ x, A.Delta P x p q ^ 2 ∂sampleLaw K b P ≤ ∫ x, A.delTable x p q ^ 2 ∂sampleLaw K b P := by
  by_cases h : p.1 = q.1
  · simp [Delta, delTable, h]
  have b1 : BM fun x => A.Delta P x p q ^ 2 := (A.bm_Delta P hM p q).pow 2
  have b2 : BM fun x => A.delTable x p q ^ 2 := (A.bm_delTable hM p q).pow 2
  unfold sampleLaw
  rw [integral_resample P p b1, integral_resample P p b2]
  refine integral_mono
    (BM.integral_right (F := fun r : (Pt K b → Z) × Z => A.Delta P (Function.update r.1 p r.2) p q ^ 2) (b1.comp measurable_update') P).integrable
    (BM.integral_right (F := fun r : (Pt K b → Z) × Z => A.delTable (Function.update r.1 p r.2) p q ^ 2) (b2.comp measurable_update') P).integrable
    fun x => ?_
  have bφ : BM fun z => A.φ x p.1 ∅ z - A.φ x p.1 {q} z := (A.bm_phi hM x p.1 ∅).sub (A.bm_phi hM x p.1 {q})
  have e1 : ∀ z, A.delTable (Function.update x p z) p q = A.φ x p.1 ∅ z - A.φ x p.1 {q} z := fun z => by
    unfold delTable loss
    rw [ite_eq_right h, A.phi_update x p.1 ∅ p z (Or.inl rfl), A.phi_update x p.1 {q} p z (Or.inl rfl), Function.update_self]
  have e2 : ∀ z, A.Delta P (Function.update x p z) p q
      = (A.φ x p.1 ∅ z - A.φ x p.1 {q} z) - ∫ ζ, (A.φ x p.1 ∅ ζ - A.φ x p.1 {q} ζ) ∂P := fun z => by
    rw [A.Delta_diff P _ h, integral_sub (A.bm_phi hM x p.1 ∅).integrable (A.bm_phi hM x p.1 {q}).integrable]
    unfold dJ
    rw [A.J_update_self, A.J_update_self, insert_empty_eq]
    unfold risk
    ring
  simp only [e1, e2]
  have h3 := integral_sq_sub_mean_le P bφ 0
  simpa using h3

theorem deltaEnergy_le : A.deltaEnergy P ≤ A.tableEnergy P :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => A.integral_Delta_sq_le P hM p q) (by positivity)

/-- The row averages subtracted by the centring carry the fraction `1/(b-1)` of the energy. -/
theorem sum_integral_rowAvg_sq (hb : 2 ≤ b) :
    ∑ p : Pt K b, ∑ q : Pt K b, ∫ x, A.rowAvg P x p q ^ 2 ∂sampleLaw K b P
      = (∑ p : Pt K b, ∑ q : Pt K b, ∫ x, A.Delta P x p q ^ 2 ∂sampleLaw K b P) / ((b : ℝ) - 1) := by
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have h1 : ∀ p q : Pt K b, ∫ x, A.rowAvg P x p q ^ 2 ∂sampleLaw K b P
      = (∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), ∫ x, A.Delta P x (p.1, u) q ^ 2 ∂sampleLaw K b P) / ((b : ℝ) - 1) ^ 2 := by
    intro p q
    unfold rowAvg
    simp only [div_pow]
    rw [integral_div, integral_sq_sum_orth _ fun u _ => A.bm_Delta P hM (p.1, u) q]
    intro u _ v _ huv
    by_cases h : p.1 = q.1
    · simp [Delta, h]
    · simp only [A.Delta_diff P _ (show ((p.1, u) : Pt K b).1 ≠ q.1 from h), A.Delta_diff P _ (show ((p.1, v) : Pt K b).1 ≠ q.1 from h)]
      exact A.integral_dJ_mul_same P hM (p := (p.1, u)) (p' := (p.1, v)) (fun e => huv (congrArg Prod.snd e)) rfl q q
  simp only [h1]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun p q => ∫ x, A.Delta P x p q ^ 2 ∂sampleLaw K b P), Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_div]
  have h2 : ∑ i : Fin b, ∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), ∫ x, A.Delta P x (k, u) q ^ 2 ∂sampleLaw K b P
      = ((b : ℝ) - 1) * ∑ u : Fin b, ∫ x, A.Delta P x (k, u) q ^ 2 ∂sampleLaw K b P := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← card_ne u]
    congr 3
    ext i; simp [ne_comm]
  rw [h2]
  field_simp

/-- Exact form of the bias: only the centring of the table contributes. -/
theorem integral_Vhat_sub_s2 (hK : 2 ≤ K) (hb : 2 ≤ b) :
    ∫ x, A.Vhat x ∂sampleLaw K b P - A.s2 P
      = ∫ x, (Qform (center (A.delTable x)) - Qform (A.Delta P x)) ∂sampleLaw K b P := by
  have e : ∫ x, A.Vhat x ∂sampleLaw K b P = A.Dn P + ∫ x, Qform (center (A.delTable x)) ∂sampleLaw K b P := by
    unfold Vhat
    rw [integral_add (A.bm_Dhat hM).integrable (A.bm_Qcenter hM).integrable, A.integral_Dhat P hM hb]
  rw [e, (s2_decomp hK (by omega) P A hM).1, A.Cn_eq_Delta,
    integral_sub (A.bm_Qcenter hM).integrable (A.bm_QΔ P hM).integrable]
  ring

/-- **Bias of the variance estimate, for every learner.** For every `K`-fold procedure with bounded loss, every data law, `K ≥ 2` folds of `b ≥ 2` points,
`|E V̂ - s²| ≤ h_b · n⁻¹ ∑ E d_{pq}²` with `h_b = 2/√(b-1) + 1/(b-1)`. The loss may be discontinuous and the learner need not be stable. -/
theorem abs_integral_Vhat_sub_s2_le (hK : 2 ≤ K) (hb : 2 ≤ b) :
    |∫ x, A.Vhat x ∂sampleLaw K b P - A.s2 P| ≤ looFactor b * A.tableEnergy P := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hbr : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  set n : ℝ := (K : ℝ) * b with hn
  have hn0 : 0 < n := mul_pos hKr hbr
  set s : ℝ := √((b : ℝ) - 1) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hb1
  have hs2 : s ^ 2 = (b : ℝ) - 1 := Real.sq_sqrt hb1.le
  have ba : ∀ p q, BM fun x => A.rowAvg P x p q := A.bm_rowAvg P hM
  have bΔ : ∀ p q, BM fun x => A.Delta P x p q := A.bm_Delta P hM
  set t : Pt K b → Pt K b → (Pt K b → Z) → ℝ := fun p q x => if p.1 = q.1 then 0 else
    A.rowAvg P x p q * A.rowAvg P x q p - A.rowAvg P x p q * A.Delta P x q p
      - A.rowAvg P x q p * A.Delta P x p q with ht
  have bt : ∀ p q, BM (t p q) := fun p q => BM.ite _ (fun _ => (((ba p q).mul (ba q p)).sub
    ((ba p q).mul (bΔ q p))).sub ((ba q p).mul (bΔ p q))) fun _ => BM.const 0
  have hx : ∀ x, Qform (center (A.delTable x)) - Qform (A.Delta P x) = (∑ p, ∑ q, t p q x) / n := by
    intro x
    unfold Qform
    rw [← hn, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [ht]
    by_cases h : p.1 = q.1
    · simp [h]
    · simp only [h, ite_false]
      rw [A.center_delTable P hb x p q, A.center_delTable P hb x q p]
      ring
  set ER : Pt K b → Pt K b → ℝ := fun p q => ∫ x, A.rowAvg P x p q ^ 2 ∂sampleLaw K b P with hER
  set ED : Pt K b → Pt K b → ℝ := fun p q => ∫ x, A.Delta P x p q ^ 2 ∂sampleLaw K b P with hED
  have ER0 : ∀ p q, 0 ≤ ER p q := fun p q => integral_nonneg fun x => sq_nonneg _
  have ED0 : ∀ p q, 0 ≤ ED p q := fun p q => integral_nonneg fun x => sq_nonneg _
  have hone : ∀ p q, ∫ x, |t p q x| ∂sampleLaw K b P
      ≤ (ER p q + ER q p) / 2 + (s * ER p q + ED q p / s) / 2 + (s * ER q p + ED p q / s) / 2 := by
    intro p q
    by_cases h : p.1 = q.1
    · simp only [ht, h, ite_true, abs_zero, integral_zero]
      have := ER0 p q; have := ER0 q p; have := ED0 p q; have := ED0 q p
      positivity
    · have m1 := integral_abs_mul_le (μ := sampleLaw K b P) (ba p q) (ba q p) one_pos
      have m2 := integral_abs_mul_le (μ := sampleLaw K b P) (ba p q) (bΔ q p) hs0
      have m3 := integral_abs_mul_le (μ := sampleLaw K b P) (ba q p) (bΔ p q) hs0
      have b1 := ((ba p q).mul (ba q p)).abs
      have b2 := ((ba p q).mul (bΔ q p)).abs
      have b3 := ((ba q p).mul (bΔ p q)).abs
      have hpt : ∀ x, |t p q x| ≤ |A.rowAvg P x p q * A.rowAvg P x q p| + |A.rowAvg P x p q * A.Delta P x q p|
          + |A.rowAvg P x q p * A.Delta P x p q| := by
        intro x
        simp only [ht, h, ite_false]
        exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      have h1 := integral_mono (μ := sampleLaw K b P) (bt p q).abs.integrable ((b1.add b2).add b3).integrable hpt
      rw [integral_add (b1.add b2).integrable b3.integrable, integral_add b1.integrable b2.integrable] at h1
      rw [one_mul, div_one] at m1
      exact h1.trans (add_le_add (add_le_add m1 m2) m3)
  have sw : ∀ E : Pt K b → Pt K b → ℝ, ∑ p, ∑ q, E q p = ∑ p, ∑ q, E p q := fun E => Finset.sum_comm
  have hsum : ∑ p, ∑ q, ((ER p q + ER q p) / 2 + (s * ER p q + ED q p / s) / 2 + (s * ER q p + ED p q / s) / 2)
      = looFactor b * ∑ p, ∑ q, ED p q := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, sw ER, sw ED]
    rw [show ∑ p, ∑ q, ER p q = (∑ p, ∑ q, ED p q) / ((b : ℝ) - 1) from A.sum_integral_rowAvg_sq P hM hb]
    unfold looFactor
    rw [← hs, ← hs2]
    field_simp
    ring
  rw [A.integral_Vhat_sub_s2 P hM hK hb]
  simp only [hx]
  rw [integral_div, abs_div, abs_of_pos hn0]
  have h2 : |∫ x, ∑ p, ∑ q, t p q x ∂sampleLaw K b P| ≤ looFactor b * ∑ p, ∑ q, ED p q := by
    refine (abs_integral_le_integral_abs).trans ((integral_abs_sum_le _ fun p _ => BM.sum _ fun q _ => bt p q).trans ?_)
    rw [← hsum]
    exact Finset.sum_le_sum fun p _ => (integral_abs_sum_le _ fun q _ => bt p q).trans (Finset.sum_le_sum fun q _ => hone p q)
  have hf0 : 0 ≤ looFactor b := by unfold looFactor; rw [← hs]; positivity
  calc _ ≤ looFactor b * (∑ p, ∑ q, ED p q) / n := div_le_div_of_nonneg_right h2 hn0.le
    _ = looFactor b * A.deltaEnergy P := by unfold deltaEnergy; rw [mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (A.deltaEnergy_le P hM) hf0

end CVArray

/-- `h_b ≤ 3 √(2K) / √n`. -/
theorem looFactor_le {K b : ℕ} (hK : 1 ≤ K) (hb : 2 ≤ b) : 0 ≤ looFactor b ∧ looFactor b ≤ 3 * √(2 * K) / √((K : ℝ) * b) := by
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb1 : (1 : ℝ) ≤ (b : ℝ) - 1 := by linarith
  have hb0 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have hs0 : 0 < √((b : ℝ) - 1) := Real.sqrt_pos.mpr hb0
  have hs1 : 1 ≤ √((b : ℝ) - 1) := Real.one_le_sqrt.mpr hb1
  have hs2 : √((b : ℝ) - 1) ^ 2 = (b : ℝ) - 1 := Real.sq_sqrt hb0.le
  refine ⟨by unfold looFactor; positivity, ?_⟩
  have h1 : looFactor b ≤ 3 / √((b : ℝ) - 1) := by
    unfold looFactor
    have : 1 / ((b : ℝ) - 1) ≤ 1 / √((b : ℝ) - 1) :=
      one_div_le_one_div_of_le hs0 (by nlinarith)
    calc _ ≤ 2 / √((b : ℝ) - 1) + 1 / √((b : ℝ) - 1) := by linarith
      _ = _ := by ring
  refine h1.trans ?_
  have hn0 : 0 < √((K : ℝ) * b) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ hs0 hn0, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  nlinarith

end CVNet
