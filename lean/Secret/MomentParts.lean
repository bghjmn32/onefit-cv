import Secret.Glue
import Secret.PostMom
/-! # The moment block for the linear margin loss from three independent pieces

`ξ` is a centred raw-data sample and `h` the hidden constants; the data are `shift h.2 ξ`.
`SizeBlock`: the squared length of the output weights is close to one on average over `(h, ξ)`.
`DiagBlock`: exact identity for the diagonal terms of the error variance, for every `h`.
`CrossBlock`: the off-diagonal terms, averaged over `ξ`, are close to their limit for most `h`.
`momentBlock_of` derives the moment block. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_self_nonneg measurable_dot₂)
open scoped ENNReal NNReal

namespace Secret
variable {K b d : ℕ}

/-- Output weights of fold `k` as a function of the hidden constants and the centred sample. -/
noncomputable def wh0 (hard : Bool) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (ξ : Pt K b → Raw d) (k : Fin K) : Fin d → ℝ :=
  wvec hard e0 κ h (shift h.2 ξ) k

/-- `n^{-1/2} ∑_{i ∈ I_k} ξ_i`. -/
noncomputable def xib (ξ : Pt K b → Raw d) (k : Fin K) : Fin d → ℝ := fun j => (√((K : ℝ) * b))⁻¹ * ∑ i : Fin b, (ξ (k, i)).1 j

/-- Contribution of block `k` to the scaled error. -/
noncomputable def Yk (hard : Bool) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (ξ : Pt K b → Raw d) (k : Fin K) : ℝ :=
  dot (xib ξ k) (wh0 hard e0 κ h ξ k)

/-- **Size of the output weights**, on average over hidden constants and sample. -/
def SizeBlock : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ ρ : ℝ, 0 < ρ → Ev fun e0 κ b => ∀ (hard : Bool) (k : Fin K),
    ∫⁻ q, ENNReal.ofReal |dot (wh0 hard e0 κ q.1 q.2 k) (wh0 hard e0 κ q.1 q.2 k) - 1|
      ∂(prior K (dim K b κ)).prod (sampleLaw K b (pop 0)) ≤ ENNReal.ofReal ρ

/-- **Diagonal terms.** For every choice of hidden constants: block `k` is independent of the
output weights of fold `k`. -/
def DiagBlock : Prop :=
  ∀ K b d : ℕ, 2 ≤ K → 1 ≤ b → 1 ≤ d → ∀ (hard : Bool) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (k : Fin K),
    MemLp (fun ξ : Pt K b → Raw d => Yk hard e0 κ h ξ k) 2 (sampleLaw K b (pop 0)) ∧
      Integrable (fun ξ : Pt K b → Raw d => dot (wh0 hard e0 κ h ξ k) (wh0 hard e0 κ h ξ k)) (sampleLaw K b (pop 0)) ∧
      ∫ ξ : Pt K b → Raw d, Yk hard e0 κ h ξ k ^ 2 ∂sampleLaw K b (pop 0)
        = (∫ ξ : Pt K b → Raw d, dot (wh0 hard e0 κ h ξ k) (wh0 hard e0 κ h ξ k) ∂sampleLaw K b (pop 0)) / K

/-- **Off-diagonal terms.** -/
def CrossBlock : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ ρ : ℝ, 0 < ρ → Ev fun e0 κ b => ∀ (hard : Bool) (k l : Fin K), k ≠ l →
    ∫⁻ h, ENNReal.ofReal |(∫ ξ : Pt K b → Raw (dim K b κ), Yk hard e0 κ h ξ k * Yk hard e0 κ h ξ l ∂sampleLaw K b (pop 0))
      - cLim hard K / (K * (K - 1))| ∂prior K (dim K b κ) ≤ ENNReal.ofReal ρ

/-- Conditional variance of the linear margin loss at a new example. -/
theorem var_linear (u w : Fin d → ℝ) : ∫ z, (dot z.1 w - risk (fun x => x) u w) ^ 2 ∂pop u = dot w w := by
  rw [risk_id, pop_eq_map, integral_map (by fun_prop) (by
    have : Measurable fun z : Raw d => (dot z.1 w - dot u w) ^ 2 := ((measurable_dot₂ measurable_fst measurable_const).sub_const _).pow_const 2
    exact this.aestronglyMeasurable)]
  have e : ∀ z : Raw d, (dot (fun j => u j + z.1 j) w - dot u w) ^ 2 = dot w z.1 ^ 2 := fun z => by
    rw [NetPrice.dot_add_left, NetPrice.dot_comm w]; ring
  simp only [e]
  have h1 : pop (0 : Fin d → ℝ) = (gs (Fin d)).prod (gs (Fin d)) := rfl
  rw [h1, integral_prod_eq_fst (f := fun x => dot w x ^ 2)]
  exact (sq_lin w).2
where
  integral_prod_eq_fst {f : (Fin d → ℝ) → ℝ} : ∫ z : (Fin d → ℝ) × (Fin d → ℝ), f z.1 ∂(gs (Fin d)).prod (gs (Fin d)) = ∫ x, f x ∂gs (Fin d) := by
    have := integral_fun_fst (μ := gs (Fin d)) (ν := gs (Fin d)) f
    simpa using this

theorem errW_blocks (hb : 0 < (K : ℝ) * b) (v : Fin d → ℝ) (ξ : Pt K b → Raw d) (W : Fin K → Fin d → ℝ) :
    errW (fun x => x) (meanOf v) (shift v ξ) W = ∑ k, dot (xib ξ k) (W k) := by
  have hr : √((K : ℝ) * b) * √((K : ℝ) * b) = K * b := Real.mul_self_sqrt hb.le
  have hr0 : 0 < √((K : ℝ) * b) := Real.sqrt_pos.2 hb
  have hK : (K : ℝ) ≠ 0 := left_ne_zero_of_mul hb.ne'
  have hb' : (b : ℝ) ≠ 0 := right_ne_zero_of_mul hb.ne'
  rw [errW_id]
  unfold linErr
  have h1 : ∑ p : Pt K b, dot (shift v ξ p).1 (W p.1) = b * ∑ k, dot (meanOf v) (W k) + ∑ k, ∑ i : Fin b, dot (ξ (k, i)).1 (W k) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : ∀ i : Fin b, dot (shift v ξ (k, i)).1 (W k) = dot (meanOf v) (W k) + dot (ξ (k, i)).1 (W k) := fun i =>
      NetPrice.dot_add_left _ _ _
    simp only [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : ∀ k, dot (xib ξ k) (W k) = (√((K : ℝ) * b))⁻¹ * ∑ i : Fin b, dot (ξ (k, i)).1 (W k) := fun k => by
    unfold xib
    rw [NetPrice.dot_smul_left, NetPrice.dot_sum_left]
  simp only [h3]
  rw [h1, ← Finset.mul_sum]
  have e : (√((K : ℝ) * b))⁻¹ = √((K : ℝ) * b) / (K * b) := by
    rw [eq_div_iff hb.ne', inv_mul_eq_iff_eq_mul₀ hr0.ne', hr]
  rw [e]
  field_simp
  ring

end Secret
