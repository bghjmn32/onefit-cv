import CVBasics.Defs.Table
import CVBasics.Defs.Asymptotic

/-! # Penalised linear classifiers -/

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace CVBasics.Linear

variable {K b d : ℕ}

/-- The space of signed rows, `ℝ^d`. -/
abbrev Row (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Training size `L = (K-1) b`. -/
def trainSize (K b : ℕ) : ℕ := (K - 1) * b

/-- The ridge-penalised objective `L⁻¹ ∑_{j∈T} ℓ(z_jᵀw) + λ‖w‖²/2`; the denominator stays `L`
after a deletion. -/
noncomputable def ridgeObj (ℓ : ℝ → ℝ) (lam : ℝ) (T : Finset (Slot K b)) (z : Slot K b → Row d)
    (w : Row d) : ℝ :=
  ((trainSize K b : ℕ) : ℝ)⁻¹ * ∑ j ∈ T, ℓ (inner ℝ (z j) w) + lam * ‖w‖ ^ 2 / 2

open Classical in
/-- The exact minimiser `ŵ(T)`: a global minimiser if one exists (it is unique under A3), and 0
otherwise (which does not happen under A3). -/
noncomputable def ridgeFit (ℓ : ℝ → ℝ) (lam : ℝ) (T : Finset (Slot K b)) (z : Slot K b → Row d) :
    Row d :=
  if h : ∃ w, ∀ v, ridgeObj ℓ lam T z w ≤ ridgeObj ℓ lam T z v then h.choose else 0

/-- The misclassification loss `χ(u) = 1{u<0}`. -/
noncomputable def chi (u : ℝ) : ℝ := if u < 0 then 1 else 0

/-- The data of a linear classifier: design, loss, penalty. -/
structure LinModel (d : ℕ) where
  mean : Row d
  cov : Matrix (Fin d) (Fin d) ℝ
  ℓ : ℝ → ℝ
  lam : ℝ

/-- Condition A3: `λ > 0`; `ℓ` is convex and `C³` with first three derivatives bounded by `B₁,
B₂, B₃`, and `b₀ = |ℓ'(0)| > 0`. `ℓ` and `λ` are constants that do not vary with `n`, so A3 is a
condition on `(ℓ, λ)` only. -/
def A3 (ℓ : ℝ → ℝ) (lam B1 B2 B3 b0 : ℝ) : Prop :=
  0 < lam ∧ ConvexOn ℝ Set.univ ℓ ∧ ContDiff ℝ 3 ℓ ∧
  (∀ u, |deriv ℓ u| ≤ B1) ∧ (∀ u, |iteratedDeriv 2 ℓ u| ≤ B2) ∧
  (∀ u, |iteratedDeriv 3 ℓ u| ≤ B3) ∧ b0 = |deriv ℓ 0| ∧ 0 < b0

lemma A3.lipschitz {ℓ : ℝ → ℝ} {lam B1 B2 B3 b0 : ℝ} (h : A3 ℓ lam B1 B2 B3 b0) :
    0 ≤ B1 ∧ ∀ u v, |ℓ u - ℓ v| ≤ B1 * |u - v| := by
  obtain ⟨-, -, hC, hB1, -⟩ := h
  have hd : Differentiable ℝ ℓ := hC.differentiable (by norm_num)
  refine ⟨(abs_nonneg _).trans (hB1 0), fun u v => ?_⟩
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := ℓ) (C := B1)
    (fun x _ => hd x) (fun x _ => by rw [Real.norm_eq_abs]; exact hB1 x) (Set.mem_univ v) (Set.mem_univ u)
  simpa [Real.norm_eq_abs] using this

/-- The full fit of fold `t`, `ŵ_t = ŵ(S_t)`. -/
noncomputable def wFold (M : LinModel d) (t : Fin K) (z : Slot K b → Row d) : Row d :=
  ridgeFit M.ℓ M.lam (trainSet t) z

/-- The fit after deleting `j`, `ŵ(S_t \ {j})`. -/
noncomputable def wFoldDel (M : LinModel d) (t : Fin K) (j : Slot K b) (z : Slot K b → Row d) : Row d :=
  ridgeFit M.ℓ M.lam (trainSet t \ {j}) z

lemma ridgeObj_congr (ℓ : ℝ → ℝ) (lam : ℝ) (T : Finset (Slot K b)) {z z' : Slot K b → Row d}
    (h : ∀ i ∈ T, z i = z' i) : ridgeObj ℓ lam T z = ridgeObj ℓ lam T z' := by
  funext w; unfold ridgeObj
  rw [Finset.sum_congr rfl fun i hi => by rw [h i hi]]

lemma ridgeFit_reads (ℓ : ℝ → ℝ) (lam : ℝ) (T : Finset (Slot K b)) :
    ReadsOnly T (fun z : Slot K b → Row d => ridgeFit ℓ lam T z) := by
  intro z z' h
  show ridgeFit ℓ lam T z = ridgeFit ℓ lam T z'
  unfold ridgeFit
  rw [ridgeObj_congr ℓ lam T h]

section RidgeRegular
variable {ℓ : ℝ → ℝ} {lam B : ℝ} {T : Finset (Slot K b)}

lemma trainSize_inv_nonneg : 0 ≤ ((trainSize K b : ℕ) : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)

lemma ridgeObj_sub_le (hℓ : ∀ u v, |ℓ u - ℓ v| ≤ B * |u - v|) (hB : 0 ≤ B)
    (z z' : Slot K b → Row d) (w : Row d) :
    |ridgeObj ℓ lam T z w - ridgeObj ℓ lam T z' w| ≤
      ((trainSize K b : ℕ) : ℝ)⁻¹ * (B * ((∑ j ∈ T, ‖z j - z' j‖) * ‖w‖)) := by
  unfold ridgeObj
  have h1 : (((trainSize K b : ℕ) : ℝ)⁻¹ * ∑ j ∈ T, ℓ (inner ℝ (z j) w) + lam * ‖w‖ ^ 2 / 2) -
      (((trainSize K b : ℕ) : ℝ)⁻¹ * ∑ j ∈ T, ℓ (inner ℝ (z' j) w) + lam * ‖w‖ ^ 2 / 2) =
      ((trainSize K b : ℕ) : ℝ)⁻¹ * ∑ j ∈ T, (ℓ (inner ℝ (z j) w) - ℓ (inner ℝ (z' j) w)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [h1, abs_mul, abs_of_nonneg trainSize_inv_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ trainSize_inv_nonneg
  calc |∑ j ∈ T, (ℓ (inner ℝ (z j) w) - ℓ (inner ℝ (z' j) w))|
      ≤ ∑ j ∈ T, |ℓ (inner ℝ (z j) w) - ℓ (inner ℝ (z' j) w)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ T, B * (‖z j - z' j‖ * ‖w‖) := Finset.sum_le_sum fun j _ => by
        calc |ℓ (inner ℝ (z j) w) - ℓ (inner ℝ (z' j) w)|
            ≤ B * |inner ℝ (z j) w - inner ℝ (z' j) w| := hℓ _ _
          _ = B * |inner ℝ (z j - z' j) w| := by rw [inner_sub_left]
          _ ≤ B * (‖z j - z' j‖ * ‖w‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hB
    _ = B * ((∑ j ∈ T, ‖z j - z' j‖) * ‖w‖) := by rw [← Finset.mul_sum, Finset.sum_mul]

lemma ridgeObj_lower (hℓ : ∀ u v, |ℓ u - ℓ v| ≤ B * |u - v|) (hB : 0 ≤ B)
    (z : Slot K b → Row d) (w : Row d) :
    ridgeObj ℓ lam T z 0 + lam * ‖w‖ ^ 2 / 2 -
        ((trainSize K b : ℕ) : ℝ)⁻¹ * (B * ((∑ j ∈ T, ‖z j‖) * ‖w‖)) ≤ ridgeObj ℓ lam T z w := by
  have h := ridgeObj_sub_le (lam := lam) (T := T) hℓ hB z (fun _ => 0) w
  have e1 : ridgeObj ℓ lam T (fun _ => (0 : Row d)) w =
      ((trainSize K b : ℕ) : ℝ)⁻¹ * ∑ j ∈ T, ℓ 0 + lam * ‖w‖ ^ 2 / 2 := by
    simp [ridgeObj]
  have e2 : ridgeObj ℓ lam T z 0 = ((trainSize K b : ℕ) : ℝ)⁻¹ * ∑ j ∈ T, ℓ 0 := by
    simp [ridgeObj]
  simp only [sub_zero] at h
  rw [e1] at h
  rw [e2]
  have := (abs_le.1 h).1
  linarith

lemma ridgeObj_exists_min (hlam : 0 < lam) (hℓ : ∀ u v, |ℓ u - ℓ v| ≤ B * |u - v|) (hB : 0 ≤ B)
    (z : Slot K b → Row d) : ∃ w, ∀ v, ridgeObj ℓ lam T z w ≤ ridgeObj ℓ lam T z v := by
  have hcontℓ : Continuous ℓ := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨B, hB⟩) fun u v => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]; exact hℓ u v
  set c := ((trainSize K b : ℕ) : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := trainSize_inv_nonneg
  set S := ∑ j ∈ T, ‖z j‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg _
  set ρ := 2 * (c * (B * S)) / lam with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hcont : Continuous (ridgeObj ℓ lam T z) := by
    unfold ridgeObj
    refine Continuous.add (continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)) ?_
    · exact hcontℓ.comp (continuous_const.inner continuous_id)
    · exact (continuous_const.mul (continuous_norm.pow 2)).div_const _
  obtain ⟨w, -, hmin⟩ := (isCompact_closedBall (0 : Row d) ρ).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hρ0⟩ hcont.continuousOn
  refine ⟨w, fun v => ?_⟩
  by_cases hv : v ∈ Metric.closedBall (0 : Row d) ρ
  · exact isMinOn_iff.1 hmin v hv
  · have h0 := isMinOn_iff.1 hmin 0 (Metric.mem_closedBall_self hρ0)
    have hv' : ρ < ‖v‖ := by simpa using hv
    have hlow := ridgeObj_lower (lam := lam) (T := T) hℓ hB z v
    have h2 : 2 * (c * (B * S)) < lam * ‖v‖ := by
      rw [hρ, div_lt_iff₀ hlam] at hv'; linarith
    have h3 : 0 ≤ ‖v‖ * (lam * ‖v‖ - 2 * (c * (B * S))) := mul_nonneg (norm_nonneg _) (by linarith)
    nlinarith

lemma ridgeObj_growth (hconv : ConvexOn ℝ Set.univ ℓ) (z : Slot K b → Row d) {w₀ : Row d}
    (hmin : ∀ v, ridgeObj ℓ lam T z w₀ ≤ ridgeObj ℓ lam T z v) (w : Row d) :
    lam / 4 * ‖w - w₀‖ ^ 2 ≤ ridgeObj ℓ lam T z w - ridgeObj ℓ lam T z w₀ := by
  set m : Row d := (1 / 2 : ℝ) • (w₀ + w) with hm
  have hmm := hmin m
  have hconvj : ∀ j ∈ T, ℓ (inner ℝ (z j) m) ≤
      (ℓ (inner ℝ (z j) w₀) + ℓ (inner ℝ (z j) w)) / 2 := by
    intro j _
    have := hconv.2 (Set.mem_univ (inner ℝ (z j) w₀)) (Set.mem_univ (inner ℝ (z j) w))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    have e : inner ℝ (z j) m = 1 / 2 * inner ℝ (z j) w₀ + 1 / 2 * inner ℝ (z j) w := by
      rw [hm, inner_smul_right, inner_add_right]; ring
    rw [e]; linarith
  have hsum : ((trainSize K b : ℕ) : ℝ)⁻¹ * ∑ j ∈ T, ℓ (inner ℝ (z j) m) ≤
      (((trainSize K b : ℕ) : ℝ)⁻¹ * ∑ j ∈ T, ℓ (inner ℝ (z j) w₀)) / 2 +
        (((trainSize K b : ℕ) : ℝ)⁻¹ * ∑ j ∈ T, ℓ (inner ℝ (z j) w)) / 2 := by
    have h := Finset.sum_le_sum hconvj
    rw [← Finset.sum_div, Finset.sum_add_distrib] at h
    calc ((trainSize K b : ℕ) : ℝ)⁻¹ * ∑ j ∈ T, ℓ (inner ℝ (z j) m)
        ≤ ((trainSize K b : ℕ) : ℝ)⁻¹ *
            ((∑ j ∈ T, ℓ (inner ℝ (z j) w₀) + ∑ j ∈ T, ℓ (inner ℝ (z j) w)) / 2) :=
          mul_le_mul_of_nonneg_left h trainSize_inv_nonneg
      _ = _ := by ring
  have hnorm : ‖m‖ ^ 2 = (‖w₀‖ ^ 2 + ‖w‖ ^ 2) / 2 - ‖w - w₀‖ ^ 2 / 4 := by
    rw [hm, norm_smul, mul_pow, norm_add_sq_real, norm_sub_sq_real, real_inner_comm w₀ w]
    have : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
    rw [this]; ring
  unfold ridgeObj at hmm ⊢
  rw [hnorm] at hmm
  nlinarith [hsum, hmm]

lemma ridgeObj_min_unique (hlam : 0 < lam) (hconv : ConvexOn ℝ Set.univ ℓ) (z : Slot K b → Row d)
    {w₀ w₁ : Row d} (h₀ : ∀ v, ridgeObj ℓ lam T z w₀ ≤ ridgeObj ℓ lam T z v)
    (h₁ : ∀ v, ridgeObj ℓ lam T z w₁ ≤ ridgeObj ℓ lam T z v) : w₁ = w₀ := by
  have := ridgeObj_growth hconv z h₀ w₁
  have h2 := h₁ w₀
  have h3 : ‖w₁ - w₀‖ ^ 2 ≤ 0 := by nlinarith
  have : ‖w₁ - w₀‖ = 0 := by nlinarith [norm_nonneg (w₁ - w₀)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

lemma ridgeFit_spec (hlam : 0 < lam) (hℓ : ∀ u v, |ℓ u - ℓ v| ≤ B * |u - v|) (hB : 0 ≤ B)
    (z : Slot K b → Row d) (v : Row d) :
    ridgeObj ℓ lam T z (ridgeFit ℓ lam T z) ≤ ridgeObj ℓ lam T z v := by
  have hex := ridgeObj_exists_min (T := T) hlam hℓ hB z
  unfold ridgeFit
  rw [dite_eq_left hex]
  exact hex.choose_spec v

theorem continuous_ridgeFit (hlam : 0 < lam) (hconv : ConvexOn ℝ Set.univ ℓ)
    (hℓ : ∀ u v, |ℓ u - ℓ v| ≤ B * |u - v|) (hB : 0 ≤ B) :
    Continuous (fun z : Slot K b → Row d => ridgeFit ℓ lam T z) := by
  set c := ((trainSize K b : ℕ) : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := trainSize_inv_nonneg
  have hbound : ∀ z : Slot K b → Row d,
      lam * ‖ridgeFit ℓ lam T z‖ ≤ 2 * (c * (B * ∑ j ∈ T, ‖z j‖)) := by
    intro z
    have h0 := ridgeFit_spec (T := T) hlam hℓ hB z 0
    have hlow := ridgeObj_lower (lam := lam) (T := T) hℓ hB z (ridgeFit ℓ lam T z)
    set r := ‖ridgeFit ℓ lam T z‖
    have hS0 : 0 ≤ ∑ j ∈ T, ‖z j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    have h1 : lam * r ^ 2 / 2 ≤ c * (B * ((∑ j ∈ T, ‖z j‖) * r)) := by linarith
    rcases (norm_nonneg (ridgeFit ℓ lam T z)).eq_or_lt with hr | hr
    · rw [show r = 0 from hr.symm]; simp only [mul_zero]; positivity
    · have : r * (lam * r) ≤ r * (2 * (c * (B * ∑ j ∈ T, ‖z j‖))) := by nlinarith
      exact le_of_mul_le_mul_left this hr
  rw [continuous_iff_continuousAt]
  intro z₀
  set w₀ := ridgeFit ℓ lam T z₀
  set δ : (Slot K b → Row d) → ℝ := fun z => ∑ j ∈ T, ‖z j - z₀ j‖ with hδ
  set φ : (Slot K b → Row d) → ℝ := fun z =>
    2 / lam * (c * (B * δ z) * (‖w₀‖ + 2 * (c * (B * ∑ j ∈ T, ‖z j‖)) / lam)) with hφ
  have hδc : Continuous δ := by
    simp only [hδ]; fun_prop
  have hφc : Continuous φ := by
    rw [hφ]
    fun_prop
  have hφ0 : φ z₀ = 0 := by simp [hφ, hδ]
  have hE : ∀ z, ‖ridgeFit ℓ lam T z - w₀‖ ^ 2 ≤ φ z := by
    intro z
    set w := ridgeFit ℓ lam T z
    have g1 := ridgeObj_growth hconv z (ridgeFit_spec (T := T) hlam hℓ hB z) w₀
    have g2 := ridgeObj_growth hconv z₀ (ridgeFit_spec (T := T) hlam hℓ hB z₀) w
    have d1 := ridgeObj_sub_le (lam := lam) (T := T) hℓ hB z z₀ w₀
    have d2 := ridgeObj_sub_le (lam := lam) (T := T) hℓ hB z z₀ w
    rw [norm_sub_rev w₀ w] at g1
    have hcd : 0 ≤ c * (B * δ z) := by
      have : 0 ≤ δ z := Finset.sum_nonneg fun j _ => norm_nonneg _
      positivity
    have key : lam / 2 * ‖w - w₀‖ ^ 2 ≤ c * (B * δ z) * (‖w₀‖ + ‖w‖) := by
      have a1 := (abs_le.1 d1).2
      have a2 := (abs_le.1 d2).1
      simp only [hδ] at hcd ⊢
      nlinarith
    have hw : ‖w‖ ≤ 2 * (c * (B * ∑ j ∈ T, ‖z j‖)) / lam := by
      rw [le_div_iff₀ hlam]; linarith [hbound z]
    calc ‖w - w₀‖ ^ 2 = 2 / lam * (lam / 2 * ‖w - w₀‖ ^ 2) := by field_simp
      _ ≤ 2 / lam * (c * (B * δ z) * (‖w₀‖ + ‖w‖)) := by gcongr
      _ ≤ 2 / lam * (c * (B * δ z) * (‖w₀‖ + 2 * (c * (B * ∑ j ∈ T, ‖z j‖)) / lam)) := by gcongr
      _ = φ z := rfl
  have hsq : Tendsto (fun z => ‖ridgeFit ℓ lam T z - w₀‖ ^ 2) (𝓝 z₀) (𝓝 0) := by
    have := hφc.tendsto z₀
    rw [hφ0] at this
    exact squeeze_zero (fun z => sq_nonneg _) hE this
  have hn : Tendsto (fun z => ‖ridgeFit ℓ lam T z - w₀‖) (𝓝 z₀) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero] at this
    refine this.congr fun z => ?_
    simp [Function.comp, Real.sqrt_sq (norm_nonneg _)]
  exact tendsto_iff_norm_sub_tendsto_zero.2 hn

theorem measurable_ridgeFit (hlam : 0 < lam) (hconv : ConvexOn ℝ Set.univ ℓ)
    (hℓ : ∀ u v, |ℓ u - ℓ v| ≤ B * |u - v|) (hB : 0 ≤ B) :
    Measurable (fun z : Slot K b → Row d => ridgeFit ℓ lam T z) :=
  (continuous_ridgeFit hlam hconv hℓ hB).measurable

end RidgeRegular

/-- The learner of the linear classifier (no exogenous seed: the seed space of every fold is
`Unit`). -/
noncomputable def learner (M : LinModel d) : FoldSeedLearner K b (Row d) Unit (Row d) where
  fit t z _ := wFold M t z
  fitDel t j z _ := wFoldDel M t j z
  fit_reads t _ := ridgeFit_reads M.ℓ M.lam (trainSet t)
  fitDel_reads t j _ := ridgeFit_reads M.ℓ M.lam (trainSet t \ {j})
  fitDel_of_not_mem t j z _ hj := by
    show ridgeFit M.ℓ M.lam (trainSet t \ {j}) z = ridgeFit M.ℓ M.lam (trainSet t) z
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hj]

lemma measurable_chi : Measurable chi := by
  unfold chi
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma measurable_wFold (M : LinModel d) {B1 B2 B3 b0 : ℝ} (hA3 : A3 M.ℓ M.lam B1 B2 B3 b0) (t : Fin K) :
    Measurable (fun z : Slot K b → Row d => wFold M t z) :=
  measurable_ridgeFit hA3.1 hA3.2.1 hA3.lipschitz.2 hA3.lipschitz.1

lemma measurable_wFoldDel (M : LinModel d) {B1 B2 B3 b0 : ℝ} (hA3 : A3 M.ℓ M.lam B1 B2 B3 b0)
    (t : Fin K) (j : Slot K b) : Measurable (fun z : Slot K b → Row d => wFoldDel M t j z) :=
  measurable_ridgeFit hA3.1 hA3.2.1 hA3.lipschitz.2 hA3.lipschitz.1

/-- The linear classifier as a problem with one seed per fold: `μ = N(mean, cov)`, trivial seeds,
loss `χ(zᵀw)`. Measurability of the fit follows from A3. -/
noncomputable def toFS (M : LinModel d) {B1 B2 B3 b0 : ℝ} (hA3 : A3 M.ℓ M.lam B1 B2 B3 b0) :
    FoldSeedProblem K b (Row d) Unit (Row d) where
  μ := multivariateGaussian M.mean M.cov
  isProb_μ := inferInstance
  ν₀ := fun _ => Measure.dirac ()
  learner := learner M
  loss w z := chi (inner ℝ z w)
  measurable_fit t := measurable_chi.comp (Measurable.inner measurable_snd
      ((measurable_wFold M hA3 t).comp (measurable_fst.comp measurable_fst)))
  measurable_fitDel t j := measurable_chi.comp (Measurable.inner measurable_snd
      ((measurable_wFoldDel M hA3 t j).comp (measurable_fst.comp measurable_fst)))

/-- The cross-validation problem of the linear classifier, `CVProblem.ofFoldSeeds (toFS M hA3)`,
with seed space `Fin K → Unit` and law `⊗_t δ_()`. -/
noncomputable def toCV (M : LinModel d) {B1 B2 B3 b0 : ℝ} (hA3 : A3 M.ℓ M.lam B1 B2 B3 b0) :
    CVProblem K b (Row d) (Fin K → Unit) (Row d) :=
  CVProblem.ofFoldSeeds (toFS M hA3)

/-- The training Hessian `H_t^z = λI + L⁻¹ ∑_{j∈S_t} ℓ''(p_j^t) z_j z_jᵀ`, `p_j^t = z_jᵀ ŵ_t`. -/
noncomputable def hess (M : LinModel d) (t : Fin K) (z : Slot K b → Row d) :
    Matrix (Fin d) (Fin d) ℝ :=
  M.lam • (1 : Matrix (Fin d) (Fin d) ℝ) + ((trainSize K b : ℕ) : ℝ)⁻¹ •
    ∑ j ∈ trainSet t, deriv (deriv M.ℓ) (inner ℝ (z j) (wFold M t z)) •
      Matrix.vecMulVec (z j).ofLp (z j).ofLp

/-- `zᵢᵀ (H_t^z)⁻¹ z_j`. -/
noncomputable def hessForm (M : LinModel d) (t : Fin K) (z : Slot K b → Row d) (u v : Row d) : ℝ :=
  dotProduct u.ofLp (Matrix.mulVec (hess M t z)⁻¹ v.ofLp)

/-- The leverage in fold `t`, `ℓ_j^{lev,t} = ℓ''(p_j^t) z_jᵀ (H_t^z)⁻¹ z_j / L`. -/
noncomputable def leverage (M : LinModel d) (t : Fin K) (j : Slot K b) (z : Slot K b → Row d) : ℝ :=
  deriv (deriv M.ℓ) (inner ℝ (z j) (wFold M t z)) * hessForm M t z (z j) (z j) /
    ((trainSize K b : ℕ) : ℝ)

/-- The first-order effect of a deletion, `I_{ij} = −ℓ'(p_j^t) zᵢᵀ(H_t^z)⁻¹z_j / (L(1 −
ℓ_j^{lev,t}))`, `t = t(i)`. -/
noncomputable def infl (M : LinModel d) (i j : Slot K b) (z : Slot K b → Row d) : ℝ :=
  -(deriv M.ℓ (inner ℝ (z j) (wFold M i.1 z)) * hessForm M i.1 z (z i) (z j)) /
    (((trainSize K b : ℕ) : ℝ) * (1 - leverage M i.1 j z))

/-- The kernel `ω_h(u) = ω(u/h)/h`. -/
noncomputable def kernelH (ω : ℝ → ℝ) (h u : ℝ) : ℝ := ω (u / h) / h

/-- The smoothed loss `f_h(u) = ∫_{u/h}^∞ ω`. -/
noncomputable def smoothLoss (ω : ℝ → ℝ) (h u : ℝ) : ℝ := ∫ a in Set.Ioi (u / h), ω a

/-- The leverage table `M(h)_{ij} = ω_{h_t}(m_i) I_{ij}` (entries from different folds; a fold
with `h_t = 0` is set to zero, and the same-fold blocks are zero). The bandwidth `h : Fin K → ℝ`
is given fold by fold; a deterministic bandwidth is the same for all folds. -/
noncomputable def levTable (M : LinModel d) (ω : ℝ → ℝ) (h : Fin K → ℝ) (z : Slot K b → Row d) :
    Table K b := fun i j =>
  if i.1 = j.1 then 0 else
  if 0 < h i.1 then kernelH ω (h i.1) (inner ℝ (z i) (wFold M i.1 z)) * infl M i j z else 0

/-- `Ê(h) = Q(M(h))`. -/
noncomputable def EHat (M : LinModel d) (ω : ℝ → ℝ) (h : Fin K → ℝ) (z : Slot K b → Row d) : ℝ :=
  tQ (levTable M ω h z)

/-- `R̂ = n⁻¹ ∑ χ(zᵢᵀŵ_{t(i)})` for the misclassification loss. -/
noncomputable def RHatLin (M : LinModel d) (z : Slot K b → Row d) : ℝ :=
  ((K * b : ℕ) : ℝ)⁻¹ * ∑ i, chi (inner ℝ (z i) (wFold M i.1 z))

/-- `V̂(h) = R̂(1 − R̂) + Ê(h)`. -/
noncomputable def VHatLin (M : LinModel d) (ω : ℝ → ℝ) (h : Fin K → ℝ) (z : Slot K b → Row d) : ℝ :=
  gBin (RHatLin M z) + EHat M ω h z

/-- Constant bandwidth. -/
def constBW (h : ℝ) : Fin K → ℝ := fun _ => h

/-- Sample standard deviation (denominator `m` or `m − 1`, chosen by `minusOne`). -/
noncomputable def sampleSD (minusOne : Bool) {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ℝ :=
  let m : ℝ := s.card
  let xbar := (∑ i ∈ s, x i) / m
  Real.sqrt ((∑ i ∈ s, (x i - xbar) ^ 2) / (if minusOne then m - 1 else m))

/-- Bandwidth from the standard deviation of every fold, `h_t = a σ̂_t`, where `σ̂_t` is the
sample standard deviation of the margins of test fold `t`. -/
noncomputable def foldSDBW (M : LinModel d) (a : ℝ) (minusOne : Bool) (z : Slot K b → Row d) :
    Fin K → ℝ := fun t =>
  a * sampleSD minusOne (testFold (b := b) t) (fun i => inner ℝ (z i) (wFold M t z))

/-- Bandwidth from the pooled standard deviation: `σ̂` uses all test margins. -/
noncomputable def pooledSDBW (M : LinModel d) (a : ℝ) (minusOne : Bool) (z : Slot K b → Row d) :
    Fin K → ℝ := fun _ =>
  a * sampleSD minusOne (univ : Finset (Slot K b)) (fun i => inner ℝ (z i) (wFold M i.1 z))

/-- Condition A1: the mean has length at most `θ₊`, and `ς₋ I ⪯ Σ ⪯ ς₊ I`. -/
def A1 (M : LinModel d) (θp sm sp : ℝ) : Prop :=
  ‖M.mean‖ ≤ θp ∧ M.cov.IsHermitian ∧ 0 < sm ∧
  (M.cov - sm • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
  (sp • (1 : Matrix (Fin d) (Fin d) ℝ) - M.cov).PosSemidef

/-- Condition A2 on the dimension ratio, `γ₋ ≤ d/L ≤ γ₊`. -/
def A2ratio (K b d : ℕ) (gm gp : ℝ) : Prop :=
  0 < gm ∧ gm ≤ (d : ℝ) / (trainSize K b : ℝ) ∧ (d : ℝ) / (trainSize K b : ℝ) ≤ gp

/-- Condition A4: a nonnegative even `C²` kernel supported in `[-1,1]` with integral one. -/
def A4 (ω : ℝ → ℝ) : Prop :=
  (∀ u, 0 ≤ ω u) ∧ (∀ u, ω (-u) = ω u) ∧ ContDiff ℝ 2 ω ∧ (∀ u, 1 < |u| → ω u = 0) ∧
  ∫ u, ω u = 1

/-- `W = 1 + max_{0≤j≤2} ‖ω^{(j)}‖_∞`. -/
noncomputable def kernelW (ω : ℝ → ℝ) : ℝ :=
  1 + max (⨆ u, |ω u|) (max (⨆ u, |iteratedDeriv 1 ω u|) (⨆ u, |iteratedDeriv 2 ω u|))

/-- The triweight kernel `ω(u) = 35(1−u²)³ 1{|u|<1} / 32`. -/
noncomputable def triweight (u : ℝ) : ℝ := if |u| < 1 then 35 * (1 - u ^ 2) ^ 3 / 32 else 0

lemma triweight_eq_posPart (u : ℝ) : triweight u = 35 / 32 * (max (1 - u ^ 2) 0) ^ 3 := by
  unfold triweight
  split_ifs with h
  · have : u ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one u).2 h
    rw [max_eq_left (by linarith)]; ring
  · have : ¬ u ^ 2 < 1 := fun h' => h ((sq_lt_one_iff_abs_lt_one u).1 h')
    rw [max_eq_right (by linarith)]; ring

lemma hasDerivAt_posPart_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ (n + 2)) (((n + 2 : ℕ) : ℝ) * (max x 0) ^ (n + 1)) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    have e : (fun y : ℝ => (max y 0) ^ (n + 2)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [max_eq_right (le_of_lt hy)]; simp
    rw [max_eq_right hx.le]
    simpa using h0.congr_of_eventuallyEq e
  · subst hx
    simp only [max_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, mul_zero]
    rw [hasDerivAt_iff_isLittleO]
    simp only [max_self, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      not_false_eq_true, zero_pow, sub_zero, smul_zero]
    have hp : (fun y : ℝ => y ^ (n + 2)) =o[𝓝 0] fun y => y := Asymptotics.isLittleO_pow_id (by omega)
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hp
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun y => ?_)
    rw [one_mul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    have key : |max y 0| ≤ |y| := by
      rcases le_total y 0 with hy | hy
      · rw [max_eq_right hy, abs_zero]; exact abs_nonneg y
      · rw [max_eq_left hy]
    exact pow_le_pow_left₀ (abs_nonneg _) key _
  · have e : (fun y : ℝ => (max y 0) ^ (n + 2)) =ᶠ[𝓝 x] fun y => y ^ (n + 2) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [max_eq_left (le_of_lt hy)]
    rw [max_eq_left hx.le]
    have := hasDerivAt_pow (n + 2) x
    rw [show n + 2 - 1 = n + 1 by omega] at this
    exact this.congr_of_eventuallyEq e

lemma contDiff_posPart_cube : ContDiff ℝ 2 (fun y : ℝ => (max y 0) ^ 3) := by
  have h3 : ∀ x, HasDerivAt (fun y : ℝ => (max y 0) ^ 3) (3 * (max x 0) ^ 2) x := by
    intro x; simpa using hasDerivAt_posPart_pow 1 x
  have h2 : ∀ x, HasDerivAt (fun y : ℝ => (max y 0) ^ 2) (2 * (max x 0) ^ 1) x := by
    intro x; simpa using hasDerivAt_posPart_pow 0 x
  have hd3 : deriv (fun y : ℝ => (max y 0) ^ 3) = fun x => 3 * (max x 0) ^ 2 :=
    funext fun x => (h3 x).deriv
  have hd2 : deriv (fun x : ℝ => 3 * (max x 0) ^ 2) = fun x => 3 * (2 * (max x 0) ^ 1) :=
    funext fun x => ((h2 x).const_mul 3).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h3 x).differentiableAt, by simp, ?_⟩
  rw [hd3, contDiff_one_iff_deriv]
  refine ⟨fun x => ((h2 x).const_mul 3).differentiableAt, ?_⟩
  rw [hd2]
  fun_prop

theorem A4_triweight : A4 triweight := by
  refine ⟨fun u => ?_, fun u => ?_, ?_, fun u hu => ?_, ?_⟩
  · rw [triweight_eq_posPart]; positivity
  · simp [triweight_eq_posPart]
  · have : triweight = fun u => 35 / 32 * (max (1 - u ^ 2) 0) ^ 3 := funext triweight_eq_posPart
    rw [this]
    exact contDiff_const.mul (contDiff_posPart_cube.comp (contDiff_const.sub (contDiff_id.pow 2)))
  · unfold triweight; rw [ite_eq_right (by linarith)]
  · have hind : triweight = (Set.Icc (-1 : ℝ) 1).indicator (fun u => 35 * (1 - u ^ 2) ^ 3 / 32) := by
      funext u
      unfold triweight Set.indicator
      by_cases h : |u| < 1
      · rw [ite_eq_left h, ite_eq_left (Set.mem_Icc.2 ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩)]
      · rw [ite_eq_right h]
        by_cases h' : u ∈ Set.Icc (-1 : ℝ) 1
        · rw [ite_eq_left h']
          have : |u| = 1 := le_antisymm (abs_le.2 ⟨h'.1, h'.2⟩) (not_lt.1 h)
          have : u ^ 2 = 1 := by rw [← sq_abs, this]; norm_num
          show (0 : ℝ) = 35 * (1 - u ^ 2) ^ 3 / 32
          rw [this]; norm_num
        · rw [ite_eq_right h']
    rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
    have hpoly : (fun u : ℝ => 35 * (1 - u ^ 2) ^ 3 / 32) =
        fun u => 35 / 32 - 105 / 32 * u ^ 2 + 105 / 32 * u ^ 4 - 35 / 32 * u ^ 6 := by
      funext u; ring
    rw [hpoly]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow,
      intervalIntegral.integral_const]
    · norm_num
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- `J = 1 + (b₀ √(d/L))⁻¹`. -/
noncomputable def scaleJ (b0 : ℝ) (K b d : ℕ) : ℝ := 1 + (b0 * Real.sqrt ((d : ℝ) / (trainSize K b)))⁻¹

/-- `L₀(p) = max{3, ⌈(2⌈p⌉+1)/γ₋⌉}`. -/
noncomputable def L0 (gm p : ℝ) : ℕ := max 3 ⌈(2 * (⌈p⌉ : ℝ) + 1) / gm⌉.toNat

/-- The product law `N(mean, cov)^{⊗n}` of the data at one layer (no seed). -/
noncomputable def linLaw (M : LinModel d) : Measure (Slot K b → Row d) :=
  Measure.pi (fun _ => multivariateGaussian M.mean M.cov)

/-- The mean at a new point of a general evaluation function `f` for the model of fold `t`,
`r_f(ŵ_t) = E_0 f(z_0ᵀ ŵ_t)` (integrates over the new point only). -/
noncomputable def riskF (M : LinModel d) (f : ℝ → ℝ) (t : Fin K) (z : Slot K b → Row d) : ℝ :=
  ∫ z0, f (inner ℝ z0 (wFold M t z)) ∂multivariateGaussian M.mean M.cov

/-- The centred evaluation `f(zᵢᵀŵ_{t(i)}) − r_f(ŵ_{t(i)})`. -/
noncomputable def JF (M : LinModel d) (f : ℝ → ℝ) (i : Slot K b) (z : Slot K b → Row d) : ℝ :=
  f (inner ℝ (z i) (wFold M i.1 z)) - riskF M f i.1 z

/-- The covariance between folds, `C_f = ∑_{t≠s} E[X_t(f) X_s(f)] = n⁻¹ ∑_{𝒫} E[J_i^f J_j^f]`;
`C_{n,0} = C_χ` and `C_{n,h} = C_{f_h}`. -/
noncomputable def crossCovF (M : LinModel d) (f : ℝ → ℝ) : ℝ :=
  ((K * b : ℕ) : ℝ)⁻¹ * ∑ p ∈ pairSet K b, ∫ z, JF M f p.1 z * JF M f p.2 z ∂(linLaw (K := K) (b := b) M)

/-- The value `π_* = Φ(−θ₊/√ς₋)`. -/
noncomputable def piStar (θp sm : ℝ) : ℝ := stdNormalCdf (-θp / Real.sqrt sm)

end CVBasics.Linear
