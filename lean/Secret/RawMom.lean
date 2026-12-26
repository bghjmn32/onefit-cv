import Secret.MomTools
/-! # Moments of the raw data

`lenA k`, `lenX p`, `lenU` are the squared lengths of the first block `A_k`, of the example `x_p` and of
the unknown mean, as functions of the first group of normals. All their moments are bounded free
of the dimension. `hsM` is the squared Hilbert–Schmidt norm of `M_k`. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg measurable_dot₂)
open scoped ENNReal NNReal

namespace Secret
variable {K b d κ : ℕ}

theorem sum_off (k : Fin K) (f : Pt K b → ℝ) : ∑ p, (if p.1 = k then 0 else f p) = ∑ s ∈ GDSpec.trainPts k ∅, f s := by
  rw [trainPts_eq, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => by by_cases h : p.1 = k <;> simp [h]

/-- Weights of `A_k`. -/
noncomputable def wtA (K b d : ℕ) (k : Fin K) (p : Pt K b) : ℝ := if p.1 = k then 0 else (√((((K : ℝ) - 1) * b) * d))⁻¹

theorem avec_raw (q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) (k : Fin K) (j : Fin d) : avec (raw q) k j = dot (xw (wtA K b d k) j) q.1 := by
  rw [dot_xw]
  unfold wtA avec
  simp only [ite_mul, zero_mul]
  rw [sum_off k fun p => (√((((K : ℝ) - 1) * b) * d))⁻¹ * (raw q p).1 j, Finset.mul_sum]

/-- `|A_k|²`. -/
noncomputable def lenA (k : Fin K) (y : Ux K b d → ℝ) : ℝ := ∑ j, dot (xw (wtA K b d k) j) y ^ 2
/-- `|x_p|²`. -/
noncomputable def lenX (p : Pt K b) (y : Ux K b d → ℝ) : ℝ := ∑ j, dot (xw (we p) j) y ^ 2
/-- `|u|²`. -/
noncomputable def lenU (y : Ux K b d → ℝ) : ℝ := ∑ j : Fin d, dot (fun i => sc d * ec (Sum.inl j) i) y ^ 2

theorem lenA_raw (q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) (k : Fin K) : dot (avec (raw q) k) (avec (raw q) k) = lenA k q.1 :=
  Finset.sum_congr rfl fun j _ => by rw [avec_raw, sq]

theorem lenU_raw (q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) : dot (meanOf (vOf q)) (meanOf (vOf q)) = lenU q.1 :=
  Finset.sum_congr rfl fun j _ => by rw [NetPrice.dot_smul_left, dot_ec, sq]; rfl

@[fun_prop] theorem measurable_lenA (k : Fin K) : Measurable (lenA (K := K) (b := b) (d := d) k) := by unfold lenA; fun_prop
@[fun_prop] theorem measurable_lenX (p : Pt K b) : Measurable (lenX (K := K) (b := b) (d := d) p) := by unfold lenX; fun_prop
@[fun_prop] theorem measurable_lenU : Measurable (lenU (K := K) (b := b) (d := d)) := by unfold lenU; fun_prop
theorem lenA_nonneg (k : Fin K) (y : Ux K b d → ℝ) : 0 ≤ lenA k y := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem lenX_nonneg (p : Pt K b) (y : Ux K b d → ℝ) : 0 ≤ lenX p y := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem lenU_nonneg (y : Ux K b d → ℝ) : 0 ≤ lenU y := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem Gx_wtA (S : Big K b d κ) (k : Fin K) : (d : ℝ) * Gx d (wtA K b d k) (wtA K b d k) = 1 + 1 / κ := by
  have hb := S.b1; have hd := S.d1; have hK := S.K2; have hκ := S.κ1
  have hL : 0 < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
  have hs := inv_sqrt_sq (a := ((K : ℝ) - 1) * b * d) (by positivity)
  have h1 : ∑ p, wtA K b d k p = ((K : ℝ) - 1) * b * (√((((K : ℝ) - 1) * b) * d))⁻¹ := by
    unfold wtA
    rw [sum_off k fun _ => (√((((K : ℝ) - 1) * b) * d))⁻¹, Finset.sum_const, nsmul_eq_mul, card_train]
  have h2 : ∑ p, wtA K b d k p * wtA K b d k p = ((K : ℝ) - 1) * b * (((K : ℝ) - 1) * b * d)⁻¹ := by
    have : ∀ p : Pt K b, wtA K b d k p * wtA K b d k p = if p.1 = k then 0 else (((K : ℝ) - 1) * b * d)⁻¹ := fun p => by
      unfold wtA; split_ifs
      · ring
      · exact hs
    rw [Finset.sum_congr rfl fun p _ => this p, sum_off k fun _ => (((K : ℝ) - 1) * b * d)⁻¹, Finset.sum_const, nsmul_eq_mul, card_train]
  have hdd := S.hd
  unfold Gx
  rw [h1, h2]
  generalize ((K : ℝ) - 1) * b = L at *
  rw [show (L * (√(L * d))⁻¹) * (L * (√(L * d))⁻¹) = L * L * ((√(L * d))⁻¹ * (√(L * d))⁻¹) by ring, hs, hdd]
  field_simp
  ring

theorem Gx_wtA_le (S : Big K b d κ) (k : Fin K) : 0 ≤ (d : ℝ) * Gx d (wtA K b d k) (wtA K b d k) ∧ (d : ℝ) * Gx d (wtA K b d k) (wtA K b d k) ≤ 2 := by
  have hκ := S.κ1
  have h1 : 1 / (κ : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hκ
  rw [Gx_wtA S]
  exact ⟨by positivity, by linarith⟩

/-- All moments of `|A_k|²`. -/
theorem lenA_mom (S : Big K b d κ) (k : Fin K) (m : ℕ) : MBd (gs (Ux K b d)) (fun y => lenA k y ^ m) (2 ^ m * gmom m) := by
  have h := MBd.rows S.d1' (fun j => xw (wtA K b d k) j) (fun j => (dot_xw_xw S.d1' _ _ j j).trans (ite_eq_left rfl)) m
  obtain ⟨h1, h2⟩ := Gx_wtA_le S k
  exact h.mono h.meas h.nn (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 h2 m) (gmom_nonneg m))

/-- `|A_k|²` is close to one in mean square. -/
theorem lenA_dev (S : Big K b d κ) (k : Fin K) : MBd (gs (Ux K b d)) (fun y => (lenA k y - 1) ^ 2) (9 / (κ : ℝ) ^ 2) := by
  have hκ := S.κ1; have hd := S.d1
  refine ⟨by fun_prop, fun y => sq_nonneg _, by positivity, ?_⟩
  have e : ∀ y : Ux K b d → ℝ, lenA k y = ∑ j, dot (xw (wtA K b d k) j) y * dot (xw (wtA K b d k) j) y := fun y =>
    Finset.sum_congr rfl fun j _ => sq _
  simp only [e]
  rw [lint_rows _ _ (dot_xw_xw S.d1' _ _) (dot_xw_xw S.d1' _ _) (dot_xw_xw S.d1' _ _), Gx_wtA S]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Gx_wtA S k
  set G := Gx d (wtA K b d k) (wtA K b d k)
  have h2 : G = (1 + 1 / κ) / d := by rw [← h1]; field_simp
  have h3 : 1 / (κ : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hκ
  have h4 : 0 ≤ 1 / (κ : ℝ) := by positivity
  have h5 : 1 / (d : ℝ) ≤ 1 / (κ : ℝ) ^ 2 := one_div_le_one_div_of_le (by positivity) S.sqd
  have e1 : (d : ℝ) * (G * G + G ^ 2) + (1 + 1 / κ - 1) ^ 2 = 2 * (1 + 1 / (κ : ℝ)) ^ 2 * (1 / d) + 1 / (κ : ℝ) ^ 2 := by
    rw [h2]; field_simp; ring
  rw [e1]
  have h6 : 2 * (1 + 1 / (κ : ℝ)) ^ 2 ≤ 8 := by nlinarith
  have h7 : 0 ≤ 1 / (d : ℝ) := by positivity
  calc 2 * (1 + 1 / (κ : ℝ)) ^ 2 * (1 / d) + 1 / (κ : ℝ) ^ 2 ≤ 8 * (1 / d) + 1 / (κ : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right h6 h7; linarith
    _ ≤ 8 * (1 / (κ : ℝ) ^ 2) + 1 / (κ : ℝ) ^ 2 := by linarith
    _ = 9 / (κ : ℝ) ^ 2 := by ring

/-- All moments of `|x_p|²`. -/
theorem lenX_mom (S : Big K b d κ) (p : Pt K b) (m : ℕ) : MBd (gs (Ux K b d)) (fun y => lenX p y ^ m) ((2 * d) ^ m * gmom m) := by
  have h := MBd.rows S.d1' (fun j => xw (we p) j) (fun j => (dot_xw_xw S.d1' _ _ j j).trans (ite_eq_left rfl)) m
  obtain ⟨h1, h2⟩ := Gx_we S p
  have hd := S.d1
  exact h.mono h.meas h.nn (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by nlinarith) m) (gmom_nonneg m))

/-- All moments of `|u|²`. -/
theorem lenU_mom (S : Big K b d κ) (m : ℕ) : MBd (gs (Ux K b d)) (fun y => lenU y ^ m) (gmom m) := by
  have hd := S.d1
  have h := MBd.rows S.d1' (fun (j : Fin d) (i : Ux K b d) => sc d * ec (Sum.inl j) i) (B := (d : ℝ)⁻¹) (fun j => by
    rw [NetPrice.dot_smul_left, dot_ec, ← sc_sq S.d1']; simp [ec]) m
  refine h.mono h.meas h.nn (fun _ => le_rfl) (le_of_eq ?_)
  rw [mul_inv_cancel₀ (by positivity), one_pow, one_mul]

/-- Squared Hilbert–Schmidt norm of `M_k`. -/
noncomputable def hsM (x : Pt K b → Raw d) (k : Fin K) : ℝ := ∑ j, dot (mk x k (Pi.single j 1)) (mk x k (Pi.single j 1))

theorem hsM_nonneg (x : Pt K b → Raw d) (k : Fin K) : 0 ≤ hsM x k := Finset.sum_nonneg fun _ _ => dot_self_nonneg _

theorem dot_single_right (p : Fin d → ℝ) (j : Fin d) : dot p (Pi.single j 1) = p j := by simp [dot, Pi.single_apply]
theorem dot_single_left (p : Fin d → ℝ) (j : Fin d) : dot (Pi.single j 1) p = p j := by rw [dot_comm, dot_single_right]

/-- Weights of a column of `M_k` on the second vectors. -/
noncomputable def wtM (k : Fin K) (j : Fin d) (y : Ux K b d → ℝ) (p : Pt K b) : ℝ :=
  if p.1 = k then 0 else (((K : ℝ) - 1) * b)⁻¹ * dot (xw (we p) j) y

theorem mk_single_raw (q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) (k : Fin K) (i j : Fin d) :
    mk (raw q) k (Pi.single j 1) i = dot (yw (wtM k j q.1) i) q.2 := by
  rw [dot_yw]
  unfold mk wtM
  simp only [ite_mul, zero_mul]
  rw [sum_off k fun p => (((K : ℝ) - 1) * b)⁻¹ * dot (xw (we p) j) q.1 * q.2 (p, i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [dot_single_right, ← x_raw, mul_assoc]
  rfl

theorem lint_hsM (y : Ux K b d → ℝ) (k : Fin K) : ∫⁻ y', ENNReal.ofReal (hsM (raw (y, y')) k) ∂gs (Pt K b × Fin d)
    = ENNReal.ofReal (d * (((K : ℝ) - 1) * b)⁻¹ ^ 2 * ∑ p ∈ GDSpec.trainPts k ∅, lenX p y) := by
  have e : ∀ y' : Pt K b × Fin d → ℝ, ENNReal.ofReal (hsM (raw (y, y')) k) = ∑ j, ENNReal.ofReal (∑ i, dot (yw (wtM k j y) i) y' ^ 2) := fun y' => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mk_single_raw, sq]
  simp only [e]
  rw [lintegral_finsetSum _ fun j _ => by fun_prop]
  have e2 : ∀ j : Fin d, ∫⁻ y', ENNReal.ofReal (∑ i, dot (yw (wtM k j y) i) y' ^ 2) ∂gs (Pt K b × Fin d)
      = ENNReal.ofReal (d * ∑ p, wtM k j y p * wtM k j y p) := fun j => lint_sum_sq _ fun i => (dot_yw_yw _ _ i i).trans (ite_eq_left rfl)
  simp only [e2]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun p _ => mul_self_nonneg _)]
  congr 1
  have e3 : ∀ j : Fin d, ∑ p, wtM k j y p * wtM k j y p = ∑ p ∈ GDSpec.trainPts k ∅, (((K : ℝ) - 1) * b)⁻¹ ^ 2 * dot (xw (we p) j) y ^ 2 := fun j => by
    rw [← sum_off k fun p => (((K : ℝ) - 1) * b)⁻¹ ^ 2 * dot (xw (we p) j) y ^ 2]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold wtM; split_ifs <;> ring
  simp only [e3]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by unfold lenX; rw [Finset.mul_sum]

theorem measurable_hsM (k : Fin K) : Measurable fun x : Pt K b → Raw d => hsM x k := by
  unfold hsM
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  have h1 : Measurable fun x : Pt K b → Raw d => mk x k (Pi.single j 1) := Measurable.of_eval fun i => by
    unfold mk
    simp only [dot_single_right]
    fun_prop
  exact measurable_dot₂ h1 h1

theorem MBd.fst {f : (Ux K b d → ℝ) → ℝ} {v : ℝ} (h : MBd (gs (Ux K b d)) f v) : MBd (rawN K b d) (fun q => f q.1) v :=
  ⟨h.meas.comp measurable_fst, fun q => h.nn q.1, h.v0, (lint_fst h.meas.ennreal_ofReal).le.trans h.le⟩

/-- Mean of `|A_k|² ‖M_k‖²`. -/
theorem lenA_hsM_mom (S : Big K b d κ) (k : Fin K) : MBd (rawN K b d) (fun q => lenA k q.1 * hsM (raw q) k) (8 * κ * d * gmom 2) := by
  have hκ := S.κ1; have hd := S.d1; have hb := S.b1; have hK := S.K2; have hg := gmom_nonneg 2
  have hL : 0 < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
  have mm : Measurable fun q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ) => lenA k q.1 * hsM (raw q) k :=
    ((measurable_lenA k).comp measurable_fst).mul ((measurable_hsM k).comp measurable_raw)
  refine ⟨mm, fun q => mul_nonneg (lenA_nonneg _ _) (hsM_nonneg _ _), by positivity, ?_⟩
  unfold rawN
  rw [lintegral_prod _ mm.ennreal_ofReal.aemeasurable]
  have e : ∀ y : Ux K b d → ℝ, ∫⁻ y', ENNReal.ofReal (lenA k y * hsM (raw (y, y')) k) ∂gs (Pt K b × Fin d)
      = ENNReal.ofReal (d * (((K : ℝ) - 1) * b)⁻¹ ^ 2 * ∑ p ∈ GDSpec.trainPts k ∅, lenA k y * lenX p y) := fun y => by
    have m1 : Measurable fun y' : Pt K b × Fin d → ℝ => hsM (raw (y, y')) k := (measurable_hsM k).comp (measurable_raw.comp measurable_prodMk_left)
    rw [lint_cmul _ m1 (lenA_nonneg k y), lint_hsM, ← ENNReal.ofReal_mul (lenA_nonneg k y), ← Finset.mul_sum]
    congr 1; ring
  simp only [e]
  have h1 : ∀ p ∈ GDSpec.trainPts k (∅ : Finset (Pt K b)), MBd (gs (Ux K b d)) (fun y => lenA k y * lenX p y) (8 * d * gmom 2) := fun p _ => by
    refine (((lenA_mom S k 2).cmul (c := (d : ℝ)) (by positivity)).add ((lenX_mom S p 2).cmul (c := (d : ℝ)⁻¹) (by positivity))).mono (by fun_prop)
      (fun y => mul_nonneg (lenA_nonneg _ _) (lenX_nonneg _ _)) (fun y => ?_) (le_of_eq ?_)
    · have h2 : 0 ≤ (d : ℝ)⁻¹ * (d * lenA k y - lenX p y) ^ 2 := by positivity
      have h3 : (d : ℝ)⁻¹ * (d * lenA k y - lenX p y) ^ 2 = d * lenA k y ^ 2 + (d : ℝ)⁻¹ * lenX p y ^ 2 - 2 * (lenA k y * lenX p y) := by field_simp; ring
      have h4 := mul_nonneg (lenA_nonneg k y) (lenX_nonneg p y)
      linarith
    · field_simp; ring
  have h2 := (MBd.sum _ (by positivity) h1).cmul (c := (d : ℝ) * (((K : ℝ) - 1) * b)⁻¹ ^ 2) (by positivity)
  refine h2.le.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [card_train]
  have hdd := S.hd
  generalize ((K : ℝ) - 1) * b = L at *
  have e5 : (d : ℝ) * L⁻¹ = κ := by rw [hdd]; field_simp
  calc (d : ℝ) * L⁻¹ ^ 2 * (L * (8 * d * gmom 2)) = 8 * (d * L⁻¹) * d * gmom 2 * (L * L⁻¹) := by ring
    _ = 8 * κ * d * gmom 2 := by rw [e5, mul_inv_cancel₀ hL.ne', mul_one]

/-- Mean of `|A_k|² |u|²`. -/
theorem lenA_lenU_mom (S : Big K b d κ) (k : Fin K) : MBd (gs (Ux K b d)) (fun y => lenA k y * lenU y) (5 * gmom 2) := by
  refine ((lenA_mom S k 2).add (lenU_mom S 2)).mono (by fun_prop) (fun y => mul_nonneg (lenA_nonneg _ _) (lenU_nonneg _)) (fun y => ?_) (le_of_eq (by ring))
  nlinarith [sq_nonneg (lenA k y - lenU y), mul_nonneg (lenA_nonneg k y) (lenU_nonneg y)]

end Secret
