import EchoFit.Facts
import CVNet.Variance.SampleVariance
/-! # The first group: tables, linear part, error of the linear part -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit

variable [Tuning] {A₁ : ℕ}

variable {b h : ℕ} {ℓ A₀ : ℝ}

omit [Tuning] in
theorem sum_center_sq_le (hb : 0 < b) (η : Fin b → ℝ) : ∑ r, (η r - (∑ s, η s) / b) ^ 2 ≤ ∑ r, η r ^ 2 := by
  have h1 := CVNet.sum_sq_sub_mean hb.ne' η 0
  have h2 : (0 : ℝ) ≤ (∑ s, η s) ^ 2 / b := by positivity
  simp only [sub_zero] at h1
  linarith

/-- The first-order table of the first fold, centred over its points. -/
noncomputable def XT (φ : Finset (Fin b) → Fin b → ℝ) (r j : Fin b) : ℝ := d1 φ ∅ j r - (∑ s, d1 φ ∅ j s) / b

omit [Tuning] in
theorem lin_eq (φ : Finset (Fin b) → Fin b → ℝ) (G : Finset (Fin b)) (r : Fin b) :
    lin h φ G r = ∑ j, XT φ r j * dev ((h : ℝ) / b) G j := rfl

section
variable {φ χ : Finset (Fin b) → Fin b → ℝ}

omit [Tuning] in
theorem Tame.abs_XT_le (hb : 0 < b) (T : Tame φ A₀ ℓ (2 * h)) (r j : Fin b) : |XT φ r j| ≤ 2 * ℓ / √(b : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : ∀ s, |d1 φ ∅ j s| ≤ ℓ / √(b : ℝ) := fun s => T.entry ∅ (by simp) j s
  have h2 : |(∑ s, d1 φ ∅ j s) / b| ≤ ℓ / √(b : ℝ) := by
    rw [abs_div, abs_of_pos hb', div_le_iff₀ hb']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => h1 s).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  unfold XT
  refine (abs_sub _ _).trans ((add_le_add (h1 r) h2).trans (le_of_eq (by ring)))

omit [Tuning] in
theorem Tame.XT_op (hb : 0 < b) (T : Tame φ A₀ ℓ (2 * h)) (c : Fin b → ℝ) :
    ∑ r, (∑ j, c j * XT φ r j) ^ 2 ≤ ℓ ^ 2 * ∑ j, c j ^ 2 := by
  have e : ∀ r, ∑ j, c j * XT φ r j = (∑ j, c j * d1 φ ∅ j r) - (∑ s, ∑ j, c j * d1 φ ∅ j s) / b := by
    intro r
    unfold XT
    rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; ring
  simp only [e]
  exact (sum_center_sq_le hb _).trans (T.first ∅ (by simp) c)

omit [Tuning] in
theorem Tame.abs_Y_le (T : Tame χ A₀ ℓ (2 * h)) (j r : Fin b) : |d1 χ ∅ r j| ≤ ℓ / √(b : ℝ) := T.entry ∅ (by simp) r j

omit [Tuning] in
/-- The trace form of the two tables is at most `2 ℓ²`. -/
theorem abs_trace_le (hb : 0 < b) (Tφ : Tame φ A₀ ℓ (2 * h)) (Tχ : Tame χ A₀ ℓ (2 * h)) :
    |(∑ r, ∑ j, d1 χ ∅ r j * XT φ r j) / b| ≤ 2 * ℓ ^ 2 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hs := Real.sqrt_pos.mpr hb'
  have h1 : ∀ r j, |d1 χ ∅ r j * XT φ r j| ≤ 2 * ℓ ^ 2 / b := by
    intro r j
    rw [abs_mul]
    have h2 := mul_le_mul (Tχ.abs_Y_le j r) (Tφ.abs_XT_le hb r j) (abs_nonneg _) ((abs_nonneg _).trans (Tχ.abs_Y_le j r))
    refine h2.trans (le_of_eq ?_)
    rw [div_mul_div_comm, Real.mul_self_sqrt hb'.le]; ring
  rw [abs_div, abs_of_pos hb', div_le_iff₀ hb']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun r _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h1 r j)).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

omit [Tuning] in
theorem pairForm_eq (K : ℕ) (φ χ : Finset (Fin b) → Fin b → ℝ) :
    pairForm K φ χ = ((K : ℝ) - 1) * ((∑ r, ∑ j, d1 χ ∅ r j * XT φ r j) / b) := by
  unfold pairForm XT; ring

/-- The part of the response that is not linear in the centred indicators. -/
noncomputable def zeta (h : ℕ) (φ : Finset (Fin b) → Fin b → ℝ) (G : Finset (Fin b)) (r : Fin b) : ℝ :=
  resp φ G r - lin h φ G r

omit [Tuning] in
theorem resp_eq (G : Finset (Fin b)) (r : Fin b) :
    resp φ G r = ∑ j, XT φ r j * dev ((h : ℝ) / b) G j + zeta h φ G r := by
  rw [← lin_eq]; unfold zeta; ring

omit [Tuning] in
theorem sum_zeta_sq_le (hb : 0 < b) (T : Tame φ A₀ ℓ (2 * h)) (G : Finset (Fin b)) :
    ∑ r, zeta h φ G r ^ 2 ≤ 2 * ∑ r, (φ ∅ r - φ G r - ∑ j ∈ G, d1 φ ∅ j r) ^ 2 + 2 * (ℓ ^ 2 * (h : ℝ) ^ 2 / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set t : ℝ := (h : ℝ) / b with ht
  set ν : Fin b → ℝ := fun r => φ ∅ r - φ G r - ∑ j ∈ G, d1 φ ∅ j r with hν
  set o : Fin b → ℝ := fun r => ∑ j, 1 * d1 φ ∅ j r with ho
  set m : Fin b → ℝ := fun r => ∑ j, dev t G j * d1 φ ∅ j r with hm
  have e1 : ∀ r, φ ∅ r - φ G r = (ν r + t * o r) + m r := by
    intro r
    have : ∑ j ∈ G, d1 φ ∅ j r = t * o r + m r := by
      rw [ho, hm]
      simp only
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not univ (fun j => j ∈ G)]
      have h1 : ∑ x ∈ univ.filter (fun j => ¬ j ∈ G), (t * (1 * d1 φ ∅ x r) + dev t G x * d1 φ ∅ x r) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          simp only [dev, (Finset.mem_filter.mp hj).2, ite_false]; ring
      rw [h1, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [dev, hj, ite_true]; ring
    simp only [hν]; rw [this]; ring
  have e2 : ∀ r, lin h φ G r = m r - (∑ s, m s) / b := by
    intro r
    rw [lin_eq, hm]
    simp only
    rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold XT
    rw [← Finset.mul_sum]; ring
  have e3 : ∀ r, zeta h φ G r = (ν r + t * o r) - (∑ s, (ν s + t * o s)) / b := by
    intro r
    unfold zeta resp
    rw [e2]
    simp only [e1]
    rw [Finset.sum_add_distrib (f := fun s => ν s + t * o s)]; ring
  simp only [e3]
  refine (sum_center_sq_le hb _).trans ?_
  have h1 := T.first ∅ (by simp) (fun _ => 1)
  have h2 : ∀ r, (ν r + t * o r) ^ 2 ≤ 2 * ν r ^ 2 + 2 * t ^ 2 * o r ^ 2 := fun r => by nlinarith [sq_nonneg (ν r - t * o r)]
  refine (Finset.sum_le_sum fun r _ => h2 r).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add le_rfl ?_
  have h3 : ∑ r, o r ^ 2 ≤ ℓ ^ 2 * b := by simpa [ho] using h1
  calc 2 * t ^ 2 * ∑ r, o r ^ 2 ≤ 2 * t ^ 2 * (ℓ ^ 2 * b) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by rw [ht]; field_simp

omit [Tuning] in
/-- For at most `2h` removed points the centred response has squared norm at most `8 ℓ² h`. -/
theorem sum_resp_sq_le (hb : 0 < b) (hℓ : 0 ≤ ℓ) (hV : BlockMove) (T : Tame φ A₀ ℓ (2 * h)) {G : Finset (Fin b)}
    (hG : G.card ≤ 2 * h) : ∑ r, resp φ G r ^ 2 ≤ 8 * ℓ ^ 2 * h := by
  have h1 := hV b (2 * h) A₀ ℓ hℓ φ T G hG
  have h2 : (G.card : ℝ) ≤ 2 * h := by exact_mod_cast hG
  refine ((sum_center_sq_le hb fun r => φ ∅ r - φ G r).trans h1).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * ℓ ^ 2)]

omit [Tuning] in
theorem abs_resp_le (hb : 0 < b) (T : Tame φ A₀ ℓ (2 * h)) (G : Finset (Fin b)) (r : Fin b) : |resp φ G r| ≤ 4 * A₀ := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : ∀ s, |φ ∅ s - φ G s| ≤ 2 * A₀ := fun s =>
    (abs_sub _ _).trans (by linarith [T.bdd ∅ s, T.bdd G s])
  have h2 : |(∑ s, (φ ∅ s - φ G s)) / b| ≤ 2 * A₀ := by
    rw [abs_div, abs_of_pos hb', div_le_iff₀ hb']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => h1 s).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  unfold resp
  exact (abs_sub _ _).trans (by linarith [h1 r])

end

/-- Mean squared error of the linear part. -/
theorem Ex_zeta (hL : BlockLinear A₁ A₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), Scale A₁ b h ℓ →
    ∀ φ : Finset (Fin b) → Fin b → ℝ, Tame φ A₀ ℓ (2 * h) →
      Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => ∑ r, zeta h φ G r ^ 2) ≤ C * ℓ ^ 2 * (h : ℝ) ^ 2 / b := by
  obtain ⟨C, hC0, hC⟩ := hL
  refine ⟨2 * C + 2, by positivity, ?_⟩
  intro b h ℓ S φ T
  have h1 := hC b h ℓ S φ T
  refine (Ex_mono (fun _ => S.ratio_nonneg) (fun _ => S.ratio_le_one) fun G => sum_zeta_sq_le S.pos T G).trans ?_
  rw [Ex_add, Ex_const_mul, Ex_const]
  calc _ ≤ 2 * (C * ℓ ^ 2 * (h : ℝ) ^ 2 / b) + 2 * (ℓ ^ 2 * (h : ℝ) ^ 2 / b) := by linarith
    _ = _ := by ring

end EchoFit
