import EchoFit.CoreSecond
/-! # The finite core -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit

variable [Tuning] {A₁ : ℕ}

/-- **The finite core, with the error of the first-order prediction as a parameter.** -/
theorem core_of (K : ℕ) (hK : 1 ≤ K) {A₀ lo hi : ℝ} {r : ℕ → ℕ → ℝ} (hr : ∀ b h, 0 ≤ r b h) (hT : BlockTail A₁) (hV : BlockMove)
    (hL : BlockLinear A₁ A₀) (hF : ∀ Z, BlockFirst A₁ lo hi Z) (hS : BlockSecond A₁ A₀ lo hi) (hM : MeanRate A₁ A₀ lo hi r) :
    CoreRate A₁ K A₀ lo hi r := by
  intro hlo
  obtain ⟨Z, hZ0, hZ⟩ := Ex_zeta hL
  obtain ⟨CF, hCF0, hCF⟩ := hF Z hlo
  obtain ⟨CS, hCS0, hCS⟩ := hS hlo
  obtain ⟨CM, hCM0, hCM⟩ := hM hlo
  have hK' : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  set c2 : ℝ := 32 + 96 * (A₁ * (5 + |hi|)) * (3 + 2 * |A₀|) with hc2
  set c3 : ℝ := 48 * |A₀| * (4 * |A₀| + |hi|) with hc3
  have hc20 : 0 ≤ c2 := by positivity
  have hc30 : 0 ≤ c3 := by positivity
  refine ⟨((K : ℝ) - 1) * (64 * √CS * (1 + √(Z * A₁)) + 64 * CM + 32 * CF + c2 + 4 + 3 * (c3 + 2)), by positivity, ?_⟩
  intro b h ℓ S φ χ Tφ Tχ τ h1 h2
  obtain ⟨s1, s2, s3, s4, s5⟩ := S.sqrt_facts
  have hh := S.h_pos; have hb := S.b_pos; have hb9 := S.b_ge; have hℓ := S.one_le
  have hA := Tχ.A₀_nonneg S.pos
  have hτ0 : 0 < τ := lt_of_lt_of_le (mul_pos hlo (Real.sqrt_pos.mpr S.ratio_pos)) h1
  have q0 : ∀ _ : Fin b, 0 ≤ (h : ℝ) / b := fun _ => S.ratio_nonneg
  have q1 : ∀ _ : Fin b, (h : ℝ) / b ≤ 1 := fun _ => S.ratio_le_one
  have hAabs : |A₀| = A₀ := abs_of_nonneg hA
  have hsb : √(h : ℝ) ≤ b := by
    have h3 : √(h : ℝ) ≤ √(h : ℝ) ^ 2 := le_self_pow₀ s1 two_ne_zero
    rw [s3] at h3
    linarith [S.few]
  -- the pointwise bound in the first group
  have key : ∀ ω : ℝ, (ω = 1 ∨ ω = -1) → ∀ G : Finset (Fin b),
      Ex (prob h (wgt τ ω (resp φ G))) (fun H => |reading K h φ χ τ ω G H - pairForm K φ χ|)
        ≤ ((K : ℝ) - 1) * (bnd h φ χ ℓ τ (√CS) c2 ω G + bad h ℓ φ G * (c3 * b + 2 * ℓ ^ 2)) := by
    intro ω hω G
    have h3 := second_avg_le hK hT hV S Tφ Tχ hCS0 hτ0 h2 hω G fun g1 g3 => by
      have hG' : (G.card : ℝ) ≤ 2 * h := by exact_mod_cast g1
      obtain ⟨d1', d2'⟩ := dev_sizes S hG'
      exact (hCS b h ℓ S χ Tχ (dev ((h : ℝ) / b) G) d1' d2' (resp φ G) (lin h φ G) (zeta h φ G)
        (fun r => by unfold zeta; ring) (sum_resp S.pos φ G) (sum_resp_sq_le S.pos S.ℓ_pos.le hV Tφ g1) g3 τ h1 h2 ω hω).2
    rw [hc2, hc3, hAabs]; exact h3
  -- the average of the pointwise bound
  have avg : ∀ ω : ℝ, (ω = 1 ∨ ω = -1) → Ex (fun _ : Fin b => (h : ℝ) / b) (bnd h φ χ ℓ τ (√CS) c2 ω)
      ≤ (64 * √CS * (1 + √(Z * A₁)) + 64 * CM + 32 * CF + c2 + 4) * (ℓ ^ 5 * (1 / √(h : ℝ) + r b h)) := by
    intro ω hω
    have a1 : Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => √(∑ r, zeta h φ G r ^ 2)) ≤ √(Z * A₁) * ℓ := by
      have e : ∀ G : Finset (Fin b), √(∑ r, zeta h φ G r ^ 2) = |√(∑ r, zeta h φ G r ^ 2)| := fun G =>
        (abs_of_nonneg (Real.sqrt_nonneg _)).symm
      rw [Ex_congr e]
      refine (Ex_abs_le_sqrt q0 q1 _).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      have e2 : ∀ G : Finset (Fin b), √(∑ r, zeta h φ G r ^ 2) ^ 2 = ∑ r, zeta h φ G r ^ 2 := fun G =>
        Real.sq_sqrt (Finset.sum_nonneg fun r _ => sq_nonneg _)
      rw [Ex_congr e2]
      refine (hZ b h ℓ S φ Tφ).trans ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left S.sq_div_le (by positivity)).trans (le_of_eq (by ring))
    have a2 := hCM b h ℓ S φ χ Tφ Tχ τ h1 h2 ω hω
    obtain ⟨a3, a4⟩ := hCF b h ℓ S (XT φ) (fun j r => d1 χ ∅ r j) (fun r j => Tφ.abs_XT_le S.pos r j)
      (fun j r => Tχ.abs_Y_le j r) (Tφ.XT_op S.pos) (fun c => Tχ.first ∅ (by simp) c) τ h1 h2 (zeta h φ) (hZ b h ℓ S φ Tφ)
    simp only [← resp_eq] at a3 a4
    have a5 := Ex_size_le S
    have hsh : 0 < √(h : ℝ) := by positivity
    have l45 : ℓ ^ 4 ≤ ℓ ^ 5 := pow_le_pow_right₀ hℓ (by norm_num)
    have l25 : ℓ ^ 2 ≤ ℓ ^ 5 := pow_le_pow_right₀ hℓ (by norm_num)
    have l1 : ℓ ^ 4 * (1 + √(Z * A₁) * ℓ) ≤ (1 + √(Z * A₁)) * ℓ ^ 5 := by
      have : ℓ ^ 4 * (√(Z * A₁) * ℓ) = √(Z * A₁) * ℓ ^ 5 := by ring
      nlinarith
    have hhs : √(h : ℝ) / h = 1 / √(h : ℝ) := Real.sqrt_div_self'
    unfold bnd
    rw [Ex_add, Ex_add, Ex_add, Ex_add, Ex_add, Ex_const, Ex_const_mul, Ex_const_mul, Ex_const_mul, Ex_const_mul, Ex_const_mul,
      Ex_const_mul, Ex_add, Ex_const]
    have b1 : 64 / h * (√CS * ℓ ^ 4 * √(h : ℝ) * (1 + Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => √(∑ r, zeta h φ G r ^ 2))))
        ≤ 64 * √CS * (1 + √(Z * A₁)) * (ℓ ^ 5 * (1 / √(h : ℝ))) := by
      calc _ ≤ 64 / h * (√CS * ℓ ^ 4 * √(h : ℝ) * (1 + √(Z * A₁) * ℓ)) := by gcongr
        _ = 64 * √CS * (√(h : ℝ) / h) * (ℓ ^ 4 * (1 + √(Z * A₁) * ℓ)) := by ring
        _ ≤ 64 * √CS * (√(h : ℝ) / h) * ((1 + √(Z * A₁)) * ℓ ^ 5) := by gcongr
        _ = _ := by rw [hhs]; ring
    have b2 : 64 / h * Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => if G.card ≤ 2 * h then |meanErr h φ χ τ ω G| else 0)
        ≤ 64 * CM * (ℓ ^ 5 * r b h) := by
      calc _ ≤ 64 / h * (CM * ℓ ^ 5 * (h * r b h)) := by gcongr
        _ = _ := by field_simp
    have b5 : c2 * ℓ ^ 2 / h * Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => |(G.card : ℝ) - h|) ≤ c2 * (ℓ ^ 5 * (1 / √(h : ℝ))) := by
      calc _ ≤ c2 * ℓ ^ 2 / h * √(h : ℝ) := by gcongr
        _ = c2 * ℓ ^ 2 * (√(h : ℝ) / h) := by ring
        _ ≤ c2 * ℓ ^ 5 * (√(h : ℝ) / h) := by gcongr
        _ = _ := by rw [hhs]; ring
    have b6 : 4 * ℓ ^ 2 / b ≤ 4 * (ℓ ^ 5 * (1 / √(h : ℝ))) := by
      have : (1 : ℝ) / b ≤ 1 / √(h : ℝ) := one_div_le_one_div_of_le hsh hsb
      calc 4 * ℓ ^ 2 / b = 4 * (ℓ ^ 2 * (1 / b)) := by ring
        _ ≤ 4 * (ℓ ^ 5 * (1 / √(h : ℝ))) := by gcongr
    have hR0 := hr b h
    have hU : 0 ≤ ℓ ^ 5 * (1 / √(h : ℝ)) := by positivity
    have hU2 : 0 ≤ ℓ ^ 5 * r b h := by positivity
    have b3 : CF * ℓ ^ 5 / √(h : ℝ) = CF * (ℓ ^ 5 * (1 / √(h : ℝ))) := by ring
    rw [b3] at a3 a4
    set U := ℓ ^ 5 * (1 / √(h : ℝ))
    set U2 := ℓ ^ 5 * r b h
    have e : ℓ ^ 5 * (1 / √(h : ℝ) + r b h) = U + U2 := by simp only [U, U2]; ring
    rw [e]
    have p1 : 0 ≤ (64 * √CS * (1 + √(Z * A₁)) + 32 * CF + c2 + 4) * U2 := by positivity
    have p2 : 0 ≤ 64 * CM * U := by positivity
    linarith
  -- everything together
  have hbad := Ex_bad_le hT S Tφ
  unfold ExAlg
  have fin1 : ∀ G : Finset (Fin b), (Ex (prob h (wgt τ 1 (resp φ G))) (fun H => |reading K h φ χ τ 1 G H - pairForm K φ χ|)
      + Ex (prob h (wgt τ (-1) (resp φ G))) (fun H => |reading K h φ χ τ (-1) G H - pairForm K φ χ|)) / 2
      ≤ ((K : ℝ) - 1) * ((bnd h φ χ ℓ τ (√CS) c2 1 G + bnd h φ χ ℓ τ (√CS) c2 (-1) G) / 2
          + bad h ℓ φ G * (c3 * b + 2 * ℓ ^ 2)) := by
    intro G
    have k1 := key 1 (Or.inl rfl) G
    have k2 := key (-1) (Or.inr rfl) G
    linarith
  refine (Ex_mono q0 q1 fin1).trans ?_
  rw [Ex_const_mul, Ex_add, Ex_div_const, Ex_add, Ex_mul_const]
  have g1 := avg 1 (Or.inl rfl)
  have g2 := avg (-1) (Or.inr rfl)
  have g3 : Ex (fun _ : Fin b => (h : ℝ) / b) (bad h ℓ φ) * (c3 * b + 2 * ℓ ^ 2) ≤ 3 * (c3 + 2) * (ℓ ^ 5 * (1 / √(h : ℝ) + r b h)) := by
    have hsh : 0 < √(h : ℝ) := by positivity
    have i1 : c3 * b + 2 * ℓ ^ 2 ≤ (c3 + 2) * (ℓ ^ 2 * b) := by
      have : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ hℓ
      have j1 : c3 * b ≤ c3 * (ℓ ^ 2 * b) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hb.le this) hc30
      have j2 : ℓ ^ 2 ≤ ℓ ^ 2 * b := le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    have i2 : 3 / (b : ℝ) ^ 8 * (ℓ ^ 2 * b) ≤ 3 * (ℓ ^ 5 * (1 / √(h : ℝ))) := by
      have j1 : 1 / (b : ℝ) ^ 7 ≤ 1 / √(h : ℝ) := one_div_le_one_div_of_le hsh (by
        have : (b : ℝ) ≤ (b : ℝ) ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
        linarith)
      have j2 : ℓ ^ 2 ≤ ℓ ^ 5 := pow_le_pow_right₀ hℓ (by norm_num)
      calc 3 / (b : ℝ) ^ 8 * (ℓ ^ 2 * b) = 3 * (ℓ ^ 2 * (1 / (b : ℝ) ^ 7)) := by field_simp
        _ ≤ _ := by gcongr
    have hR0 := hr b h
    calc _ ≤ 3 / (b : ℝ) ^ 8 * ((c3 + 2) * (ℓ ^ 2 * b)) :=
          mul_le_mul hbad i1 (by positivity) (by positivity)
      _ = (c3 + 2) * (3 / (b : ℝ) ^ 8 * (ℓ ^ 2 * b)) := by ring
      _ ≤ (c3 + 2) * (3 * (ℓ ^ 5 * (1 / √(h : ℝ)))) := mul_le_mul_of_nonneg_left i2 (by positivity)
      _ ≤ (c3 + 2) * (3 * (ℓ ^ 5 * (1 / √(h : ℝ) + r b h))) := by gcongr; linarith
      _ = _ := by ring
  rw [mul_assoc ((K : ℝ) - 1)]
  refine mul_le_mul_of_nonneg_left ?_ hK'
  linarith

/-- The finite core with the second rate `√(h / b)`. -/
theorem core_sharp (K : ℕ) (hK : 1 ≤ K) {A₀ lo hi : ℝ} (hT : BlockTail A₁) (hV : BlockMove) (hL : BlockLinear A₁ A₀)
    (hF : ∀ Z, BlockFirst A₁ lo hi Z) (hS : BlockSecond A₁ A₀ lo hi) (hE : BlockSharp A₁ A₀ lo hi) :
    CoreRate A₁ K A₀ lo hi fun b h => √((h : ℝ) / b) :=
  core_of K hK (fun _ _ => Real.sqrt_nonneg _) hT hV hL hF hS hE

end EchoFit
