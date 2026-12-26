import OneFit.AInner
/-! # The mean error of one reading, from the separate statements

The parts of the error are integrated over the data and compared with `rate K b h ℓ`. When the group is not small compared with
the fold, or the sample is small, the claim holds for trivial reasons. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 cross unif pick emb pairForm pairTarget DeletionTablesUpTo MeanClose cQ)

namespace OneFit

universe u

namespace BlkA

section Scalar
variable {K b h : ℕ} {ℓ : ℝ} (S : Sizes K b h ℓ)
include S

/-- The spread of the average over the random group. -/
theorem s1 {G₀ CN : ℝ} (hG : 0 ≤ G₀) (hN : 0 ≤ CN) :
    G₀ * ((b : ℝ) / h) * ((CN + 1) * (3 * ℓ) * √(h : ℝ) / b) ≤ 3 * G₀ * (CN + 1) * rate K b h ℓ := by
  have hb := S.b_pos
  have hh := S.h_pos
  have hs := S.sqrt_h_pos
  have e : G₀ * ((b : ℝ) / h) * ((CN + 1) * (3 * ℓ) * √(h : ℝ) / b) = 3 * G₀ * (CN + 1) * (ℓ / √(h : ℝ)) := by
    have h1 : √(h : ℝ) / h = 1 / √(h : ℝ) := by
      rw [div_eq_div_iff hh.ne' hs.ne', Real.mul_self_sqrt hh.le, one_mul]
    calc _ = 3 * G₀ * (CN + 1) * ℓ * (√(h : ℝ) / h) := by field_simp
      _ = _ := by rw [h1]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left S.r4 (by positivity)

/-- The mean square of the centred part is of the order of the square of `rate · h / b`. -/
theorem s2 {CC CT g₀ PB : ℝ} (hCC : 0 ≤ CC) (hP : PB ≤ CT / ((K : ℝ) * b) ^ 4) (hCT : 0 ≤ CT) :
    CC * (1 / b + (g₀ * ((h : ℝ) / b)) ^ 2 * (3 * ℓ) ^ 4 / b + (g₀ * ((h : ℝ) / b)) ^ 4 * (3 * ℓ) ^ 6 + PB)
      ≤ CC * (1 + 81 * g₀ ^ 2 * (K : ℝ) ^ 2 + 729 * g₀ ^ 4 * (K : ℝ) ^ 2 + CT) * (rate K b h ℓ * ((h : ℝ) / b)) ^ 2 := by
  have hb := S.b_pos
  have hh := S.h_pos
  have hn := S.n_pos
  set ρ := rate K b h ℓ with hρ
  have hρ0 : 0 < ρ := S.rate_pos
  set y : ℝ := (h : ℝ) / b with hy
  have hy0 : 0 < y := div_pos hh hb
  have a1 : 1 / (b : ℝ) ≤ ρ ^ 2 * y ^ 2 := by
    have h1 := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hh.le) S.r1 2
    rw [div_pow, Real.sq_sqrt hb.le] at h1
    calc 1 / (b : ℝ) = (b : ℝ) / (h : ℝ) ^ 2 * y ^ 2 := by rw [hy]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have a2 : ℓ ^ 4 / b ≤ (K : ℝ) ^ 2 * ρ ^ 2 := by
    have h1 := pow_le_pow_left₀ (div_nonneg (sq_nonneg ℓ) (Real.sqrt_nonneg _)) S.r2 2
    rw [div_pow, Real.sq_sqrt hb.le, mul_pow] at h1
    calc ℓ ^ 4 / (b : ℝ) = (ℓ ^ 2) ^ 2 / b := by ring
      _ ≤ _ := h1
  have a3 : y ^ 2 * ℓ ^ 6 ≤ (K : ℝ) ^ 2 * ρ ^ 2 := by
    have h1 := pow_le_pow_left₀ (div_nonneg (mul_nonneg (pow_nonneg S.ℓ_pos.le 3) hh.le) hb.le) S.r3 2
    rw [mul_pow] at h1
    calc y ^ 2 * ℓ ^ 6 = (ℓ ^ 3 * h / b) ^ 2 := by rw [hy]; ring
      _ ≤ _ := h1
  have a4 : 1 / ((K : ℝ) * b) ^ 4 ≤ ρ ^ 2 * y ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) S.r7 2
    have h2 : 1 / ((K : ℝ) * b) ≤ y := by
      rw [hy, div_le_div_iff₀ hn hb, one_mul]
      calc (b : ℝ) ≤ (K : ℝ) * b := S.b_le_n
        _ ≤ h * ((K : ℝ) * b) := le_mul_of_one_le_left hn.le S.h_ge
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    calc 1 / ((K : ℝ) * b) ^ 4 = (1 / ((K : ℝ) * b)) ^ 2 * (1 / ((K : ℝ) * b)) ^ 2 := by rw [← pow_add, one_div_pow]
      _ ≤ _ := mul_le_mul h1 h3 (sq_nonneg _) (sq_nonneg _)
  have b1 : PB ≤ CT * (ρ ^ 2 * y ^ 2) := by
    refine hP.trans ?_
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left a4 hCT
  have b2 : (g₀ * y) ^ 2 * (3 * ℓ) ^ 4 / b ≤ 81 * g₀ ^ 2 * (K : ℝ) ^ 2 * (ρ ^ 2 * y ^ 2) := by
    calc (g₀ * y) ^ 2 * (3 * ℓ) ^ 4 / b = 81 * g₀ ^ 2 * y ^ 2 * (ℓ ^ 4 / b) := by ring
      _ ≤ 81 * g₀ ^ 2 * y ^ 2 * ((K : ℝ) ^ 2 * ρ ^ 2) := mul_le_mul_of_nonneg_left a2 (by positivity)
      _ = _ := by ring
  have b3 : (g₀ * y) ^ 4 * (3 * ℓ) ^ 6 ≤ 729 * g₀ ^ 4 * (K : ℝ) ^ 2 * (ρ ^ 2 * y ^ 2) := by
    calc (g₀ * y) ^ 4 * (3 * ℓ) ^ 6 = 729 * g₀ ^ 4 * y ^ 2 * (y ^ 2 * ℓ ^ 6) := by ring
      _ ≤ 729 * g₀ ^ 4 * y ^ 2 * ((K : ℝ) ^ 2 * ρ ^ 2) := mul_le_mul_of_nonneg_left a3 (by positivity)
      _ = _ := by ring
  calc _ ≤ CC * (ρ ^ 2 * y ^ 2 + 81 * g₀ ^ 2 * (K : ℝ) ^ 2 * (ρ ^ 2 * y ^ 2) + 729 * g₀ ^ 4 * (K : ℝ) ^ 2 * (ρ ^ 2 * y ^ 2)
        + CT * (ρ ^ 2 * y ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add a1 b2) b3) b1) hCC
    _ = _ := by ring

/-- The error of the signal. -/
theorem s3 {CS g₀ : ℝ} (hCS : 0 ≤ CS) (hg : 0 ≤ g₀) :
    ((K : ℝ) - 1) / b * (CS * ((3 * ℓ) ^ 2 * h + b * (g₀ * ((h : ℝ) / b)) * (3 * ℓ) ^ 3))
      ≤ ((K : ℝ) - 1) * CS * (9 + 27 * g₀) * K * rate K b h ℓ := by
  have hb := S.b_pos
  have hK' : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith [S.Kr]
  have e : ((K : ℝ) - 1) / b * (CS * ((3 * ℓ) ^ 2 * h + b * (g₀ * ((h : ℝ) / b)) * (3 * ℓ) ^ 3))
      = ((K : ℝ) - 1) * CS * (9 * (ℓ ^ 2 * h / b) + 27 * g₀ * (ℓ ^ 3 * h / b)) := by field_simp; ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left S.r3 (by positivity : 0 ≤ 27 * g₀)
  have h2 := S.r3'
  calc _ ≤ ((K : ℝ) - 1) * CS * (9 * (K * rate K b h ℓ) + 27 * g₀ * (K * rate K b h ℓ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- The error of the control group, integrated over the data. -/
theorem s6 {G₀ CB A₀ v : ℝ} (hG : 0 ≤ G₀) (hCB : 0 ≤ CB) (hv : v ≤ CB * A₀ ^ 2 / h) :
    G₀ * ((b : ℝ) / h) * ((1 / √(h : ℝ) + v / (1 / √(h : ℝ))) / 2) ≤ G₀ * ((1 + CB * A₀ ^ 2) / 2) * rate K b h ℓ := by
  have hh := S.h_pos
  have hs := S.sqrt_h_pos
  have hr := S.ratio_pos
  have h1 : v / (1 / √(h : ℝ)) ≤ CB * A₀ ^ 2 * (1 / √(h : ℝ)) := by
    rw [div_div_eq_mul_div, div_one]
    refine (mul_le_mul_of_nonneg_right hv hs.le).trans (le_of_eq ?_)
    have : √(h : ℝ) / h = 1 / √(h : ℝ) := by
      rw [div_eq_div_iff hh.ne' hs.ne', Real.mul_self_sqrt hh.le, one_mul]
    rw [← this]; ring
  calc _ ≤ G₀ * ((b : ℝ) / h) * ((1 / √(h : ℝ) + CB * A₀ ^ 2 * (1 / √(h : ℝ))) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = G₀ * ((1 + CB * A₀ ^ 2) / 2) * ((b : ℝ) / h / √(h : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left S.r6 (by positivity)

/-- The contribution of the bad data. -/
theorem s7 {C₅ C₆ CT PB : ℝ} (h5 : 0 ≤ C₅) (h6 : 0 ≤ C₆) (hCT : 0 ≤ CT) (hP : PB ≤ CT / ((K : ℝ) * b) ^ 4) :
    (C₅ * ((b : ℝ) / h) ^ 2 + C₆) * PB ≤ (C₅ + C₆) * CT * rate K b h ℓ := by
  have hn := S.n_pos
  set n : ℝ := (K : ℝ) * b with hnd
  have hn1 : 1 ≤ n := by linarith [S.b_le_n, S.br]
  have h1 : ((b : ℝ) / h) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ S.ratio_pos.le S.ratio_le 2
  have h2 : C₅ * ((b : ℝ) / h) ^ 2 + C₆ ≤ (C₅ + C₆) * n ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left h1 h5
    have h4 : C₆ ≤ C₆ * n ^ 2 := le_mul_of_one_le_right h6 (one_le_pow₀ hn1)
    linarith
  have h7 : 1 / n ^ 2 ≤ rate K b h ℓ :=
    (one_div_le_one_div_of_le hn (by nlinarith : n ≤ n ^ 2)).trans S.r7
  calc _ ≤ (C₅ * ((b : ℝ) / h) ^ 2 + C₆) * (CT / n ^ 4) := mul_le_mul_of_nonneg_left hP (by positivity)
    _ ≤ (C₅ + C₆) * n ^ 2 * (CT / n ^ 4) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (C₅ + C₆) * CT * (1 / n ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)

end Scalar

/-- The slope in terms of `h / b`. -/
theorem slope_eq {s M : ℝ} {b h : ℕ} (hs0 : 0 < s) (hM : 0 < M) (hb : 0 < b) :
    slope s M b h = s / ((1 + s) * M) * ((h : ℝ) / b) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have h1 : (1 : ℝ) + s ≠ 0 := by positivity
  unfold slope base
  field_simp

/-- Constant for groups that are large compared with the logarithm and small compared with the fold. -/
noncomputable def wideC (K : ℕ) (s A₀ Cω CB CT CN CS CC : ℝ) : ℝ :=
  let G₀ := ((K : ℝ) - 1) * ((1 + s) * A₀ / s)
  let g₀ := s / ((1 + s) * A₀)
  3 * G₀ * (CN + 1)
    + G₀ * ((CC * (1 + 81 * g₀ ^ 2 * (K : ℝ) ^ 2 + 729 * g₀ ^ 4 * (K : ℝ) ^ 2 + CT) + 1) / 2)
    + ((K : ℝ) - 1) * CS * (9 + 27 * g₀) * K
    + 6 * ((K : ℝ) - 1) * K
    + ((K : ℝ) * ((K : ℝ) - 1) / 2 * ((cQ K A₀ Cω + 1) / 2) + 20 * ((K : ℝ) - 1) * K)
    + G₀ * ((1 + CB * A₀ ^ 2) / 2)
    + (crudeC K s A₀ + (K : ℝ) * ((K : ℝ) - 1) / 2 * (K * A₀ ^ 2)) * CT

/-- **The reading is close to its target in mean**, for groups in the main range of sizes. -/
theorem meanClose_wide {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) {CB CT CN CS CC : ℝ}
    (hCB : 0 ≤ CB) (hCT : 0 ≤ CT) (hCN : 0 ≤ CN) (hCS : 0 ≤ CS) (hCC : 0 ≤ CC)
    (hN : ∀ (b h : ℕ) (ℓ : ℝ), Wide b h ℓ → ∀ Φ : Finset (Fin b) → Fin b → ℝ, Tame Φ (2 * A₀) ℓ (2 * h) →
      ∀ p : Fin b → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ (h : ℝ) / b) →
      Ex p (fun D => ((∑ j, Φ D j) / b - Ex p (fun D' => (∑ j, Φ D' j) / b)) ^ 2) ≤ CN * ℓ ^ 2 * h / (b : ℝ) ^ 2)
    (hS : ∀ (b h : ℕ) (ℓ : ℝ), Wide b h ℓ → ∀ φ Ψ : Finset (Fin b) → Fin b → ℝ, Tame φ A₀ ℓ (2 * h) →
      Tame Ψ (2 * A₀) ℓ (2 * h) → ∀ a g : ℝ, 0 < g → (∀ i, 0 ≤ a + g * φ ∅ i ∧ a + g * φ ∅ i ≤ (h : ℝ) / b) →
      (∀ j i, 0 ≤ a + g * φ {j} i ∧ a + g * φ {j} i ≤ (h : ℝ) / b) →
      |(∑ j, (Ex (fun i => a + g * φ ∅ i) (fun D => Ψ D j) - Ex (fun i => a + g * φ {j} i) (fun D => Ψ D j))) / g
          + ∑ j, ∑ i, d1 φ ∅ j i * d1 Ψ ∅ i j| ≤ CS * (ℓ ^ 2 * h + b * g * ℓ ^ 3))
    {Z : Type u} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {b h : ℕ} {A : CVNet.CVArray Z K b} {c₀ ℓ : ℝ}
    (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h)) (S : Sizes K b h ℓ) (W : Wide b h (3 * ℓ)) {k q : Fin K} (hkq : k ≠ q)
    (hBm : CVNet.BM (controlSq A P s A₀ h k q)) (hBi : ∫ x, controlSq A P s A₀ h k q x ∂CVNet.sampleLaw K b P ≤ CB * A₀ ^ 2 / h)
    {Ω₁ : Set (CVNet.Pt K b → Z)} (mΩ : MeasurableSet Ω₁) (hΩ : Ω₁ ⊆ T.good)
    (hP : (CVNet.sampleLaw K b P).real Ω₁ᶜ ≤ CT / ((K : ℝ) * b) ^ 4)
    (hT : ∀ x ∈ Ω₁, Tame (crossJ A P x q k) (2 * A₀) (3 * ℓ) (2 * h))
    (hCm : CVNet.BM (centredMean A P s A₀ h k q))
    (hCi : ∫ x, centredMean A P s A₀ h k q x ^ 2 ∂CVNet.sampleLaw K b P
      ≤ CC * (1 / b + slope s A₀ b h ^ 2 * (3 * ℓ) ^ 4 / b + slope s A₀ b h ^ 4 * (3 * ℓ) ^ 6 + (CVNet.sampleLaw K b P).real Ω₁ᶜ)) :
    MeanClose (CVNet.sampleLaw K b P) (dice b) (fun y => Cone A s A₀ h k q y.1 y.2) (pairTarget A P k q)
      (wideC K s A₀ Cω CB CT CN CS CC * rate K b h ℓ) := by
  have hb : 0 < b := W.pos
  have hbr := S.b_pos
  have hhr := S.h_pos
  have hh := S.h_pos'
  have hhb := S.h_le'
  have hK1 : 1 ≤ K := by omega
  have hK' : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith [S.Kr]
  have hCω := Cω_nonneg T hK S.b2
  have hcQ := EchoFit.cQ_nonneg (K := K) (A₀ := A₀) hCω
  have hρ := S.rate_pos
  set μ := CVNet.sampleLaw K b P with hμ
  set c := pairTarget A P k q with hc
  set G₀ : ℝ := ((K : ℝ) - 1) * ((1 + s) * A₀ / s) with hG₀
  set g₀ : ℝ := s / ((1 + s) * A₀) with hg₀
  have hG0 : 0 ≤ G₀ := by positivity
  have hg0 : 0 ≤ g₀ := by positivity
  have eΓ : ((K : ℝ) - 1) / slope s A₀ b h = G₀ * ((b : ℝ) / h) := by
    rw [div_eq_mul_one_div, inv_slope hs0 hA hb hh, hG₀]; ring
  have eγ : slope s A₀ b h = g₀ * ((h : ℝ) / b) := slope_eq hs0 hA hb
  obtain ⟨g, bg, hg1, hg2, hg3⟩ := pairForm_target T hK S.b2 hh hCω hkq
  set C₆ : ℝ := (K : ℝ) * ((K : ℝ) - 1) / 2 * (K * A₀ ^ 2) with hC₆
  have hC6 : 0 ≤ C₆ := by positivity
  have hC5 := crudeC_nonneg hK1 hs0 hs1 hA
  have hM : ∀ y : (CVNet.Pt K b → Z) × (Fin b → ℝ), |Cone A s A₀ h k q y.1 y.2 - c| ≤ crudeC K s A₀ * ((b : ℝ) / h) ^ 2 + C₆ :=
    fun y => (abs_sub _ _).trans (add_le_add (abs_Cone_le A hK1 hs0 hs1 hA hh hhb T.bdd k q y.1 y.2)
      (EchoFit.abs_pairTarget_le hK hb A P hA.le T.bdd hkq))
  set u : ℝ := 1 / √(h : ℝ) with hu
  have hu0 : 0 < u := one_div_pos.mpr S.sqrt_h_pos
  set Γ : ℝ := G₀ * ((b : ℝ) / h) with hΓ
  have hΓ0 : 0 ≤ Γ := mul_nonneg hG0 S.ratio_pos.le
  set B₁ : ℝ := Γ * ((CN + 1) * (3 * ℓ) * √(h : ℝ) / b) with hB₁
  set B₃ : ℝ := ((K : ℝ) - 1) / b * (CS * ((3 * ℓ) ^ 2 * h + b * (g₀ * ((h : ℝ) / b)) * (3 * ℓ) ^ 3)) with hB₃
  set B₄ : ℝ := 6 * ((K : ℝ) - 1) * ℓ ^ 2 / b with hB₄
  have hℓ := S.ℓ_pos
  have hB10 : 0 ≤ B₁ := by positivity
  have hB30 : 0 ≤ B₃ := by positivity
  have hB40 : 0 ≤ B₄ := by positivity
  have hV0 : ∀ x, 0 ≤ controlSq A P s A₀ h k q x := fun x => by
    have hr : (h : ℝ) / b ≤ 1 := by rw [div_le_one hbr]; exact S.h_le
    have hπ := base_pos (b := b) (h := h) hs0 hb hh
    refine EchoFit.Ex_nonneg (fun i => ?_) (fun i => ?_) fun _ => sq_nonneg _
    · exact (mul_nonneg (by linarith) hπ.le).trans (incl_mem hs0 hA hb (T.bdd x k ∅ (x (k, i)))).1
    · exact (incl_mem hs0 hA hb (T.bdd x k ∅ (x (k, i)))).2.trans hr
  set G : (CVNet.Pt K b → Z) → ℝ := fun x => B₁ + Γ * |centredMean A P s A₀ h k q x| + B₃ + B₄ + g x
    + Γ * ((u + controlSq A P s A₀ h k q x / u) / 2) with hG
  have b1 : CVNet.BM fun x => Γ * |centredMean A P s A₀ h k q x| := hCm.abs.const_mul Γ
  have b2 : CVNet.BM fun x => Γ * ((u + controlSq A P s A₀ h k q x / u) / 2) :=
    (((CVNet.BM.const u).add (hBm.div_const u)).div_const 2).const_mul Γ
  have b3 : CVNet.BM fun x => B₁ + Γ * |centredMean A P s A₀ h k q x| := (CVNet.BM.const B₁).add b1
  have b4 : CVNet.BM fun x => B₁ + Γ * |centredMean A P s A₀ h k q x| + B₃ := b3.add (CVNet.BM.const B₃)
  have b5 : CVNet.BM fun x => B₁ + Γ * |centredMean A P s A₀ h k q x| + B₃ + B₄ := b4.add (CVNet.BM.const B₄)
  have b6 : CVNet.BM fun x => B₁ + Γ * |centredMean A P s A₀ h k q x| + B₃ + B₄ + g x := b5.add bg
  have bG : CVNet.BM G := b6.add b2
  refine meanClose_of_event (measurable_Cone A s A₀ h k q) hM mΩ bG (fun x => ?_) (fun x hx => ?_) ?_
  · have h1 := hg1 x
    have h2 := hV0 x
    have h3 : 0 ≤ Γ * |centredMean A P s A₀ h k q x| := mul_nonneg hΓ0 (abs_nonneg _)
    have h4 : 0 ≤ Γ * ((u + controlSq A P s A₀ h k q x / u) / 2) := by positivity
    show 0 ≤ B₁ + Γ * |centredMean A P s A₀ h k q x| + B₃ + B₄ + g x + Γ * ((u + controlSq A P s A₀ h k q x / u) / 2)
    linarith
  · have h1 := inner_le (P := P) hs0 hs1 hA hh hhb hK1 hℓ.le T.bdd hCN hN hS W (T.tame hb (hΩ hx) hkq)
      (T.tame hb (hΩ hx) hkq.symm) (hT x hx) c hu0
    rw [eΓ, eγ] at h1
    have h2 := hg2 x (hΩ hx)
    refine h1.trans ?_
    show _ ≤ B₁ + Γ * |centredMean A P s A₀ h k q x| + B₃ + B₄ + g x + Γ * ((u + controlSq A P s A₀ h k q x / u) / 2)
    linarith
  · have i1 : ∫ x, G x ∂μ = B₁ + Γ * (∫ x, |centredMean A P s A₀ h k q x| ∂μ) + B₃ + B₄ + (∫ x, g x ∂μ)
        + Γ * ((u + (∫ x, controlSq A P s A₀ h k q x ∂μ) / u) / 2) := by
      have jc : ∀ r : ℝ, ∫ _x, r ∂μ = r := fun r => by simp
      have j1 : ∫ x, Γ * |centredMean A P s A₀ h k q x| ∂μ = Γ * ∫ x, |centredMean A P s A₀ h k q x| ∂μ :=
        integral_const_mul _ _
      have j2 : ∫ x, Γ * ((u + controlSq A P s A₀ h k q x / u) / 2) ∂μ
          = Γ * ((u + (∫ x, controlSq A P s A₀ h k q x ∂μ) / u) / 2) := by
        have j3 : ∫ x, controlSq A P s A₀ h k q x / u ∂μ = (∫ x, controlSq A P s A₀ h k q x ∂μ) / u := integral_div _ _
        rw [integral_const_mul, integral_div, integral_add (CVNet.BM.const u).integrable (hBm.div_const u).integrable, jc, j3]
      rw [hG, integral_add b6.integrable b2.integrable, integral_add b5.integrable bg.integrable,
        integral_add b4.integrable (CVNet.BM.const B₄).integrable, integral_add b3.integrable (CVNet.BM.const B₃).integrable,
        integral_add (CVNet.BM.const B₁).integrable b1.integrable, j1, j2, jc, jc, jc]
    rw [i1]
    set ρ := rate K b h ℓ with hρd
    have p1 : B₁ ≤ 3 * G₀ * (CN + 1) * ρ := s1 S hG0 hCN
    set c₂ : ℝ := CC * (1 + 81 * g₀ ^ 2 * (K : ℝ) ^ 2 + 729 * g₀ ^ 4 * (K : ℝ) ^ 2 + CT) with hc₂
    have p2 : Γ * (∫ x, |centredMean A P s A₀ h k q x| ∂μ) ≤ G₀ * ((c₂ + 1) / 2) * ρ := by
      have ha : 0 < ρ * ((h : ℝ) / b) := mul_pos hρ (div_pos hhr hbr)
      rw [eγ] at hCi
      have h1 := EchoFit.integral_abs_le_rate hCm ha (hCi.trans (s2 S hCC hP hCT))
      have hxy : (b : ℝ) / h * ((h : ℝ) / b) = 1 := by field_simp
      refine (mul_le_mul_of_nonneg_left h1 hΓ0).trans (le_of_eq ?_)
      calc _ = G₀ * ((c₂ + 1) / 2) * ρ * ((b : ℝ) / h * ((h : ℝ) / b)) := by rw [hΓ]; ring
        _ = _ := by rw [hxy, mul_one]
    have p3 : B₃ ≤ ((K : ℝ) - 1) * CS * (9 + 27 * g₀) * K * ρ := s3 S hCS hg0
    have p4 : B₄ ≤ 6 * ((K : ℝ) - 1) * K * ρ := by
      have h1 := mul_le_mul_of_nonneg_left S.r3'' (by positivity : 0 ≤ 6 * ((K : ℝ) - 1))
      calc B₄ = 6 * ((K : ℝ) - 1) * (ℓ ^ 2 / b) := by rw [hB₄]; ring
        _ ≤ _ := h1
        _ = _ := by ring
    have p5 : ∫ x, g x ∂μ ≤ ((K : ℝ) * ((K : ℝ) - 1) / 2 * ((cQ K A₀ Cω + 1) / 2) + 20 * ((K : ℝ) - 1) * K) * ρ := by
      refine hg3.trans ?_
      have h1 := mul_le_mul_of_nonneg_left S.r5 (by positivity : 0 ≤ (K : ℝ) * ((K : ℝ) - 1) / 2 * ((cQ K A₀ Cω + 1) / 2))
      have h2 := mul_le_mul_of_nonneg_left S.r3'' (by positivity : 0 ≤ 20 * ((K : ℝ) - 1))
      calc _ = (K : ℝ) * ((K : ℝ) - 1) / 2 * ((cQ K A₀ Cω + 1) / 2) * (ℓ ^ 2 / √((K : ℝ) * b))
            + 20 * ((K : ℝ) - 1) * (ℓ ^ 2 / b) := by ring
        _ ≤ _ := add_le_add h1 h2
        _ = _ := by ring
    have p6 : Γ * ((u + (∫ x, controlSq A P s A₀ h k q x ∂μ) / u) / 2) ≤ G₀ * ((1 + CB * A₀ ^ 2) / 2) * ρ := s6 S hG0 hCB hBi
    have p7 : (crudeC K s A₀ * ((b : ℝ) / h) ^ 2 + C₆) * μ.real Ω₁ᶜ ≤ (crudeC K s A₀ + C₆) * CT * ρ := s7 S hC5 hC6 hCT hP
    calc _ ≤ 3 * G₀ * (CN + 1) * ρ + G₀ * ((c₂ + 1) / 2) * ρ + ((K : ℝ) - 1) * CS * (9 + 27 * g₀) * K * ρ
          + 6 * ((K : ℝ) - 1) * K * ρ
          + ((K : ℝ) * ((K : ℝ) - 1) / 2 * ((cQ K A₀ Cω + 1) / 2) + 20 * ((K : ℝ) - 1) * K) * ρ
          + G₀ * ((1 + CB * A₀ ^ 2) / 2) * ρ + (crudeC K s A₀ + C₆) * CT * ρ :=
          add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add p1 p2) p3) p4) p5) p6) p7
      _ = _ := by unfold wideC; ring

end BlkA

open BlkA in
/-- **One pair of folds, one more fit**, from the separate statements. -/
theorem pairMean_of {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ)
    (hB : BlockControl.{u} s) (hT : BlockTables.{u} K A₀ Cω) (hN : BlockNoise (2 * A₀)) (hS : BlockSignal A₀ (2 * A₀))
    (hC : BlockCentred.{u} K s A₀) : PairMean.{u} K s A₀ Cω := by
  obtain ⟨CB, hCB, HB⟩ := hB
  obtain ⟨CT, hCT, HT⟩ := hT
  obtain ⟨CN, hCN, HN⟩ := hN
  obtain ⟨CS, hCS, HS⟩ := hS
  obtain ⟨CC, hCC, HC⟩ := hC
  have hK1 : 1 ≤ K := by omega
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hC5 := crudeC_nonneg hK1 hs0 hs1 hA
  set C₆ : ℝ := (K : ℝ) * ((K : ℝ) - 1) / 2 * (K * A₀ ^ 2) with hC₆
  have hC6 : 0 ≤ C₆ := by
    have : 0 ≤ (K : ℝ) - 1 := by linarith
    positivity
  set B₀ : ℝ := 2 * 10 ^ 8 with hB₀
  have hB0 : 0 < B₀ := by norm_num [hB₀]
  set C₁ : ℝ := |wideC K s A₀ Cω CB CT CN CS CC| with hC₁
  set C₂ : ℝ := (crudeC K s A₀ * B₀ ^ 2 + C₆) * (K * B₀) with hC₂
  have hC2 : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro Z _ P _ b h A c₀ ℓ hb T hlo hhi k q hkq
  have S : Sizes K b h ℓ := ⟨hK, hb, hlo, hhi, T.one_le⟩
  have hρ := S.rate_pos
  have hbr := S.b_pos
  have hhr := S.h_pos
  by_cases hW : 30 * Real.log (Real.exp 1 * b) ≤ h ∧ 40 * (h : ℝ) ≤ b
  · have h3 : Real.log (Real.exp 1 * b) ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left S.b_le_n (Real.exp_pos 1).le)
    have hℓ1 := S.one
    have W : Wide b h (3 * ℓ) := ⟨by omega, by linarith, (h3.trans T.log_le).trans (by nlinarith), hW.1, hW.2⟩
    obtain ⟨Ω₁, mΩ, hΩ, hP, hΨ⟩ := HT Z P b h A c₀ ℓ hb S.h_pos' T k q hkq
    obtain ⟨b1, b2⟩ := HB Z P K b h A A₀ hA T.bdd S.h_pos' S.h_le' k q hkq
    obtain ⟨b3, b4⟩ := HC Z P b h A (3 * ℓ) W T.bdd k q hkq Ω₁ mΩ fun x hx =>
      ⟨tame_mono (T.tame (by omega) (hΩ hx) hkq) S.ℓ_pos.le (by linarith), hΨ x hx⟩
    refine (meanClose_wide hK hs0 hs1 hA hCB hCT hCN hCS hCC HN HS T S W hkq b1 b2 mΩ hΩ hP hΨ b3 b4).mono ?_
    refine mul_le_mul_of_nonneg_right ?_ hρ.le
    exact (le_abs_self _).trans (le_add_of_nonneg_right hC2)
  · have hbB : (b : ℝ) ≤ B₀ * h := by
      rcases not_and_or.mp hW with h1 | h1
      · have h2 := small_of_log S (not_le.mp h1)
        exact h2.trans (le_mul_of_one_le_right hB0.le S.h_ge)
      · have h2 := not_le.mp h1
        refine h2.le.trans (mul_le_mul_of_nonneg_right ?_ hhr.le)
        norm_num [hB₀]
    refine MeanClose.of_bdd (measurable_Cone A s A₀ h k q) fun y => ?_
    have h1 : |Cone A s A₀ h k q y.1 y.2 - pairTarget A P k q| ≤ crudeC K s A₀ * ((b : ℝ) / h) ^ 2 + C₆ :=
      (abs_sub _ _).trans (add_le_add (abs_Cone_le A hK1 hs0 hs1 hA S.h_pos' S.h_le' T.bdd k q y.1 y.2)
        (EchoFit.abs_pairTarget_le hK (by omega) A P hA.le T.bdd hkq))
    have h2 : (b : ℝ) / h ≤ B₀ := by rwa [div_le_iff₀ hhr]
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ S.ratio_pos.le h2 2) hC5
    have h4 := S.const_le hbB
    have h5 : 0 ≤ crudeC K s A₀ * B₀ ^ 2 + C₆ := by positivity
    calc _ ≤ crudeC K s A₀ * B₀ ^ 2 + C₆ := by linarith
      _ ≤ (crudeC K s A₀ * B₀ ^ 2 + C₆) * (K * B₀ * rate K b h ℓ) := le_mul_of_one_le_right h5 h4
      _ = C₂ * rate K b h ℓ := by rw [hC₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) hρ.le

end OneFit
