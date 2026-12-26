import OneFit.FAverage
import OneFit.CTables
import OneFit.CCentred
import OneFit.DNoise
import OneFit.DSignal
/-! # Every further fit improves the reading

The average of `m` readings of one pair of folds, each from one more fit with its own random numbers, is within
`C (n h^{-3/2} m^{-1/2} + ℓ √n / h + ℓ³ h / n)` in mean of the contribution of the pair. For learners whose pairs of folds contribute equally
this is the missing term of the variance, and the interval with variance `D̂ + (average of the readings)` is exact up to the square root
of this rate. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 cross unif pick emb pairForm pairTarget DeletionTablesUpTo EqualPairs MeanClose Reads cQ)
open OneFit.BlkA (Sizes centredMean controlSq crudeC crudeC_nonneg)

namespace OneFit

universe u

namespace BlkF

/-- The average of numbers close to `c` is close to `c`. -/
theorem abs_average_sub_le {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ} {c M : ℝ} (h : ∀ r, |a r - c| ≤ M) : |(∑ r, a r) / m - c| ≤ M := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : (∑ r, a r) / m - c = (∑ r, (a r - c)) / m := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  rw [e, abs_div, abs_of_pos hm', div_le_iff₀ hm']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ => h r).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Constant for groups that are large compared with the logarithm and small compared with the fold. -/
noncomputable def manyC (K : ℕ) (s A₀ Cω CB CT CN CS CC : ℝ) : ℝ :=
  let G₀ := ((K : ℝ) - 1) * ((1 + s) * A₀ / s)
  let g₀ := s / ((1 + s) * A₀)
  G₀ * (1 + 18 * CN + 2 * (CB * A₀ ^ 2))
    + G₀ * ((CC * (1 + 81 * g₀ ^ 2 * (K : ℝ) ^ 2 + 729 * g₀ ^ 4 * (K : ℝ) ^ 2 + CT) + 1) / 2)
    + ((K : ℝ) - 1) * CS * (9 + 27 * g₀) * K
    + 6 * ((K : ℝ) - 1) * K
    + ((K : ℝ) * ((K : ℝ) - 1) / 2 * ((cQ K A₀ Cω + 1) / 2) + 20 * ((K : ℝ) - 1) * K)
    + G₀ * ((meanC s A₀ Cω CT CN + 1) / 2)
    + (crudeC K s A₀ + (K : ℝ) * ((K : ℝ) - 1) / 2 * (K * A₀ ^ 2)) * CT

/-- **The average of `m` readings is close to its target in mean**, for groups in the main range of sizes. -/
theorem many_wide {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) {CB CT CN CS CC : ℝ}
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
      ≤ CC * (1 / b + slope s A₀ b h ^ 2 * (3 * ℓ) ^ 4 / b + slope s A₀ b h ^ 4 * (3 * ℓ) ^ 6 + (CVNet.sampleLaw K b P).real Ω₁ᶜ))
    {m : ℕ} (hm : 0 < m) :
    MeanClose (CVNet.sampleLaw K b P) (diceRounds (Fin m) b) (fun y => ConeAvg A s A₀ h (fun _ : Fin m => (k, q)) y.1 y.2)
      (pairTarget A P k q) (manyC K s A₀ Cω CB CT CN CS CC * rateRounds K b h m ℓ) := by
  have hb : 0 < b := W.pos
  have hbr := S.b_pos
  have hhr := S.h_pos
  have hh := S.h_pos'
  have hhb := S.h_le'
  have hK1 : 1 ≤ K := by omega
  have hK'' : (0 : ℝ) < (K : ℝ) - 1 := by linarith [S.Kr]
  have hK' := hK''.le
  have hCω := BlkA.Cω_nonneg T hK S.b2
  have hcQ := EchoFit.cQ_nonneg (K := K) (A₀ := A₀) hCω
  have hρ := rounds_pos (m := m) S
  obtain ⟨hMm, hMi⟩ := controlMean_sq_le T hs0 hs1 hA hK1 W hh hhb hkq hCN hCT hN mΩ hΩ hP hT
  set μ := CVNet.sampleLaw K b P with hμ
  set c := pairTarget A P k q with hc
  set G₀ : ℝ := ((K : ℝ) - 1) * ((1 + s) * A₀ / s) with hG₀
  set g₀ : ℝ := s / ((1 + s) * A₀) with hg₀
  have hG0' : 0 < G₀ := by positivity
  have hG0 := hG0'.le
  have hg0 : 0 ≤ g₀ := by positivity
  have eΓ : ((K : ℝ) - 1) / slope s A₀ b h = G₀ * ((b : ℝ) / h) := by
    rw [div_eq_mul_one_div, BlkA.inv_slope hs0 hA hb hh, hG₀]; ring
  have eγ : slope s A₀ b h = g₀ * ((h : ℝ) / b) := BlkA.slope_eq hs0 hA hb
  obtain ⟨g, bg, hg1, hg2, hg3⟩ := BlkA.pairForm_target T hK S.b2 hh hCω hkq
  set C₆ : ℝ := (K : ℝ) * ((K : ℝ) - 1) / 2 * (K * A₀ ^ 2) with hC₆
  have hC6 : 0 ≤ C₆ := by positivity
  have hC5 := crudeC_nonneg hK1 hs0 hs1 hA
  have eA : ∀ (x : CVNet.Pt K b → Z) (t : Fin m → Fin b → ℝ), ConeAvg A s A₀ h (fun _ : Fin m => (k, q)) x t
      = (∑ r : Fin m, Cone A s A₀ h k q x (t r)) / m := fun x t => by unfold ConeAvg; rw [Fintype.card_fin]
  have hM : ∀ y : (CVNet.Pt K b → Z) × (Fin m → Fin b → ℝ), |ConeAvg A s A₀ h (fun _ : Fin m => (k, q)) y.1 y.2 - c|
      ≤ crudeC K s A₀ * ((b : ℝ) / h) ^ 2 + C₆ := fun y => by
    rw [eA]
    exact abs_average_sub_le hm fun r => (abs_sub _ _).trans (add_le_add (BlkA.abs_Cone_le A hK1 hs0 hs1 hA hh hhb T.bdd k q y.1 (y.2 r))
      (EchoFit.abs_pairTarget_le hK hb A P hA.le T.bdd hkq))
  have hV0 : ∀ x, 0 ≤ controlSq A P s A₀ h k q x := fun x => by
    have hr : (h : ℝ) / b ≤ 1 := by rw [div_le_one hbr]; exact S.h_le
    have hπ := base_pos (b := b) (h := h) hs0 hb hh
    refine EchoFit.Ex_nonneg (fun i => ?_) (fun i => ?_) fun _ => sq_nonneg _
    · exact (mul_nonneg (by linarith) hπ.le).trans (incl_mem hs0 hA hb (T.bdd x k ∅ (x (k, i)))).1
    · exact (incl_mem hs0 hA hb (T.bdd x k ∅ (x (k, i)))).2.trans hr
  obtain ⟨u, hu0, p1⟩ := rounds_spread (m := m) S hm hG0' hCN (by positivity : 0 ≤ CB * A₀ ^ 2) hBi
  set Γ : ℝ := G₀ * ((b : ℝ) / h) with hΓ
  have hΓ0 : 0 ≤ Γ := mul_nonneg hG0 S.ratio_pos.le
  set ν : ℝ := CN * (3 * ℓ) ^ 2 * h / (b : ℝ) ^ 2 with hν
  set B₃ : ℝ := ((K : ℝ) - 1) / b * (CS * ((3 * ℓ) ^ 2 * h + b * (g₀ * ((h : ℝ) / b)) * (3 * ℓ) ^ 3)) with hB₃
  set B₄ : ℝ := 6 * ((K : ℝ) - 1) * ℓ ^ 2 / b with hB₄
  have hℓ := S.ℓ_pos
  have hν0 : 0 ≤ ν := by positivity
  have hB30 : 0 ≤ B₃ := by positivity
  have hB40 : 0 ≤ B₄ := by positivity
  set G₁ : (CVNet.Pt K b → Z) → ℝ := fun x => (u + 2 * Γ ^ 2 * (ν + controlSq A P s A₀ h k q x) / m / u) / 2 with hG₁
  set G₂ : (CVNet.Pt K b → Z) → ℝ := fun x => Γ * |centredMean A P s A₀ h k q x| with hG₂
  set G₃ : (CVNet.Pt K b → Z) → ℝ := fun x => Γ * |controlMean A P s A₀ h k q x| with hG₃
  have b1 : CVNet.BM G₁ := ((CVNet.BM.const u).add
    (((((CVNet.BM.const ν).add hBm).const_mul (2 * Γ ^ 2)).div_const m).div_const u)).div_const 2
  have b2 : CVNet.BM G₂ := hCm.abs.const_mul Γ
  have b3 : CVNet.BM G₃ := hMm.abs.const_mul Γ
  have bG : CVNet.BM fun x => G₁ x + (G₂ x + (g x + (G₃ x + (B₃ + B₄)))) :=
    b1.add (b2.add (bg.add (b3.add (CVNet.BM.const (B₃ + B₄)))))
  refine BlkA.meanClose_of_event (measurable_ConeAvg A s A₀ h _) hM mΩ bG (fun x => ?_) (fun x hx => ?_) ?_
  · have h1 := hg1 x
    have h2 := hV0 x
    have h3 : 0 ≤ G₁ x := by rw [hG₁]; positivity
    have h4 : 0 ≤ G₂ x := mul_nonneg hΓ0 (abs_nonneg _)
    have h5 : 0 ≤ G₃ x := mul_nonneg hΓ0 (abs_nonneg _)
    linarith
  · have h1 := rounds_inner_le (P := P) hm hs0 hs1 hA hh hhb hK1 hℓ.le T.bdd hN hS W (T.tame hb (hΩ hx) hkq)
      (T.tame hb (hΩ hx) hkq.symm) (hT x hx) c hu0
    rw [eΓ, eγ] at h1
    have h2 := hg2 x (hΩ hx)
    simp only [eA]
    refine h1.trans ?_
    show _ ≤ (u + 2 * Γ ^ 2 * (ν + controlSq A P s A₀ h k q x) / m / u) / 2 + (Γ * |centredMean A P s A₀ h k q x|
      + (g x + (Γ * |controlMean A P s A₀ h k q x| + (B₃ + B₄))))
    linarith
  · have jc : ∀ r : ℝ, ∫ _x, r ∂μ = r := fun r => by simp
    have j1 : ∫ x, G₁ x ∂μ = (u + 2 * Γ ^ 2 * (ν + ∫ x, controlSq A P s A₀ h k q x ∂μ) / m / u) / 2 := by
      rw [hG₁, integral_div, integral_add (CVNet.BM.const u).integrable
        ((((((CVNet.BM.const ν).add hBm).const_mul (2 * Γ ^ 2)).div_const m).div_const u)).integrable, integral_div, integral_div,
        integral_const_mul, integral_add (CVNet.BM.const ν).integrable hBm.integrable, jc, jc]
    have j2 : ∫ x, G₂ x ∂μ = Γ * ∫ x, |centredMean A P s A₀ h k q x| ∂μ := integral_const_mul _ _
    have j3 : ∫ x, G₃ x ∂μ = Γ * ∫ x, |controlMean A P s A₀ h k q x| ∂μ := integral_const_mul _ _
    have b5 : CVNet.BM fun x => G₃ x + (B₃ + B₄) := b3.add (CVNet.BM.const (B₃ + B₄))
    have b6 : CVNet.BM fun x => g x + (G₃ x + (B₃ + B₄)) := bg.add b5
    have b7 : CVNet.BM fun x => G₂ x + (g x + (G₃ x + (B₃ + B₄))) := b2.add b6
    rw [integral_add b1.integrable b7.integrable, integral_add b2.integrable b6.integrable, integral_add bg.integrable b5.integrable,
      integral_add b3.integrable (CVNet.BM.const (B₃ + B₄)).integrable, j1, j2, j3, jc]
    set ρ := rateRounds K b h m ℓ with hρd
    set c₂ : ℝ := CC * (1 + 81 * g₀ ^ 2 * (K : ℝ) ^ 2 + 729 * g₀ ^ 4 * (K : ℝ) ^ 2 + CT) with hc₂
    set c₃ : ℝ := meanC s A₀ Cω CT CN with hc₃
    have ha : 0 < ρ * ((h : ℝ) / b) := mul_pos hρ (div_pos hhr hbr)
    have hxy : (b : ℝ) / h * ((h : ℝ) / b) = 1 := by field_simp
    have p2 : Γ * (∫ x, |centredMean A P s A₀ h k q x| ∂μ) ≤ G₀ * ((c₂ + 1) / 2) * ρ := by
      rw [eγ] at hCi
      have h1 := EchoFit.integral_abs_le_rate hCm ha (hCi.trans (rounds_centred S hCC hP hCT))
      refine (mul_le_mul_of_nonneg_left h1 hΓ0).trans (le_of_eq ?_)
      calc _ = G₀ * ((c₂ + 1) / 2) * ρ * ((b : ℝ) / h * ((h : ℝ) / b)) := by rw [hΓ]; ring
        _ = _ := by rw [hxy, mul_one]
    have hc30 : 0 ≤ c₃ := by
      have : 0 < 1 - s := by linarith
      rw [hc₃]; unfold meanC; positivity
    have p6 : Γ * (∫ x, |controlMean A P s A₀ h k q x| ∂μ) ≤ G₀ * ((c₃ + 1) / 2) * ρ := by
      have h2 : c₃ * ℓ ^ 2 / b ≤ c₃ * (ρ * ((h : ℝ) / b)) ^ 2 := by
        have h3 := pow_le_pow_left₀ (by positivity) (k1 (m := m) S) 2
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hc30
        calc ℓ ^ 2 / (b : ℝ) = (ℓ * √(b : ℝ) / h) ^ 2 * ((h : ℝ) / b) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt hbr.le]; field_simp
          _ ≤ ρ ^ 2 * ((h : ℝ) / b) ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
          _ = _ := by ring
      have h1 := EchoFit.integral_abs_le_rate hMm ha (hMi.trans h2)
      refine (mul_le_mul_of_nonneg_left h1 hΓ0).trans (le_of_eq ?_)
      calc _ = G₀ * ((c₃ + 1) / 2) * ρ * ((b : ℝ) / h * ((h : ℝ) / b)) := by rw [hΓ]; ring
        _ = _ := by rw [hxy, mul_one]
    have p3 : B₃ ≤ ((K : ℝ) - 1) * CS * (9 + 27 * g₀) * K * ρ := rounds_signal S hCS hg0
    have p4 : B₄ ≤ 6 * ((K : ℝ) - 1) * K * ρ := by
      have h1 := mul_le_mul_of_nonneg_left (k3'' (m := m) S) (by positivity : 0 ≤ 6 * ((K : ℝ) - 1))
      calc B₄ = 6 * ((K : ℝ) - 1) * (ℓ ^ 2 / b) := by rw [hB₄]; ring
        _ ≤ _ := h1
        _ = _ := by ring
    have p5 : ∫ x, g x ∂μ ≤ ((K : ℝ) * ((K : ℝ) - 1) / 2 * ((cQ K A₀ Cω + 1) / 2) + 20 * ((K : ℝ) - 1) * K) * ρ := by
      refine hg3.trans ?_
      have h1 := mul_le_mul_of_nonneg_left (k5 (m := m) S) (by positivity : 0 ≤ (K : ℝ) * ((K : ℝ) - 1) / 2 * ((cQ K A₀ Cω + 1) / 2))
      have h2 := mul_le_mul_of_nonneg_left (k3'' (m := m) S) (by positivity : 0 ≤ 20 * ((K : ℝ) - 1))
      calc _ = (K : ℝ) * ((K : ℝ) - 1) / 2 * ((cQ K A₀ Cω + 1) / 2) * (ℓ ^ 2 / √((K : ℝ) * b))
            + 20 * ((K : ℝ) - 1) * (ℓ ^ 2 / b) := by ring
        _ ≤ _ := add_le_add h1 h2
        _ = _ := by ring
    have p7 : (crudeC K s A₀ * ((b : ℝ) / h) ^ 2 + C₆) * μ.real Ω₁ᶜ ≤ (crudeC K s A₀ + C₆) * CT * ρ := rounds_bad S hC5 hC6 hCT hP
    calc _ ≤ G₀ * (1 + 18 * CN + 2 * (CB * A₀ ^ 2)) * ρ + (G₀ * ((c₂ + 1) / 2) * ρ
          + (((K : ℝ) * ((K : ℝ) - 1) / 2 * ((cQ K A₀ Cω + 1) / 2) + 20 * ((K : ℝ) - 1) * K) * ρ + (G₀ * ((c₃ + 1) / 2) * ρ
            + (((K : ℝ) - 1) * CS * (9 + 27 * g₀) * K * ρ + 6 * ((K : ℝ) - 1) * K * ρ)))) + (crudeC K s A₀ + C₆) * CT * ρ :=
          add_le_add (add_le_add p1 (add_le_add p2 (add_le_add p5 (add_le_add p6 (add_le_add p3 p4))))) p7
      _ = _ := by unfold manyC; ring

end BlkF
end OneFit
