import EchoFit.Facts
/-! # The random numbers of the algorithm: integrals are finite sums, and `Ĉ` is measurable -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit
universe u
variable [Tuning]

omit [Tuning] in
theorem integral_coin (f : Bool → ℝ) : ∫ e, f e ∂coin = (f true + f false) / 2 := by
  have hi : ∀ e : Bool, Integrable f ((2 : ENNReal)⁻¹ • Measure.dirac e) := fun e =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  unfold coin
  rw [integral_add_measure (hi true) (hi false), integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

omit [Tuning] in
theorem sgn_cases (e : Bool) : sgn e = 1 ∨ sgn e = -1 := by cases e <;> simp [sgn]

omit [Tuning] in
theorem measurable_sgn : Measurable sgn := measurable_from_top

section
variable {b : ℕ}

omit [Tuning] in
/-- Finitely many values are bounded by the sum of all of them. -/
theorem abs_le_sum_pairs (F : ℝ → Finset (Fin b) → Finset (Fin b) → ℝ) {ω : ℝ} (hω : ω = 1 ∨ ω = -1)
    (G H : Finset (Fin b)) :
    |F ω G H| ≤ ∑ G : Finset (Fin b), ∑ H : Finset (Fin b), (|F 1 G H| + |F (-1) G H|) := by
  have a1 : |F ω G H| ≤ |F 1 G H| + |F (-1) G H| := by
    rcases hω with h | h <;> subst h
    · linarith [abs_nonneg (F (-1) G H)]
    · linarith [abs_nonneg (F 1 G H)]
  refine a1.trans ((Finset.single_le_sum (f := fun H => |F 1 G H| + |F (-1) G H|) (fun H _ => by positivity)
    (Finset.mem_univ H)).trans ?_)
  exact Finset.single_le_sum (f := fun G => ∑ H : Finset (Fin b), (|F 1 G H| + |F (-1) G H|))
    (fun G _ => Finset.sum_nonneg fun H _ => by positivity) (Finset.mem_univ G)

omit [Tuning] in
/-- A function of the sign and of the two groups is bounded and measurable in the random numbers. -/
theorem bm_dice (p₀ : Fin b → ℝ) (p₁ : ℝ → Finset (Fin b) → Fin b → ℝ) (F : ℝ → Finset (Fin b) → Finset (Fin b) → ℝ) :
    CVNet.BM fun s : Dice b => F (sgn s.2.1) (pick p₀ s.1) (pick (p₁ (sgn s.2.1) (pick p₀ s.1)) s.2.2) := by
  classical
  have m1 : ∀ G : Finset (Fin b), Measurable fun s : Dice b => F (sgn s.2.1) G (pick (p₁ (sgn s.2.1) G) s.2.2) := by
    intro G
    refine measurable_pick (p := fun s : Dice b => p₁ (sgn s.2.1) G) (u := fun s : Dice b => s.2.2) (fun j => ?_)
      (fun j => (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
      (F := fun s H => F (sgn s.2.1) G H) fun H => ?_
    · exact (measurable_from_top (f := fun e : Bool => p₁ (sgn e) G j)).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_from_top (f := fun e : Bool => F (sgn e) G H)).comp (measurable_fst.comp measurable_snd)
  have m2 : Measurable fun s : Dice b => F (sgn s.2.1) (pick p₀ s.1) (pick (p₁ (sgn s.2.1) (pick p₀ s.1)) s.2.2) :=
    measurable_pick (p := fun _ : Dice b => p₀) (u := fun s : Dice b => s.1) (fun _ => measurable_const)
      (fun j => (measurable_pi_apply j).comp measurable_fst)
      (F := fun s G => F (sgn s.2.1) G (pick (p₁ (sgn s.2.1) G) s.2.2)) m1
  exact ⟨m2, _, fun s => abs_le_sum_pairs F (sgn_cases _) _ _⟩

omit [Tuning] in
/-- **Averages over the random numbers are finite sums over the two groups and the sign.** The probabilities of the
second group may depend on the first group and on the sign. -/
theorem integral_dice {p₀ : Fin b → ℝ} (h0 : ∀ j, 0 ≤ p₀ j) (h1 : ∀ j, p₀ j ≤ 1) {p₁ : ℝ → Finset (Fin b) → Fin b → ℝ}
    (hp : ∀ ω, (ω = 1 ∨ ω = -1) → ∀ G j, 0 ≤ p₁ ω G j ∧ p₁ ω G j ≤ 1) (F : ℝ → Finset (Fin b) → Finset (Fin b) → ℝ) :
    ∫ s : Dice b, F (sgn s.2.1) (pick p₀ s.1) (pick (p₁ (sgn s.2.1) (pick p₀ s.1)) s.2.2) ∂diceLaw b
      = Ex p₀ fun G => (Ex (p₁ 1 G) (F 1 G) + Ex (p₁ (-1) G) (F (-1) G)) / 2 := by
  classical
  have bm2 := bm_dice p₀ p₁ F
  unfold diceLaw
  rw [integral_prod _ bm2.integrable]
  have inner : ∀ G : Finset (Fin b), ∫ t : Bool × (Fin b → ℝ), F (sgn t.1) G (pick (p₁ (sgn t.1) G) t.2)
      ∂(coin.prod (Measure.pi fun _ : Fin b => unif)) = (Ex (p₁ 1 G) (F 1 G) + Ex (p₁ (-1) G) (F (-1) G)) / 2 := by
    intro G
    have m3 : Measurable fun t : Bool × (Fin b → ℝ) => F (sgn t.1) G (pick (p₁ (sgn t.1) G) t.2) := by
      refine measurable_pick (p := fun t : Bool × (Fin b → ℝ) => p₁ (sgn t.1) G) (u := fun t => t.2) (fun j => ?_)
        (fun j => (measurable_pi_apply j).comp measurable_snd) (F := fun t H => F (sgn t.1) G H) fun H => ?_
      · exact (measurable_from_top (f := fun e : Bool => p₁ (sgn e) G j)).comp measurable_fst
      · exact (measurable_from_top (f := fun e : Bool => F (sgn e) G H)).comp measurable_fst
    have bm3 : CVNet.BM fun t : Bool × (Fin b → ℝ) => F (sgn t.1) G (pick (p₁ (sgn t.1) G) t.2) :=
      ⟨m3, _, fun t => abs_le_sum_pairs F (sgn_cases _) _ _⟩
    rw [integral_prod _ bm3.integrable]
    have h3 : ∀ e : Bool, ∫ v : Fin b → ℝ, F (sgn e) G (pick (p₁ (sgn e) G) v) ∂(Measure.pi fun _ : Fin b => unif)
        = Ex (p₁ (sgn e) G) (F (sgn e) G) := fun e =>
      integral_pick (fun j => (hp _ (sgn_cases e) G j).1) (fun j => (hp _ (sgn_cases e) G j).2) (F (sgn e) G)
    simp only [h3]
    rw [integral_coin]
    simp [sgn]
  simp only [inner]
  exact integral_pick h0 h1 fun G => (Ex (p₁ 1 G) (F 1 G) + Ex (p₁ (-1) G) (F (-1) G)) / 2

end

section Meas
variable {Y : Type*} [MeasurableSpace Y] {b : ℕ}

omit [Tuning] in
theorem measurable_wgt {τ ω : Y → ℝ} {u : Y → Fin b → ℝ} (hτ : Measurable τ) (hω : Measurable ω)
    (hu : ∀ r, Measurable fun y => u y r) (r : Fin b) : Measurable fun y => wgt (τ y) (ω y) (u y) r := by
  unfold wgt psi
  exact (((((hu r).pow_const 2).add (hτ.pow_const 2)).sqrt).add (hω.mul (hu r))).div_const 2

theorem measurable_cap (h : ℕ) {w : Y → Fin b → ℝ} (hw : ∀ r, Measurable fun y => w y r) :
    Measurable fun y => cap h (w y) := by
  unfold cap
  exact (measurable_const.div (Finset.measurable_sum _ fun r _ => hw r)).min
    (measurable_const.div (Measurable.iSup fun r => hw r))

theorem measurable_prob (h : ℕ) {w : Y → Fin b → ℝ} (hw : ∀ r, Measurable fun y => w y r) (r : Fin b) :
    Measurable fun y => prob h (w y) r := by
  unfold prob
  exact (measurable_cap h hw).mul (hw r)

omit [Tuning] in
theorem measurable_resp {φ : Y → Finset (Fin b) → Fin b → ℝ} (hφ : ∀ G r, Measurable fun y => φ y G r)
    (G : Finset (Fin b)) (r : Fin b) : Measurable fun y => resp (φ y) G r := by
  unfold resp
  exact ((hφ ∅ r).sub (hφ G r)).sub ((Finset.measurable_sum _ fun s _ => (hφ ∅ s).sub (hφ G s)).div_const _)

theorem measurable_reading (K h : ℕ) {φ χ : Y → Finset (Fin b) → Fin b → ℝ} {τ ω : Y → ℝ}
    (hφ : ∀ G r, Measurable fun y => φ y G r) (hχ : ∀ G r, Measurable fun y => χ y G r) (hτ : Measurable τ)
    (hω : Measurable ω) (G H : Finset (Fin b)) : Measurable fun y => reading K h (φ y) (χ y) (τ y) (ω y) G H := by
  unfold reading
  by_cases hG : G = ∅ ∨ G = univ
  · simp only [hG, ite_true]; exact measurable_const
  · simp only [hG, ite_false]
    have m1 := measurable_cap h (measurable_wgt hτ hω (measurable_resp hφ G))
    have m2 : ∀ S : Finset (Fin b), Measurable fun y => ∑ j ∈ S, (χ y ∅ j - χ y H j) := fun S =>
      Finset.measurable_sum _ fun j _ => (hχ ∅ j).sub (hχ H j)
    exact ((hω.mul (measurable_const.div m1)).mul measurable_const).mul
      (((m2 G).div_const _).sub ((m2 Gᶜ).div_const _))

end Meas

section Learner
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVNet.CVArray Z K b)

omit [Tuning] in
theorem measurable_cross (k q : Fin K) (B : Finset (Fin b)) (r : Fin b) :
    Measurable fun y : (CVNet.Pt K b → Z) × Dice b => cross A y.1 k q B r :=
  (A.measurable_loss (k, r) _).comp measurable_fst

omit [Tuning] in
theorem measurable_Dhat : Measurable A.Dhat := by
  unfold CVNet.CVArray.Dhat
  refine (Finset.measurable_sum _ fun k _ => ?_).div_const _
  refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
  exact ((A.measurable_loss (k, i) ∅).sub
    ((Finset.measurable_sum _ fun u _ => A.measurable_loss (k, u) ∅).div_const _)).pow_const 2

/-- `Ĉ` is a measurable function of the data and of the random numbers. -/
theorem measurable_Chat (h : ℕ) (k q : Fin K) :
    Measurable fun y : (CVNet.Pt K b → Z) × Dice b => Chat A h k q y.1 y.2 := by
  have hτ : Measurable fun y : (CVNet.Pt K b → Z) × Dice b => tau A h y.1 := by
    unfold tau
    exact measurable_const.mul (measurable_const.mul ((measurable_Dhat A).comp measurable_fst)).sqrt
  have hω : Measurable fun y : (CVNet.Pt K b → Z) × Dice b => sgn y.2.2.1 :=
    measurable_sgn.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hφ := measurable_cross A k q
  have hχ := measurable_cross A q k
  unfold Chat
  refine measurable_pick (p := fun _ : (CVNet.Pt K b → Z) × Dice b => fun _ : Fin b => (h : ℝ) / b)
    (u := fun y => y.2.1) (fun _ => measurable_const)
    (fun j => (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
    (F := fun y G => reading K h (cross A y.1 k q) (cross A y.1 q k) (tau A h y.1) (sgn y.2.2.1) G
      (pick (prob h (wgt (tau A h y.1) (sgn y.2.2.1) (resp (cross A y.1 k q) G))) y.2.2.2)) fun G => ?_
  exact measurable_pick
    (p := fun y : (CVNet.Pt K b → Z) × Dice b =>
      prob h (wgt (tau A h y.1) (sgn y.2.2.1) (resp (cross A y.1 k q) G)))
    (u := fun y => y.2.2.2) (measurable_prob h (measurable_wgt hτ hω (measurable_resp hφ G)))
    (fun j => (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    (F := fun y H => reading K h (cross A y.1 k q) (cross A y.1 q k) (tau A h y.1) (sgn y.2.2.1) G H)
    fun H => measurable_reading K h hφ hχ hτ hω G H

end Learner

end EchoFit
