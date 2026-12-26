import CVNet.AnyLearner.FoldAverage
import CVNet.NormalApprox.Conditional
/-! # Consequences of the interface at a new point

The first-order table bounds a sum over the points of a fold on the good event. By
`new_point_le` it also bounds the second moment, at a new point, of every linear combination of
deletion differences, with coefficients that do not depend on the new point. The exceptional term is
the conditional probability of the bad event given the points outside the fold. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b)

/-- Deletion difference of the loss of the fold-`k` model at the point `ζ`. -/
def dphi (x : Pt K b → Z) (k : Fin K) (j : Pt K b) (B : Finset (Pt K b)) (ζ : Z) : ℝ :=
  A.φ x k B ζ - A.φ x k (insert j B) ζ

theorem phi_refill (x y : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) :
    A.φ (refill k x y) k B = A.φ x k B :=
  A.reads k B B _ _ (fun _ _ => Iff.rfl) fun _ hp _ => refill_other x y hp

theorem dphi_refill (x y : Pt K b → Z) (k : Fin K) (j : Pt K b) (B : Finset (Pt K b)) :
    A.dphi (refill k x y) k j B = A.dphi x k j B := by
  funext ζ; simp only [dphi, A.phi_refill]

theorem dphi_self (x : Pt K b → Z) (p j : Pt K b) (B : Finset (Pt K b)) :
    A.dphi x p.1 j B (x p) = A.loss x p B - A.loss x p (insert j B) := rfl

end CVArray

/-- Indicator of the bad event, plus its conditional probabilities given the points outside each
fold. -/
noncomputable def slack {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (P : Measure Z) (E : Set (Pt K b → Z))
    (x : Pt K b → Z) : ℝ := Eᶜ.indicator (fun _ => (1 : ℝ)) x + ∑ k, foldProb P Eᶜ k x

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (P : Measure Z) [IsProbabilityMeasure P]
  {E : Set (Pt K b → Z)} (hE : MeasurableSet E)
include hE

theorem bm_slack : BM (slack P E) :=
  (bm_indicator_one hE.compl).add (BM.sum _ fun k _ => bm_foldProb P hE.compl k)

omit hE in
theorem slack_nonneg (x : Pt K b → Z) : 0 ≤ slack P E x :=
  add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (Finset.sum_nonneg fun k _ => foldProb_nonneg P _ k x)

omit hE in
theorem foldProb_le_slack (k : Fin K) (x : Pt K b → Z) : foldProb P Eᶜ k x ≤ slack P E x := by
  have h1 := Finset.single_le_sum (f := fun k => foldProb P Eᶜ k x)
    (fun k _ => foldProb_nonneg P _ k x) (mem_univ k)
  have h2 : 0 ≤ Eᶜ.indicator (fun _ => (1 : ℝ)) x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  unfold slack; linarith

omit hE in
theorem one_le_slack {x : Pt K b → Z} (hx : x ∉ E) : 1 ≤ slack P E x := by
  have h1 : 0 ≤ ∑ k, foldProb P Eᶜ k x := Finset.sum_nonneg fun k _ => foldProb_nonneg P _ k x
  have h2 : Eᶜ.indicator (fun _ => (1 : ℝ)) x = 1 := Set.indicator_of_mem hx _
  unfold slack; linarith

theorem slack_le (x : Pt K b → Z) : slack P E x ≤ 1 + K := by
  have h1 : ∑ k, foldProb P Eᶜ k x ≤ ∑ _k : Fin K, (1 : ℝ) :=
    Finset.sum_le_sum fun k _ => foldProb_le_one P hE.compl k x
  have h2 : Eᶜ.indicator (fun _ => (1 : ℝ)) x ≤ 1 :=
    Set.indicator_le_self' (fun _ _ => zero_le_one) x
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  unfold slack; linarith

theorem integral_slack : ∫ x, slack P E x ∂sampleLaw K b P = (1 + K) * (sampleLaw K b P).real Eᶜ := by
  unfold slack
  rw [integral_add (bm_indicator_one hE.compl).integrable
    (BM.sum _ fun k _ => bm_foldProb P hE.compl k).integrable,
    integral_finsetSum _ fun k _ => (bm_foldProb P hE.compl k).integrable]
  simp only [integral_foldProb P hE.compl]
  rw [integral_indicator_const _ hE.compl]
  simp; ring

end

namespace CVArray.DeletionTables
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVArray Z K b} {P : Measure Z}
  [IsProbabilityMeasure P] {A₀ c₀ Cω ℓ : ℝ} (T : A.DeletionTables P A₀ c₀ Cω ℓ)
include T

omit [IsProbabilityMeasure P] in
theorem bm_dphi (k : Fin K) (j : Pt K b) (B : Finset (Pt K b)) :
    BM fun q : (Pt K b → Z) × Z => A.dphi q.1 k j B q.2 := by
  have h : ∀ B, BM fun q : (Pt K b → Z) × Z => A.φ q.1 k B q.2 := fun B =>
    ⟨A.meas k B, A₀, fun q => T.bdd _ _ _ _⟩
  exact (h B).sub (h (insert j B))

omit [IsProbabilityMeasure P] in
theorem abs_dphi_le (x : Pt K b → Z) (k : Fin K) (j : Pt K b) (B : Finset (Pt K b)) (ζ : Z) :
    |A.dphi x k j B ζ| ≤ 2 * A₀ :=
  (abs_sub _ _).trans (by linarith [T.bdd x k B ζ, T.bdd x k (insert j B) ζ])

omit [IsProbabilityMeasure P] in
theorem dphi_sq_le (x : Pt K b → Z) (k : Fin K) (j : Pt K b) (B : Finset (Pt K b)) (ζ : Z) :
    A.dphi x k j B ζ ^ 2 ≤ 4 * A₀ ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (T.abs_dphi_le x k j B ζ) 2
  rw [sq_abs] at h; linarith [h, (by ring : (2 * A₀) ^ 2 = 4 * A₀ ^ 2)]

/-- **First-order table at a new point.** For every coefficient vector `c`,
`b E_ζ (∑_r c_r δ_r φ(ζ))² ≤ (ℓ² + 4 A₀² n² · slack) |c|²`. -/
theorem comb_new_point (hK : 2 ≤ K) (hb : 2 ≤ b) (x : Pt K b → Z) (k : Fin K) (c : Pt K b → ℝ) :
    b * ∫ ζ, (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r * A.dphi x k r ∅ ζ) ^ 2 ∂P
      ≤ (ℓ ^ 2 + 4 * A₀ ^ 2 * ((K : ℝ) * b) ^ 2 * slack P T.good x)
        * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2 := by
  have hn := four_le_size hK hb
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  set n : ℝ := (K : ℝ) * b with hnd
  set S : ℝ := ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hcrude : ∀ (x : Pt K b → Z) (ζ : Z),
      (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r * A.dphi x k r ∅ ζ) ^ 2 ≤ S * (n * (4 * A₀ ^ 2)) := by
    intro x ζ
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hS0)
    exact (Finset.sum_le_sum fun r _ => T.dphi_sq_le x k r ∅ ζ).trans
      (NormalApprox.sum_filter_const_le _ (by positivity))
  have h := new_point_le P k (G := fun x ζ =>
      (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r * A.dphi x k r ∅ ζ) ^ 2)
    ((BM.sum _ fun r _ => (T.bm_dphi k r ∅).const_mul (c r)).pow 2)
    (fun x y => by funext ζ; simp only [A.dphi_refill]) T.measurable_good
    (T := ℓ ^ 2 * S) (T' := b * (S * (n * (4 * A₀ ^ 2)))) (by positivity)
    (fun x hx => T.first x hx k c)
    (fun x => by
      have h1 : ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r * A.dphi x k r ∅ (x (k, i))) ^ 2
          ≤ ∑ _i : Fin b, S * (n * (4 * A₀ ^ 2)) := Finset.sum_le_sum fun i _ => hcrude x _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 : 0 ≤ ℓ ^ 2 * S := by positivity
      linarith) x
  refine h.trans ?_
  have h3 := foldProb_le_slack P (E := T.good) k x
  have h4 : (b : ℝ) ≤ n := by rw [hnd]; nlinarith
  have h5 := slack_nonneg P (E := T.good) x
  have h6 : b * (S * (n * (4 * A₀ ^ 2))) * foldProb P T.goodᶜ k x
      ≤ n * (S * (n * (4 * A₀ ^ 2))) * slack P T.good x :=
    mul_le_mul (mul_le_mul_of_nonneg_right h4 (by positivity)) h3 (foldProb_nonneg P _ k x) (by positivity)
  calc _ ≤ ℓ ^ 2 * S + n * (S * (n * (4 * A₀ ^ 2))) * slack P T.good x := by linarith
    _ = _ := by ring

/-- One cell at a new point, possibly after another deletion. -/
theorem cell_new_point (hK : 2 ≤ K) (hb : 2 ≤ b) (x : Pt K b → Z) (k : Fin K) (j : Pt K b)
    (B : Finset (Pt K b)) (hj : j.1 ≠ k) (hB : B.card ≤ 1) :
    ∫ ζ, A.dphi x k j B ζ ^ 2 ∂P ≤ ℓ ^ 2 / ((K : ℝ) * b) + 4 * A₀ ^ 2 * slack P T.good x := by
  have hn := four_le_size hK hb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  have h := new_point_le P k (G := fun x ζ => A.dphi x k j B ζ ^ 2) ((T.bm_dphi k j B).pow 2)
    (fun x y => by funext ζ; simp only [A.dphi_refill]) T.measurable_good
    (T := b * (ℓ ^ 2 / n)) (T' := b * (4 * A₀ ^ 2)) (by positivity)
    (fun x hx => by
      have h1 : ∀ i ∈ (univ : Finset (Fin b)), A.dphi x k j B (x (k, i)) ^ 2 ≤ ℓ ^ 2 / n := fun i _ => by
        have h2 := T.entry x hx (k, i) j B (Ne.symm hj) hB
        have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rw [sq_abs, div_pow, Real.sq_sqrt hn0.le] at h3
        exact h3
      refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
      simp)
    (fun x => by
      have h1 : ∑ i : Fin b, A.dphi x k j B (x (k, i)) ^ 2 ≤ ∑ _i : Fin b, 4 * A₀ ^ 2 :=
        Finset.sum_le_sum fun i _ => T.dphi_sq_le x k j B _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 : 0 ≤ b * (ℓ ^ 2 / n) := by positivity
      linarith) x
  have h3 := foldProb_le_slack P (E := T.good) k x
  have h4 : b * ∫ ζ, A.dphi x k j B ζ ^ 2 ∂P ≤ b * (ℓ ^ 2 / n + 4 * A₀ ^ 2 * slack P T.good x) := by
    refine h.trans ?_
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ b * (4 * A₀ ^ 2))
    calc _ ≤ b * (ℓ ^ 2 / n) + b * (4 * A₀ ^ 2) * slack P T.good x := by linarith
      _ = _ := by ring
  exact le_of_mul_le_mul_left h4 hb0

omit [IsProbabilityMeasure P] T in
theorem risk_sub (hbd : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀) [IsProbabilityMeasure P] (x : Pt K b → Z) (k : Fin K)
    (j : Pt K b) (B : Finset (Pt K b)) :
    A.risk P x k B - A.risk P x k (insert j B) = ∫ ζ, A.dphi x k j B ζ ∂P := by
  unfold CVArray.risk CVArray.dphi
  rw [integral_sub (A.bm_phi hbd x k B).integrable (A.bm_phi hbd x k _).integrable]

theorem dJ_eq (x : Pt K b → Z) (p j : Pt K b) (B : Finset (Pt K b)) :
    A.dJ P x p j B = A.dphi x p.1 j B (x p) - ∫ ζ, A.dphi x p.1 j B ζ ∂P := by
  rw [← risk_sub T.bdd]
  unfold CVArray.dJ CVArray.J CVArray.dphi CVArray.loss
  ring

/-- **Pointwise bound for the centred deletion differences**, valid for every sample. -/
theorem dJ_sq_pointwise (hK : 2 ≤ K) (hb : 2 ≤ b) (x : Pt K b → Z) (p j : Pt K b) (B : Finset (Pt K b))
    (hpj : p.1 ≠ j.1) (hB : B.card ≤ 1) :
    A.dJ P x p j B ^ 2 ≤ 4 * ℓ ^ 2 / ((K : ℝ) * b) + 16 * A₀ ^ 2 * slack P T.good x := by
  have hn := four_le_size hK hb
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  have h5 := slack_nonneg P (E := T.good) x
  have h1 : (∫ ζ, A.dphi x p.1 j B ζ ∂P) ^ 2 ≤ ℓ ^ 2 / n + 4 * A₀ ^ 2 * slack P T.good x := by
    refine le_trans ?_ (T.cell_new_point hK hb x p.1 j B (Ne.symm hpj) hB)
    have b1 : BM fun ζ => A.dphi x p.1 j B ζ := (T.bm_dphi p.1 j B).comp (measurable_const.prodMk measurable_id)
    have h2 := integral_sq_sub_mean_le P b1 0
    have h3 : 0 ≤ ∫ y, (A.dphi x p.1 j B y - ∫ u, A.dphi x p.1 j B u ∂P) ^ 2 ∂P :=
      integral_nonneg fun _ => sq_nonneg _
    set m := ∫ u, A.dphi x p.1 j B u ∂P with hm
    have h4 : ∫ y, (A.dphi x p.1 j B y - m) ^ 2 ∂P = ∫ y, A.dphi x p.1 j B y ^ 2 ∂P - m ^ 2 := by
      have e : ∀ y, (A.dphi x p.1 j B y - m) ^ 2 = A.dphi x p.1 j B y ^ 2 - (2 * m * A.dphi x p.1 j B y - m ^ 2) :=
        fun y => by ring
      simp only [e]
      rw [integral_sub (b1.pow 2).integrable ((b1.const_mul (2 * m)).sub (BM.const _)).integrable,
        integral_sub (b1.const_mul (2 * m)).integrable (BM.const _).integrable, integral_const_mul]
      simp [← hm]; ring
    linarith
  have h2 : A.dphi x p.1 j B (x p) ^ 2 ≤ ℓ ^ 2 / n + 4 * A₀ ^ 2 * slack P T.good x := by
    by_cases hx : x ∈ T.good
    · have h3 := pow_le_pow_left₀ (abs_nonneg _) (T.entry x hx p j B hpj hB) 2
      rw [sq_abs, div_pow, Real.sq_sqrt hn0.le] at h3
      have h4 : A.dphi x p.1 j B (x p) ^ 2 ≤ ℓ ^ 2 / n := h3
      have : 0 ≤ 4 * A₀ ^ 2 * slack P T.good x := by positivity
      linarith
    · have h3 := T.dphi_sq_le x p.1 j B (x p)
      have h4 := one_le_slack P hx
      have h6 : 4 * A₀ ^ 2 * 1 ≤ 4 * A₀ ^ 2 * slack P T.good x := mul_le_mul_of_nonneg_left h4 (by positivity)
      have : 0 ≤ ℓ ^ 2 / n := by positivity
      linarith
  rw [T.dJ_eq]
  set u := A.dphi x p.1 j B (x p)
  set v := ∫ ζ, A.dphi x p.1 j B ζ ∂P
  have h7 : 4 * ℓ ^ 2 / n = 4 * (ℓ ^ 2 / n) := by ring
  rw [h7]
  nlinarith [sq_nonneg (u + v)]

/-- The exceptional term is negligible: `E slack ≤ (1 + K) Cω / n⁸`. -/
theorem integral_slack_le : ∫ x, slack P T.good x ∂sampleLaw K b P ≤ (1 + K) * (Cω / ((K : ℝ) * b) ^ 8) := by
  rw [integral_slack P T.measurable_good]
  exact mul_le_mul_of_nonneg_left T.prob (by positivity)

theorem integral_dJ_sq_le (hK : 2 ≤ K) (hb : 2 ≤ b) (hC : 0 ≤ Cω) (p j : Pt K b) (B : Finset (Pt K b))
    (hpj : p.1 ≠ j.1) (hB : B.card ≤ 1) :
    ∫ x, A.dJ P x p j B ^ 2 ∂sampleLaw K b P ≤ (4 + 16 * A₀ ^ 2 * (1 + K) * Cω) * ℓ ^ 2 / ((K : ℝ) * b) := by
  have hn := four_le_size hK hb
  have h1 := T.integral_slack_le
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  have bs := bm_slack P T.measurable_good
  have h := integral_mono (μ := sampleLaw K b P) ((A.bm_dJ P T.bdd p j B).pow 2).integrable
    ((BM.const (4 * ℓ ^ 2 / n)).add (bs.const_mul (16 * A₀ ^ 2))).integrable
    fun x => T.dJ_sq_pointwise hK hb x p j B hpj hB
  rw [integral_add (BM.const _).integrable (bs.const_mul _).integrable, integral_const_mul] at h
  refine h.trans ?_
  have h2 : Cω / n ^ 8 ≤ Cω * ℓ ^ 2 / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]
    have h3 : n ≤ n ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
    have h4 : 1 ≤ ℓ ^ 2 := one_le_pow₀ T.one_le
    calc Cω * n ≤ Cω * n ^ 8 := mul_le_mul_of_nonneg_left h3 hC
      _ ≤ Cω * ℓ ^ 2 * n ^ 8 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact le_mul_of_one_le_right hC h4
  have h5 : 16 * A₀ ^ 2 * ∫ x, slack P T.good x ∂sampleLaw K b P ≤ 16 * A₀ ^ 2 * ((1 + K) * (Cω * ℓ ^ 2 / n)) :=
    mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  calc _ ≤ 4 * ℓ ^ 2 / n + 16 * A₀ ^ 2 * ((1 + K) * (Cω * ℓ ^ 2 / n)) := by linarith
    _ = _ := by ring

end CVArray.DeletionTables

end CVNet
