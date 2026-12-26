module

public import Bridges.TraceBridge
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Tactic.FieldSimp

/-! # Exchangeability: surviving cross moments with one training point removed -/

open Matrix MeasureTheory Filter Finset
open scoped MeasureTheory
@[expose] public section
noncomputable section
namespace Bridges.Exchange
variable {b : ℕ}
abbrev Block (b : ℕ) := Mat (Fin b)

def center (A : Block b) : Block b :=
  Matrix.of fun i j => (b : ℝ) / (b - 1) * (A i j - (∑ u, A u j) / b)

def deltas (f g : Fin b → ℝ) (A : Block b) : Block b :=
  Matrix.of fun i j => f i - (A i j + g j)

theorem center_loo (hb : 2 ≤ b) (A : Block b) (i j : Fin b) :
    center A i j = A i j - (∑ u ∈ univ.erase i, A u j) / ((b : ℝ) - 1) := by
  have hp : (1 : ℝ) < b := by exact_mod_cast hb
  have h := sub_pos.mpr hp
  have h' : (0 : ℝ) < b := by linarith
  rw [center, of_apply, ← add_sum_erase _ (fun u => A u j) (mem_univ i)]
  field_simp
  ring

theorem center_diff (hb : 2 ≤ b) (A : Block b) (i j : Fin b) :
    center A i j = (∑ u ∈ univ.erase i, (A i j - A u j)) / ((b : ℝ) - 1) := by
  have hp : (1 : ℝ) < b := by exact_mod_cast hb
  have h := sub_pos.mpr hp
  rw [center_loo hb, sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  field_simp

theorem center_sum (hb : 2 ≤ b) (A : Block b) (j : Fin b) :
    ∑ i, center A i j = 0 := by
  have hp : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  simp only [center, of_apply, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne', sub_self, mul_zero]

def offset (f : Fin b → ℝ) (i : Fin b) :=
  (b : ℝ) / (b - 1) * (f i - (∑ u, f u) / b)

theorem center_delta (hb : 2 ≤ b) (A : Block b) (f g : Fin b → ℝ) (i j : Fin b) :
    center (deltas f g A) i j = offset f i - center A i j := by
  have hp : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  simp only [center, deltas, of_apply, offset, sum_sub_distrib, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sub_div, add_div, mul_div_cancel_left₀ _ hp.ne']
  ring

theorem trace_entries (A B : Block b) :
    (A * B).trace = ∑ i, ∑ j, A i j * B j i := by
  simp [Matrix.trace, Matrix.mul_apply]

theorem trace_remove (hb : 2 ≤ b) (A B : Block b) (f g : Fin b → ℝ) :
    (center (deltas f g A) * center B).trace = -(center A * center B).trace := by
  simp only [trace_entries, center_delta hb, sub_mul, sum_sub_distrib, ← mul_sum,
    center_sum hb, mul_zero, zero_sub, sum_neg_distrib]

theorem trace_exchange (hb : 2 ≤ b) (A B : Block b) (f g r s : Fin b → ℝ) :
    (center (deltas f g A) * center (deltas r s B)).trace =
      (center A * center B).trace := by
  rw [trace_remove hb, trace_mul_comm, trace_remove hb, neg_neg, trace_mul_comm]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
abbrev RBlock (b : ℕ) (Ω : Type) := Fin b → Fin b → Ω → ℝ
def atSample (A : RBlock b Ω) (w : Ω) : Block b := Matrix.of fun i j => A i j w

/-- A row is centered given all data except its evaluation point.
The opposite deleted fits (column i) use none of that point. -/
structure HeldOut (μ : Measure Ω) (A B : RBlock b Ω) where
  G : Fin b → MeasurableSpace Ω
  le : ∀ i, G i ≤ mΩ
  mean : ∀ i j, μ[A i j | G i] =ᵐ[μ] 0
  meas : ∀ i v, StronglyMeasurable[G i] (B v i)
  int : ∀ i j, Integrable (A i j) μ
  prod : ∀ i j u v, Integrable (A i j * B u v) μ

variable {A B : RBlock b Ω} [IsProbabilityMeasure μ]

theorem orthogonal (h : HeldOut μ A B) (i j v : Fin b) :
    (∫ w, A i j w * B v i w ∂μ) = 0 := by
  change (∫ w, (A i j * B v i) w ∂μ) = 0
  rw [← integral_condExp (h.le i)]
  have he := condExp_mul_of_stronglyMeasurable_right (h.meas i v)
    (h.prod i j v i) (h.int i j)
  refine (integral_congr_ae (he.trans ?_)).trans (integral_zero Ω ℝ)
  filter_upwards [h.mean i j] with w hw
  simp only [Pi.mul_apply, hw, Pi.zero_apply, zero_mul]

def term (A B : RBlock b Ω) (i j u v : Fin b) (w : Ω) :=
  (A i j w - A u j w) * (B j i w - B v i w)

omit [IsProbabilityMeasure μ] in
theorem term_int (h : HeldOut μ A B) (i j u v : Fin b) :
    Integrable (term A B i j u v) μ := by
  have hh := ((h.prod i j j i).sub (h.prod i j v i)).sub
    ((h.prod u j j i).sub (h.prod u j v i))
  unfold term
  simp only [sub_mul]
  simp only [mul_sub]
  exact hh

theorem term_mean (h : HeldOut μ A B) (k : HeldOut μ B A) (i j u v : Fin b) :
    (∫ w, term A B i j u v w ∂μ) = ∫ w, A u j w * B v i w ∂μ := by
  have he : (∫ w, A u j w * B j i w ∂μ) = 0 := by
    simpa only [mul_comm] using orthogonal k j i u
  simp only [term, sub_mul]
  simp only [mul_sub]
  change (∫ w, (A i j * B j i - A i j * B v i) w - (A u j * B j i - A u j * B v i) w ∂μ) = _
  rw [integral_sub ((h.prod i j j i).sub (h.prod i j v i))
      ((h.prod u j j i).sub (h.prod u j v i)),
    show (∫ w, (A i j * B j i - A i j * B v i) w ∂μ) = _ from integral_sub' (h.prod i j j i) (h.prod i j v i),
    integral_sub' (h.prod u j j i) (h.prod u j v i)]
  simp only [Pi.mul_apply, orthogonal h, he, sub_zero, zero_sub, neg_neg]

def pairSum (i j : Fin b) (w : Ω) (A B : RBlock b Ω) :=
  (∑ u ∈ univ.erase i, ∑ v ∈ univ.erase j, term A B i j u v w) / ((b : ℝ) - 1)^2

omit [IsProbabilityMeasure μ] in
theorem pair_int (h : HeldOut μ A B) (i j : Fin b) :
    Integrable (fun w => pairSum i j w A B) μ :=
  (integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ =>
    term_int h i j u v).div_const _

theorem pair_mean (h : HeldOut μ A B) (k : HeldOut μ B A) (i j : Fin b) :
    (∫ w, pairSum i j w A B ∂μ) =
      (∑ u ∈ univ.erase i, ∑ v ∈ univ.erase j, ∫ w, A u j w * B v i w ∂μ) /
        ((b : ℝ) - 1)^2 := by
  unfold pairSum
  rw [integral_div, integral_finsetSum _ (fun u _ =>
    integrable_finsetSum _ fun v _ => term_int h i j u v)]
  simp_rw [integral_finsetSum (univ.erase j) (fun v _ => term_int h i j _ v),
    term_mean h k]

theorem unbiased_trace (hb : 2 ≤ b) (h : HeldOut μ A B) (k : HeldOut μ B A)
    (f g r s : Ω → Fin b → ℝ) :
    (∫ w, (center (deltas (f w) (g w) (atSample A w)) *
      center (deltas (r w) (s w) (atSample B w))).trace ∂μ) =
      ∑ i, ∑ j, (∑ u ∈ univ.erase i, ∑ v ∈ univ.erase j,
        ∫ w, A u j w * B v i w ∂μ) / ((b : ℝ) - 1)^2 := by
  have he (w : Ω) : (center (atSample A w) * center (atSample B w)).trace =
      ∑ i, ∑ j, pairSum i j w A B := by
    simp only [trace_entries, center_diff hb, div_mul_div_comm, sum_mul_sum,
      pairSum, term, atSample, of_apply, pow_two]
  simp_rw [trace_exchange hb, he]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => pair_int h i j]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => pair_int h i j]
  simp_rw [pair_mean h k]

/-- Under exchangeability the two fits in each surviving cross moment
each have one training point removed. -/
theorem unbiased_common (hb : 2 ≤ b) (h : HeldOut μ A B) (k : HeldOut μ B A)
    (f g r s : Ω → Fin b → ℝ) (c : ℝ)
    (hc : ∀ i j u v, u ≠ i → v ≠ j → (∫ w, A u j w * B v i w ∂μ) = c) :
    (∫ w, (center (deltas (f w) (g w) (atSample A w)) *
      center (deltas (r w) (s w) (atSample B w))).trace ∂μ) = (b : ℝ)^2 * c := by
  rw [unbiased_trace hb h k]
  have hp : (1 : ℝ) < b := by exact_mod_cast hb
  have hn := sub_pos.mpr hp
  have he (i j : Fin b) :
      (∑ u ∈ univ.erase i, ∑ v ∈ univ.erase j, ∫ w, A u j w * B v i w ∂μ) /
        ((b : ℝ) - 1)^2 = c := by
    have hu : (∑ u ∈ univ.erase i, ∑ v ∈ univ.erase j, ∫ w, A u j w * B v i w ∂μ) =
        ∑ _u ∈ univ.erase i, ∑ _v ∈ univ.erase j, c := by
      exact sum_congr rfl fun u hu => sum_congr rfl fun v hv =>
        hc i j u v (mem_erase.mp hu).1 (mem_erase.mp hv).1
    rw [hu]
    simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    field_simp
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
end Bridges.Exchange
