import PriceLean.IdealPair
import PriceLean.GradDesc
/-! # Linear models trained by mirror descent -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

section MD
variable {ι : Type*} [Fintype ι]

/-- The dual variable after `t` steps of step size `h`, started at `0`. -/
noncomputable def mdDual (s : ℕ) (h : ℝ) (S : Multiset (ℝ × (ι → ℝ))) : ℕ → ι → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun i => mdDual s h S t i - h * gdGrad 0 S (fun j => mdDual s h S t j ^ s) i

/-- The weights: coordinatewise `s`-th power of the dual variable. -/
noncomputable def mdFit (s : ℕ) (h : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (t : ℕ) : ι → ℝ := fun j => mdDual s h S t j ^ s

/-- The learning rule: `t` steps of mirror descent on `S`, followed by the squared loss at the
test point. -/
noncomputable def mdRule (ι : Type*) [Fintype ι] (s : ℕ) (h : ℝ) (t : ℕ) : Rule (ℝ × (ι → ℝ)) :=
  fun S z => sqLoss (mdFit s h S t) z

/-- The potential `ψ(w) = (1/q)∑_j |w_j|^q`, `q = (s+1)/s`. -/
noncomputable def mdPot (s : ℕ) (w : ι → ℝ) : ℝ := ∑ j, ((s : ℝ) / (s + 1)) * |w j| ^ (((s : ℝ) + 1) / s)

theorem mdPot_lt {s : ℕ} (hs : Odd s) (θ : ι → ℝ) {w : ι → ℝ} (hw : w ≠ fun j => θ j ^ s) :
    mdPot s (fun j => θ j ^ s) - ∑ j, θ j * θ j ^ s < mdPot s w - ∑ j, θ j * w j := by
  unfold mdPot
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ θ j ^ s := by
    by_contra hc
    push Not at hc
    exact hw (funext hc)
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · have := (bridge_one hs (θ j) (w j)).1
    linarith
  · have := (bridge_one hs (θ j) (w j)).2 hj
    linarith

lemma mdFit_one (h : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (t : ℕ) : mdFit 1 h S t = gdFit h 0 S t := by
  have e : ∀ t, mdDual 1 h S t = gdFit h 0 S t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih =>
      funext i
      simp only [mdDual, gdFit, ih, pow_one]
  funext j
  simp only [mdFit, e, pow_one]

/-- The normalised dual variable. -/
noncomputable def mdU (s t : ℕ) (ε : ℝ) (S : Multiset (ℝ × (ι → ℝ))) : ℕ → ι → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun i => mdU s t ε S n i - (t : ℝ)⁻¹ * (ε ^ 2 * ∑ j, gramS S i j * mdU s t ε S n j ^ s - mS ε S i)

theorem mdDual_scaled {l ε h : ℝ} {s t : ℕ} (hl : 0 < l) (hε : ε ≠ 0) (ht : 1 ≤ t) (hl2 : (h * t * √l) ^ s * √l = 1)
    (S : Multiset (ℝ × (ι → ℝ))) (n : ℕ) :
    mdDual s h (S.map (sc l ε)) n = fun i => h * t * √l * mdU s t ε S n i := by
  have q : √l ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have qq : √l * √l = l := Real.mul_self_sqrt hl.le
  have t0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  induction n with
  | zero => funext i; simp [mdDual, mdU]
  | succ n ih =>
    funext i
    simp only [mdDual, mdU]
    have e : (fun j => mdDual s h (S.map (sc l ε)) n j ^ s) = (√l)⁻¹ • fun j => mdU s t ε S n j ^ s := by
      funext j
      rw [ih]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow (h * t * √l)]
      rw [eq_inv_of_mul_eq_one_left hl2]
    rw [e, gdGrad_sc hl hε, ih]
    have : (√l)⁻¹ * l = √l := by rw [inv_mul_eq_iff_eq_mul₀ q, qq]
    simp only [zero_mul, add_zero]
    rw [← mul_assoc (√l)⁻¹, this]
    field_simp

theorem md_loss {l ε h : ℝ} {s t : ℕ} (hl : 0 < l) (hε : ε ≠ 0) (ht : 1 ≤ t) (hl2 : (h * t * √l) ^ s * √l = 1)
    (S : Multiset (ℝ × (ι → ℝ))) (z : ℝ × (ι → ℝ)) :
    mdRule ι s h t (S.map (sc l ε)) (sc l ε z) = 1 / (2 * ε ^ 2) + losV ε (fun j => mdU s t ε S t j ^ s) z := by
  have e : mdFit s h (S.map (sc l ε)) t = (√l)⁻¹ • fun j => mdU s t ε S t j ^ s := by
    funext j
    unfold mdFit
    rw [mdDual_scaled hl hε ht hl2]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow (h * t * √l)]
    rw [eq_inv_of_mul_eq_one_left hl2]
  unfold mdRule
  rw [e]
  exact sqLoss_sc hl hε _ _

lemma exists_scale {h : ℝ} (hh : 0 < h) {t : ℕ} (ht : 1 ≤ t) (s : ℕ) : ∃ l : ℝ, 0 < l ∧ (h * t * √l) ^ s * √l = 1 := by
  have t0 : (0 : ℝ) < t := by exact_mod_cast ht
  have B0 : 0 < (h * t) ^ s := by positivity
  set x := (((h * t) ^ s)⁻¹) ^ (((s + 1 : ℕ) : ℝ)⁻¹) with hx
  have hx1 : x ^ (s + 1) = ((h * t) ^ s)⁻¹ := Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero s)
  have x0 : 0 < x := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨x ^ 2, by positivity, ?_⟩
  rw [Real.sqrt_sq x0.le, mul_pow (h * (t : ℝ)), mul_assoc, ← pow_succ, hx1, mul_inv_cancel₀ B0.ne']

variable {K b : ℕ}

lemma measurable_mdDual (s : ℕ) (h : ℝ) (k : Fin K) (t : ℕ) (i : ι) :
    Measurable fun x : Pt K b → ℝ × (ι → ℝ) => mdDual s h (trainSet x k) t i := by
  induction t generalizing i with
  | zero => exact measurable_const
  | succ t ih =>
    have my : ∀ a : Pt K b, Measurable fun x : Pt K b → ℝ × (ι → ℝ) => (x a).1 := fun a => by fun_prop
    have mx : ∀ (a : Pt K b) (j : ι), Measurable fun x : Pt K b → ℝ × (ι → ℝ) => (x a).2 j := fun a j => by fun_prop
    have h1 : Measurable fun x : Pt K b → ℝ × (ι → ℝ) =>
        gdGrad 0 (trainSet x k) (fun j => mdDual s h (trainSet x k) t j ^ s) i := by
      simp only [gdGrad, sq_sum_trainSet, card_trainSet']
      refine Measurable.add (Measurable.div_const (Finset.measurable_fun_sum _ fun a _ => ?_) _) (((ih i).pow_const s).const_mul 0)
      exact ((Finset.measurable_fun_sum _ fun j _ => (mx a j).mul ((ih j).pow_const s)).sub (my a)).mul (mx a i)
    exact (ih i).sub (h1.const_mul h)

lemma measurable_md_table (s : ℕ) (h : ℝ) (t : ℕ) : Measurable (lossTable (K := K) (b := b) (mdRule ι s h t)) := by
  refine Measurable.of_eval fun p => ?_
  unfold lossTable mdRule sqLoss mdFit
  have my : Measurable fun x : Pt K b → ℝ × (ι → ℝ) => (x p).1 := by fun_prop
  have mx : ∀ j : ι, Measurable fun x : Pt K b → ℝ × (ι → ℝ) => (x p).2 j := fun j => by fun_prop
  exact ((my.sub (Finset.measurable_fun_sum _ fun i _ => (mx i).mul ((measurable_mdDual s h p.1 t i).pow_const s))).pow_const
    2).div_const 2

lemma measurable_mdRule (s : ℕ) (h : ℝ) (t : ℕ) (S : Multiset (ℝ × (ι → ℝ))) : Measurable (mdRule ι s h t S) := by
  unfold mdRule sqLoss; fun_prop

end MD

section Lin
variable {κ : Type*} [Fintype κ]

lemma stdG_lin_memLp (α : ℝ) (c : κ → ℝ) : MemLp (fun g : κ → ℝ => α + ∑ i, c i * g i) 2 (stdG κ) :=
  (memLp_const α).add (memLp_finsetSum _ fun i _ => (stdG_memLp i).const_mul (c i))

lemma stdG_lin (α : ℝ) (c : κ → ℝ) : ∫ g : κ → ℝ, (α + ∑ i, c i * g i) ∂stdG κ = α := by
  have i1 : ∀ i ∈ (Finset.univ : Finset κ), Integrable (fun g : κ → ℝ => c i * g i) (stdG κ) := fun i _ =>
    ((stdG_memLp i).integrable one_le_two).const_mul _
  rw [integral_add (integrable_const _) (integrable_finsetSum _ i1), integral_finsetSum _ i1]
  simp [integral_const_mul, stdG_mean]

lemma stdG_lin_sq (α : ℝ) (c : κ → ℝ) : ∫ g : κ → ℝ, (α + ∑ i, c i * g i) ^ 2 ∂stdG κ = α ^ 2 + ∑ i, c i ^ 2 := by
  classical
  have e : ∀ g : κ → ℝ, (α + ∑ i, c i * g i) ^ 2 = (α ^ 2 + ∑ i, (2 * α * c i) * g i) + ∑ i, ∑ j, (c i * c j) * (g i * g j) := by
    intro g
    have e1 : ∑ i, (2 * α * c i) * g i = 2 * α * ∑ i, c i * g i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, ∑ j, (c i * c j) * (g i * g j) = (∑ i, c i * g i) * ∑ i, c i * g i := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2]; ring
  have i2 : ∀ i j, Integrable (fun g : κ → ℝ => (c i * c j) * (g i * g j)) (stdG κ) := fun i j =>
    ((stdG_memLp i).integrable_mul (stdG_memLp j)).const_mul _
  have i3 : ∀ i ∈ (Finset.univ : Finset κ), Integrable (fun g : κ → ℝ => ∑ j, (c i * c j) * (g i * g j)) (stdG κ) :=
    fun i _ => integrable_finsetSum _ fun j _ => i2 i j
  simp only [e]
  rw [integral_add ((stdG_lin_memLp (α ^ 2) fun i => 2 * α * c i).integrable one_le_two) (integrable_finsetSum _ i3),
    stdG_lin, integral_finsetSum _ i3]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => i2 i j]
  simp only [integral_const_mul, stdG_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

end Lin

end PriceOfTable
