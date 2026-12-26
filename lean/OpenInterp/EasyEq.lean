import OpenInterp.PatI
/-! # The easy family: the interpolation equations in terms of the counts of sign patterns

For signs `ζ` the equations of fold `k` depend on the columns only through the shares `2^{-n} + w_σ` of the `2^n` sign patterns.
`solW` is their solution as a function of the shares and of the right-hand side; it is unique as long as all shares are
positive. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
namespace Easy
open PriceOfTable TwoStepNetwork OpenPrice

section Shares
variable {K b : ℕ}

/-- Scalar product. -/
def dt (s t : Pt K b → ℝ) : ℝ := ∑ j, s j * t j

/-- Share of a pattern among the columns: `2^{-n} + w_σ`. -/
noncomputable def shr (w : Typ K b → ℝ) (σ : Typ K b) : ℝ := (Fintype.card (Typ K b) : ℝ)⁻¹ + w σ

/-- `Phi` when the pattern `σ` has the share `shr w σ` among the columns. -/
noncomputable def Psi (A θ : ℝ) (w : Typ K b → ℝ) (s : Pt K b → ℝ) (i : Pt K b) : ℝ :=
  A * ∑ j, s j + θ * ∑ σ, shr w σ * (Real.sinh (dt s (sv σ)) * sv σ i)

lemma sum_shr (w φ : Typ K b → ℝ) : ∑ σ, shr w σ * φ σ = Av φ + ∑ σ, w σ * φ σ := by
  unfold shr Av
  simp only [add_mul, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, div_eq_inv_mul]

lemma col_sum {q : ℕ} (hq : 0 < q) {ζ : Fin q → Pt K b → ℝ} (hζ : ∀ u, Signs (ζ u)) (θ : ℝ) (φ : (Pt K b → ℝ) → ℝ) :
    θ / q * ∑ u, φ (ζ u) = θ * ∑ σ, shr (fun σ => eps q * cnt ζ σ) σ * φ (sv σ) := by
  rw [count_sum hq hζ φ θ, sum_shr, Finset.mul_sum]
  simp only [mul_assoc]

lemma Phi_eq {q : ℕ} (hq : 0 < q) {ζ : Fin q → Pt K b → ℝ} (hζ : ∀ u, Signs (ζ u)) (A θ : ℝ) (s : Pt K b → ℝ) (i : Pt K b) :
    Phi A (θ / q) ζ s i = Psi A θ (fun σ => eps q * cnt ζ σ) s i := by
  unfold Phi Psi
  rw [← col_sum hq hζ θ fun x => Real.sinh (dt s x) * x i]; rfl

/-! ## Uniqueness -/

lemma eq_zero_of_dt {d : Pt K b → ℝ} (h : ∀ σ : Typ K b, dt d (sv σ) = 0) : d = 0 := by
  funext i
  have h1 : Av (fun σ : Typ K b => dt d (sv σ) * sv σ i) = d i := by
    have e : ∀ σ : Typ K b, dt d (sv σ) * sv σ i = ∑ j, d j * (sv σ j * sv σ i) := fun σ => by
      unfold dt; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    simp only [e]
    rw [Av_sum]
    simp only [Av_mul_left, Av_sv_mul]
    simp
  rw [← h1]
  simp only [h, zero_mul, Av_const, Pi.zero_apply]

/-- The argument behind uniqueness and behind the invertibility of the derivative. -/
lemma pair_zero {A θ : ℝ} (hA : 0 ≤ A) (hθ : 0 < θ) {d : Pt K b → ℝ} {m : Typ K b → ℝ}
    (hm : ∀ σ, dt d (sv σ) ≠ 0 → 0 < m σ * dt d (sv σ))
    (h : ∀ j, d j = 0 ∨ A * ∑ l, d l + θ * ∑ σ, m σ * sv σ j = 0) : d = 0 := by
  have e : ∑ j, d j * (A * ∑ l, d l + θ * ∑ σ, m σ * sv σ j) = A * (∑ l, d l) ^ 2 + θ * ∑ σ, m σ * dt d (sv σ) := by
    have e1 : ∑ j, d j * (θ * ∑ σ, m σ * sv σ j) = θ * ∑ σ, m σ * dt d (sv σ) := by
      unfold dt
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [mul_add, Finset.sum_add_distrib, e1]
    rw [← Finset.sum_mul]; ring
  have z : ∑ j, d j * (A * ∑ l, d l + θ * ∑ σ, m σ * sv σ j) = 0 := Finset.sum_eq_zero fun j _ => by
    rcases h j with h | h
    · rw [h, zero_mul]
    · rw [h, mul_zero]
  have nn : ∀ σ ∈ (Finset.univ : Finset (Typ K b)), 0 ≤ m σ * dt d (sv σ) := fun σ _ => by
    by_cases hz : dt d (sv σ) = 0
    · rw [hz, mul_zero]
    · exact (hm σ hz).le
  have s0 : ∑ σ, m σ * dt d (sv σ) = 0 := by
    have a1 := Finset.sum_nonneg nn
    have a2 : 0 ≤ A * (∑ l, d l) ^ 2 := by positivity
    rw [e] at z
    have a3 : θ * ∑ σ, m σ * dt d (sv σ) = 0 := by
      have : 0 ≤ θ * ∑ σ, m σ * dt d (sv σ) := by positivity
      linarith
    exact (mul_eq_zero.1 a3).resolve_left hθ.ne'
  have a := (Finset.sum_eq_zero_iff_of_nonneg nn).1 s0
  refine eq_zero_of_dt fun σ => ?_
  by_contra hz
  exact (hm σ hz).ne' (a σ (Finset.mem_univ σ))

lemma sinh_sub_mul_pos {x y : ℝ} (h : x - y ≠ 0) : 0 < (Real.sinh x - Real.sinh y) * (x - y) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.2 (Real.sinh_lt_sinh.2 (sub_neg.1 h))) h
  · exact mul_pos (sub_pos.2 (Real.sinh_lt_sinh.2 (sub_pos.1 h))) h

/-- `s` solves the equations of fold `k` for the shares `shr w`. -/
def IsSolW (A θ : ℝ) (w : Typ K b → ℝ) (r : Pt K b → ℝ) (k : Fin K) (s : Pt K b → ℝ) : Prop :=
  (∀ j, j.1 = k → s j = 0) ∧ ∀ j, j.1 ≠ k → Psi A θ w s j = r j

open Classical in
/-- The solution (`0` if there is none). -/
noncomputable def solW (A θ : ℝ) (w : Typ K b → ℝ) (r : Pt K b → ℝ) (k : Fin K) : Pt K b → ℝ :=
  if h : ∃ s, IsSolW A θ w r k s then h.choose else 0

variable {A θ : ℝ} {w : Typ K b → ℝ} {r : Pt K b → ℝ} {k : Fin K}

lemma dt_sub (s s' t : Pt K b → ℝ) : dt (s - s') t = dt s t - dt s' t := by
  unfold dt; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [Pi.sub_apply]; ring

theorem isSolW_unique (hA : 0 ≤ A) (hθ : 0 < θ) (hw : ∀ σ, 0 < shr w σ) {s s' : Pt K b → ℝ} (h : IsSolW A θ w r k s)
    (h' : IsSolW A θ w r k s') : s = s' := by
  refine sub_eq_zero.1 (pair_zero hA hθ (d := s - s')
    (m := fun σ => shr w σ * (Real.sinh (dt s (sv σ)) - Real.sinh (dt s' (sv σ)))) (fun σ hσ => ?_) fun j => ?_)
  · rw [dt_sub] at hσ ⊢
    rw [mul_assoc]
    exact mul_pos (hw σ) (sinh_sub_mul_pos hσ)
  · by_cases hj : j.1 = k
    · left; rw [Pi.sub_apply, h.1 j hj, h'.1 j hj, sub_self]
    · right
      have e : Psi A θ w s j - Psi A θ w s' j = 0 := by rw [h.2 j hj, h'.2 j hj, sub_self]
      rw [← e]
      unfold Psi
      have e1 : ∑ l, (s - s') l = ∑ l, s l - ∑ l, s' l := by simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      have e2 : ∑ σ, shr w σ * (Real.sinh (dt s (sv σ)) - Real.sinh (dt s' (sv σ))) * sv σ j
          = ∑ σ, shr w σ * (Real.sinh (dt s (sv σ)) * sv σ j) - ∑ σ, shr w σ * (Real.sinh (dt s' (sv σ)) * sv σ j) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun σ _ => by ring
      rw [e1, e2]; ring

lemma solW_eq (hA : 0 ≤ A) (hθ : 0 < θ) (hw : ∀ σ, 0 < shr w σ) {s : Pt K b → ℝ} (h : IsSolW A θ w r k s) :
    solW A θ w r k = s := by
  have hex : ∃ s, IsSolW A θ w r k s := ⟨s, h⟩
  unfold solW
  rw [dite_eq_left hex]
  exact isSolW_unique hA hθ hw hex.choose_spec h

/-- Every pattern occurs, so all shares are positive. -/
lemma shr_pos {q : ℕ} {ζ : Fin q → Pt K b → ℝ} (hζ : Good ζ) (σ : Typ K b) : 0 < shr (fun σ => eps q * cnt ζ σ) σ := by
  obtain ⟨u₀, hu₀⟩ := hζ.2 σ
  have hq : 0 < q := Fin.pos u₀
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  classical
  have e := col_sum hq hζ.1 1 fun x => if x = sv σ then 1 else 0
  have e1 : ∑ τ : Typ K b, shr (fun σ => eps q * cnt ζ σ) τ * (if sv τ = sv σ then (1 : ℝ) else 0)
      = shr (fun σ => eps q * cnt ζ σ) σ := by
    rw [Finset.sum_eq_single σ]
    · simp
    · intro τ _ hτ; rw [ite_eq_right fun h => hτ (sv_inj h), mul_zero]
    · intro h; exact absurd (Finset.mem_univ σ) h
  rw [e1, one_mul] at e
  rw [← e]
  refine mul_pos (by positivity) (Finset.sum_pos' (fun u _ => by split_ifs <;> norm_num) ⟨u₀, Finset.mem_univ _, ?_⟩)
  rw [hu₀]; simp

/-- `sol` in terms of the shares. -/
lemma sol_eq_solW (hS : SolFacts) (hA : 0 ≤ A) (hθ : 0 < θ) {q : ℕ} (hq : 0 < q) {ζ : Fin q → Pt K b → ℝ} (hζ : Good ζ)
    (r : Pt K b → ℝ) (k : Fin K) : sol A (θ / q) ζ r k = solW A θ (fun σ => eps q * cnt ζ σ) r k
      ∧ IsSolW A θ (fun σ => eps q * cnt ζ σ) r k (sol A (θ / q) ζ r k) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hex : ∃ s, IsSol A (θ / q) ζ r k s := ((hS K b q (θ / q) ζ (by positivity) hζ).1 A hA r k).exists
  have h1 : IsSol A (θ / q) ζ r k (sol A (θ / q) ζ r k) := by
    unfold sol; rw [dite_eq_left hex]; exact hex.choose_spec
  have h2 : IsSolW A θ (fun σ => eps q * cnt ζ σ) r k (sol A (θ / q) ζ r k) :=
    ⟨h1.1, fun j hj => by rw [← Phi_eq hq hζ.1]; exact h1.2 j hj⟩
  exact ⟨(solW_eq hA hθ (shr_pos hζ) h2).symm, h2⟩

end Shares

/-! ## The solution without noise -/

section Base
variable {K b : ℕ}

lemma Av_prod (f : Pt K b → ℝ → ℝ) : Av (fun σ : Typ K b => ∏ j, f j (sv σ j)) = ∏ j, ((f j 1 + f j (-1)) / 2) := by
  have e2 : ∑ σ : Typ K b, ∏ j, f j (sv σ j) = ∏ j : Pt K b, ∑ t : Bool, f j (sg t) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]; rfl
  unfold Av
  rw [e2, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  · exact Finset.prod_congr rfl fun j _ => by simp [sg]
  · rw [Fintype.card_fun, Fintype.card_bool]; push_cast; rfl

/-- `E e^{t S_k} σ_i = sinh t cosh^{L-1} t` for a training point `i`. -/
lemma Av_exp (k : Fin K) {i : Pt K b} (hi : i ∈ outFold K b k) (t : ℝ) :
    Av (fun σ : Typ K b => Real.exp (t * ∑ j ∈ outFold K b k, sv σ j) * sv σ i)
      = Real.sinh t * Real.cosh t ^ ((K - 1) * b - 1) := by
  classical
  have e : ∀ σ : Typ K b, Real.exp (t * ∑ j ∈ outFold K b k, sv σ j) * sv σ i
      = ∏ j, (fun j x => (if j ∈ outFold K b k then Real.exp (t * x) else 1) * (if j = i then x else 1)) j (sv σ j) :=
      fun σ => by
    simp only [Finset.prod_mul_distrib]
    rw [Fintype.prod_ite_mem, Finset.prod_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), Finset.mul_sum, Real.exp_sum]
  simp only [e]
  have h := Av_prod (K := K) (b := b)
    (fun j x => (if j ∈ outFold K b k then Real.exp (t * x) else 1) * (if j = i then x else 1))
  refine h.trans ?_
  have f : ∀ j : Pt K b, ((if j ∈ outFold K b k then Real.exp (t * 1) else 1) * (if j = i then (1 : ℝ) else 1)
      + (if j ∈ outFold K b k then Real.exp (t * -1) else 1) * (if j = i then (-1 : ℝ) else 1)) / 2
      = if j ∈ outFold K b k then (if j = i then Real.sinh t else Real.cosh t) else 1 := fun j => by
    by_cases h1 : j ∈ outFold K b k
    · by_cases h2 : j = i
      · simp only [h2, ite_true, hi]; rw [Real.sinh_eq]; ring_nf
      · simp only [h1, h2, ite_true, ite_false]; rw [Real.cosh_eq]; ring_nf
    · have h2 : j ≠ i := fun h2 => h1 (h2 ▸ hi)
      simp only [h1, h2, ite_false]; norm_num
  rw [Finset.prod_congr rfl fun j _ => f j, Fintype.prod_ite_mem, ← Finset.mul_prod_erase _ _ hi, ite_eq_left rfl]
  congr 1
  rw [Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj), Finset.prod_const,
    Finset.card_erase_of_mem hi, card_outFold]

/-- `E sinh(t S_k) σ_i = sinh t cosh^{L-1} t` for a training point `i`. -/
lemma Av_sinh (k : Fin K) {i : Pt K b} (hi : i ∈ outFold K b k) (t : ℝ) :
    Av (fun σ : Typ K b => Real.sinh (t * ∑ j ∈ outFold K b k, sv σ j) * sv σ i)
      = Real.sinh t * Real.cosh t ^ ((K - 1) * b - 1) := by
  have h1 := Av_exp k hi t
  have h2 := Av_exp k hi (-t)
  rw [Real.sinh_neg, Real.cosh_neg] at h2
  have e : ∀ σ : Typ K b, Real.sinh (t * ∑ j ∈ outFold K b k, sv σ j) * sv σ i
      = 2⁻¹ * (Real.exp (t * ∑ j ∈ outFold K b k, sv σ j) * sv σ i)
        + (-2⁻¹) * (Real.exp (-t * ∑ j ∈ outFold K b k, sv σ j) * sv σ i) := fun σ => by
    rw [Real.sinh_eq, neg_mul t]; ring
  simp only [e]
  rw [Av_add, Av_mul_left, Av_mul_left, h1, h2]; ring

/-- The solution for equal shares and a constant right-hand side. -/
noncomputable def base (s₀ : ℝ) (k : Fin K) (j : Pt K b) : ℝ := if j.1 = k then 0 else s₀

lemma sum_out_ite (k : Fin K) (f : Pt K b → ℝ) : ∑ j ∈ outFold K b k, f j = ∑ j, if j.1 = k then 0 else f j := by
  unfold outFold
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by by_cases h : j.1 = k <;> simp [h]

lemma dt_base (s₀ : ℝ) (k : Fin K) (t : Pt K b → ℝ) : dt (base s₀ k) t = s₀ * ∑ j ∈ outFold K b k, t j := by
  rw [sum_out_ite, Finset.mul_sum]
  unfold dt base
  exact Finset.sum_congr rfl fun j _ => by by_cases h : j.1 = k <;> simp [h]

lemma isSolW_base (θ s₀ : ℝ) (k : Fin K) :
    IsSolW 0 θ (fun _ => 0) (fun _ : Pt K b => θ * (Real.sinh s₀ * Real.cosh s₀ ^ ((K - 1) * b - 1))) k (base s₀ k) := by
  refine ⟨fun j hj => ite_eq_left hj, fun j hj => ?_⟩
  unfold Psi
  rw [zero_mul, zero_add, sum_shr]
  simp only [zero_mul, Finset.sum_const_zero, add_zero, dt_base]
  rw [Av_sinh k (mem_outFold.2 hj)]

end Base

end Easy
end OpenInterp
