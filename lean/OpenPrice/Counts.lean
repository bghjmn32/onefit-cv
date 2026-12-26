import OpenPrice.Poly
/-! # The closed form in terms of the counts of sign patterns

For signs `ζ` the sum of any function of a column over all `p` columns is `p` times its average over the `2^n` patterns plus
`√p` times a linear form in the centred counts. This turns held-out residuals and target into polynomials. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace OpenPrice
open PriceOfTable TwoStepNetwork

section Avg
variable {K b : ℕ} (k : Fin K)

lemma avgOut_add (v v' : Pt K b → ℝ) : avgOut k (fun j => v j + v' j) = avgOut k v + avgOut k v' := by
  unfold avgOut; rw [Finset.sum_add_distrib, add_div]
lemma avgOut_sub (v v' : Pt K b → ℝ) : avgOut k (fun j => v j - v' j) = avgOut k v - avgOut k v' := by
  unfold avgOut; rw [Finset.sum_sub_distrib, sub_div]
lemma avgOut_scale (c : ℝ) (v : Pt K b → ℝ) : avgOut k (fun j => c * v j) = c * avgOut k v := by
  unfold avgOut; rw [← Finset.mul_sum, mul_div_assoc]
lemma avgOut_congr_on {v v' : Pt K b → ℝ} (e : ∀ j ∈ outFold K b k, v j = v' j) : avgOut k v = avgOut k v' := by
  unfold avgOut; rw [Finset.sum_congr rfl e]
lemma avgOut_const (hL : 0 < Lr K b) (c : ℝ) : avgOut (b := b) k (fun _ => c) = c := by
  unfold avgOut
  rw [Finset.sum_const, card_outFold, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c hL.ne'
lemma avgOut_sum {τ : Type*} (s : Finset τ) (v : τ → Pt K b → ℝ) :
    avgOut k (fun j => ∑ t ∈ s, v t j) = ∑ t ∈ s, avgOut k (v t) := by
  unfold avgOut; rw [Finset.sum_comm, Finset.sum_div]

lemma Lr_pos (hK : 2 ≤ K) (hb : 1 ≤ b) : 0 < Lr K b := by
  unfold Lr; exact_mod_cast Nat.mul_pos (by omega) (by omega)
end Avg

/-! ## Counts -/

section Count
variable {K b : ℕ}

/-- Indicator of a pattern minus its probability. -/
noncomputable def hit (σ : Typ K b) (s : Pt K b → ℝ) : ℝ :=
  Set.indicator ({sv σ} : Set (Pt K b → ℝ)) (fun _ => 1) s - (Fintype.card (Typ K b) : ℝ)⁻¹

/-- Centred and scaled counts of the patterns among the `p` columns. -/
noncomputable def cnt {p : ℕ} (ζ : Fin p → Pt K b → ℝ) (σ : Typ K b) : ℝ := (√(p : ℝ))⁻¹ * ∑ u, hit σ (ζ u)

lemma sum_hit {s : Pt K b → ℝ} (hs : ∀ j, s j = 1 ∨ s j = -1) (φ : (Pt K b → ℝ) → ℝ) :
    ∑ σ : Typ K b, hit σ s * φ (sv σ) = φ s - Av fun σ => φ (sv σ) := by
  have e1 : ∑ σ : Typ K b, Set.indicator ({sv σ} : Set (Pt K b → ℝ)) (fun _ => (1 : ℝ)) s * φ (sv σ) = φ s := by
    rw [Finset.sum_eq_single (pat s)]
    · rw [sv_pat hs, Set.indicator_of_mem (Set.mem_singleton s), one_mul]
    · intro σ _ hσ
      rw [Set.indicator_of_notMem, zero_mul]
      intro h
      apply hσ
      apply sv_inj
      rw [sv_pat hs]
      exact (Set.mem_singleton_iff.1 h).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold hit Av
  simp only [sub_mul, Finset.sum_sub_distrib, e1]
  rw [← Finset.mul_sum, div_eq_inv_mul]

lemma count_sum {p : ℕ} (hp : 0 < p) {ζ : Fin p → Pt K b → ℝ} (hζ : ∀ u j, ζ u j = 1 ∨ ζ u j = -1) (φ : (Pt K b → ℝ) → ℝ)
    (c : ℝ) : c / p * ∑ u, φ (ζ u) = c * ((Av fun σ => φ (sv σ)) + eps p * ∑ σ, cnt ζ σ * φ (sv σ)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have e : ∑ σ, cnt ζ σ * φ (sv σ) = (√(p : ℝ))⁻¹ * (∑ u, φ (ζ u) - p * Av fun σ => φ (sv σ)) := by
    unfold cnt
    simp only [mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [sum_hit (hζ _), Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs : (√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hp'.le]
  rw [e, eps, ← mul_assoc, hs]
  field_simp
  ring

lemma eps_sq {p : ℕ} : eps p ^ 2 = 1 / (p : ℝ) := by
  unfold eps
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg p), one_div]

end Count

/-! ## The polynomials -/

namespace Prm
variable {h : ℕ} (π : Prm h) {K b : ℕ} (ε : ℝ) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) (k : Fin K)

/-- `ρ_j = -(τ̂ + σ₀ g_j)`, where `τ̂ = τ_H w_none` and `g_j = w_j`. -/
def rho (j : Pt K b) : ℝ := -(π.τH * w none + π.σ₀ * w (some j))
/-- `m_u` as a function of the pattern. -/
noncomputable def mE (s : Pt K b → ℝ) : ℝ := π.r₀ * avgOut k s + ε * avgOut k fun j => π.rho w j * s j
/-- Residuals after the first step are `(1 - κ) r₀ + ε R1`. -/
noncomputable def R1 (j : Pt K b) : ℝ := (1 - π.κ₁) * π.rho w j - π.A * avgOut k (π.rho w)
  - π.κ₁ * Lr K b * ∑ σ, v σ * (π.mE ε w k (sv σ) * sv σ j)
/-- `n_u` as a function of the pattern. -/
noncomputable def nE (s : Pt K b → ℝ) : ℝ := (1 - π.κ) * π.r₀ * avgOut k s + ε * avgOut k fun j => π.R1 ε v w k j * s j
/-- Slope of the adapter divided by `a₀`, as a function of the pattern. -/
noncomputable def BE (s : Pt K b → ℝ) : ℝ := (π.mE ε w k s + π.nE ε v w k s)
  * ∏ l, (1 + π.tl K b l * (π.mE ε w k s * π.nE ε v w k s))
/-- The shift from the good feature is `c̄ r₀ + ε sh`. -/
noncomputable def sh : ℝ := π.A * (avgOut k (π.rho w) + avgOut k (π.R1 ε v w k))
/-- `Y_i = (λ₀ - resOut_i) / ε`. -/
noncomputable def YY (i : Pt K b) : ℝ := -π.rho w i + π.sh ε v w i.1
  + π.κ₁ * Lr K b * ∑ σ, v σ * (π.BE ε v w i.1 (sv σ) * sv σ i)
/-- The mean residual at a new point is `λ₀ - ε U_k`. -/
noncomputable def Uk : ℝ := π.τH * w none + π.sh ε v w k
/-- Second-order part of the risk. -/
noncomputable def Vk : ℝ := π.Uk ε v w k ^ 2 + π.σ₀ ^ 2 + (π.κ₁ * Lr K b) ^ 2
  * ((Av fun σ : Typ K b => π.BE ε v w k (sv σ) ^ 2) + ε * ∑ σ, v σ * π.BE ε v w k (sv σ) ^ 2)
/-- `X = (λ₀² - R̄) / (2 λ₀ ε)`. -/
noncomputable def XX : ℝ := (∑ k : Fin K, (π.Uk ε v w k - ε / (2 * π.lam0) * π.Vk ε v w k)) / K
/-- All `n + 1` numbers together. -/
noncomputable def FF (o : Option (Pt K b)) : ℝ := o.elim (π.XX ε v w) (π.YY ε v w)

variable {ε v w k}

lemma mE_eq (s : Pt K b → ℝ) : π.mE ε w k s = avgOut k fun j => (π.r₀ + ε * π.rho w j) * s j := by
  unfold mE
  rw [← avgOut_scale, ← avgOut_scale, ← avgOut_add]
  exact avgOut_congr_on k fun j _ => by ring

lemma Av_mE {j : Pt K b} (hj : j ∈ outFold K b k) :
    (Av fun σ => π.mE ε w k (sv σ) * sv σ j) = (π.r₀ + ε * π.rho w j) / Lr K b := by
  have e : ∀ σ : Typ K b, π.mE ε w k (sv σ) * sv σ j
      = ∑ l ∈ outFold K b k, (π.r₀ + ε * π.rho w l) / Lr K b * (sv σ l * sv σ j) := fun σ => by
    rw [mE_eq]
    unfold avgOut Lr
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [e]
  rw [Av_sum]
  simp only [Av_mul_left, Av_sv_mul]
  rw [Finset.sum_eq_single_of_mem j hj fun l _ hl => by rw [ite_eq_right hl, mul_zero]]
  rw [ite_eq_left rfl, mul_one]

end Prm

/-! ## The closed form is given by the polynomials -/

section Exact
variable {h : ℕ} (π : Prm h) {K b p : ℕ} {ζ : Fin p → Pt K b → ℝ} {w : Option (Pt K b) → ℝ} {k : Fin K}

/-- Residuals before training. -/
noncomputable def rr (π : Prm h) (p : ℕ) (w : Option (Pt K b) → ℝ) (j : Pt K b) : ℝ := π.r₀ + eps p * π.rho w j

lemma mOne_eq (u : Fin p) : mOne ζ (rr π p w) k u = π.mE (eps p) w k (ζ u) := by
  rw [Prm.mE_eq]; rfl

lemma resOne_eq (hL : 0 < Lr K b) (hp : 0 < p) (hζ : ∀ u j, ζ u j = 1 ∨ ζ u j = -1) {j : Pt K b} (hj : j ∈ outFold K b k) :
    resOne (π.cst K b p) ζ (rr π p w) k j = (1 - π.κ) * π.r₀ + eps p * π.R1 (eps p) (cnt ζ) w k j := by
  unfold resOne
  simp only [mOne_eq]
  have e1 := count_sum hp hζ (fun s => π.mE (eps p) w k s * s j) (π.κ₁ * Lr K b)
  have e2 : avgOut k (rr π p w) = π.r₀ + eps p * avgOut k (π.rho w) := by
    unfold rr
    rw [avgOut_add, avgOut_const k hL, avgOut_scale]
  show rr π p w j - π.A * avgOut k (rr π p w) - π.κ₁ * Lr K b / p * ∑ u, π.mE (eps p) w k (ζ u) * ζ u j = _
  rw [e1, e2, π.Av_mE hj]
  unfold rr Prm.R1 Prm.κ₁
  field_simp
  ring

lemma mTwo_eq (hL : 0 < Lr K b) (hp : 0 < p) (hζ : ∀ u j, ζ u j = 1 ∨ ζ u j = -1) (u : Fin p) :
    mTwo (π.cst K b p) ζ (rr π p w) k u = π.nE (eps p) (cnt ζ) w k (ζ u) := by
  unfold mTwo Prm.nE
  rw [← avgOut_scale, ← avgOut_scale, ← avgOut_add]
  exact avgOut_congr_on k fun j hj => by rw [resOne_eq π hL hp hζ hj]; ring

lemma slope_eq (hL : 0 < Lr K b) (hp : 0 < p) (hζ : ∀ u j, ζ u j = 1 ∨ ζ u j = -1) (u : Fin p) :
    slope (π.cst K b p) ζ (rr π p w) k u = π.κ₁ * Lr K b / p * π.BE (eps p) (cnt ζ) w k (ζ u) := by
  unfold slope Prm.BE
  simp only [mOne_eq, mTwo_eq π hL hp hζ]
  rw [mul_assoc]; rfl

lemma shiftK_eq (hL : 0 < Lr K b) (hp : 0 < p) (hζ : ∀ u j, ζ u j = 1 ∨ ζ u j = -1) :
    shiftK (π.cst K b p) ζ (rr π p w) k = π.cb * π.r₀ + eps p * π.sh (eps p) (cnt ζ) w k := by
  have e2 : avgOut k (rr π p w) = π.r₀ + eps p * avgOut k (π.rho w) := by
    unfold rr
    rw [avgOut_add, avgOut_const k hL, avgOut_scale]
  have e3 : avgOut k (resOne (π.cst K b p) ζ (rr π p w) k)
      = (1 - π.κ) * π.r₀ + eps p * avgOut k (π.R1 (eps p) (cnt ζ) w k) := by
    rw [avgOut_congr_on k fun j hj => resOne_eq π hL hp hζ hj, avgOut_add, avgOut_const k hL, avgOut_scale]
  unfold shiftK
  rw [e2, e3]
  unfold Prm.sh Prm.cb
  show π.A * _ = _
  ring

/-- `B_k` depends on the training points only. -/
lemma BE_congr {ε : ℝ} {v : Typ K b → ℝ} {s s' : Pt K b → ℝ} (hs : ∀ j ∈ outFold K b k, s j = s' j) :
    π.BE ε v w k s = π.BE ε v w k s' := by
  have e1 : ∀ f : Pt K b → ℝ, avgOut k (fun j => f j * s j) = avgOut k fun j => f j * s' j := fun f =>
    avgOut_congr_on k fun j hj => by rw [hs j hj]
  have e2 : avgOut k s = avgOut k s' := avgOut_congr_on k hs
  unfold Prm.BE Prm.mE Prm.nE
  rw [e1, e1, e2]

lemma slope_sum (hL : 0 < Lr K b) (hp : 0 < p) (hζ : ∀ u j, ζ u j = 1 ∨ ζ u j = -1) (i : Pt K b) :
    ∑ u, slope (π.cst K b p) ζ (rr π p w) i.1 u * ζ u i
      = eps p * (π.κ₁ * Lr K b * ∑ σ, cnt ζ σ * (π.BE (eps p) (cnt ζ) w i.1 (sv σ) * sv σ i)) := by
  simp only [slope_eq π hL hp hζ, mul_assoc (π.κ₁ * Lr K b / p)]
  rw [← Finset.mul_sum, count_sum hp hζ (fun s => π.BE (eps p) (cnt ζ) w i.1 s * s i) (π.κ₁ * Lr K b),
    Av_flip i (fun s => π.BE (eps p) (cnt ζ) w i.1 s) fun s s' hs => BE_congr π fun j hj =>
      hs j fun e => mem_outFold.1 hj (by rw [e])]
  ring

lemma slope_sq (hL : 0 < Lr K b) (hp : 0 < p) (hζ : ∀ u j, ζ u j = 1 ∨ ζ u j = -1) :
    ∑ u, slope (π.cst K b p) ζ (rr π p w) k u ^ 2
      = eps p ^ 2 * ((π.κ₁ * Lr K b) ^ 2 * ((Av fun σ : Typ K b => π.BE (eps p) (cnt ζ) w k (sv σ) ^ 2)
        + eps p * ∑ σ, cnt ζ σ * π.BE (eps p) (cnt ζ) w k (sv σ) ^ 2)) := by
  simp only [slope_eq π hL hp hζ, mul_pow]
  rw [← Finset.mul_sum, eps_sq]
  have e := count_sum hp hζ (fun s => π.BE (eps p) (cnt ζ) w k s ^ 2) (π.κ₁ * Lr K b)
  have e2 : (π.κ₁ * Lr K b / p) ^ 2 * ∑ u, π.BE (eps p) (cnt ζ) w k (ζ u) ^ 2
      = 1 / p * (π.κ₁ * Lr K b) * (π.κ₁ * Lr K b / p * ∑ u, π.BE (eps p) (cnt ζ) w k (ζ u) ^ 2) := by ring
  rw [e2, e]
  ring

/-- **Held-out residuals.** -/
theorem resOut_eq (hL : 0 < Lr K b) (hp : 0 < p) (hζ : ∀ u j, ζ u j = 1 ∨ ζ u j = -1) (i : Pt K b) :
    resOut (π.cst K b p) ζ (rr π p w) i = π.lam0 - eps p * π.YY (eps p) (cnt ζ) w i := by
  unfold resOut
  rw [shiftK_eq π hL hp hζ, slope_sum π hL hp hζ]
  unfold Prm.YY rr Prm.lam0
  ring

/-- **The target.** -/
theorem riskBar_eq (hK : 0 < K) (hL : 0 < Lr K b) (hp : 0 < p) (h0 : π.lam0 ≠ 0) (hζ : ∀ u j, ζ u j = 1 ∨ ζ u j = -1) :
    riskBar (π.cst K b p) ζ (rr π p w) (π.r₀ - eps p * (π.τH * w none)) (eps p ^ 2 * π.σ₀ ^ 2)
      = π.lam0 ^ 2 - 2 * π.lam0 * eps p * π.XX (eps p) (cnt ζ) w := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have e : ∀ k : Fin K, riskK (π.cst K b p) ζ (rr π p w) k (π.r₀ - eps p * (π.τH * w none)) (eps p ^ 2 * π.σ₀ ^ 2)
      = π.lam0 ^ 2 - 2 * π.lam0 * eps p * (π.Uk (eps p) (cnt ζ) w k
        - eps p / (2 * π.lam0) * π.Vk (eps p) (cnt ζ) w k) := fun k => by
    unfold riskK
    rw [shiftK_eq π hL hp hζ, slope_sq π hL hp hζ]
    unfold Prm.Vk Prm.Uk
    generalize (Av fun σ : Typ K b => π.BE (eps p) (cnt ζ) w k (sv σ) ^ 2) = a1
    generalize ∑ σ, cnt ζ σ * π.BE (eps p) (cnt ζ) w k (sv σ) ^ 2 = a2
    generalize π.sh (eps p) (cnt ζ) w k = a3
    have e3 : π.r₀ - eps p * (π.τH * w none) - (π.cb * π.r₀ + eps p * a3) = π.lam0 - eps p * (π.τH * w none + a3) := by
      unfold Prm.lam0; ring
    rw [e3]
    field_simp
    ring
  unfold riskBar Prm.XX
  simp only [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Exact

/-! ## Values at `ε = 0` -/

section Sums
variable {K b : ℕ}

/-- Elementary symmetric polynomial of the training points of fold `k`. -/
noncomputable def esy (r : ℕ) (k : Fin K) (s : Pt K b → ℝ) : ℝ := ∑ G ∈ (outFold K b k).powersetCard r, ∏ j ∈ G, s j

lemma esy_eq (r : ℕ) (k : Fin K) (s : Pt K b → ℝ) : ((outFold K b k).val.map s).esymm r = esy r k s := by
  unfold esy; rw [Finset.esymm_map_val]

lemma sum_out_eq (hL : 0 < Lr K b) (k : Fin K) (s : Pt K b → ℝ) : ∑ j ∈ outFold K b k, s j = Lr K b * avgOut k s := by
  unfold avgOut; exact (mul_div_cancel₀ _ hL.ne').symm

lemma signs_mem {k : Fin K} (σ : Typ K b) : ∀ a ∈ (outFold K b k).val.map (sv σ), a ^ 2 = 1 := by
  intro a ha
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 ha
  exact sv_sq σ j

/-- `q! e_q` is the polynomial `signPoly` in the sum. -/
lemma esy_signPoly (hL : 0 < Lr K b) (r : ℕ) (k : Fin K) (σ : Typ K b) :
    (r.factorial : ℝ) * esy r k (sv σ) = signPoly (((K - 1) * b : ℕ) : ℝ) (Lr K b * avgOut k (sv σ)) r := by
  have h := esymm_eq_signPoly (signs_mem (k := k) σ) r
  rw [esy_eq, Multiset.card_map] at h
  rw [h, ← sum_out_eq hL]
  congr 1
  exact_mod_cast card_outFold (b := b) k

/-- `L M² = 1 + (2/L) e₂`. -/
lemma avg_sq (hL : 0 < Lr K b) (k : Fin K) (σ : Typ K b) :
    Lr K b * avgOut k (sv σ) ^ 2 = 1 + 2 / Lr K b * esy 2 k (sv σ) := by
  have h := esy_signPoly hL 2 k σ
  rw [signPoly_add_two, signPoly_one, signPoly_zero] at h
  have e : (((K - 1) * b : ℕ) : ℝ) = Lr K b := rfl
  rw [e] at h
  have h2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [h2] at h
  push_cast at h
  field_simp
  linarith

lemma sum_fold_out (f : Pt K b → ℝ) : ∑ k : Fin K, ∑ j ∈ outFold K b k, f j = ((K : ℝ) - 1) * ∑ j, f j := by
  have e : ∀ k : Fin K, ∑ j ∈ outFold K b k, f j = ∑ j : Pt K b, if j.1 = k then 0 else f j := fun k => by
    unfold outFold
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : j.1 = k <;> simp [h]
  simp only [e]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e2 : ∀ k : Fin K, (if j.1 = k then (0 : ℝ) else f j) = f j - if j.1 = k then f j else 0 := fun k => by
    by_cases h : j.1 = k <;> simp [h]
  simp only [e2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_ite_eq]
  simp
  ring

lemma sum_avgOut (hK : 2 ≤ K) (hb : 1 ≤ b) (f : Pt K b → ℝ) :
    (∑ k : Fin K, avgOut k f) / K = (∑ j, f j) / (K * b) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have e : (((K - 1) * b : ℕ) : ℝ) = ((K : ℝ) - 1) * b := by push_cast [Nat.cast_sub (by omega : 1 ≤ K)]; ring
  unfold avgOut
  rw [← Finset.sum_div, sum_fold_out, e]
  field_simp

end Sums

namespace Prm
variable {h : ℕ} (π : Prm h) {K b : ℕ}

/-- Coefficients of the normal numbers in the limit. -/
noncomputable def mco (t c : Option (Pt K b)) : ℝ :=
  match t, c with
  | some _, none => (1 - π.cb) * π.τH
  | some i, some j => π.σ₀ * ((if i = j then 1 else 0) - if j.1 = i.1 then 0 else π.cb / Lr K b)
  | none, none => (1 - π.cb) * π.τH
  | none, some _ => -(π.cb * π.σ₀ / (K * b))

/-- Coefficients of the counts in the limit. -/
noncomputable def psi (t : Option (Pt K b)) (s : Pt K b → ℝ) : ℝ :=
  match t with
  | some i => -(π.ah * (Lr K b * avgOut i.1 s ^ 2)) + π.aw * (esy (2 * h + 1) i.1 s * s i)
  | none => -(π.ah * ((∑ k : Fin K, Lr K b * avgOut k s ^ 2) / K))

variable {π}

lemma BE_zero (hπ : π.Valid K b) (hL : 0 < Lr K b) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) (k : Fin K) (σ : Typ K b) :
    π.κ₁ * Lr K b * π.BE 0 v w k (sv σ) = π.aw * esy (2 * h + 1) k (sv σ) := by
  have hr := hπ.r₀_pos
  have hk := hπ.κ_gt
  have hk' : 0 < π.κ - 1 := by linarith
  have hu : ∀ l, π.u l ≠ 0 := fun l => (hπ.u_pos l).ne'
  have hU : ∏ l, π.u l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hu l
  have e1 := esy_signPoly hL (2 * h + 1) k σ
  rw [hπ.fac] at e1
  set M := avgOut k (sv σ) with hM
  have e2 : ∀ l, 1 + π.tl K b l * (π.r₀ * M * ((1 - π.κ) * π.r₀ * M)) = -1 * ((Lr K b * M) ^ 2 - π.u l) / π.u l := fun l => by
    have h1 := hu l
    unfold tl
    field_simp
    ring
  unfold BE mE nE
  simp only [zero_mul, add_zero]
  rw [← hM]
  simp only [e2]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e3 : π.aw * esy (2 * h + 1) k (sv σ)
      = π.κ₁ * π.r₀ * (2 - π.κ) * (-1) ^ h * (((2 * h + 1).factorial : ℝ) * esy (2 * h + 1) k (sv σ)) / ∏ l, π.u l := by
    unfold aw; ring
  rw [e3, e1]
  ring

lemma avg_rho (hL : 0 < Lr K b) (w : Option (Pt K b) → ℝ) (k : Fin K) :
    avgOut k (π.rho w) = -(π.τH * w none + π.σ₀ * avgOut k fun j => w (some j)) := by
  have e : π.rho w = fun j => -(π.τH * w none) - π.σ₀ * w (some j) := by funext j; unfold rho; ring
  rw [e, avgOut_sub, avgOut_const k hL, avgOut_scale]; ring

lemma sh_zero (hL : 0 < Lr K b) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) (k : Fin K) :
    π.sh 0 v w k = -(π.cb * (π.τH * w none + π.σ₀ * avgOut k fun j => w (some j)))
      - π.ah * ∑ σ, v σ * (Lr K b * avgOut k (sv σ) ^ 2) := by
  have e : π.R1 0 v w k = fun j => (1 - π.κ₁) * π.rho w j - π.A * avgOut k (π.rho w)
      - ∑ σ, (π.κ₁ * Lr K b * v σ * (π.r₀ * avgOut k (sv σ))) * sv σ j := by
    funext j
    unfold R1 mE
    simp only [zero_mul, add_zero]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by ring
  have e2 : avgOut k (π.R1 0 v w k) = (1 - π.κ₁) * avgOut k (π.rho w) - π.A * avgOut k (π.rho w)
      - π.κ₁ * π.r₀ * ∑ σ, v σ * (Lr K b * avgOut k (sv σ) ^ 2) := by
    rw [e, avgOut_sub, avgOut_sub, avgOut_scale, avgOut_const k hL, avgOut_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by rw [avgOut_scale]; ring
  unfold sh
  rw [e2, avg_rho hL]
  unfold cb ah κ₁
  ring

/-- **The limit is linear** in the normal numbers and the counts. -/
theorem FF_zero (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) (t : Option (Pt K b)) :
    π.FF 0 v w t = ∑ c, π.mco t c * w c + ∑ σ, v σ * π.psi t (sv σ) := by
  have hL := Lr_pos hK hb
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  rw [Fintype.sum_option]
  cases t with
  | some i =>
    show π.YY 0 v w i = _
    unfold YY
    have e1 : π.κ₁ * Lr K b * ∑ σ, v σ * (π.BE 0 v w i.1 (sv σ) * sv σ i)
        = ∑ σ, v σ * (π.aw * (esy (2 * h + 1) i.1 (sv σ) * sv σ i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have := BE_zero hπ hL v w i.1 σ
      linear_combination v σ * sv σ i * this
    rw [sh_zero hL, e1]
    have e2 : ∑ σ, v σ * π.psi (some i) (sv σ) = -(π.ah * ∑ σ, v σ * (Lr K b * avgOut i.1 (sv σ) ^ 2))
        + ∑ σ, v σ * (π.aw * (esy (2 * h + 1) i.1 (sv σ) * sv σ i)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => by unfold psi; ring
    have e3 : ∑ j : Pt K b, π.mco (some i) (some j) * w (some j)
        = π.σ₀ * (w (some i) - π.cb * avgOut i.1 fun j => w (some j)) := by
      have a : ∀ j : Pt K b, π.mco (some i) (some j) * w (some j)
          = (if i = j then π.σ₀ * w (some j) else 0) - π.σ₀ * π.cb / Lr K b * if j.1 = i.1 then 0 else w (some j) :=
        fun j => by
          unfold mco
          by_cases h1 : i = j
          · subst h1; simp
          · by_cases h2 : j.1 = i.1
            · simp only [h1, h2, ite_true, ite_false]; ring
            · simp only [h1, h2, ite_false]; ring
      simp only [a]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
      have c : ∑ j : Pt K b, (if j.1 = i.1 then 0 else w (some j)) = ∑ j ∈ outFold K b i.1, w (some j) := by
        unfold outFold
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by by_cases h : j.1 = i.1 <;> simp [h]
      rw [c, sum_out_eq hL]
      simp only [Finset.mem_univ, ite_true]
      field_simp
    rw [e2, e3]
    unfold rho mco
    ring
  | none =>
    show π.XX 0 v w = _
    unfold XX Uk
    simp only [sh_zero hL, zero_div, zero_mul, sub_zero]
    have e1 : ∑ σ, v σ * π.psi (none : Option (Pt K b)) (sv σ)
        = -(π.ah * ((∑ k : Fin K, ∑ σ, v σ * (Lr K b * avgOut k (sv σ) ^ 2)) / K)) := by
      rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      unfold psi
      simp only [← Finset.mul_sum]; ring
    have e2 : ∑ j : Pt K b, π.mco (none : Option (Pt K b)) (some j) * w (some j)
        = -(π.cb * π.σ₀ * ((∑ k : Fin K, avgOut k fun j => w (some j)) / K)) := by
      rw [sum_avgOut hK hb, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by unfold mco; ring
    have e3 : ∀ a B : Fin K → ℝ, ∑ k, (π.τH * w none + (-(π.cb * (π.τH * w none + π.σ₀ * a k)) - π.ah * B k))
        = K * ((1 - π.cb) * π.τH * w none) - π.cb * π.σ₀ * ∑ k, a k - π.ah * ∑ k, B k := fun a B => by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, mul_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [e1, e2, e3]
    unfold mco
    generalize (∑ k : Fin K, ∑ σ, v σ * (Lr K b * avgOut k (sv σ) ^ 2)) = q1
    generalize (∑ k : Fin K, avgOut k fun j => w (some j)) = q2
    field_simp
    ring

end Prm

end OpenPrice
