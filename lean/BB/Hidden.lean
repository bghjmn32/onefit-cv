import BB.World
import BB.GaussOne
import PriceLean.Gram
/-! # The hidden loss table and its second moments -/
open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal

namespace PriceOfTable.BB

/-- Indices of the hidden coordinates: `inl (false, x)` is `ξ_x`, `inl (true, x)` is `ζ_x`, `inr
E` is `H_E`. -/
abbrev Crd (N : ℕ) := (Bool × Fin N) ⊕ Finset (Fin N)

/-- A set of parameters (public). -/
structure HPar where
  a0 : ℝ
  a1 : ℝ
  β : ℝ
  g : ℝ

section Vec
variable {N : ℕ}

/-- Coefficient vector of `ξ_x`. -/
def xiV (x : Fin N) : Crd N → ℝ := Pi.single (Sum.inl (false, x)) 1
/-- Coefficient vector of `ζ_x`. -/
def zeV (x : Fin N) : Crd N → ℝ := Pi.single (Sum.inl (true, x)) 1
/-- Coefficient vector of `H_E`. -/
def hhV (E : Finset (Fin N)) : Crd N → ℝ := Pi.single (Sum.inr E) 1

lemma xi_xi (x y : Fin N) : xiV x ⬝ᵥ xiV y = if x = y then 1 else 0 := by
  simp [xiV, Pi.single_apply, eq_comm]
lemma ze_ze (x y : Fin N) : zeV x ⬝ᵥ zeV y = if x = y then 1 else 0 := by
  simp [zeV, Pi.single_apply, eq_comm]
lemma xi_ze (x y : Fin N) : xiV x ⬝ᵥ zeV y = 0 := by simp [xiV, zeV]
lemma ze_xi (x y : Fin N) : zeV x ⬝ᵥ xiV y = 0 := by simp [xiV, zeV]
lemma xi_hh (x : Fin N) (E : Finset (Fin N)) : xiV x ⬝ᵥ hhV E = 0 := by simp [xiV, hhV]
lemma hh_xi (x : Fin N) (E : Finset (Fin N)) : hhV E ⬝ᵥ xiV x = 0 := by simp [xiV, hhV]
lemma ze_hh (x : Fin N) (E : Finset (Fin N)) : zeV x ⬝ᵥ hhV E = 0 := by simp [zeV, hhV]
lemma hh_ze (x : Fin N) (E : Finset (Fin N)) : hhV E ⬝ᵥ zeV x = 0 := by simp [zeV, hhV]
lemma hh_hh (E F : Finset (Fin N)) : hhV E ⬝ᵥ hhV F = if E = F then 1 else 0 := by
  simp [hhV, Pi.single_apply, eq_comm]

/-- Coefficient vector of the higher-order interaction term: the test point is combined with
every set of `K-1` identifiers of the training set. -/
noncomputable def tauV (K : ℕ) (A : Finset (Fin N)) (x : Fin N) : Crd N → ℝ :=
  (√(A.card.choose (K - 1)))⁻¹ • ∑ G ∈ A.powersetCard (K - 1), hhV (insert x G)

/-- Coefficient vector of the centred loss. -/
noncomputable def jayV (K : ℕ) (π : HPar) (A : Finset (Fin N)) (x : Fin N) : Crd N → ℝ :=
  π.a0 • xiV x + π.a1 • tauV K A x

/-- Coefficient vector of the training-set average `η̄_A`. -/
noncomputable def etaV (π : HPar) (A : Finset (Fin N)) : Crd N → ℝ :=
  (A.card : ℝ)⁻¹ • ∑ a ∈ A, (π.β • xiV a + π.g • zeV a)

/-- Coefficient vector of the hidden loss (minus `θ`). -/
noncomputable def lamV (K : ℕ) (π : HPar) (A : Finset (Fin N)) (x : Fin N) : Crd N → ℝ :=
  jayV K π A x + etaV π A

/-- The hidden loss table. -/
noncomputable def lam (K : ℕ) (θ : ℝ) (π : HPar) (γ : Crd N → ℝ) (A : Finset (Fin N)) (x : Fin N) : ℝ :=
  θ + lamV K π A x ⬝ᵥ γ

lemma lam_eq (K : ℕ) (θ : ℝ) (π : HPar) (γ : Crd N → ℝ) (A : Finset (Fin N)) (x : Fin N) :
    lam K θ π γ A x = θ + π.a0 * γ (Sum.inl (false, x))
      + π.a1 * ((√(A.card.choose (K - 1)))⁻¹ * ∑ G ∈ A.powersetCard (K - 1), γ (Sum.inr (insert x G)))
      + (A.card : ℝ)⁻¹ * ∑ a ∈ A, (π.β * γ (Sum.inl (false, a)) + π.g * γ (Sum.inl (true, a))) := by
  unfold lam lamV jayV tauV etaV
  simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, smul_eq_mul, xiV, zeV, hhV,
    single_one_dotProduct]
  ring

lemma measurable_lam (K : ℕ) (θ : ℝ) (π : HPar) (A : Finset (Fin N)) (x : Fin N) :
    Measurable fun γ => lam K θ π γ A x := (measurable_dot _).const_add θ

lemma tau_tau_same {K : ℕ} {A : Finset (Fin N)} (hA : K - 1 ≤ A.card) {x y : Fin N} (hx : x ∉ A)
    (hy : y ∉ A) : tauV K A x ⬝ᵥ tauV K A y = if x = y then 1 else 0 := by
  have cpos : (0 : ℝ) < A.card.choose (K - 1) := by exact_mod_cast Nat.choose_pos hA
  have hs : (√(A.card.choose (K - 1) : ℝ))⁻¹ * (√(A.card.choose (K - 1) : ℝ))⁻¹
      = (A.card.choose (K - 1) : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt cpos.le]
  have inner : ∀ G ∈ A.powersetCard (K - 1), ∑ G' ∈ A.powersetCard (K - 1),
      (if insert x G = insert y G' then (1 : ℝ) else 0) = if x = y then 1 else 0 := by
    intro G hG
    have hxG : x ∉ G := fun h => hx ((Finset.mem_powersetCard.1 hG).1 h)
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, Finset.sum_eq_single_of_mem G hG]
      · simp
      · intro G' hG' hne
        have hxG' : x ∉ G' := fun h => hx ((Finset.mem_powersetCard.1 hG').1 h)
        refine ite_eq_right fun e => hne ?_
        rw [← Finset.erase_insert hxG', ← e, Finset.erase_insert hxG]
    · rw [ite_eq_right hxy]
      refine Finset.sum_eq_zero fun G' hG' => ite_eq_right fun e => ?_
      have : x ∈ insert y G' := e ▸ Finset.mem_insert_self x G
      rcases Finset.mem_insert.1 this with t | t
      · exact hxy t
      · exact hx ((Finset.mem_powersetCard.1 hG').1 t)
  unfold tauV
  rw [smul_dotProduct, dotProduct_smul, sum_dotProduct]
  simp only [dotProduct_sum, hh_hh, smul_eq_mul]
  rw [Finset.sum_congr rfl inner, Finset.sum_const, Finset.card_powersetCard, ← mul_assoc, hs,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ cpos.ne', one_mul]

lemma xi_tau (K : ℕ) (A : Finset (Fin N)) (x y : Fin N) : xiV x ⬝ᵥ tauV K A y = 0 := by
  unfold tauV; simp [dotProduct_smul, dotProduct_sum, xi_hh]
lemma tau_xi (K : ℕ) (A : Finset (Fin N)) (x y : Fin N) : tauV K A y ⬝ᵥ xiV x = 0 := by
  rw [dotProduct_comm]; exact xi_tau _ _ _ _
lemma tau_ze (K : ℕ) (A : Finset (Fin N)) (x y : Fin N) : tauV K A y ⬝ᵥ zeV x = 0 := by
  unfold tauV; simp [smul_dotProduct, sum_dotProduct, hh_ze]

lemma jay_eta (K : ℕ) (π : HPar) (A B : Finset (Fin N)) (x : Fin N) :
    jayV K π B x ⬝ᵥ etaV π A = if x ∈ A then (A.card : ℝ)⁻¹ * (π.β * π.a0) else 0 := by
  unfold jayV etaV
  simp only [add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_sum, dotProduct_add, xi_xi,
    xi_ze, tau_xi, tau_ze, smul_eq_mul, mul_zero, add_zero, mul_ite, mul_one]
  rw [Finset.sum_ite_eq]
  split_ifs <;> ring

lemma jay_jay_same {K : ℕ} (π : HPar) {A : Finset (Fin N)} (hA : K - 1 ≤ A.card) {x y : Fin N}
    (hx : x ∉ A) (hy : y ∉ A) :
    jayV K π A x ⬝ᵥ jayV K π A y = if x = y then π.a0 ^ 2 + π.a1 ^ 2 else 0 := by
  unfold jayV
  simp only [add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_add, xi_xi, xi_tau, tau_xi,
    tau_tau_same hA hx hy, smul_eq_mul]
  split_ifs <;> ring

lemma eta_eta (π : HPar) (A B : Finset (Fin N)) :
    etaV π A ⬝ᵥ etaV π B
      = (A.card : ℝ)⁻¹ * ((B.card : ℝ)⁻¹ * ((π.β ^ 2 + π.g ^ 2) * (A ∩ B).card)) := by
  have h : ∀ a c : Fin N, (π.β • xiV a + π.g • zeV a) ⬝ᵥ (π.β • xiV c + π.g • zeV c)
      = if a = c then π.β ^ 2 + π.g ^ 2 else 0 := fun a c => by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, xi_xi, ze_ze, xi_ze,
      ze_xi, smul_eq_mul]
    split_ifs <;> ring
  unfold etaV
  rw [smul_dotProduct, dotProduct_smul, sum_dotProduct]
  simp only [dotProduct_sum, h, Finset.sum_ite_eq, smul_eq_mul]
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  ring

end Vec
end PriceOfTable.BB
