import OpenInterp.Signs
/-! # The covariance matrix of the limit experiment

`H_k = S_k sinh(s S_k)` and `W_i = sinh(s S_k) σ_i` for a point `i` of fold `k`, where `S_k` is the sum of the signs over the
training points of fold `k`. All covariances are taken over a uniform sign pattern. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

namespace CovC
section Pattern
variable {K b : ℕ}

/-- `H_k = S_k sinh(s S_k)`. -/
noncomputable def HI (s : ℝ) (k : Fin K) (σ : Typ K b) : ℝ := So k σ * Real.sinh (s * So k σ)
/-- `W_i = sinh(s S_k) σ_i`, `k` the fold of `i`. -/
noncomputable def WI (s : ℝ) (i : Pt K b) (σ : Typ K b) : ℝ := Real.sinh (s * So i.1 σ) * sv σ i

/-- A function of the training points of fold `k` times the sign of a point of fold `k` has average `0`. -/
lemma Av_out_mul (i : Pt K b) (f : ℝ → ℝ) : Av (fun σ : Typ K b => f (So i.1 σ) * sv σ i) = 0 :=
  Av_flip i (fun s => f (∑ j ∈ outFold K b i.1, s j)) fun s s' hs => by
    have : ∑ j ∈ outFold K b i.1, s j = ∑ j ∈ outFold K b i.1, s' j :=
      Finset.sum_congr rfl fun j hj => hs j fun e => mem_outFold.1 hj (by rw [e])
    simp only [this]

lemma Av_WI (s : ℝ) (i : Pt K b) : Av (WI s i) = 0 := Av_out_mul i fun x => Real.sinh (s * x)

/-- `Var W_i = (cosh^L 2s - 1)/2`. -/
lemma acov_WI_self (s : ℝ) (i : Pt K b) : acov (WI s i) (WI s i) = (Real.cosh (2 * s) ^ ((K - 1) * b) - 1) / 2 := by
  unfold acov
  rw [Av_WI s i, mul_zero, sub_zero, ← Av_sinh_sq s i.1]
  congr 1
  funext σ
  have := sv_sq σ i
  unfold WI
  linear_combination Real.sinh (s * So i.1 σ) ^ 2 * this

/-- Two points of one fold are uncorrelated. -/
lemma acov_WI_same (s : ℝ) {i j : Pt K b} (h : i.1 = j.1) (hij : i ≠ j) : acov (WI s i) (WI s j) = 0 := by
  have z := Av_flip i (fun v : Pt K b → ℝ => Real.sinh (s * ∑ a ∈ outFold K b i.1, v a) ^ 2 * v j) fun v v' hv => by
    have h1 : ∑ a ∈ outFold K b i.1, v a = ∑ a ∈ outFold K b i.1, v' a :=
      Finset.sum_congr rfl fun a ha => hv a fun e => mem_outFold.1 ha (by rw [e])
    simp only [h1, hv j (Ne.symm hij)]
  unfold acov
  rw [Av_WI s i, zero_mul, sub_zero, ← z]
  congr 1
  funext σ
  unfold WI
  rw [← h]
  show Real.sinh (s * So i.1 σ) * sv σ i * (Real.sinh (s * So i.1 σ) * sv σ j) = Real.sinh (s * So i.1 σ) ^ 2 * sv σ j * sv σ i
  ring

lemma tanh_mul_cosh_pow (s : ℝ) {r : ℕ} (hr : 2 ≤ r) :
    Real.tanh s ^ 2 * Real.cosh s ^ r = Real.sinh s ^ 2 * Real.cosh s ^ (r - 2) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  have := (Real.cosh_pos s).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Nat.add_sub_cancel, pow_add]
  field_simp

/-- `Γ_n`: covariance of `W_i` and `W_j` for points of different folds. -/
noncomputable def GI (K b : ℕ) (s : ℝ) : ℝ :=
  Real.sinh s ^ 2 * Real.cosh s ^ (2 * b - 2) * (Real.cosh (2 * s) ^ ((K - 2) * b) + 1) / 2

lemma acov_WI_diff (s : ℝ) {i j : Pt K b} (h : i.1 ≠ j.1) : acov (WI s i) (WI s j) = GI K b s := by
  have hb : 1 ≤ b := by have := i.2.2; omega
  have hij : i ≠ j := fun e => h (by rw [e])
  unfold acov
  rw [Av_WI s i, zero_mul, sub_zero]
  have e : (fun σ : Typ K b => WI s i σ * WI s j σ)
      = fun σ => sv σ i * sv σ j * (Real.sinh (s * So i.1 σ) * Real.sinh (s * So j.1 σ)) := by
    funext σ; unfold WI; ring
  have t := tanh_mul_cosh_pow s (r := 2 * b) (by omega)
  rw [e, Av_pair s h]
  unfold od GI
  simp only [hij, h, Ne.symm h, ite_true, ite_false, mul_zero, mul_one, zero_add, add_zero, zero_sub, sub_zero,
    Real.tanh_neg]
  linear_combination (1 / 2 * (Real.cosh (2 * s) ^ ((K - 2) * b) + 1)) * t

/-- `χ_n`: covariance of `H_k` and `W_j` for a point `j` outside fold `k`. -/
noncomputable def XI (K b : ℕ) (s : ℝ) : ℝ :=
  Real.cosh s ^ (2 * b) * (Real.cosh (2 * s) ^ ((K - 2) * b) - 1) / 2
    + mr K b * (Real.sinh s ^ 2 * Real.cosh s ^ (2 * b) * Real.cosh (2 * s) ^ ((K - 2) * b - 1))
    + ((b : ℝ) - 1) * (Real.sinh s ^ 2 * Real.cosh s ^ (2 * b - 2) * (Real.cosh (2 * s) ^ ((K - 2) * b) - 1)) / 2

/-- `H_k` and a point of fold `k` are uncorrelated. -/
lemma acov_HI_WI_same (s : ℝ) (i : Pt K b) : acov (HI s i.1) (WI s i) = 0 := by
  unfold acov
  rw [Av_WI s i, mul_zero, sub_zero]
  have h := Av_out_mul i fun x => x * Real.sinh (s * x) * Real.sinh (s * x)
  rw [← h]
  congr 1
  funext σ; unfold HI WI; ring

/-- Sum over the training points of fold `k` of a function that has one value on fold `l` and another elsewhere. -/
lemma sum_out_two {k l : Fin K} (h : k ≠ l) (x y : ℝ) :
    ∑ a ∈ outFold K b k, (if a.1 = l then x else y) = b * x + mr K b * y := by
  have hK : 2 ≤ K := by
    have h1 := k.2; have h2 := l.2
    by_contra hh
    exact h (Fin.ext (by omega))
  have e : ∀ a : Pt K b, (if a.1 = l then x else y) = y + if a.1 = l then x - y else 0 := fun a => by
    by_cases ha : a.1 = l <;> simp [ha]
  have c : (((K - 1) * b : ℕ) : ℝ) = b + mr K b := by
    obtain ⟨j, rfl⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
    unfold mr
    simp only [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]; push_cast; ring
  have d : ∑ a ∈ outFold K b k, (if a.1 = l then x - y else 0) = b * (x - y) := by
    unfold outFold
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single l]
    · simp [Ne.symm h]; ring
    · intro f _ hf; simp [hf]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  simp only [e]
  rw [Finset.sum_add_distrib, d, Finset.sum_const, card_outFold, nsmul_eq_mul, c]
  ring

lemma acov_HI_WI_diff (s : ℝ) (hK : 3 ≤ K) {k : Fin K} {j : Pt K b} (h : k ≠ j.1) : acov (HI s k) (WI s j) = XI K b s := by
  have hb : 1 ≤ b := by have := j.2.2; omega
  have hm : 1 ≤ (K - 2) * b := Nat.mul_pos (by omega) (by omega)
  unfold acov
  rw [Av_WI s j, mul_zero, sub_zero]
  have e : (fun σ : Typ K b => HI s k σ * WI s j σ)
      = fun σ => ∑ a ∈ outFold K b k, sv σ a * sv σ j * (Real.sinh (s * So k σ) * Real.sinh (s * So j.1 σ)) := by
    funext σ
    unfold HI WI
    rw [show So k σ * Real.sinh (s * So k σ) * (Real.sinh (s * So j.1 σ) * sv σ j)
      = So k σ * (sv σ j * (Real.sinh (s * So k σ) * Real.sinh (s * So j.1 σ))) by ring]
    conv_lhs => arg 1; unfold So
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e, Av_sum]
  simp only [Av_pair s h]
  set P : ℝ := Real.cosh (2 * s) ^ ((K - 2) * b) * Real.cosh s ^ (2 * b) with hP
  set Q : ℝ := Real.cosh s ^ (2 * b) with hQ
  have t1 : Real.tanh (s * od k j + s * od j.1 j) = Real.tanh s := by unfold od; simp [Ne.symm h]
  have t2 : Real.tanh (s * od k j - s * od j.1 j) = Real.tanh s := by unfold od; simp [Ne.symm h]
  rw [t1, t2]
  have f : ∀ a ∈ outFold K b k,
      1 / 2 * ((if a = j then 1 else Real.tanh (s * od k a + s * od j.1 a) * Real.tanh s) * P)
        - 1 / 2 * ((if a = j then 1 else Real.tanh (s * od k a - s * od j.1 a) * Real.tanh s) * Q)
      = (if a.1 = j.1 then 1 / 2 * (Real.tanh s ^ 2 * (P - Q)) else 1 / 2 * (Real.tanh (2 * s) * Real.tanh s * P))
        + if a = j then 1 / 2 * (P - Q) - 1 / 2 * (Real.tanh s ^ 2 * (P - Q)) else 0 := fun a ha => by
    have hak : a.1 ≠ k := mem_outFold.1 ha
    by_cases h1 : a = j
    · subst h1; simp only [ite_true]; ring
    · by_cases h2 : a.1 = j.1
      · have o1 : od k a = 1 := by unfold od; simp [hak]
        have o2 : od j.1 a = 0 := by unfold od; simp [h2]
        simp only [h1, h2, o1, o2, ite_true, ite_false, mul_one, mul_zero, add_zero, sub_zero]; ring
      · have o1 : od k a = 1 := by unfold od; simp [hak]
        have o2 : od j.1 a = 1 := by unfold od; simp [h2]
        simp only [h1, h2, o1, o2, ite_false, mul_one, sub_self, Real.tanh_zero, zero_mul, mul_zero, add_zero, sub_zero]
        rw [two_mul]
  rw [Finset.sum_congr rfl f, Finset.sum_add_distrib, sum_out_two h, Finset.sum_ite_eq',
    ite_eq_left (mem_outFold.2 (Ne.symm h))]
  have t := tanh_mul_cosh_pow s (r := 2 * b) (by omega)
  have c0 := (Real.cosh_pos s).ne'
  have c2 := (Real.cosh_pos (2 * s)).ne'
  have u : Real.tanh (2 * s) * Real.tanh s * P
      = 2 * (Real.sinh s ^ 2 * Real.cosh s ^ (2 * b) * Real.cosh (2 * s) ^ ((K - 2) * b - 1)) := by
    rw [hP, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul]
    obtain ⟨q, hq⟩ : ∃ q, (K - 2) * b = q + 1 := ⟨(K - 2) * b - 1, by omega⟩
    rw [hq, Nat.add_sub_cancel, pow_succ]
    field_simp
    rw [hQ]
  rw [u]
  unfold XI
  rw [hP, ← hQ]
  linear_combination (1 / 2 * ((b : ℝ) - 1) * (Real.cosh (2 * s) ^ ((K - 2) * b) - 1)) * t

/-! ### Variance and covariance of the `H_k` -/

/-- Averages over patterns do not change when the points are permuted. -/
lemma Av_perm (e : Pt K b ≃ Pt K b) (φ : Typ K b → ℝ) : Av (fun σ : Typ K b => φ (σ ∘ e)) = Av φ := by
  unfold Av
  congr 1
  exact Equiv.sum_comp (Equiv.arrowCongr e.symm (Equiv.refl Bool)) φ

/-- Permutation of the folds. -/
def pf (ρ : Equiv.Perm (Fin K)) : Pt K b ≃ Pt K b := Equiv.prodCongr ρ (Equiv.refl _)

lemma So_perm (ρ : Equiv.Perm (Fin K)) (k : Fin K) (σ : Typ K b) : So k (σ ∘ pf ρ) = So (ρ k) σ := by
  unfold So
  refine Finset.sum_equiv (pf ρ) (fun j => ?_) fun j _ => rfl
  rw [mem_outFold, mem_outFold]
  exact (ρ.injective.ne_iff (x := j.1) (y := k)).symm

lemma acov_HI_perm (s : ℝ) (ρ : Equiv.Perm (Fin K)) (k l : Fin K) :
    acov (HI (b := b) s k) (HI s l) = acov (HI (b := b) s (ρ k)) (HI s (ρ l)) := by
  have e : ∀ k, (fun σ : Typ K b => HI s k (σ ∘ pf ρ)) = HI s (ρ k) := fun k => by
    funext σ; unfold HI; rw [So_perm]
  unfold acov
  have a1 := Av_perm (pf (b := b) ρ) fun σ => HI s k σ * HI s l σ
  have a2 := Av_perm (pf (b := b) ρ) (HI s k)
  have a3 := Av_perm (pf (b := b) ρ) (HI s l)
  rw [← a1, ← a2, ← a3, e, e]
  simp only [← e]

/-- Two different folds can be moved to any two different folds. -/
lemma exists_perm {k l k' l' : Fin K} (h : k ≠ l) (h' : k' ≠ l') : ∃ ρ : Equiv.Perm (Fin K), ρ k = k' ∧ ρ l = l' := by
  have h1 : Equiv.swap k k' l ≠ k' := fun e => by
    have := (Equiv.swap k k').injective (e.trans (Equiv.swap_apply_left k k').symm)
    exact h this.symm
  refine ⟨(Equiv.swap k k').trans (Equiv.swap (Equiv.swap k k' l) l'), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) h']
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- `V_H`: variance of `H_k` (the same for all folds). -/
noncomputable def VI (K b : ℕ) (s : ℝ) : ℝ := (∑ k : Fin K, acov (HI (b := b) s k) (HI s k)) / K
/-- `C_H`: covariance of `H_k` and `H_l` for `k ≠ l` (the same for all pairs). -/
noncomputable def CI (K b : ℕ) (s : ℝ) : ℝ :=
  (∑ k : Fin K, ∑ l : Fin K, if k = l then 0 else acov (HI (b := b) s k) (HI s l)) / (K * ((K : ℝ) - 1))

lemma acov_HI (s : ℝ) (k l : Fin K) : acov (HI (b := b) s k) (HI s l) = if k = l then VI K b s else CI K b s := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast (Nat.zero_le _).trans_lt k.2
  by_cases h : k = l
  · subst h
    rw [ite_eq_left rfl]
    unfold VI
    have e : ∀ k' : Fin K, acov (HI (b := b) s k') (HI s k') = acov (HI (b := b) s k) (HI s k) := fun k' => by
      rw [acov_HI_perm s (Equiv.swap k' k), Equiv.swap_apply_left]
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ K0.ne']
  · rw [ite_eq_right h]
    have K2 : (2 : ℝ) ≤ K := by
      have h1 := k.2; have h2 := l.2
      have : 2 ≤ K := by
        by_contra hh
        exact h (Fin.ext (by omega))
      exact_mod_cast this
    unfold CI
    have e : ∀ k' l' : Fin K, (if k' = l' then 0 else acov (HI (b := b) s k') (HI s l'))
        = acov (HI (b := b) s k) (HI s l) - if k' = l' then acov (HI (b := b) s k) (HI s l) else 0 := fun k' l' => by
      by_cases hh : k' = l'
      · simp [hh]
      · obtain ⟨ρ, r1, r2⟩ := exists_perm hh h
        rw [ite_eq_right hh, ite_eq_right hh, acov_HI_perm s ρ, r1, r2, sub_zero]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have K1 : (K : ℝ) - 1 ≠ 0 := by linarith
    field_simp

lemma acov_self_nonneg (φ : Typ K b → ℝ) : 0 ≤ acov φ φ := by
  have h : Av (fun σ => (φ σ + -Av φ) * (φ σ + -Av φ)) = acov φ φ := by
    have e : ∀ σ, (φ σ + -Av φ) * (φ σ + -Av φ) = φ σ * φ σ + (-(2 * Av φ) * φ σ + Av φ * Av φ) := fun σ => by ring
    simp only [e]
    rw [Av_add, Av_add, Av_mul_left, Av_const]; unfold acov; ring
  rw [← h]
  unfold Av
  exact div_nonneg (Finset.sum_nonneg fun σ _ => mul_self_nonneg _) card_Typ_pos.le

lemma VI_nonneg (s : ℝ) : 0 ≤ VI K b s := by
  unfold VI; exact div_nonneg (Finset.sum_nonneg fun k _ => acov_self_nonneg _) (Nat.cast_nonneg _)

/-- `C_H ≤ V_H`. -/
lemma CI_le_VI (hK : 2 ≤ K) (s : ℝ) : CI K b s ≤ VI K b s := by
  let k : Fin K := ⟨0, by omega⟩
  let l : Fin K := ⟨1, by omega⟩
  have h : k ≠ l := fun e => by simp [k, l] at e
  have h1 := acov_self_nonneg fun σ : Typ K b => HI s k σ + -1 * HI s l σ
  rw [acov_add_left, acov_add_right, acov_add_right, acov_mul_left, acov_mul_left, acov_mul_right, acov_mul_right,
    acov_HI, acov_HI, acov_HI, acov_HI, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h, ite_eq_right (Ne.symm h)] at h1
  linarith

/-- Scaled sums over patterns are covariances. -/
lemma sum_scaled (f g : Typ K b → ℝ) :
    ∑ σ : Typ K b, (√(Fintype.card (Typ K b) : ℝ))⁻¹ * (f σ - Av f) * ((√(Fintype.card (Typ K b) : ℝ))⁻¹ * (g σ - Av g)) = acov f g := by
  have hN := card_Typ_pos (K := K) (b := b)
  set N : ℝ := (Fintype.card (Typ K b) : ℝ) with hNd
  have hs : (√N)⁻¹ * (√N)⁻¹ = N⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hN.le]
  have A1 : ∀ φ : Typ K b → ℝ, N⁻¹ * ∑ σ, φ σ = Av φ := fun φ => by unfold Av; rw [← hNd]; field_simp
  have e : ∀ σ : Typ K b, (√N)⁻¹ * (f σ - Av f) * ((√N)⁻¹ * (g σ - Av g))
      = N⁻¹ * (f σ * g σ + (-Av g * f σ + (-Av f * g σ + Av f * Av g))) := fun σ => by
    rw [← hs]; ring
  simp only [e]
  rw [← Finset.mul_sum, A1, Av_add, Av_add, Av_add, Av_mul_left, Av_mul_left, Av_const]
  unfold acov
  ring

end Pattern
end CovC

open CovC

/-! ## The covariances of the limit -/

namespace IPrm
variable {π : IPrm} {K b : ℕ}

/-- Covariance matrix of the limit. -/
noncomputable def gramC (π : IPrm) (s t : Option (Pt K b)) : ℝ :=
  ∑ c, π.mco s c * π.mco t c + acov (fun σ : Typ K b => π.psi s (sv σ)) fun σ => π.psi t (sv σ)

lemma uu_mulC (s t : Option (Pt K b)) : ∑ c, π.uu s c * π.uu t c = π.gramC s t := by
  rw [Fintype.sum_sum_type]
  unfold gramC
  rw [add_comm]
  congr 1
  exact sum_scaled (fun σ : Typ K b => π.psi s (sv σ)) fun σ => π.psi t (sv σ)

lemma psi_someC (i : Pt K b) : (fun σ : Typ K b => π.psi (some i) (sv σ))
    = fun σ => π.θ * WI π.s₀ i σ + -(π.g1 K b * π.θ / Lr K b) * HI π.s₀ i.1 σ := by
  funext σ
  show π.θ * (Real.sinh (π.s₀ * So i.1 σ) * sv σ i) - π.g1 K b * π.θ / Lr K b * (So i.1 σ * Real.sinh (π.s₀ * So i.1 σ)) = _
  unfold HI WI; ring

lemma psi_noneC : (fun σ : Typ K b => π.psi (none : Option (Pt K b)) (sv σ))
    = fun σ => -(π.g1 K b * π.θ / Lr K b / K) * ∑ k, HI π.s₀ k σ := by
  funext σ
  show -(π.g1 K b * π.θ / Lr K b * ((∑ k : Fin K, HI π.s₀ k σ) / K)) = _
  ring

lemma acov_psi_someC (hK : 3 ≤ K) (i j : Pt K b) :
    acov (fun σ : Typ K b => π.psi (some i) (sv σ)) (fun σ => π.psi (some j) (sv σ))
      = if i.1 = j.1 then (π.g1 K b * π.θ / Lr K b) ^ 2 * VI K b π.s₀ + (if i = j then π.θ ^ 2 * π.En K b else 0)
        else π.θ ^ 2 * GI K b π.s₀ - 2 * (π.g1 K b * π.θ / Lr K b) * π.θ * XI K b π.s₀
          + (π.g1 K b * π.θ / Lr K b) ^ 2 * CI K b π.s₀ := by
  rw [psi_someC, psi_someC, acov_add_left, acov_add_right, acov_add_right, acov_mul_left, acov_mul_left, acov_mul_left,
    acov_mul_left, acov_mul_right, acov_mul_right, acov_mul_right, acov_mul_right, acov_comm (WI π.s₀ i) (HI π.s₀ j.1),
    acov_HI]
  by_cases h : i.1 = j.1
  · have a1 := acov_HI_WI_same π.s₀ i
    have a2 := acov_HI_WI_same π.s₀ j
    rw [h] at a1
    rw [← h] at a2
    rw [ite_eq_left h, ite_eq_left h, a1, a2]
    by_cases hij : i = j
    · subst hij
      rw [acov_WI_self, ite_eq_left rfl]
      unfold En c2; ring
    · rw [ite_eq_right hij, acov_WI_same π.s₀ h hij]; ring
  · rw [ite_eq_right h, ite_eq_right h, acov_WI_diff π.s₀ h, acov_HI_WI_diff π.s₀ hK h,
      acov_HI_WI_diff π.s₀ hK (Ne.symm h)]
    ring

lemma sum_acov_HI_WI (hK : 3 ≤ K) (s : ℝ) (j : Pt K b) :
    ∑ k, acov (HI s k) (WI s j) = ((K : ℝ) - 1) * XI K b s := by
  have e : ∀ k : Fin K, acov (HI s k) (WI s j) = XI K b s - if k = j.1 then XI K b s else 0 := fun k => by
    by_cases h : k = j.1
    · subst h; rw [acov_HI_WI_same, ite_eq_left rfl, sub_self]
    · rw [acov_HI_WI_diff s hK h, ite_eq_right h, sub_zero]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

lemma sum_acov_HI (s : ℝ) (l : Fin K) :
    ∑ k, acov (HI (b := b) s k) (HI s l) = VI K b s + ((K : ℝ) - 1) * CI K b s := by
  have e : ∀ k : Fin K, acov (HI (b := b) s k) (HI s l) = CI K b s + if k = l then VI K b s - CI K b s else 0 := fun k => by
    rw [acov_HI]; by_cases h : k = l <;> simp [h]
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

lemma acov_psi_noneC (hK : 3 ≤ K) (j : Pt K b) :
    acov (fun σ : Typ K b => π.psi (none : Option (Pt K b)) (sv σ)) (fun σ => π.psi (some j) (sv σ))
      = (π.g1 K b * π.θ / Lr K b) ^ 2 * (VI K b π.s₀ + ((K : ℝ) - 1) * CI K b π.s₀) / K
        - π.g1 K b * π.θ / Lr K b * π.θ * (((K : ℝ) - 1) * XI K b π.s₀) / K := by
  rw [psi_noneC, psi_someC, acov_mul_left, acov_add_right, acov_mul_right, acov_mul_right, acov_sum_left, acov_sum_left,
    sum_acov_HI_WI hK, sum_acov_HI]
  ring

lemma acov_psi_noneC' (hK : 3 ≤ K) :
    acov (fun σ : Typ K b => π.psi (none : Option (Pt K b)) (sv σ)) (fun σ => π.psi (none : Option (Pt K b)) (sv σ))
      = (π.g1 K b * π.θ / Lr K b) ^ 2 * (VI K b π.s₀ + ((K : ℝ) - 1) * CI K b π.s₀) / K := by
  have K0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  rw [psi_noneC, acov_mul_left, acov_mul_right, acov_sum_right]
  simp only [acov_sum_left, sum_acov_HI, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  generalize π.g1 K b * π.θ / Lr K b = q
  field_simp

/-! ### The part of the normal numbers -/

/-- The coefficients of the normal numbers have the same form as in the two-step theorem, with `g₁` in place of `c̄`. -/
lemma mco_prmC (t c : Option (Pt K b)) :
    π.mco t c = (⟨1, π.g1 K b, 0, π.σ₀, π.τH, fun _ => 1⟩ : Prm 0).mco t c := by
  have e : (⟨1, π.g1 K b, 0, π.σ₀, π.τH, fun _ => 1⟩ : Prm 0).cb = π.g1 K b := by
    show π.g1 K b * (2 - 1) = _; ring
  cases t <;> cases c <;> simp only [mco, Prm.mco, e]

lemma mco_some_someC (hK : 2 ≤ K) (hb : 1 ≤ b) (i j : Pt K b) :
    ∑ a : Pt K b, π.mco (some i) (some a) * π.mco (some j) (some a)
      = π.σ₀ ^ 2 * ((if i = j then 1 else 0) + if i.1 = j.1 then π.g1 K b ^ 2 / Lr K b
        else -(2 * π.g1 K b / Lr K b) + π.g1 K b ^ 2 * mr K b / Lr K b ^ 2) := by
  have h := Prm.mco_some_some (π := (⟨1, π.g1 K b, 0, π.σ₀, π.τH, fun _ => 1⟩ : Prm 0)) hK hb i j
  have e : (⟨1, π.g1 K b, 0, π.σ₀, π.τH, fun _ => 1⟩ : Prm 0).cb = π.g1 K b := by
    show π.g1 K b * (2 - 1) = _; ring
  rw [e] at h
  simp only [mco_prmC]
  exact h

lemma mco_none_someC (hK : 2 ≤ K) (hb : 1 ≤ b) (j : Pt K b) :
    ∑ a : Pt K b, π.mco none (some a) * π.mco (some j) (some a) = -(π.σ₀ ^ 2 * π.g1 K b * (1 - π.g1 K b) / (K * b)) := by
  have h := Prm.mco_none_some (π := (⟨1, π.g1 K b, 0, π.σ₀, π.τH, fun _ => 1⟩ : Prm 0)) hK hb j
  have e : (⟨1, π.g1 K b, 0, π.σ₀, π.τH, fun _ => 1⟩ : Prm 0).cb = π.g1 K b := by
    show π.g1 K b * (2 - 1) = _; ring
  rw [e] at h
  simp only [mco_prmC]
  exact h

lemma mco_none_noneC (hK : 2 ≤ K) (hb : 1 ≤ b) :
    ∑ a : Pt K b, π.mco none (some a) * π.mco none (some a) = π.σ₀ ^ 2 * π.g1 K b ^ 2 / (K * b) := by
  have h := Prm.mco_none_none (π := (⟨1, π.g1 K b, 0, π.σ₀, π.τH, fun _ => 1⟩ : Prm 0)) hK hb
  have e : (⟨1, π.g1 K b, 0, π.σ₀, π.τH, fun _ => 1⟩ : Prm 0).cb = π.g1 K b := by
    show π.g1 K b * (2 - 1) = _; ring
  rw [e] at h
  simp only [mco_prmC]
  exact h

/-! ### The matrix -/

/-- The calibration `(★)` as an equation between the constants. -/
def StarEq (π : IPrm) (K b : ℕ) : Prop :=
  π.σ₀ ^ 2 * (2 * π.g1 K b + π.g1 K b ^ 2 / ((K : ℝ) - 1)) / Lr K b
    = π.θ ^ 2 * (GI K b π.s₀ - 2 * π.g1 K b * XI K b π.s₀ / Lr K b
      - π.g1 K b ^ 2 * (VI K b π.s₀ - CI K b π.s₀) / Lr K b ^ 2)

/-- `β`: the common covariance of the held-out residuals. -/
noncomputable def bet (π : IPrm) (K b : ℕ) : ℝ := (1 - π.g1 K b) ^ 2 * π.τH ^ 2 + π.g1 K b ^ 2 * π.σ₀ ^ 2 / Lr K b
  + (π.g1 K b * π.θ / Lr K b) ^ 2 * VI K b π.s₀
/-- `ϖ`: covariance of (average of the table) - (target) with any entry of the table. -/
noncomputable def vpi (π : IPrm) (K b : ℕ) : ℝ := ((1 - π.g1 K b) * π.σ₀ ^ 2
  + π.θ ^ 2 * (π.En K b + Lr K b * GI K b π.s₀ - π.g1 K b * XI K b π.s₀)) / (K * b)
/-- `γ = 1 - ϖ / (D/n + β)`. -/
noncomputable def gam (π : IPrm) (K b : ℕ) : ℝ := 1 - π.vpi K b / (π.D K b / (K * b) + π.bet K b)
/-- `s² = (D + C)/n - ϖ² / (D/n + β)`. -/
noncomputable def ss (π : IPrm) (K b : ℕ) : ℝ :=
  (π.D K b + π.C K b) / (K * b) - π.vpi K b ^ 2 / (π.D K b / (K * b) + π.bet K b)

/-- Covariance of two held-out residuals, before `(★)` is used. -/
lemma gramC_some_some' (hK : 3 ≤ K) (hb : 1 ≤ b) (i j : Pt K b) :
    π.gramC (some i) (some j) = if i.1 = j.1 then π.bet K b + (if i = j then π.D K b else 0)
      else π.bet K b + (π.θ ^ 2 * (GI K b π.s₀ - 2 * π.g1 K b * XI K b π.s₀ / Lr K b
        - π.g1 K b ^ 2 * (VI K b π.s₀ - CI K b π.s₀) / Lr K b ^ 2)
          - π.σ₀ ^ 2 * (2 * π.g1 K b + π.g1 K b ^ 2 / ((K : ℝ) - 1)) / Lr K b) := by
  have hK2 : 2 ≤ K := by omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  unfold gramC
  rw [Fintype.sum_option, mco_some_someC hK2 hb, acov_psi_someC hK]
  show (1 - π.g1 K b) * π.τH * ((1 - π.g1 K b) * π.τH) + _ + _ = _
  unfold bet D
  by_cases h : i.1 = j.1
  · simp only [h, ite_true]
    by_cases hij : i = j
    · simp only [hij, ite_true]; ring
    · simp only [hij, ite_false]; ring
  · have hij : i ≠ j := fun e => h (by rw [e])
    simp only [h, hij, ite_false]
    rw [Prm.Lr_eq hK2, Prm.mr_eq hK2]
    field_simp
    ring

/-- Two held-out residuals: covariance `β`, plus `D` on the diagonal. This is where `(★)` enters. -/
theorem gramC_some_some (hs : π.StarEq K b) (hK : 3 ≤ K) (hb : 1 ≤ b) (i j : Pt K b) :
    π.gramC (some i) (some j) = π.bet K b + if i = j then π.D K b else 0 := by
  rw [gramC_some_some' hK hb]
  unfold StarEq at hs
  by_cases h : i.1 = j.1
  · rw [ite_eq_left h]
  · have hij : i ≠ j := fun e => h (by rw [e])
    rw [ite_eq_right h, ite_eq_right hij, hs, sub_self]

end IPrm
end OpenInterp
