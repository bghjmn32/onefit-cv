import CVNet.Transformer.TokenNetworksUnbounded
import CVNet.Transformer.Smoothness
/-! # Families of smooth functions whose derivatives grow polynomially, uniformly over the family: closure properties

`UTemp f` (`f : Λ → E → F`) says: every `f l` is smooth and, for each order `n`, `‖Dⁿ (f l) x‖ ≤ C (1 + ‖x‖) ^ k` with `C, k` that do not depend on `l`.
This file shows that such families are closed under composition, pairing, sums, products, and that bounded constants form such a family. Hyperparameters of an
optimizer (learning rates, decay rates, moment coefficients) enter as bounded constants. -/

open Function Finset
open scoped ContDiff Nat

namespace CVNet

section
variable {Λ H : Type*} {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Re-indexing a family. -/
theorem UTemp.reindex {f : Λ → E → F} (h : UTemp f) (idx : H → Λ) : UTemp fun a => f (idx a) :=
  ⟨fun a => h.1 _, fun n => by obtain ⟨k, C, hC⟩ := h.2 n; exact ⟨k, C, fun a => hC _⟩⟩

/-- **Composition.** The family of all compositions `g l ∘ f a` is uniformly temperate. -/
theorem UTemp.comp_prod {g : Λ → E → F} {f : H → D → E} (hg : UTemp g) (hf : UTemp f) : UTemp fun q : Λ × H => g q.1 ∘ f q.2 := by
  refine ⟨fun q => (hg.1 q.1).comp (hf.1 q.2), fun n => ?_⟩
  obtain ⟨C₁, c₁, h1C, hfb⟩ := hf.unif n
  obtain ⟨C₂, c₂, h2C, hgb⟩ := hg.unif n
  refine ⟨c₁ * c₂ + c₁ * n, n ! * (C₂ * (2 * C₁) ^ c₂) * C₁ ^ n, fun q x => ?_⟩
  have hx : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hX : (1 : ℝ) ≤ (1 + ‖x‖) ^ c₁ := one_le_pow₀ hx
  have h0 : ‖f q.2 x‖ ≤ C₁ * (1 + ‖x‖) ^ c₁ := by simpa using hfb q.2 x 0 (Nat.zero_le _)
  have h1 : 1 + ‖f q.2 x‖ ≤ 2 * C₁ * (1 + ‖x‖) ^ c₁ := by nlinarith
  have hC : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i (g q.1) (f q.2 x)‖ ≤ C₂ * (2 * C₁) ^ c₂ * (1 + ‖x‖) ^ (c₁ * c₂) := fun i hi => by
    refine (hgb q.1 (f q.2 x) i hi).trans ?_
    rw [mul_assoc, pow_mul, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 _) (by linarith)
  have hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (f q.2) x‖ ≤ (C₁ * (1 + ‖x‖) ^ c₁) ^ i := fun i h1i hi =>
    (hfb q.2 x i hi).trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le h1C hX) (by omega))
  refine (norm_iteratedFDeriv_comp_le (hg.1 q.1) (hf.1 q.2) (n := n) (by exact_mod_cast le_top) x hC hD).trans (le_of_eq ?_)
  rw [mul_pow C₁, ← pow_mul (1 + ‖x‖) c₁ n, pow_add]
  ring

/-- Composition of two families with the same index. -/
theorem UTemp.comp {g : H → E → F} {f : H → D → E} (hg : UTemp g) (hf : UTemp f) : UTemp fun a x => g a (f a x) :=
  (hg.comp_prod hf).reindex fun a => (a, a)

/-- A fixed function of polynomial growth composed with a family. -/
theorem UTemp.comp_left {g : E → F} {f : H → D → E} (hg : g.HasTemperateGrowth) (hf : UTemp f) : UTemp fun a x => g (f a x) :=
  (UTemp.of_temperate (Λ := H) hg).comp hf

theorem UTemp.clm (L : E →L[ℝ] F) {f : H → D → E} (hf : UTemp f) : UTemp fun a x => L (f a x) :=
  UTemp.comp_left L.hasTemperateGrowth hf

/-- Bounded constants. -/
theorem UTemp.const_bdd {c : H → F} {C : ℝ} (hc : ∀ a, ‖c a‖ ≤ C) : UTemp fun (a : H) (_ : E) => c a := by
  refine ⟨fun a => contDiff_const, fun n => ⟨0, |C|, fun a x => ?_⟩⟩
  rw [pow_zero, mul_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [norm_iteratedFDeriv_zero]
    exact (hc a).trans (le_abs_self _)
  · rw [iteratedFDeriv_const_of_ne hn.ne']
    simp

/-- Pairing. -/
theorem UTemp.prodMk {f : H → D → E} {g : H → D → F} (hf : UTemp f) (hg : UTemp g) : UTemp fun a x => (f a x, g a x) := by
  refine ⟨fun a => (hf.1 a).prodMk (hg.1 a), fun n => ?_⟩
  obtain ⟨C₁, c₁, h1C, h1⟩ := hf.unif n
  obtain ⟨C₂, c₂, h2C, h2⟩ := hg.unif n
  refine ⟨max c₁ c₂, max C₁ C₂, fun a x => ?_⟩
  have hx : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  rw [iteratedFDeriv_prodMk ((hf.1 a).contDiffAt) ((hg.1 a).contDiffAt) (i := n) (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.opNorm_prod _ _).le.trans (max_le ?_ ?_)
  · exact (h1 a x n le_rfl).trans (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hx (le_max_left _ _)) (by positivity) (by positivity))
  · exact (h2 a x n le_rfl).trans (mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hx (le_max_right _ _)) (by positivity) (by positivity))

theorem UTemp.fst {f : H → D → E × F} (hf : UTemp f) : UTemp fun a x => (f a x).1 := hf.clm (ContinuousLinearMap.fst ℝ E F)

theorem UTemp.snd {f : H → D → E × F} (hf : UTemp f) : UTemp fun a x => (f a x).2 := hf.clm (ContinuousLinearMap.snd ℝ E F)

theorem UTemp.add {f g : H → D → E} (hf : UTemp f) (hg : UTemp g) : UTemp fun a x => f a x + g a x :=
  (hf.prodMk hg).clm (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)

theorem UTemp.sub {f g : H → D → E} (hf : UTemp f) (hg : UTemp g) : UTemp fun a x => f a x - g a x :=
  (hf.prodMk hg).clm (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)

theorem UTemp.neg {f : H → D → E} (hf : UTemp f) : UTemp fun a x => -f a x := hf.clm (-ContinuousLinearMap.id ℝ E)

theorem UTemp.smul {f : H → D → ℝ} {g : H → D → E} (hf : UTemp f) (hg : UTemp g) : UTemp fun a x => f a x • g a x := by
  have h : (fun p : ℝ × E => p.1 • p.2).HasTemperateGrowth :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasTemperateGrowth.fun_smul (ContinuousLinearMap.snd ℝ ℝ E).hasTemperateGrowth
  exact UTemp.comp_left h (hf.prodMk hg)

theorem UTemp.mul {f g : H → D → ℝ} (hf : UTemp f) (hg : UTemp g) : UTemp fun a x => f a x * g a x := hf.smul hg

theorem UTemp.sum {κ : Type*} (s : Finset κ) {f : κ → H → D → E} (hf : ∀ i ∈ s, UTemp (f i)) : UTemp fun a x => ∑ i ∈ s, f i a x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact UTemp.const_bdd (C := 0) fun _ => by simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- A family of vectors is uniformly temperate when each coordinate is. -/
theorem UTemp.euclid {ι : Type*} [Fintype ι] {f : ι → H → D → ℝ} (hf : ∀ i, UTemp (f i)) :
    UTemp fun a x => (WithLp.toLp 2 fun i => f i a x : EuclideanSpace ℝ ι) := by
  classical
  have h : (fun a x => (WithLp.toLp 2 fun i => f i a x : EuclideanSpace ℝ ι))
      = fun a x => ∑ i, f i a x • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ ι) := by
    funext a x
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h]
  exact UTemp.sum _ fun i _ => (hf i).smul (UTemp.const_bdd (C := 1) fun _ => by simp)

theorem UTemp.coord {ι : Type*} [Fintype ι] {f : H → D → EuclideanSpace ℝ ι} (hf : UTemp f) (i : ι) : UTemp fun a x => f a x i :=
  hf.clm (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)

/-- The inverse square root `1 / √(δ + ∑ᵢ fᵢ²)`, `δ > 0`. -/
theorem UTemp.inv_sqrt {κ : Type*} [Fintype κ] {δ : ℝ} (hδ : 0 < δ) {f : κ → H → D → ℝ} (hf : ∀ i, UTemp (f i)) :
    UTemp fun a x => (√(δ + ∑ i, f i a x ^ 2))⁻¹ := by
  have h1 : (fun y : EuclideanSpace ℝ κ => (δ + ∑ i, y i ^ 2) ^ (-(1 / 2) : ℝ)).HasTemperateGrowth :=
    tok_temperate_rpow hδ _ univ fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ κ →L[ℝ] ℝ).hasTemperateGrowth
  have h2 := UTemp.comp_left h1 (UTemp.euclid hf)
  have h3 : (fun a x => (√(δ + ∑ i, f i a x ^ 2))⁻¹)
      = fun a x => (δ + ∑ i, (WithLp.toLp 2 fun i => f i a x : EuclideanSpace ℝ κ) i ^ 2) ^ (-(1 / 2) : ℝ) := by
    funext a x
    have h4 : 0 ≤ ∑ i, f i a x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
  rw [h3]
  exact h2

end

end CVNet
