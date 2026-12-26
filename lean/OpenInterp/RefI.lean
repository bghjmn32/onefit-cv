import OpenInterp.CovI
/-! # The limit experiment is the reference experiment

For constants that satisfy `Valid` and the calibration `(★)` the vector (table, target) in the limit has the covariance
`β + D 1{i = j}` between two held-out residuals and the same covariance between the target and every residual. So its law is
that of the easy family's table together with a target that keeps an independent normal part of variance `s² > 0`. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

/-! ## A Gaussian vector with this covariance -/

namespace CovC
section General
variable {K b : ℕ} {κ : Type*} [Fintype κ]

/-- Coefficients of the reference law. -/
noncomputable def refI (β D γ s2 : ℝ) (t : Option (Pt K b)) (c : Option (Option (Pt K b))) : ℝ :=
  match t, c with
  | some _, none => 0
  | some _, some none => √β
  | some i, some (some j) => if i = j then √D else 0
  | none, none => -√s2
  | none, some none => γ * √β
  | none, some (some _) => γ * √D / (K * b)

lemma refI_congr (hK : 0 < K) (hb : 0 < b) {β D γ s2 : ℝ} (hβ : 0 ≤ β) (hD : 0 ≤ D) (hs : 0 ≤ s2)
    {u : Option (Pt K b) → κ → ℝ} (h1 : ∀ i j, ∑ c, u (some i) c * u (some j) c = β + if i = j then D else 0)
    (h2 : ∀ i, ∑ c, u none c * u (some i) c = γ * (D / (K * b) + β))
    (h3 : ∑ c, u none c * u none c = s2 + γ ^ 2 * (D / (K * b) + β)) :
    linG u = linG (refI (K := K) (b := b) β D γ s2) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have qβ := Real.mul_self_sqrt hβ
  have qD := Real.mul_self_sqrt hD
  have qs := Real.mul_self_sqrt hs
  have key : ∀ j : Pt K b, ∑ c, refI β D γ s2 none c * refI β D γ s2 (some j) c = γ * (D / (K * b) + β) := fun j => by
    rw [Fintype.sum_option, Fintype.sum_option]
    show -√s2 * 0 + (γ * √β * √β + ∑ a : Pt K b, γ * √D / (K * b) * (if j = a then √D else 0)) = _
    rw [← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j)]
    linear_combination γ * qβ + γ / (K * b) * qD
  refine linG_congr fun s t => ?_
  cases s with
  | none =>
    cases t with
    | none =>
      rw [h3, Fintype.sum_option, Fintype.sum_option]
      show _ = -√s2 * -√s2 + (γ * √β * (γ * √β) + ∑ _a : Pt K b, γ * √D / (K * b) * (γ * √D / (K * b)))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have e : (K : ℝ) * b * (γ * √D / (K * b) * (γ * √D / (K * b))) = γ ^ 2 / (K * b) * (√D * √D) := by field_simp
      rw [e]
      linear_combination -qs - γ ^ 2 * qβ - γ ^ 2 / (K * b) * qD
    | some j => rw [h2, key j]
  | some i =>
    cases t with
    | none =>
      have e1 : ∑ c, u (some i) c * u none c = ∑ c, u none c * u (some i) c := Finset.sum_congr rfl fun c _ => mul_comm _ _
      rw [e1, h2, ← key i]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    | some j =>
      rw [h1, Fintype.sum_option, Fintype.sum_option]
      show _ = 0 * 0 + (√β * √β + ∑ a : Pt K b, (if i = a then √D else 0) * (if j = a then √D else 0))
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        linear_combination -qβ - qD
      · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
        linear_combination -qβ

lemma measurable_postI (π : IPrm) (p : ℕ) : Measurable (π.post (K := K) (b := b) p) := by
  unfold IPrm.post
  exact (Measurable.of_eval fun i => measurable_const.sub ((measurable_pi_apply _).const_mul _)).prodMk
    (measurable_const.sub ((measurable_pi_apply _).const_mul _))

/-- The reference law: the easy table and a target with an independent normal part. -/
lemma refI_law (π : IPrm) (hK : 0 < K) (hb : 0 < b) {β γ s2 : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s2) (p : ℕ) :
    (linG (refI (K := K) (b := b) β (π.D K b) γ s2)).map (π.post p) = gaussTarget (easyRef π K b β p) (ctr π K b γ)
      (Real.toNNReal ((2 * π.lam0 K b * eps p) ^ 2 * s2)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have a4 : ∀ {c v : ℝ}, c ^ 2 = v → MeasurePreserving (fun x : ℝ => c * x) (gaussianReal 0 1) (gaussianReal 0 (Real.toNNReal v)) :=
    fun {c v} e => by
      refine ⟨by fun_prop, ?_⟩
      rw [gaussianReal_map_const_mul, mul_zero, mul_one, ← e]
      congr 1
      exact (Real.toNNReal_of_nonneg (sq_nonneg c)).symm
  have m1 := a4 (c := √β) (Real.sq_sqrt hβ)
  have m2 := a4 (c := 2 * π.lam0 K b * eps p * √s2) (v := (2 * π.lam0 K b * eps p) ^ 2 * s2) (by
    rw [mul_pow, Real.sq_sqrt hs])
  have b1 := (MeasurePreserving.id (gaussianReal 0 1)).prod (mp_opt (α := Pt K b))
  have b2 := b1.comp (mp_opt (α := Option (Pt K b)))
  have b3 := (Measure.measurePreserving_swap (μ := gaussianReal 0 1) (ν := (gaussianReal 0 1).prod (stdG (Pt K b)))).comp b2
  have mf : Measurable fun (q : ℝ × (Pt K b → ℝ)) i => π.lam0 K b - eps p * (q.1 + √(π.D K b) * q.2 i) := by fun_prop
  have b4 : MeasurePreserving (fun (q : ℝ × (Pt K b → ℝ)) i => π.lam0 K b - eps p * (q.1 + √(π.D K b) * q.2 i))
      ((gaussianReal 0 (Real.toNNReal β)).prod (stdG (Pt K b))) (easyRef π K b β p) := ⟨mf, rfl⟩
  have b5 := ((b4.comp (m1.prod (MeasurePreserving.id (stdG (Pt K b))))).prod m2).comp b3
  have mc : Measurable (ctr π K b γ) := by unfold ctr; fun_prop
  unfold gaussTarget linG
  rw [← b5.map_eq, Measure.map_map (measurable_gaussShift mc) b5.measurable,
    Measure.map_map (measurable_postI π p) (measurable_linG _)]
  congr 1
  funext x
  have e1 : ∀ i : Pt K b, ∑ c, refI β (π.D K b) γ s2 (some i) c * x c = √β * x (some none) + √(π.D K b) * x (some (some i)) := fun i => by
    rw [Fintype.sum_option, Fintype.sum_option]
    show 0 * x none + (√β * x (some none) + ∑ a : Pt K b, (if i = a then √(π.D K b) else 0) * x (some (some a))) = _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have e2 : ∑ c, refI (K := K) (b := b) β (π.D K b) γ s2 none c * x c = -√s2 * x none + (γ * √β * x (some none)
      + γ * √(π.D K b) / (K * b) * ∑ a : Pt K b, x (some (some a))) := by
    rw [Fintype.sum_option, Fintype.sum_option, Finset.mul_sum]; rfl
  refine Prod.ext (funext fun i => ?_) ?_
  · show π.lam0 K b - eps p * ∑ c, refI β (π.D K b) γ s2 (some i) c * x c
      = π.lam0 K b - eps p * (√β * x (some none) + √(π.D K b) * x (some (some i)))
    rw [e1]
  · show π.lam0 K b ^ 2 - 2 * π.lam0 K b * eps p * ∑ c, refI β (π.D K b) γ s2 none c * x c
      = ctr π K b γ (fun i => π.lam0 K b - eps p * (√β * x (some none) + √(π.D K b) * x (some (some i))))
        + 2 * π.lam0 K b * eps p * √s2 * x none
    rw [e2]
    unfold ctr
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring

end General
end CovC

open CovC

/-! ## The limit experiment -/

namespace IPrm
variable {π : IPrm} {K b : ℕ}

/-! ### The two forms of the calibration -/

/-- The equation gives `(★)` as stated in the definitions. -/
theorem star_of_starEq (hs : π.StarEq K b) (hK : 3 ≤ K) (hb : 1 ≤ b) : π.Star K b := by
  intro i j hij i' j' hne _
  rw [uu_mulC, uu_mulC, gramC_some_some hs hK hb, gramC_some_some hs hK hb, ite_eq_right hne,
    ite_eq_right fun e => hij (by rw [e])]

/-- With at least two points per fold `(★)` is the equation. (With one point per fold `(★)` compares nothing.) -/
theorem star_iff (hK : 3 ≤ K) (hb : 2 ≤ b) : π.Star K b ↔ π.StarEq K b := by
  refine ⟨fun hs => ?_, fun hs => star_of_starEq hs hK (by omega)⟩
  let k : Fin K := ⟨0, by omega⟩
  let l : Fin K := ⟨1, by omega⟩
  let a : Fin b := ⟨0, by omega⟩
  let c : Fin b := ⟨1, by omega⟩
  have hkl : k ≠ l := fun e => by simp [k, l] at e
  have hac : a ≠ c := fun e => by simp [a, c] at e
  have h := hs (k, a) (l, a) hkl (k, a) (k, c) (fun e => hac (congrArg Prod.snd e)) rfl
  rw [uu_mulC, uu_mulC, gramC_some_some' hK (by omega), gramC_some_some' hK (by omega), ite_eq_right hkl, ite_eq_left rfl,
    ite_eq_right fun e : (k, a) = (k, c) => hac (congrArg Prod.snd e)] at h
  unfold StarEq
  linarith

/-! ### Signs of the constants -/

lemma g1_memC (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) : 0 < π.g1 K b ∧ π.g1 K b < 1 := by
  have hL := Lr_pos hK hb
  have h1 : 0 < π.A * Lr K b := mul_pos hπ.A_pos hL
  have h2 : 0 < π.θ * (π.ch ^ ((K - 1) * b - 2) * (1 + Lr K b * π.sh ^ 2)) := by
    have := hπ.θ_pos
    have : 0 < π.ch := Real.cosh_pos _
    positivity
  unfold g1
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

lemma En_nonnegC : 0 ≤ π.En K b := by
  have : 1 ≤ π.c2 ^ ((K - 1) * b) := one_le_pow₀ (Real.one_le_cosh _)
  unfold En; linarith

lemma D_posC (hσ : 0 < π.σ₀) : 0 < π.D K b := by
  have := En_nonnegC (π := π) (K := K) (b := b)
  unfold D; positivity

lemma bet_posC (hτ : 0 < π.τH) (hg : π.g1 K b < 1) : 0 < π.bet K b := by
  have h1 := VI_nonneg (K := K) (b := b) π.s₀
  have h2 : 0 < (1 - π.g1 K b) ^ 2 * π.τH ^ 2 := by
    have : 0 < 1 - π.g1 K b := by linarith
    positivity
  have h3 : 0 ≤ Lr K b := by unfold Lr; positivity
  unfold bet; positivity

lemma gam_mulC (hQ : π.D K b / (K * b) + π.bet K b ≠ 0) :
    π.gam K b * (π.D K b / (K * b) + π.bet K b) = π.D K b / (K * b) + π.bet K b - π.vpi K b := by
  unfold gam; rw [sub_mul, one_mul, div_mul_cancel₀ _ hQ]

section Values
variable (hs : π.StarEq K b) (hK : 3 ≤ K) (hb : 1 ≤ b)
include hs hK hb

/-- Target and held-out residual. -/
theorem gramC_none_some (hQ : π.D K b / (K * b) + π.bet K b ≠ 0) (j : Pt K b) :
    π.gramC none (some j) = π.gam K b * (π.D K b / (K * b) + π.bet K b) := by
  have hK2 : 2 ≤ K := by omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hK' : (0 : ℝ) < K := by linarith
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  rw [gam_mulC hQ]
  unfold gramC
  rw [Fintype.sum_option, mco_none_someC hK2 hb, acov_psi_noneC hK]
  show (1 - π.g1 K b) * π.τH * ((1 - π.g1 K b) * π.τH) + _ + _ = _
  unfold StarEq at hs
  unfold bet vpi D
  rw [Prm.Lr_eq hK2] at hs ⊢
  linear_combination (norm := (field_simp; ring)) (-((K : ℝ) - 1) / K) * hs

/-- Variance of the target. -/
theorem gramC_none_none (hQ : π.D K b / (K * b) + π.bet K b ≠ 0) :
    π.gramC (K := K) (b := b) none none = π.ss K b + π.gam K b ^ 2 * (π.D K b / (K * b) + π.bet K b) := by
  have hK2 : 2 ≤ K := by omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hK' : (0 : ℝ) < K := by linarith
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have e1 : π.ss K b + π.gam K b ^ 2 * (π.D K b / (K * b) + π.bet K b)
      = (π.D K b + π.C K b) / (K * b) + (π.D K b / (K * b) + π.bet K b) - 2 * π.vpi K b := by
    unfold gam ss
    generalize π.D K b / (K * b) + π.bet K b = Q at hQ ⊢
    field_simp
    ring
  rw [e1]
  unfold gramC
  rw [Fintype.sum_option, mco_none_noneC hK2 hb, acov_psi_noneC' hK]
  show (1 - π.g1 K b) * π.τH * ((1 - π.g1 K b) * π.τH) + _ + _ = _
  have eC : π.C K b = π.θ ^ 2 * (Lr K b * GI K b π.s₀) := rfl
  rw [eC]
  unfold StarEq at hs
  unfold bet vpi D
  rw [Prm.Lr_eq hK2] at hs ⊢
  linear_combination (norm := (field_simp; ring)) (-((K : ℝ) - 1) / K) * hs

/-- Second moment of every combination of the target and the average of the table. -/
lemma sq_formC (hQ : π.D K b / (K * b) + π.bet K b ≠ 0) (z t : ℝ) :
    ∑ c, (z * π.uu (none : Option (Pt K b)) c - t / (K * b) * ∑ i : Pt K b, π.uu (some i) c) ^ 2
      = z ^ 2 * π.ss K b + (z * π.gam K b - t) ^ 2 * (π.D K b / (K * b) + π.bet K b) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have e1 : ∀ c, (z * π.uu (none : Option (Pt K b)) c - t / (K * b) * ∑ i : Pt K b, π.uu (some i) c) ^ 2
      = z ^ 2 * (π.uu (none : Option (Pt K b)) c * π.uu none c)
        - 2 * z * (t / (K * b)) * ∑ i : Pt K b, π.uu none c * π.uu (some i) c
        + (t / (K * b)) ^ 2 * ∑ i : Pt K b, ∑ j : Pt K b, π.uu (some i) c * π.uu (some j) c := fun c => by
    rw [← Finset.mul_sum, ← Finset.sum_mul_sum]; ring
  have e2 : ∑ c, ∑ i : Pt K b, π.uu none c * π.uu (some i) c = ∑ i : Pt K b, π.gramC none (some i) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => uu_mulC _ _
  have e3 : ∑ c, ∑ i : Pt K b, ∑ j : Pt K b, π.uu (some i) c * π.uu (some j) c
      = ∑ i : Pt K b, ∑ j : Pt K b, π.gramC (some i) (some j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => uu_mulC _ _
  simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, e2, e3, uu_mulC, gramC_none_none hs hK hb hQ]
  simp only [gramC_none_some hs hK hb hQ, gramC_some_some hs hK hb, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Finset.mem_univ, ite_true]
  push_cast
  field_simp
  ring

/-- **The target keeps an independent part**: its conditional variance given the table is positive. -/
theorem ss_posC (hσ : 0 < π.σ₀) (hτ : 0 < π.τH) (hg : π.g1 K b < 1) : 0 < π.ss K b := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hL := Lr_pos (by omega : 2 ≤ K) hb
  have hQ : π.D K b / (K * b) + π.bet K b ≠ 0 := by
    have := D_posC (K := K) (b := b) hσ
    have := bet_posC (K := K) (b := b) hτ hg
    positivity
  have e := sq_formC hs hK hb hQ 1 (π.gam K b)
  have e' : (1 : ℝ) ^ 2 * π.ss K b + (1 * π.gam K b - π.gam K b) ^ 2 * (π.D K b / (K * b) + π.bet K b) = π.ss K b := by ring
  rw [e'] at e
  have nn : ∀ c ∈ (Finset.univ : Finset (Typ K b ⊕ Option (Pt K b))),
      0 ≤ (1 * π.uu (none : Option (Pt K b)) c - π.gam K b / (K * b) * ∑ i : Pt K b, π.uu (some i) c) ^ 2 := fun c _ => sq_nonneg _
  refine lt_of_le_of_ne (by rw [← e]; exact Finset.sum_nonneg nn) fun h0 => ?_
  rw [← h0] at e
  have z := (Finset.sum_eq_zero_iff_of_nonneg nn).1 e
  have a : Pt K b := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have z1 := pow_eq_zero_iff two_ne_zero |>.1 (z (.inr none) (Finset.mem_univ _))
  have z2 := pow_eq_zero_iff two_ne_zero |>.1 (z (.inr (some a)) (Finset.mem_univ _))
  have s1 : ∑ i : Pt K b, π.uu (some i) (.inr none) = K * b * ((1 - π.g1 K b) * π.τH) := by
    show ∑ _i : Pt K b, (1 - π.g1 K b) * π.τH = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have s2 : ∑ i : Pt K b, π.uu (some i) (.inr (some a)) = π.σ₀ * (1 - π.g1 K b) := by
    have o : ∀ i : Pt K b, π.uu (some i) (.inr (some a)) = π.σ₀ * ((if i = a then 1 else 0) - π.g1 K b / Lr K b * Prm.oo a i) := fun i => by
      show π.σ₀ * ((if i = a then 1 else 0) - if a.1 = i.1 then 0 else π.g1 K b / Lr K b) = _
      unfold Prm.oo
      by_cases h : a.1 = i.1
      · rw [ite_eq_left h, ite_eq_left h.symm, mul_zero]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_one]
    simp only [o]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Prm.sum_oo, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    field_simp
  rw [s1] at z1
  rw [s2] at z2
  have y1 : (1 - π.gam K b) * ((1 - π.g1 K b) * π.τH) = 0 := by
    have : 1 * ((1 - π.g1 K b) * π.τH) - π.gam K b / (K * b) * (K * b * ((1 - π.g1 K b) * π.τH)) = 0 := z1
    rw [← this]; field_simp
  have y2 : π.g1 K b + π.gam K b * (1 - π.g1 K b) = 0 := by
    have : 1 * -(π.g1 K b * π.σ₀ / (K * b)) - π.gam K b / (K * b) * (π.σ₀ * (1 - π.g1 K b)) = 0 := z2
    have h : π.σ₀ / (K * b) * (π.g1 K b + π.gam K b * (1 - π.g1 K b)) = 0 := by linear_combination -this
    exact (mul_eq_zero.1 h).resolve_left (by positivity)
  have p1 : (1 - π.g1 K b) * π.τH ≠ 0 := (mul_pos (by linarith) hτ).ne'
  have y3 : 1 - π.gam K b = 0 := (mul_eq_zero.1 y1).resolve_right p1
  have y4 : π.gam K b = 1 := by linarith
  rw [y4] at y2
  linarith

/-- **The limit experiment is the reference experiment.** -/
theorem ref_of_star (hπ : π.Valid K b) : Ref π K b (π.bet K b) (π.gam K b) (π.ss K b) := by
  have hK2 : 2 ≤ K := by omega
  have hg := (g1_memC hπ hK2 hb).2
  have p1 := D_posC (K := K) (b := b) hπ.σ₀_pos
  have p2 := bet_posC (K := K) (b := b) hπ.τH_pos hg
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hQ : π.D K b / (K * b) + π.bet K b ≠ 0 := by positivity
  have p3 := ss_posC hs hK hb hπ.σ₀_pos hπ.τH_pos hg
  refine ⟨p2, p3, fun i j => ?_, ⟨π.gam K b * (π.D K b / (K * b) + π.bet K b), fun i => ?_⟩, ?_, fun p _ => ?_⟩
  · rw [uu_mulC, gramC_some_some hs hK hb]
  · rw [uu_mulC, gramC_none_some hs hK hb hQ]
  · have h := sq_formC hs hK hb hQ 1 1
    have e : ∀ c, ((∑ i : Pt K b, π.uu (some i) c) / ((K : ℝ) * b) - π.uu none c) ^ 2
        = (1 * π.uu (none : Option (Pt K b)) c - 1 / (K * b) * ∑ i : Pt K b, π.uu (some i) c) ^ 2 := fun c => by ring
    simp only [e]
    rw [h]
    unfold ss gam
    generalize π.D K b / (K * b) + π.bet K b = Q at hQ ⊢
    field_simp
    ring
  · rw [refI_congr (by omega) (by omega) p2.le p1.le p3.le (γ := π.gam K b)
      (fun i j => by rw [uu_mulC, gramC_some_some hs hK hb]) (fun i => by rw [uu_mulC, gramC_none_some hs hK hb hQ])
      (by rw [uu_mulC, gramC_none_none hs hK hb hQ])]
    exact refI_law π (by omega) (by omega) p2.le p3.le p

end Values

end IPrm
end OpenInterp
