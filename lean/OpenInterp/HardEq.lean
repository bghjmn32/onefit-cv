import OpenInterp.Iface
/-! # The hard family: the interpolation equations in terms of the counts of sign patterns

With `s = s₀ 1_{S_k} + ε e` the interpolation equations of fold `k`, divided by `ε = p^{-1/2}`, are exactly `Gh … e = 0`, where
`Gh` is a smooth function of `ε`, of the centred counts `v`, of the normal numbers `w` and of the unknown `e`. Held-out
residuals and target are `λ₀ - ε Y` and `λ₀² - 2 λ₀ ε X`; nothing is divided by `ε`. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
namespace Hard
open PriceOfTable TwoStepNetwork OpenPrice

/-! ## The slope of `sinh` -/

/-- `(sinh (c + x) - sinh c) / x`, with the value `cosh c` at `x = 0`. -/
noncomputable def dsh (c x : ℝ) : ℝ := dslope (fun t => Real.sinh (c + t)) 0 x

lemma dsh_mul (c x : ℝ) : Real.sinh (c + x) = Real.sinh c + x * dsh c x := by
  have h := sub_smul_dslope (fun t => Real.sinh (c + t)) 0 x
  simp only [sub_zero, add_zero, smul_eq_mul] at h
  unfold dsh; linarith

lemma dsh_zero (c : ℝ) : dsh c 0 = Real.cosh c := by
  unfold dsh
  rw [dslope_same]
  have : HasDerivAt (fun t => Real.sinh (c + t)) (Real.cosh (c + 0) * 1) 0 :=
    (Real.hasDerivAt_sinh (c + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add c)
  simpa using this.deriv

lemma dsh_smooth (c : ℝ) : ContDiff ℝ 1 (dsh c) := by
  have h : ∀ x, AnalyticAt ℝ (fun t => Real.sinh (c + t)) x := fun x => by fun_prop
  exact contDiff_iff_contDiffAt.2 fun x => ((h x).dslope 0).contDiffAt

@[fun_prop] lemma dsh_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 fun x => dsh c (f x) := (dsh_smooth c).comp hf

lemma sinh_mono_sq (X Y : ℝ) : (X - Y) ^ 2 ≤ (Real.sinh X - Real.sinh Y) * (X - Y) := by
  rcases le_total X Y with h | h
  · have h1 : Real.sinh X - X ≤ Real.sinh Y - Y := Real.sinh_sub_id_strictMono.monotone h
    nlinarith
  · have h1 : Real.sinh Y - Y ≤ Real.sinh X - X := Real.sinh_sub_id_strictMono.monotone h
    nlinarith

/-- `x ↦ x dsh c (ε x)` increases at least as fast as `x`, for every `ε`. -/
lemma dsh_mono (c ε x y : ℝ) : (x - y) ^ 2 ≤ (x * dsh c (ε * x) - y * dsh c (ε * y)) * (x - y) := by
  by_cases he : ε = 0
  · subst he
    simp only [zero_mul, dsh_zero]
    nlinarith [Real.one_le_cosh c, sq_nonneg (x - y)]
  · have h := sinh_mono_sq (c + ε * x) (c + ε * y)
    rw [dsh_mul, dsh_mul] at h
    have e2 : 0 < ε ^ 2 := by positivity
    refine le_of_mul_le_mul_left (?_ : ε ^ 2 * _ ≤ ε ^ 2 * _) e2
    linarith

/-! ## The equations -/

section Eqn
variable (π : IPrm) {K b : ℕ}

/-- Sum of the signs over the training points of fold `k`. -/
def Sk (k : Fin K) (s : Pt K b → ℝ) : ℝ := ∑ j ∈ outFold K b k, s j
/-- Scalar product. -/
def dt (e s : Pt K b → ℝ) : ℝ := ∑ j, e j * s j
/-- Share of a pattern among the columns: `2^{-n} + ε v_σ`. -/
noncomputable def wt (ε : ℝ) (v : Typ K b → ℝ) (σ : Typ K b) : ℝ := (Fintype.card (Typ K b) : ℝ)⁻¹ + ε * v σ
/-- `κ₁ = 1 / (2 (1 - λ₀))`. -/
noncomputable def kap (K b : ℕ) : ℝ := 1 / (2 * (1 - π.lam0 K b))
/-- `(A' ∑ s - (1 - λ₀)) / ε`: the mean residual at a new point is `λ₀ - ε Uh`. -/
noncomputable def Uh (ε : ℝ) (w : Option (Pt K b) → ℝ) (e : Pt K b → ℝ) : ℝ :=
  π.τH * w none + ε * (kap π K b / 2 * (π.τH * w none) ^ 2)
    + π.A * (1 + ε * (kap π K b * (π.τH * w none))) ^ 2 * ∑ j, e j
/-- Contribution of the noise features that involves the unknown `e`. -/
noncomputable def Nh (k : Fin K) (ε : ℝ) (v : Typ K b → ℝ) (e : Pt K b → ℝ) (j : Pt K b) : ℝ :=
  ∑ σ, wt ε v σ * (dt e (sv σ) * dsh (π.s₀ * Sk k (sv σ)) (ε * dt e (sv σ))) * sv σ j
/-- Contribution of the counts. -/
noncomputable def Ch (k : Fin K) (v : Typ K b → ℝ) (j : Pt K b) : ℝ :=
  ∑ σ, v σ * (Real.sinh (π.s₀ * Sk k (sv σ)) * sv σ j)
/-- `(λ₀ - residual) / ε` at the point `j` for the model of fold `k`; on training points `-residual / ε`. -/
noncomputable def Fh (k : Fin K) (ε : ℝ) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) (e : Pt K b → ℝ) (j : Pt K b) : ℝ :=
  π.σ₀ * w (some j) + Uh π ε w e + π.θ * Nh π k ε v e j + π.θ * Ch π k v j
/-- The equations for the unknown `e`: it lives on the training points and the training residuals are `0`. -/
noncomputable def Gh (k : Fin K) (ε : ℝ) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) (e : Pt K b → ℝ) (j : Pt K b) : ℝ :=
  if j.1 = k then e j else Fh π k ε v w e j

variable {π}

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

/-- **The equations have at most one solution** as long as all shares are positive. -/
theorem Gh_inj {k : Fin K} {ε : ℝ} {v : Typ K b → ℝ} (w : Option (Pt K b) → ℝ) (hA : 0 ≤ π.A) (hθ : 0 < π.θ)
    (hv : ∀ σ, 0 < wt ε v σ) {e e' : Pt K b → ℝ} (h : ∀ j, Gh π k ε v w e j = Gh π k ε v w e' j) : e = e' := by
  obtain ⟨d, hd⟩ : ∃ d : Pt K b → ℝ, d = fun j => e j - e' j := ⟨_, rfl⟩
  have hd' : ∀ j, d j = e j - e' j := fun j => by rw [hd]
  have h0 : ∀ j, d j * (Fh π k ε v w e j - Fh π k ε v w e' j) = 0 := fun j => by
    have hj' := h j
    unfold Gh at hj'
    by_cases hj : j.1 = k
    · rw [ite_eq_left hj, ite_eq_left hj] at hj'; rw [hd', hj', sub_self, zero_mul]
    · rw [ite_eq_right hj, ite_eq_right hj] at hj'; rw [hj', sub_self, mul_zero]
  obtain ⟨c, hc⟩ : ∃ c, c = π.A * (1 + ε * (kap π K b * (π.τH * w none))) ^ 2 := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨m, hm⟩ : ∃ m : (Pt K b → ℝ) → Typ K b → ℝ,
      m = fun e σ => dt e (sv σ) * dsh (π.s₀ * Sk k (sv σ)) (ε * dt e (sv σ)) := ⟨_, rfl⟩
  have e1 : ∀ j, Fh π k ε v w e j - Fh π k ε v w e' j
      = c * ∑ l, d l + π.θ * ∑ σ, wt ε v σ * (m e σ - m e' σ) * sv σ j := fun j => by
    have a : ∑ l, d l = ∑ l, e l - ∑ l, e' l := by simp only [hd', Finset.sum_sub_distrib]
    have a2 : ∑ σ, wt ε v σ * (m e σ - m e' σ) * sv σ j = Nh π k ε v e j - Nh π k ε v e' j := by
      unfold Nh
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun σ _ => by rw [hm]; ring
    rw [a, a2, hc]; unfold Fh Uh; ring
  have dd : ∀ σ : Typ K b, ∑ j, d j * sv σ j = dt e (sv σ) - dt e' (sv σ) := fun σ => by
    unfold dt
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hd']; ring
  have h2 : c * (∑ l, d l) ^ 2 + π.θ * ∑ σ, wt ε v σ * ((m e σ - m e' σ) * (dt e (sv σ) - dt e' (sv σ))) = 0 := by
    have h1 := Finset.sum_eq_zero fun j (_ : j ∈ (Finset.univ : Finset (Pt K b))) => h0 j
    rw [← h1]
    simp only [e1, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_mul]; ring
    · simp only [← dd, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => by ring
  have t0 : ∀ σ ∈ (Finset.univ : Finset (Typ K b)),
      0 ≤ wt ε v σ * ((m e σ - m e' σ) * (dt e (sv σ) - dt e' (sv σ))) := fun σ _ => by
    refine mul_nonneg (hv σ).le ((sq_nonneg (dt e (sv σ) - dt e' (sv σ))).trans ?_)
    rw [hm]; exact dsh_mono _ _ _ _
  have h3 : ∑ σ, wt ε v σ * ((m e σ - m e' σ) * (dt e (sv σ) - dt e' (sv σ))) = 0 := by
    have a1 : 0 ≤ c * (∑ l, d l) ^ 2 := by positivity
    have a2 := Finset.sum_nonneg t0
    nlinarith
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg t0).1 h3
  have hz : d = 0 := eq_zero_of_dt fun σ => by
    have h5 := (mul_eq_zero.1 (h4 σ (Finset.mem_univ σ))).resolve_left (hv σ).ne'
    have h6 : (dt e (sv σ) - dt e' (sv σ)) ^ 2 ≤ 0 := by
      rw [← h5, hm]; exact dsh_mono _ _ _ _
    have h7 : dt e (sv σ) - dt e' (sv σ) = 0 := by nlinarith [sq_nonneg (dt e (sv σ) - dt e' (sv σ))]
    show ∑ j, d j * sv σ j = 0
    rw [dd, h7]
  funext j
  have := congrFun hz j
  rw [hd'] at this
  exact sub_eq_zero.1 this

end Eqn

/-! ## Averages over the sign patterns -/

section Avg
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
    Av (fun σ : Typ K b => Real.exp (t * Sk k (sv σ)) * sv σ i) = Real.sinh t * Real.cosh t ^ ((K - 1) * b - 1) := by
  classical
  have e : ∀ σ : Typ K b, Real.exp (t * Sk k (sv σ)) * sv σ i
      = ∏ j, (fun j x => (if j ∈ outFold K b k then Real.exp (t * x) else 1) * (if j = i then x else 1)) j (sv σ j) := fun σ => by
    simp only [Finset.prod_mul_distrib]
    rw [Fintype.prod_ite_mem, Finset.prod_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]
    unfold Sk; rw [Finset.mul_sum, Real.exp_sum]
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
  rw [Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj), Finset.prod_const, Finset.card_erase_of_mem hi,
    card_outFold]

/-- `E sinh(t S_k) σ_i = sinh t cosh^{L-1} t` for a training point `i`. -/
lemma Av_sinh (k : Fin K) {i : Pt K b} (hi : i ∈ outFold K b k) (t : ℝ) :
    Av (fun σ : Typ K b => Real.sinh (t * Sk k (sv σ)) * sv σ i) = Real.sinh t * Real.cosh t ^ ((K - 1) * b - 1) := by
  have h1 := Av_exp k hi t
  have h2 := Av_exp k hi (-t)
  rw [Real.sinh_neg, Real.cosh_neg] at h2
  have e : ∀ σ : Typ K b, Real.sinh (t * Sk k (sv σ)) * sv σ i
      = 2⁻¹ * (Real.exp (t * Sk k (sv σ)) * sv σ i) + (-2⁻¹) * (Real.exp (-t * Sk k (sv σ)) * sv σ i) := fun σ => by
    rw [Real.sinh_eq, neg_mul]; ring_nf
  simp only [e]
  rw [Av_add, Av_mul_left, Av_mul_left, h1, h2]; ring

/-- `E S_k cosh(t S_k) σ_i = cosh^{L-2} t (1 + L sinh² t)` for a training point `i`. -/
lemma Av_cosh (k : Fin K) {i : Pt K b} (hi : i ∈ outFold K b k) (hL : 2 ≤ (K - 1) * b) (t : ℝ) :
    Av (fun σ : Typ K b => Sk k (sv σ) * Real.cosh (t * Sk k (sv σ)) * sv σ i)
      = Real.cosh t ^ ((K - 1) * b - 2) * (1 + Lr K b * Real.sinh t ^ 2) := by
  obtain ⟨L, hL'⟩ : ∃ L, (K - 1) * b = L + 2 := ⟨(K - 1) * b - 2, by omega⟩
  have hr : Lr K b = (L : ℝ) + 2 := by unfold Lr; rw [hL']; push_cast; ring
  have d1 : HasDerivAt (fun t : ℝ => Av (fun σ : Typ K b => Real.sinh (t * Sk k (sv σ)) * sv σ i))
      (Av (fun σ : Typ K b => Sk k (sv σ) * Real.cosh (t * Sk k (sv σ)) * sv σ i)) t := by
    unfold Av
    refine HasDerivAt.div_const (HasDerivAt.fun_sum fun σ _ => ?_) _
    have h1 : HasDerivAt (fun t : ℝ => t * Sk k (sv σ)) (Sk k (sv σ)) t := by
      simpa using (hasDerivAt_id t).mul_const (Sk k (sv σ))
    have h2 := (h1.sinh).mul_const (sv σ i)
    convert! h2 using 1
    ring
  have d2 : HasDerivAt (fun t : ℝ => Real.sinh t * Real.cosh t ^ (L + 1))
      (Real.cosh t * Real.cosh t ^ (L + 1) + Real.sinh t * (((L + 1 : ℕ) : ℝ) * Real.cosh t ^ L * Real.sinh t)) t := by
    have h1 := (Real.hasDerivAt_cosh t).pow (L + 1)
    exact (Real.hasDerivAt_sinh t).mul h1
  have e : (fun t : ℝ => Av (fun σ : Typ K b => Real.sinh (t * Sk k (sv σ)) * sv σ i))
      = fun t : ℝ => Real.sinh t * Real.cosh t ^ (L + 1) := by
    funext t; rw [Av_sinh k hi t, hL']; rfl
  rw [e] at d1
  rw [d1.unique d2, hL', hr]
  have hc : Real.cosh t ^ 2 = 1 + Real.sinh t ^ 2 := by rw [Real.cosh_sq]; ring
  show _ = Real.cosh t ^ L * _
  push_cast
  have : Real.cosh t * Real.cosh t ^ (L + 1) = Real.cosh t ^ L * Real.cosh t ^ 2 := by ring
  rw [this, hc]; ring

end Avg

/-! ## The solution, held-out residuals and the target -/

section Out
variable (π : IPrm) {K b : ℕ}

/-- All variables: `((ε, counts), normal numbers)`. -/
abbrev VH (K b : ℕ) := (ℝ × (Typ K b → ℝ)) × (Option (Pt K b) → ℝ)

open Classical in
/-- The solution of the equations of fold `k` (`0` if there is none). -/
noncomputable def etaK (k : Fin K) (q : VH K b) : Pt K b → ℝ :=
  if h : ∃ e, ∀ j, Gh π k q.1.1 q.1.2 q.2 e j = 0 then h.choose else 0
/-- Second-order part of the risk of the fold-`k` model. -/
noncomputable def Vh (k : Fin K) (ε : ℝ) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) (e : Pt K b → ℝ) : ℝ :=
  Uh π ε w e ^ 2 + π.σ₀ ^ 2
    + π.θ ^ 2 * ∑ σ, wt ε v σ * Real.sinh (π.s₀ * Sk k (sv σ) + ε * dt e (sv σ)) ^ 2
/-- `Y_i = (λ₀ - residual of the held-out point i) / ε`. -/
noncomputable def Yh (q : VH K b) (i : Pt K b) : ℝ := Fh π i.1 q.1.1 q.1.2 q.2 (etaK π i.1 q) i
/-- `X = (λ₀² - target) / (2 λ₀ ε)`. -/
noncomputable def Xh (q : VH K b) : ℝ := (∑ k : Fin K, (Uh π q.1.1 q.2 (etaK π k q)
  - q.1.1 / (2 * π.lam0 K b) * Vh π k q.1.1 q.1.2 q.2 (etaK π k q))) / K
/-- All `n + 1` numbers together. -/
noncomputable def Zh (q : VH K b) (t : Option (Pt K b)) : ℝ := t.elim (Xh π q) (Yh π q)
/-- The point `s₀ 1_{S_k} + ε e`. -/
noncomputable def pt0 (k : Fin K) (ε : ℝ) (e : Pt K b → ℝ) (j : Pt K b) : ℝ := (if j.1 = k then 0 else π.s₀) + ε * e j
/-- Strength of the good feature at the location `ϑ`. -/
noncomputable def Ap (K b p : ℕ) (ϑ : ℝ) : ℝ := π.A * (1 + eps p * ϑ / (2 * (1 - π.lam0 K b))) ^ 2

variable {π}

lemma etaK_eq {k : Fin K} {q : VH K b} (hA : 0 ≤ π.A) (hθ : 0 < π.θ) (hv : ∀ σ, 0 < wt q.1.1 q.1.2 σ) {e : Pt K b → ℝ}
    (he : ∀ j, Gh π k q.1.1 q.1.2 q.2 e j = 0) : etaK π k q = e := by
  have h : ∃ e, ∀ j, Gh π k q.1.1 q.1.2 q.2 e j = 0 := ⟨e, he⟩
  unfold etaK
  rw [dite_eq_left h]
  exact Gh_inj q.2 hA hθ hv fun j => (h.choose_spec j).trans (he j).symm

lemma dt_pt0 (k : Fin K) (ε : ℝ) (e s : Pt K b → ℝ) : dt (pt0 π k ε e) s = π.s₀ * Sk k s + ε * dt e s := by
  unfold dt pt0 Sk outFold
  simp only [add_mul, Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by by_cases h : j.1 = k <;> simp [h]
  · exact Finset.sum_congr rfl fun j _ => by ring

lemma sum_pt0 (k : Fin K) (ε : ℝ) (e : Pt K b → ℝ) : ∑ j, pt0 π k ε e j = Lr K b * π.s₀ + ε * ∑ j, e j := by
  have h := dt_pt0 (π := π) k ε e fun _ => 1
  unfold dt Sk at h
  simp only [mul_one, Finset.sum_const, card_outFold, nsmul_eq_mul] at h
  rw [h]; unfold Lr; ring

lemma lam_lt (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) : π.lam0 K b < 1 := by
  have h := hπ.norm
  have h1 : 0 < π.A * Lr K b * π.s₀ := mul_pos (mul_pos hπ.A_pos (Lr_pos hK hb)) hπ.s₀_pos
  linarith

lemma sh_pos (hπ : π.Valid K b) : 0 < π.sh := Real.sinh_pos_iff.2 hπ.s₀_pos
lemma ch_pos : 0 < π.ch := Real.cosh_pos _

lemma lam_pos (hπ : π.Valid K b) : 0 < π.lam0 K b := by
  have := hπ.θ_pos; have := sh_pos hπ; have := ch_pos (π := π)
  unfold IPrm.lam0; positivity

/-- The common part of the shift. -/
lemma Ap_sum (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (p : ℕ) (w : Option (Pt K b) → ℝ) (k : Fin K) (e : Pt K b → ℝ) :
    Ap π K b p (π.τH * w none) * ∑ j, pt0 π k (eps p) e j = 1 - π.lam0 K b + eps p * Uh π (eps p) w e := by
  have h := hπ.norm
  have h1 : 1 - π.lam0 K b ≠ 0 := by linarith [lam_lt hπ hK hb]
  have h2 : π.A * Lr K b * π.s₀ = 1 - π.lam0 K b := by linarith
  rw [sum_pt0]
  unfold Ap Uh kap
  generalize 1 - π.lam0 K b = l at *
  generalize π.τH * w none = ϑ
  have e1 : π.A * (1 + eps p * ϑ / (2 * l)) ^ 2 * (Lr K b * π.s₀ + eps p * ∑ j, e j)
      = (π.A * Lr K b * π.s₀) * (1 + eps p * ϑ / (2 * l)) ^ 2 + eps p * (π.A * (1 + eps p * ϑ / (2 * l)) ^ 2 * ∑ j, e j) := by ring
  rw [e1, h2]
  field_simp
  ring

end Out

/-! ## Exact formulas -/

section Exact
variable {π : IPrm} {K b p : ℕ} {ζ : Fin p → Pt K b → ℝ}

lemma count_wt (hp : 0 < p) (hζ : ∀ u, Signs (ζ u)) (φ : (Pt K b → ℝ) → ℝ) (c : ℝ) :
    c / p * ∑ u, φ (ζ u) = c * ∑ σ, wt (eps p) (cnt ζ) σ * φ (sv σ) := by
  rw [count_sum hp hζ]
  congr 1
  unfold wt Av
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- All shares are positive as soon as every pattern occurs. -/
lemma wt_pos (hp : 0 < p) (hζ : Good ζ) (σ : Typ K b) : 0 < wt (eps p) (cnt ζ) σ := by
  classical
  have h := count_wt hp hζ.1 (fun s => if s = sv σ then 1 else 0) 1
  have e : ∑ τ, wt (eps p) (cnt ζ) τ * (if sv τ = sv σ then (1 : ℝ) else 0) = wt (eps p) (cnt ζ) σ := by
    rw [Finset.sum_eq_single σ (fun τ _ hτ => by rw [ite_eq_right fun e => hτ (sv_inj e), mul_zero])
      fun h => absurd (Finset.mem_univ _) h, ite_eq_left rfl, mul_one]
  rw [e, one_mul] at h
  rw [← h]
  obtain ⟨u, hu⟩ := hζ.2 σ
  have hs : 0 < ∑ u, (if ζ u = sv σ then (1 : ℝ) else 0) :=
    Finset.sum_pos' (fun u _ => by split_ifs <;> norm_num) ⟨u, Finset.mem_univ u, by rw [ite_eq_left hu]; norm_num⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  positivity

/-- `E sinh(s₀ S_k) σ_j`, times `θ`: `λ₀` on training points, `0` on held-out points. -/
lemma mean_term (k : Fin K) (j : Pt K b) :
    π.θ * Av (fun σ : Typ K b => Real.sinh (π.s₀ * Sk k (sv σ)) * sv σ j) = if j.1 = k then 0 else π.lam0 K b := by
  by_cases hj : j.1 = k
  · rw [ite_eq_left hj, Av_flip j (fun s => Real.sinh (π.s₀ * Sk k s)) fun s s' hs => ?_, mul_zero]
    have : Sk k s = Sk k s' := Finset.sum_congr rfl fun l hl => hs l fun e => mem_outFold.1 hl (by rw [e, hj])
    show Real.sinh (π.s₀ * Sk k s) = Real.sinh (π.s₀ * Sk k s')
    rw [this]
  · rw [ite_eq_right hj, Av_sinh k (mem_outFold.2 hj)]; rfl

/-- **The equations of training, exactly.** -/
theorem Phi_pt0 (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (hp : 0 < p) (hζ : ∀ u, Signs (ζ u)) (w : Option (Pt K b) → ℝ)
    (k : Fin K) (e : Pt K b → ℝ) (j : Pt K b) :
    Phi (Ap π K b p (π.τH * w none)) (π.θ / p) ζ (pt0 π k (eps p) e) j
      = 1 - π.lam0 K b + (if j.1 = k then 0 else π.lam0 K b)
        + eps p * (Uh π (eps p) w e + π.θ * Nh π k (eps p) (cnt ζ) e j + π.θ * Ch π k (cnt ζ) j) := by
  have h2 := count_wt hp hζ (fun s => Real.sinh (dt (pt0 π k (eps p) e) s) * s j) π.θ
  have e3 : ∑ σ, wt (eps p) (cnt ζ) σ * (Real.sinh (dt (pt0 π k (eps p) e) (sv σ)) * sv σ j)
      = Av (fun σ : Typ K b => Real.sinh (π.s₀ * Sk k (sv σ)) * sv σ j)
        + eps p * (Nh π k (eps p) (cnt ζ) e j + Ch π k (cnt ζ) j) := by
    unfold Nh Ch Av
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [dt_pt0, dsh_mul]
    unfold wt; ring
  rw [e3] at h2
  have h3 := mean_term (π := π) k j
  unfold Phi
  rw [Ap_sum hπ hK hb]
  have h4 : π.θ / p * ∑ u, Real.sinh (∑ l, pt0 π k (eps p) e l * ζ u l) * ζ u j
      = π.θ * (Av (fun σ : Typ K b => Real.sinh (π.s₀ * Sk k (sv σ)) * sv σ j)
        + eps p * (Nh π k (eps p) (cnt ζ) e j + Ch π k (cnt ζ) j)) := h2
  rw [h4, ← h3]; ring

lemma Ap_nonneg (hπ : π.Valid K b) (p : ℕ) (ϑ : ℝ) : 0 ≤ Ap π K b p ϑ := mul_nonneg hπ.A_pos.le (sq_nonneg _)

/-- **The multipliers of training** are `s₀ 1_{S_k} + ε e` with the solution `e` of the equations. -/
theorem sol_pt0 (hS : SolFacts) (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (hp : 0 < p) (hζ : Good ζ)
    (w : Option (Pt K b) → ℝ) (k : Fin K) :
    sol (Ap π K b p (π.τH * w none)) (π.θ / p) ζ (fun j => 1 - eps p * π.σ₀ * w (some j)) k
      = pt0 π k (eps p) (etaK π k ((eps p, cnt ζ), w)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have he0 : 0 < eps p := eps_pos hp
  obtain ⟨s₁, hs₁, -⟩ := (hS K b p (π.θ / p) ζ (div_pos hπ.θ_pos hp') hζ).1 (Ap π K b p (π.τH * w none)) (Ap_nonneg hπ p _)
    (fun j => 1 - eps p * π.σ₀ * w (some j)) k
  have h : ∃ s, IsSol (Ap π K b p (π.τH * w none)) (π.θ / p) ζ (fun j => 1 - eps p * π.σ₀ * w (some j)) k s := ⟨s₁, hs₁⟩
  have h1 : IsSol (Ap π K b p (π.τH * w none)) (π.θ / p) ζ (fun j => 1 - eps p * π.σ₀ * w (some j)) k
      (sol (Ap π K b p (π.τH * w none)) (π.θ / p) ζ (fun j => 1 - eps p * π.σ₀ * w (some j)) k) := by
    unfold sol; rw [dite_eq_left h]; exact h.choose_spec
  generalize sol (Ap π K b p (π.τH * w none)) (π.θ / p) ζ (fun j => 1 - eps p * π.σ₀ * w (some j)) k = s at *
  obtain ⟨e, he⟩ : ∃ e : Pt K b → ℝ, e = fun j => (s j - if j.1 = k then 0 else π.s₀) / eps p := ⟨_, rfl⟩
  have hs : s = pt0 π k (eps p) e := by
    funext j; unfold pt0; rw [he]; field_simp; ring
  have h2 : etaK π k ((eps p, cnt ζ), w) = e := by
    refine etaK_eq hπ.A_pos.le hπ.θ_pos (wt_pos hp hζ) fun j => ?_
    show Gh π k (eps p) (cnt ζ) w e j = 0
    unfold Gh
    by_cases hj : j.1 = k
    · rw [ite_eq_left hj, he]
      show (s j - if j.1 = k then 0 else π.s₀) / eps p = 0
      rw [h1.1 j hj, ite_eq_left hj, sub_zero, zero_div]
    · rw [ite_eq_right hj]
      have h3 := h1.2 j hj
      rw [hs, Phi_pt0 hπ hK hb hp hζ.1, ite_eq_right hj] at h3
      have h4 : eps p * Fh π k (eps p) (cnt ζ) w e j = 0 := by unfold Fh; linarith
      exact (mul_eq_zero.1 h4).resolve_left he0.ne'
  rw [h2]; exact hs

/-- **Held-out residuals and target, exactly**, in terms of `ε`, the counts and the normal numbers. -/
theorem outH_eq (hS : SolFacts) (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (hp : 0 < p) (hζ : Good ζ)
    (w : Option (Pt K b) → ℝ) :
    π.outH (π.τH * w none) (fun i => w (some i)) ζ = π.post p (Zh π ((eps p, cnt ζ), w)) := by
  have hl : π.lam0 K b ≠ 0 := (lam_pos hπ).ne'
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hS' := sol_pt0 hS hπ hK hb hp hζ w
  refine Prod.ext (funext fun i => ?_) ?_
  · show resI (Ap π K b p (π.τH * w none)) (π.θ / p) ζ (fun j => 1 - eps p * π.σ₀ * w (some j)) i
      = π.lam0 K b - eps p * Yh π ((eps p, cnt ζ), w) i
    unfold resI
    rw [hS', Phi_pt0 hπ hK hb hp hζ.1, ite_eq_left rfl]
    unfold Yh Fh; ring
  · show rskI (Ap π K b p (π.τH * w none)) (π.θ / p) ζ (fun j => 1 - eps p * π.σ₀ * w (some j)) 1 ((eps p * π.σ₀) ^ 2)
      = π.lam0 K b ^ 2 - 2 * π.lam0 K b * eps p * Xh π ((eps p, cnt ζ), w)
    have e1 : ∀ k : Fin K, meanI (Ap π K b p (π.τH * w none)) (π.θ / p) ζ (fun j => 1 - eps p * π.σ₀ * w (some j)) 1 k ^ 2
        + varI (Ap π K b p (π.τH * w none)) (π.θ / p) ζ (fun j => 1 - eps p * π.σ₀ * w (some j)) ((eps p * π.σ₀) ^ 2) k
        = π.lam0 K b ^ 2 - 2 * π.lam0 K b * eps p * (Uh π (eps p) w (etaK π k ((eps p, cnt ζ), w))
          - eps p / (2 * π.lam0 K b) * Vh π k (eps p) (cnt ζ) w (etaK π k ((eps p, cnt ζ), w))) := fun k => by
      unfold meanI varI
      rw [hS']
      have a1 := Ap_sum hπ hK hb p w k (etaK π k ((eps p, cnt ζ), w))
      have a2 := count_wt hp hζ.1 (fun s => Real.sinh (dt (pt0 π k (eps p) (etaK π k ((eps p, cnt ζ), w))) s) ^ 2) π.θ
      have a3 : (π.θ / p) ^ 2 * ∑ u, Real.sinh (∑ j, pt0 π k (eps p) (etaK π k ((eps p, cnt ζ), w)) j * ζ u j) ^ 2
          = eps p ^ 2 * (π.θ ^ 2 * ∑ σ, wt (eps p) (cnt ζ) σ
            * Real.sinh (π.s₀ * Sk k (sv σ) + eps p * dt (etaK π k ((eps p, cnt ζ), w)) (sv σ)) ^ 2) := by
        have a4 : (π.θ / p) ^ 2 * ∑ u, Real.sinh (∑ j, pt0 π k (eps p) (etaK π k ((eps p, cnt ζ), w)) j * ζ u j) ^ 2
            = 1 / p * π.θ * (π.θ / p * ∑ u, Real.sinh (dt (pt0 π k (eps p) (etaK π k ((eps p, cnt ζ), w))) (ζ u)) ^ 2) := by
          unfold dt; ring
        rw [a4, a2, eps_sq]
        simp only [dt_pt0]
        ring
      rw [a1, a3]
      unfold Vh
      field_simp
      ring
    unfold rskI Xh
    simp only [e1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

end Exact

end Hard
end OpenInterp
