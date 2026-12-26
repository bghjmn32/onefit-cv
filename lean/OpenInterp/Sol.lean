import OpenInterp.Iface
/-! # The interpolation equations: existence, uniqueness and continuity of the solution -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
namespace Fit
open PriceOfTable TwoStepNetwork OpenPrice

/-! ## The equations over an arbitrary finite set of training points and arbitrary real features -/

section Core
variable {J U : Type*} [Fintype J] [Fintype U]

/-- The map `Φ` for training points `J` and real features `X`. -/
noncomputable def phiJ (A a : ℝ) (X : U → J → ℝ) (s : J → ℝ) (i : J) : ℝ :=
  A * ∑ j, s j + a * ∑ u, Real.sinh (∑ j, s j * X u j) * X u i

/-- The features separate the training points, with constant `c`. -/
def Sep (c : ℝ) (X : U → J → ℝ) : Prop := ∀ δ : J → ℝ, c * ∑ j, δ j ^ 2 ≤ ∑ u, (∑ j, δ j * X u j) ^ 2

/-- `sinh` expands distances. -/
lemma sinh_gap (x y : ℝ) : (x - y) ^ 2 ≤ (Real.sinh x - Real.sinh y) * (x - y) := by
  rcases le_total y x with h | h
  · have h1 : Real.sinh y - y ≤ Real.sinh x - x := Real.sinh_sub_id_strictMono.monotone h
    nlinarith
  · have h1 : Real.sinh x - x ≤ Real.sinh y - y := Real.sinh_sub_id_strictMono.monotone h
    nlinarith

lemma phiJ_inner (A a : ℝ) (X : U → J → ℝ) (s t : J → ℝ) :
    ∑ j, (phiJ A a X s j - phiJ A a X t j) * (s j - t j) = A * (∑ j, (s j - t j)) ^ 2
      + a * ∑ u, (Real.sinh (∑ j, s j * X u j) - Real.sinh (∑ j, t j * X u j)) * ∑ j, (s j - t j) * X u j := by
  have e : ∀ j, (phiJ A a X s j - phiJ A a X t j) * (s j - t j) = A * (∑ l, (s l - t l)) * (s j - t j)
      + ∑ u, a * ((Real.sinh (∑ l, s l * X u l) - Real.sinh (∑ l, t l * X u l)) * ((s j - t j) * X u j)) := fun j => by
    have h1 : ∑ u, a * ((Real.sinh (∑ l, s l * X u l) - Real.sinh (∑ l, t l * X u l)) * ((s j - t j) * X u j))
        = a * (∑ u, Real.sinh (∑ l, s l * X u l) * X u j - ∑ u, Real.sinh (∑ l, t l * X u l) * X u j) * (s j - t j) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [h1, Finset.sum_sub_distrib]
    unfold phiJ
    ring
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  · ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- **Strong monotonicity.** -/
theorem phiJ_mono {A a c : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) {X : U → J → ℝ} (hX : Sep c X) (s t : J → ℝ) :
    a * c * ∑ j, (s j - t j) ^ 2 ≤ ∑ j, (phiJ A a X s j - phiJ A a X t j) * (s j - t j) := by
  rw [phiJ_inner]
  have h1 : ∑ u, (∑ j, (s j - t j) * X u j) ^ 2
      ≤ ∑ u, (Real.sinh (∑ j, s j * X u j) - Real.sinh (∑ j, t j * X u j)) * ∑ j, (s j - t j) * X u j := by
    refine Finset.sum_le_sum fun u _ => ?_
    have e : ∑ j, (s j - t j) * X u j = ∑ j, s j * X u j - ∑ j, t j * X u j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]; exact sinh_gap _ _
  have h2 := mul_le_mul_of_nonneg_left ((hX fun j => s j - t j).trans h1) ha
  have h3 := mul_nonneg hA (sq_nonneg (∑ j, (s j - t j)))
  rw [mul_assoc]; linarith

/-- Solutions depend on the strength `A` and on the right-hand side in a Lipschitz way. -/
theorem phiJ_stab {A A' a c : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hc : 0 < c) {X : U → J → ℝ} (hX : Sep c X)
    {s t r r' : J → ℝ} (hs : ∀ j, phiJ A a X s j = r j) (ht : ∀ j, phiJ A' a X t j = r' j) :
    (a * c) ^ 2 * ∑ j, (s j - t j) ^ 2 ≤ ∑ j, (r j - r' j - (A - A') * ∑ l, t l) ^ 2 := by
  have h1 := phiJ_mono hA ha.le hX s t
  have e : ∀ j, phiJ A a X s j - phiJ A a X t j = r j - r' j - (A - A') * ∑ l, t l := fun j => by
    rw [hs j, ← ht j]; unfold phiJ; ring
  simp only [e] at h1
  have hp : 0 < a * c := mul_pos ha hc
  generalize (A - A') * ∑ l, t l = M at h1 ⊢
  have h2 : 2 * (a * c) * ∑ j, (r j - r' j - M) * (s j - t j)
      ≤ ∑ j, (r j - r' j - M) ^ 2 + (a * c) ^ 2 * ∑ j, (s j - t j) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [sq_nonneg ((r j - r' j - M) - a * c * (s j - t j))]
  nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]

/-- The solution is unique. -/
theorem phiJ_unique {A a c : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hc : 0 < c) {X : U → J → ℝ} (hX : Sep c X)
    {s t r : J → ℝ} (hs : ∀ j, phiJ A a X s j = r j) (ht : ∀ j, phiJ A a X t j = r j) : s = t := by
  have h := phiJ_stab hA ha hc hX hs ht
  have h0 : ∑ j, (s j - t j) ^ 2 ≤ 0 := by
    have : ∑ j, (r j - r j - (A - A) * ∑ l, t l) ^ 2 = 0 := by simp
    rw [this] at h
    exact nonpos_of_mul_nonpos_right h (pow_pos (mul_pos ha hc) 2)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (s j - t j)).1
    (le_antisymm h0 (Finset.sum_nonneg fun j _ => sq_nonneg _))
  funext j
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h1 j (Finset.mem_univ j)))

/-- The convex potential whose gradient is `Φ - r`. -/
noncomputable def potJ (A a : ℝ) (X : U → J → ℝ) (r s : J → ℝ) : ℝ :=
  A / 2 * (∑ j, s j) ^ 2 + a * ∑ u, Real.cosh (∑ j, s j * X u j) - ∑ j, r j * s j

lemma cosh_quad (x : ℝ) : x ^ 2 / 4 ≤ Real.cosh x := by
  rw [← Real.cosh_abs, Real.cosh_eq, ← sq_abs]
  have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  have h2 := Real.exp_pos (-|x|)
  have h3 := abs_nonneg x
  linarith

lemma norm_sq_le_sum (s : J → ℝ) : ‖s‖ ^ 2 ≤ ∑ j, s j ^ 2 := by
  have h0 : 0 ≤ ∑ j, s j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : ‖s‖ ≤ √(∑ j, s j ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => by
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => s j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j))
  calc ‖s‖ ^ 2 ≤ √(∑ j, s j ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := Real.sq_sqrt h0

lemma potJ_coercive {A a c : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hc : 0 < c) {X : U → J → ℝ} (hX : Sep c X) (r : J → ℝ) :
    Tendsto (potJ A a X r) (cocompact (J → ℝ)) atTop := by
  have hp : 0 < a * c := mul_pos ha hc
  have low : ∀ s : J → ℝ, a * c / 8 * ‖s‖ ^ 2 + -(2 / (a * c) * ∑ j, r j ^ 2) ≤ potJ A a X r s := fun s => by
    have h1 : c * ∑ j, s j ^ 2 / 4 ≤ ∑ u, Real.cosh (∑ j, s j * X u j) := by
      calc c * ∑ j, s j ^ 2 / 4 = (c * ∑ j, s j ^ 2) / 4 := by rw [← Finset.sum_div]; ring
        _ ≤ (∑ u, (∑ j, s j * X u j) ^ 2) / 4 := by have := hX s; linarith
        _ = ∑ u, (∑ j, s j * X u j) ^ 2 / 4 := by rw [Finset.sum_div]
        _ ≤ _ := Finset.sum_le_sum fun u _ => cosh_quad _
    have h2 : ∑ j, r j * s j ≤ 2 / (a * c) * ∑ j, r j ^ 2 + a * c / 8 * ∑ j, s j ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have h3 : 0 ≤ (4 * r j - a * c * s j) ^ 2 / (8 * (a * c)) := by positivity
      have h4 : (4 * r j - a * c * s j) ^ 2 / (8 * (a * c)) = 2 / (a * c) * r j ^ 2 + a * c / 8 * s j ^ 2 - r j * s j := by
        field_simp; ring
      linarith
    have h5 := mul_le_mul_of_nonneg_left h1 ha.le
    have h6 := mul_le_mul_of_nonneg_left (norm_sq_le_sum s) (by positivity : 0 ≤ a * c / 8)
    have h7 : 0 ≤ A / 2 * (∑ j, s j) ^ 2 := by positivity
    have h8 : a * (c * ∑ j, s j ^ 2 / 4) = a * c / 4 * ∑ j, s j ^ 2 := by rw [← Finset.sum_div]; ring
    unfold potJ
    linarith
  refine tendsto_atTop_mono low (tendsto_atTop_add_const_right _ _ ?_)
  exact (((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := J → ℝ))).const_mul_atTop
    (by positivity : 0 < a * c / 8))

/-- **Existence and uniqueness.** -/
theorem phiJ_existsUnique {A a c : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hc : 0 < c) {X : U → J → ℝ} (hX : Sep c X) (r : J → ℝ) :
    ∃! s : J → ℝ, ∀ j, phiJ A a X s j = r j := by
  classical
  have cont : Continuous (potJ A a X r) := by unfold potJ; fun_prop
  obtain ⟨s, hs⟩ := cont.exists_forall_le (potJ_coercive hA ha hc hX r)
  have sol : ∀ j, phiJ A a X s j = r j := fun j => by
    let g : ℝ → ℝ := fun t => potJ A a X r fun i => s i + t * if i = j then 1 else 0
    have eg : g = fun t => A / 2 * (∑ i, s i + t) ^ 2 + a * ∑ u, Real.cosh (∑ i, s i * X u i + t * X u j)
        - (∑ i, r i * s i + t * r j) := by
      funext t
      have h1 : ∑ i, (s i + t * if i = j then 1 else 0) = ∑ i, s i + t := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      have h2 : ∀ v : J → ℝ, ∑ i, (s i + t * if i = j then 1 else 0) * v i = ∑ i, s i * v i + t * v j := fun v => by
        simp only [add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (fun h => absurd (Finset.mem_univ j) h)]
        simp
      have h3 : ∑ i, r i * (s i + t * if i = j then 1 else 0) = ∑ i, r i * s i + t * r j := by
        have := h2 r
        simp only [mul_comm (r _)]
        exact this
      show potJ A a X r _ = _
      unfold potJ
      simp only [h1, h2, h3]
    have hd : HasDerivAt g (phiJ A a X s j - r j) 0 := by
      rw [eg]
      have d1 : HasDerivAt (fun t : ℝ => A / 2 * (∑ i, s i + t) ^ 2) (A * ∑ i, s i) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add (∑ i, s i)).pow 2).const_mul (A / 2)).congr_deriv (by simp; ring)
      have d2 : HasDerivAt (fun t : ℝ => a * ∑ u, Real.cosh (∑ i, s i * X u i + t * X u j))
          (a * ∑ u, Real.sinh (∑ i, s i * X u i) * X u j) 0 := by
        refine (HasDerivAt.fun_sum fun u _ => ?_).const_mul a
        exact (((hasDerivAt_id (0 : ℝ)).mul_const (X u j)).const_add (∑ i, s i * X u i)).cosh.congr_deriv (by simp)
      have d3 : HasDerivAt (fun t : ℝ => ∑ i, r i * s i + t * r j) (r j) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (r j)).const_add (∑ i, r i * s i)).congr_deriv (by simp)
      exact (d1.add d2).sub d3
    have hm : IsLocalMin g 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      have : g 0 = potJ A a X r s := by show potJ A a X r _ = _; simp
      rw [this]; exact hs _
    exact sub_eq_zero.1 (hm.hasDerivAt_eq_zero hd)
  exact ⟨s, sol, fun t ht => phiJ_unique hA ha hc hX ht sol⟩

end Core

/-! ## Sums over the training points of one fold -/

section Fold
variable {q K b : ℕ}

/-- The training points of fold `k`. -/
abbrev Out (K b : ℕ) (k : Fin K) := {j : Pt K b // j.1 ≠ k}

lemma sum_out {k : Fin K} {f : Pt K b → ℝ} (hf : ∀ j, j.1 = k → f j = 0) : ∑ j, f j = ∑ j : Out K b k, f j.1 := by
  rw [← Finset.sum_subtype (univ.filter fun j : Pt K b => j.1 ≠ k) (by simp) f, Finset.sum_filter_of_ne]
  intro j _ h e
  exact h (hf j e)

/-- `Φ` at a vector which lives on the training points of fold `k`. -/
lemma Phi_out (A a : ℝ) (ζ : Fin q → Pt K b → ℝ) {k : Fin K} {s : Pt K b → ℝ} (hs : ∀ j, j.1 = k → s j = 0) (i : Pt K b) :
    Phi A a ζ s i = A * ∑ j : Out K b k, s j.1 + a * ∑ u, Real.sinh (∑ j : Out K b k, s j.1 * ζ u j.1) * ζ u i := by
  unfold Phi
  rw [sum_out hs]
  have e : ∀ u, ∑ j, s j * ζ u j = ∑ j : Out K b k, s j.1 * ζ u j.1 := fun u =>
    sum_out fun j hj => by rw [hs j hj, zero_mul]
  simp only [e]

/-- Extension by zero of a vector on the training points of fold `k`. -/
def ext0 {k : Fin K} (s : Out K b k → ℝ) (j : Pt K b) : ℝ := if h : j.1 ≠ k then s ⟨j, h⟩ else 0

lemma ext0_in {k : Fin K} (s : Out K b k → ℝ) (j : Pt K b) (hj : j.1 = k) : ext0 s j = 0 := by
  unfold ext0; rw [dite_eq_right (not_not.2 hj)]

lemma ext0_out {k : Fin K} (s : Out K b k → ℝ) (j : Out K b k) : ext0 s j.1 = s j := by
  unfold ext0; rw [dite_eq_left j.2]

/-- The interpolation equations of fold `k` as equations over its training points. -/
theorem isSol_iff (A a : ℝ) (ζ : Fin q → Pt K b → ℝ) (r : Pt K b → ℝ) (k : Fin K) (s : Pt K b → ℝ) :
    IsSol A a ζ r k s ↔ (∀ j, j.1 = k → s j = 0) ∧
      ∀ j : Out K b k, phiJ A a (fun u (j : Out K b k) => ζ u j.1) (fun j => s j.1) j = r j.1 := by
  refine and_congr_right fun hs => ⟨fun h j => ?_, fun h j hj => ?_⟩
  · rw [← h j.1 j.2, Phi_out A a ζ hs]; rfl
  · rw [← h ⟨j, hj⟩, Phi_out A a ζ hs]; rfl

/-- When every sign pattern occurs, the features separate the points. -/
theorem sep_out {ζ : Fin q → Pt K b → ℝ} (hζ : AllPat ζ) (k : Fin K) :
    Sep 1 fun u (j : Out K b k) => ζ u j.1 := fun δ => by
  classical
  obtain ⟨u, hu⟩ := hζ fun j => if h : j.1 ≠ k then decide (0 ≤ δ ⟨j, h⟩) else true
  have e : ∀ j : Out K b k, δ j * ζ u j.1 = |δ j| := fun j => by
    rw [hu]
    unfold sv
    beta_reduce
    rw [dite_eq_left j.2]
    by_cases h : 0 ≤ δ j
    · rw [abs_of_nonneg h]; simp [sg, h]
    · rw [abs_of_neg (not_le.1 h)]; simp [sg, h]
  have h1 : ∑ j, δ j ^ 2 ≤ (∑ j : Out K b k, δ j * ζ u j.1) ^ 2 := by
    simp only [e]
    calc ∑ j, δ j ^ 2 = ∑ j, |δ j| ^ 2 := by simp only [sq_abs]
      _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => abs_nonneg _
  rw [one_mul]
  exact h1.trans (Finset.single_le_sum (f := fun u => (∑ j : Out K b k, δ j * ζ u j.1) ^ 2)
    (fun u _ => sq_nonneg _) (Finset.mem_univ u))

/-- Existence and uniqueness of the solution of the interpolation equations. -/
theorem isSol_existsUnique {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) {ζ : Fin q → Pt K b → ℝ} (hζ : AllPat ζ)
    (r : Pt K b → ℝ) (k : Fin K) : ∃! s, IsSol A a ζ r k s := by
  obtain ⟨s, hs, hu⟩ := phiJ_existsUnique hA ha one_pos (sep_out hζ k) fun j => r j.1
  refine ⟨ext0 s, (isSol_iff A a ζ r k _).2 ⟨ext0_in s, fun j => ?_⟩, fun t ht => ?_⟩
  · have e : (fun j : Out K b k => ext0 s j.1) = s := funext (ext0_out s)
    rw [e]; exact hs j
  · obtain ⟨h1, h2⟩ := (isSol_iff A a ζ r k t).1 ht
    have h3 := hu _ h2
    funext j
    by_cases h : j.1 = k
    · rw [h1 j h, ext0_in s j h]
    · have := congrFun h3 ⟨j, h⟩
      rw [ext0_out s ⟨j, h⟩, ← this]

/-- `sol` solves the equations. -/
theorem sol_isSol {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) {ζ : Fin q → Pt K b → ℝ} (hζ : AllPat ζ)
    (r : Pt K b → ℝ) (k : Fin K) : IsSol A a ζ r k (sol A a ζ r k) := by
  have h := (isSol_existsUnique hA ha hζ r k).exists
  unfold sol
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Every solution is `sol`. -/
theorem sol_eq {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) {ζ : Fin q → Pt K b → ℝ} (hζ : AllPat ζ)
    {r : Pt K b → ℝ} {k : Fin K} {s : Pt K b → ℝ} (hs : IsSol A a ζ r k s) : sol A a ζ r k = s :=
  (isSol_existsUnique hA ha hζ r k).unique (sol_isSol hA ha hζ r k) hs

/-- The solution is continuous in the strength of the good feature and in the right-hand side. -/
theorem sol_continuousOn {a : ℝ} (ha : 0 < a) {ζ : Fin q → Pt K b → ℝ} (hζ : AllPat ζ) (k : Fin K) :
    ContinuousOn (fun c : ℝ × (Pt K b → ℝ) => sol c.1 a ζ c.2 k) (Set.Ici 0 ×ˢ Set.univ) := by
  intro c₀ hc₀
  have h₀ : 0 ≤ c₀.1 := hc₀.1
  obtain ⟨z₀, e₀⟩ := (isSol_iff _ _ _ _ _ _).1 (sol_isSol h₀ ha hζ c₀.2 k)
  let g : ℝ × (Pt K b → ℝ) → ℝ := fun c => √((a ^ 2)⁻¹ * ∑ j : Out K b k,
    (c.2 j.1 - c₀.2 j.1 - (c.1 - c₀.1) * ∑ l : Out K b k, sol c₀.1 a ζ c₀.2 k l.1) ^ 2)
  have hg : Continuous g := by fun_prop
  have hg0 : g c₀ = 0 := by simp [g]
  have hT : Tendsto g (𝓝[Set.Ici 0 ×ˢ Set.univ] c₀) (𝓝 0) := by
    rw [← hg0]; exact hg.continuousAt.continuousWithinAt
  refine tendsto_pi_nhds.2 fun i => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hT)
  filter_upwards [self_mem_nhdsWithin] with c hc
  have h : 0 ≤ c.1 := hc.1
  obtain ⟨z, e⟩ := (isSol_iff _ _ _ _ _ _).1 (sol_isSol h ha hζ c.2 k)
  have st := phiJ_stab h ha one_pos (sep_out hζ k) e e₀
  rw [mul_one] at st
  rw [Real.dist_eq]
  by_cases hi : i.1 = k
  · rw [z i hi, z₀ i hi, sub_zero, abs_zero]; exact Real.sqrt_nonneg _
  · refine Real.abs_le_sqrt ?_
    have h1 : (sol c.1 a ζ c.2 k i - sol c₀.1 a ζ c₀.2 k i) ^ 2
        ≤ ∑ j : Out K b k, (sol c.1 a ζ c.2 k j.1 - sol c₀.1 a ζ c₀.2 k j.1) ^ 2 :=
      Finset.single_le_sum (f := fun j : Out K b k => (sol c.1 a ζ c.2 k j.1 - sol c₀.1 a ζ c₀.2 k j.1) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ (⟨i, hi⟩ : Out K b k))
    refine h1.trans ?_
    rw [inv_mul_eq_div, le_div_iff₀ (pow_pos ha 2), mul_comm]
    exact st

end Fold
end Fit

/-- **Existence, uniqueness and continuity of the solution of the interpolation equations.** -/
theorem solFacts : SolFacts := fun _ _ _ _ _ ha hζ =>
  ⟨fun _ hA r k => Fit.isSol_existsUnique hA ha hζ.2 r k, fun k => Fit.sol_continuousOn ha hζ.2 k⟩

end OpenInterp
