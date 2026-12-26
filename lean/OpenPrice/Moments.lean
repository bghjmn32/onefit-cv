import OpenPrice.LimitTV
import OpenPrice.Labels
/-! # Second moments of the centred losses on the hard family

`p E J_i J_j / (4 λ₀²)` tends to `D` on the diagonal, to `0` for two points of one fold and to `a_w² C(m, q - 1)` across
folds, at rate `p^{-1/2}` and uniformly for bounded locations; hence `C_n / D_n → C / D`. The centred losses are `ε` times
polynomials in the counts and the normal numbers. At `ε = 0` the second moments are exact for every `p`; the rest is `O(ε)`
because the counts have exponential moments bounded in `p`. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenPrice
open PriceOfTable TwoStepNetwork

/-! ## The polynomials of the closed form have polynomial growth -/

namespace Gro
variable {V W : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup W]

lemma avg {K b : ℕ} (k : Fin K) {F : Pt K b → ℝ → V → W → ℝ} (h : ∀ j, Gro (F j)) :
    Gro fun ε v w => avgOut k fun j => F j ε v w := by
  unfold avgOut; simpa only [div_eq_mul_inv] using (sum _ h).mul (const _)

lemma av {K b : ℕ} {F : Typ K b → ℝ → V → W → ℝ} (h : ∀ σ, Gro (F σ)) : Gro fun ε v w => Av fun σ => F σ ε v w := by
  unfold Av; simpa only [div_eq_mul_inv] using (sum _ h).mul (const _)

end Gro

namespace Prm
variable {h : ℕ} (π : Prm h) {K b : ℕ}

lemma gro_v (σ : Typ K b) : Gro fun (_ : ℝ) (v : Typ K b → ℝ) (_ : Option (Pt K b) → ℝ) => v σ :=
  Gro.left fun v => norm_le_pi_norm v σ
lemma gro_w (c : Option (Pt K b)) : Gro fun (_ : ℝ) (_ : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) => w c :=
  Gro.right fun w => norm_le_pi_norm w c
lemma gro_rho (j : Pt K b) : Gro fun (_ : ℝ) (_ : Typ K b → ℝ) w => π.rho w j := by
  unfold rho; exact (((gro_w none).cmul _).add ((gro_w (some j)).cmul _)).neg
lemma gro_mE (k : Fin K) (s : Pt K b → ℝ) : Gro fun ε (_ : Typ K b → ℝ) w => π.mE ε w k s := by
  unfold mE; exact (Gro.const _).add (Gro.eps.mul (Gro.avg k fun j => (π.gro_rho j).mul (Gro.const _)))
lemma gro_R1 (k : Fin K) (j : Pt K b) : Gro fun ε v w => π.R1 ε v w k j := by
  unfold R1
  exact (((π.gro_rho j).cmul _).sub ((Gro.avg k fun j => π.gro_rho j).cmul _)).sub
    ((Gro.sum _ fun σ => (gro_v σ).mul ((π.gro_mE k _).mul (Gro.const _))).cmul _)
lemma gro_nE (k : Fin K) (s : Pt K b → ℝ) : Gro fun ε v w => π.nE ε v w k s := by
  unfold nE; exact (Gro.const _).add (Gro.eps.mul (Gro.avg k fun j => (π.gro_R1 k j).mul (Gro.const _)))
lemma gro_BE (k : Fin K) (s : Pt K b → ℝ) : Gro fun ε v w => π.BE ε v w k s := by
  unfold BE
  exact ((π.gro_mE k s).add (π.gro_nE k s)).mul
    (Gro.prod _ fun l => (Gro.const _).add (((π.gro_mE k s).mul (π.gro_nE k s)).cmul _))
lemma gro_sh (k : Fin K) : Gro fun ε v w => π.sh (b := b) ε v w k := by
  unfold sh; exact ((Gro.avg k fun j => π.gro_rho j).add (Gro.avg k fun j => π.gro_R1 k j)).cmul _
lemma gro_YY (i : Pt K b) : Gro fun ε v w => π.YY ε v w i := by
  unfold YY
  exact ((π.gro_rho i).neg.add (π.gro_sh i.1)).add
    ((Gro.sum _ fun σ => (gro_v σ).mul ((π.gro_BE i.1 _).mul (Gro.const _))).cmul _)
lemma gro_Uk (k : Fin K) : Gro fun ε v w => π.Uk (b := b) ε v w k := by
  unfold Uk; exact ((gro_w none).cmul _).add (π.gro_sh k)
lemma gro_Vk (k : Fin K) : Gro fun ε v w => π.Vk (b := b) ε v w k := by
  unfold Vk
  exact ((π.gro_Uk k).sq.add (Gro.const _)).add
    (((Gro.av fun σ => (π.gro_BE k _).sq).add (Gro.eps.mul (Gro.sum _ fun σ => (gro_v σ).mul (π.gro_BE k _).sq))).cmul _)

/-- `J_i / ε` as a polynomial. -/
noncomputable def GG (ε : ℝ) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) (i : Pt K b) : ℝ :=
  -(2 * π.lam0) * (π.YY ε v w i - π.Uk ε v w i.1) + ε * (π.YY ε v w i ^ 2 - π.Vk ε v w i.1)

lemma gro_GG (i : Pt K b) : Gro fun ε v w => π.GG ε v w i := by
  unfold GG
  exact (((π.gro_YY i).sub (π.gro_Uk i.1)).cmul _).add (Gro.eps.mul ((π.gro_YY i).sq.sub (π.gro_Vk i.1)))

lemma measurable_GG (ε : ℝ) (i : Pt K b) : Measurable fun q : (Typ K b → ℝ) × (Option (Pt K b) → ℝ) => π.GG ε q.1 q.2 i := by
  have c : Continuous fun q : (Typ K b → ℝ) × (Option (Pt K b) → ℝ) => ((ε, q.1), q.2) := by fun_prop
  have c1 := (π.smooth_YY i).continuous.comp c
  have c2 := (π.smooth_Uk (b := b) i.1).continuous.comp c
  have c3 := (π.smooth_Vk (b := b) i.1).continuous.comp c
  unfold GG
  exact ((continuous_const.mul (c1.sub c2)).add (continuous_const.mul ((c1.pow 2).sub c3))).measurable

lemma measurable_YY (ε : ℝ) (i : Pt K b) : Measurable fun q : (Typ K b → ℝ) × (Option (Pt K b) → ℝ) => π.YY ε q.1 q.2 i :=
  ((π.smooth_YY i).continuous.comp
    (by fun_prop : Continuous fun q : (Typ K b → ℝ) × (Option (Pt K b) → ℝ) => ((ε, q.1), q.2))).measurable

/-- At `ε = 0` the centred loss is linear in the normal number of the point and in the counts. -/
lemma GG_zero {π : Prm h} (hπ : π.Valid K b) (hL : 0 < Lr K b) (v : Typ K b → ℝ) (w : Option (Pt K b) → ℝ) (i : Pt K b) :
    π.GG 0 v w i = -(2 * π.lam0) * (π.σ₀ * w (some i)
      + π.aw * ∑ σ, v σ * (esy (2 * h + 1) i.1 (sv σ) * sv σ i)) := by
  have e1 : π.κ₁ * Lr K b * ∑ σ, v σ * (π.BE 0 v w i.1 (sv σ) * sv σ i)
      = π.aw * ∑ σ, v σ * (esy (2 * h + 1) i.1 (sv σ) * sv σ i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    linear_combination v σ * sv σ i * BE_zero hπ hL v w i.1 σ
  unfold GG YY Uk
  rw [e1]
  unfold rho
  ring

end Prm

/-! ## The second moments on the hard family -/

section Hard
variable {h : ℕ} {π : Prm h} {K b : ℕ}

/-- Centred loss of point `i` on the hard family, as a function of the location, the normal numbers and the signs. -/
noncomputable def jj (π : Prm h) (p : ℕ) (ϑ : ℝ) (q : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)) (i : Pt K b) : ℝ :=
  resOut (π.cst K b p) q.2 (res0 π p ϑ q.1) i ^ 2
    - riskK (π.cst K b p) q.2 (res0 π p ϑ q.1) i.1 (π.r₀ - eps p * ϑ) ((eps p * π.σ₀) ^ 2)

/-- Limit of the second moments divided by `4 λ₀²`: `D`, `0` inside a fold, `a_w² C(m, q - 1)` across folds. -/
noncomputable def Prm.smom (π : Prm h) (i j : Pt K b) : ℝ :=
  if i = j then π.D K b else if i.1 = j.1 then 0 else π.aw ^ 2 * (((K - 2) * b).choose (2 * h) : ℝ)

/-- The normal numbers with the location in front. -/
noncomputable def wv (π : Prm h) (ϑ : ℝ) (g : Pt K b → ℝ) : Option (Pt K b) → ℝ := fun o => o.elim (ϑ / π.τH) g

lemma measurable_wv (ϑ : ℝ) : Measurable (wv (K := K) (b := b) π ϑ) := Measurable.of_eval fun o => by
  cases o with
  | none => exact measurable_const
  | some i => exact measurable_pi_apply i

lemma norm_wv (hτ : 0 < π.τH) {ϑ Λ : ℝ} (hϑ : |ϑ| ≤ Λ) (g : Pt K b → ℝ) : ‖wv π ϑ g‖ ≤ Λ / π.τH + ‖g‖ := by
  have h2 : 0 ≤ Λ / π.τH := div_nonneg ((abs_nonneg _).trans hϑ) hτ.le
  have h3 := norm_nonneg g
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun o => ?_
  cases o with
  | none =>
    show ‖ϑ / π.τH‖ ≤ _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hτ]
    have := div_le_div_of_nonneg_right hϑ hτ.le
    linarith
  | some i =>
    have h1 := norm_le_pi_norm g i
    show ‖g i‖ ≤ _
    linarith

lemma res0_eq (hτ : 0 < π.τH) (p : ℕ) (ϑ : ℝ) (g : Pt K b → ℝ) : res0 π p ϑ g = rr π p (wv π ϑ g) := by
  have e0 : π.τH * wv π ϑ g none = ϑ := mul_div_cancel₀ _ hτ.ne'
  funext j
  unfold res0 rr Prm.rho
  rw [e0]
  show _ = π.r₀ + eps p * -(ϑ + π.σ₀ * g j)
  ring

/-- The centred loss is `ε` times a polynomial. -/
lemma jj_eq (hπ : π.Valid K b) (hL : 0 < Lr K b) {p : ℕ} (hp : 0 < p) (ϑ : ℝ) {q : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)}
    (hζ : ∀ u j, q.2 u j = 1 ∨ q.2 u j = -1) (i : Pt K b) :
    jj π p ϑ q i = eps p * π.GG (eps p) (cnt q.2) (wv π ϑ q.1) i := by
  have e0 : π.τH * wv π ϑ q.1 none = ϑ := mul_div_cancel₀ _ hπ.τH_pos.ne'
  unfold jj riskK
  rw [res0_eq hπ.τH_pos, resOut_eq π hL hp hζ, shiftK_eq π hL hp hζ, slope_sq π hL hp hζ]
  unfold Prm.GG Prm.Vk Prm.Uk Prm.lam0
  rw [e0]
  ring

/-- Second moments of the polynomial at `ε = 0`. -/
lemma zero_mean (hπ : π.Valid K b) (hL : 0 < Lr K b) {p : ℕ} (hp : 0 < p) (ϑ : ℝ) (i j : Pt K b) :
    ∫ q, π.GG 0 (cnt q.2) (wv π ϑ q.1) i * π.GG 0 (cnt q.2) (wv π ϑ q.1) j ∂((stdTable K b).prod (signLaw p K b))
      = 4 * π.lam0 ^ 2 * π.smom i j := by
  let T : Pt K b → (Fin p → Pt K b → ℝ) → ℝ := fun i => lf fun s => esy (2 * h + 1) i.1 s * s i
  have e : ∀ q : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ), π.GG 0 (cnt q.2) (wv π ϑ q.1) i * π.GG 0 (cnt q.2) (wv π ϑ q.1) j
      = 4 * π.lam0 ^ 2 * π.σ₀ ^ 2 * ((q.1 i * q.1 j) * 1) + 4 * π.lam0 ^ 2 * π.σ₀ * π.aw * (q.1 i * T j q.2)
        + 4 * π.lam0 ^ 2 * π.σ₀ * π.aw * (q.1 j * T i q.2) + 4 * π.lam0 ^ 2 * π.aw ^ 2 * (1 * (T i q.2 * T j q.2)) := fun q => by
    rw [Prm.GG_zero hπ hL, Prm.GG_zero hπ hL]
    show -(2 * π.lam0) * (π.σ₀ * q.1 i + π.aw * T i q.2) * (-(2 * π.lam0) * (π.σ₀ * q.1 j + π.aw * T j q.2)) = _
    ring
  have Tb : ∀ i ζ, |T i ζ| ≤ ∑ σ : Typ K b, eps p * p * |esy (2 * h + 1) i.1 (sv σ) * sv σ i| := fun i ζ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (cnt_bound ζ σ) (abs_nonneg _))
  have Tm : ∀ i, Measurable (T i) := fun i => measurable_lf _ p
  have Ti : ∀ i, Integrable (T i) (signLaw p K b) := fun i =>
    Integrable.of_bound (Tm i).aestronglyMeasurable _ (ae_of_all _ fun ζ => Tb i ζ)
  have TT : Integrable (fun ζ => T i ζ * T j ζ) (signLaw p K b) :=
    (Ti j).bdd_mul (Tm i).aestronglyMeasurable (ae_of_all _ fun ζ => Tb i ζ)
  have gL : ∀ i : Pt K b, MemLp (fun g : Pt K b → ℝ => g i) 2 (stdTable K b) := fun i =>
    (memLp_id_gaussianReal 2).comp_measurePreserving (mp_coord i)
  have gi : ∀ i : Pt K b, Integrable (fun g : Pt K b → ℝ => g i) (stdTable K b) := fun i => (gL i).integrable one_le_two
  have gg : Integrable (fun g : Pt K b → ℝ => g i * g j) (stdTable K b) := (gL i).integrable_mul (gL j)
  have g0 : ∀ i : Pt K b, ∫ g : Pt K b → ℝ, g i ∂stdTable K b = 0 := fun i =>
    (integral_mp (F := fun x => x) (mp_coord i) measurable_id).trans integral_id_gaussianReal
  have g1 : ∫ g : Pt K b → ℝ, g i * g j ∂stdTable K b = if i = j then 1 else 0 := by
    have := integral_pi_mul (ι := Pt K b) (gaussianReal 0 1) (f := fun x => x) (g := fun x => x) measurable_id measurable_id
      integral_id_gaussianReal i j
    simp only [← pow_two, gauss_sq] at this
    exact this
  have T2 : ∫ ζ, T i ζ * T j ζ ∂signLaw p K b = _ :=
    (integral_lf_mul _ _ hp).trans (acov_WW (K := K) (b := b) (2 * h) i j)
  have a1 := (gg.mul_prod (integrable_const (μ := signLaw p K b) (1 : ℝ))).const_mul (4 * π.lam0 ^ 2 * π.σ₀ ^ 2)
  have a2 := ((gi i).mul_prod (Ti j)).const_mul (4 * π.lam0 ^ 2 * π.σ₀ * π.aw)
  have a3 := ((gi j).mul_prod (Ti i)).const_mul (4 * π.lam0 ^ 2 * π.σ₀ * π.aw)
  have a4 := ((integrable_const (μ := stdTable K b) (1 : ℝ)).mul_prod TT).const_mul (4 * π.lam0 ^ 2 * π.aw ^ 2)
  simp only [e]
  rw [integral_four a1 a2 a3 a4, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_prod_mul (fun g : Pt K b → ℝ => g i * g j) fun _ => 1,
    integral_prod_mul (fun g : Pt K b → ℝ => g i) (T j), integral_prod_mul (fun g : Pt K b → ℝ => g j) (T i),
    integral_prod_mul (fun _ => 1) fun ζ => T i ζ * T j ζ, g0, g0, g1, T2]
  simp only [integral_const, probReal_univ, smul_eq_mul]
  unfold Prm.smom Prm.D
  split_ifs <;> ring

/-- Bound for the size of counts and normal numbers with a product of two functions that do not depend on `p`. -/
lemma sz_wv_le (hτ : 0 < π.τH) {ϑ Λ : ℝ} (hϑ : |ϑ| ≤ Λ) (N : ℕ) {p : ℕ} (g : Pt K b → ℝ) (ζ : Fin p → Pt K b → ℝ) :
    sz (cnt ζ) (wv π ϑ g) ^ N ≤ N.factorial * Real.exp 1 * Real.exp (Λ / π.τH) * (Real.exp ‖g‖ * Real.exp ‖cnt ζ‖) := by
  have h2 : Real.exp ‖wv π ϑ g‖ ≤ Real.exp (Λ / π.τH) * Real.exp ‖g‖ := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (norm_wv hτ hϑ g)
  have h3 : (0 : ℝ) ≤ N.factorial * Real.exp 1 := by positivity
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos ‖cnt ζ‖).le) h3
  calc _ ≤ _ := sz_pow_le (cnt ζ) (wv π ϑ g) N
    _ ≤ _ := h4
    _ = _ := by ring

lemma measurable_draw {f : (Typ K b → ℝ) × (Option (Pt K b) → ℝ) → ℝ} (hf : Measurable f) (p : ℕ) (ϑ : ℝ) :
    Measurable fun q : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => f (cnt q.2, wv π ϑ q.1) := by
  have m1 : Measurable fun q : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => cnt q.2 := (measurable_cnt p).comp measurable_snd
  have m2 : Measurable fun q : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => wv π ϑ q.1 :=
    (measurable_wv (π := π) ϑ).comp measurable_fst
  exact hf.comp (m1.prodMk m2)

lemma abs_eps_le {p : ℕ} (hp : 1 ≤ p) : |eps p| ≤ 1 := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  refine (sq_le_one_iff_abs_le_one _).1 ?_
  rw [eps_sq, div_le_one (by linarith)]; exact hp'

/-- Functions of polynomial growth of the counts and the normal numbers are integrable. -/
lemma integrable_gro {F : ℝ → (Typ K b → ℝ) → (Option (Pt K b) → ℝ) → ℝ} (hF : Gro F) (hτ : 0 < π.τH) [Nonempty (Pt K b)]
    {p : ℕ} (ϑ : ℝ) {ε : ℝ} (hε : |ε| ≤ 1)
    (m : Measurable fun q : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => F ε (cnt q.2) (wv π ϑ q.1)) :
    Integrable (fun q : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => F ε (cnt q.2) (wv π ϑ q.1))
      ((stdTable K b).prod (signLaw p K b)) := by
  obtain ⟨C, N, hC, H⟩ := hF
  have iD : Integrable (fun q : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => Real.exp ‖q.1‖ * Real.exp ‖cnt q.2‖)
      ((stdTable K b).prod (signLaw p K b)) := integrable_exp_normal.mul_prod (integrable_exp_cnt p)
  refine (iD.const_mul (C * (N.factorial * Real.exp 1 * Real.exp (|ϑ| / π.τH)))).mono' m.aestronglyMeasurable
    (ae_of_all _ fun q => ((H ε _ _ hε).1).trans ?_)
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left (sz_wv_le hτ le_rfl N q.1 q.2) hC

lemma signLaw_ae (p : ℕ) : ∀ᵐ ζ ∂signLaw p K b, ∀ u j, ζ u j = 1 ∨ ζ u j = -1 := ae_all_iff.2 fun u =>
  (measurePreserving_eval (fun _ : Fin p => colLaw K b) u).quasiMeasurePreserving.ae col_signs

/-- `p E J_i J_j` through the polynomials. -/
lemma jj_mean (hπ : π.Valid K b) (hL : 0 < Lr K b) {p : ℕ} (hp : 0 < p) (ϑ : ℝ) (i j : Pt K b) :
    p * ∫ q, jj π p ϑ q i * jj π p ϑ q j ∂((stdTable K b).prod (signLaw p K b))
      = ∫ q, π.GG (eps p) (cnt q.2) (wv π ϑ q.1) i * π.GG (eps p) (cnt q.2) (wv π ϑ q.1) j
          ∂((stdTable K b).prod (signLaw p K b)) := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := stdTable K b) (ν := signLaw p K b)).ae (signLaw_ae p)] with q hq
  rw [jj_eq hπ hL hp ϑ hq, jj_eq hπ hL hp ϑ hq]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1 : (p : ℝ) * eps p ^ 2 = 1 := by rw [eps_sq]; field_simp
  linear_combination (π.GG (eps p) (cnt q.2) (wv π ϑ q.1) i * π.GG (eps p) (cnt q.2) (wv π ϑ q.1) j) * h1

/-- **Second moments with rate**: `|p E J_i J_j - 4 λ₀² S_ij| ≤ B p^{-1/2}` for every number of features and every location in
a bounded interval. -/
theorem jj_moment (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (Λ : ℝ) (i j : Pt K b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℕ, 1 ≤ p → ∀ ϑ : ℝ, |ϑ| ≤ Λ →
      |p * ∫ q, jj π p ϑ q i * jj π p ϑ q j ∂((stdTable K b).prod (signLaw p K b)) - 4 * π.lam0 ^ 2 * π.smom i j|
        ≤ eps p * B := by
  have hL := Lr_pos hK hb
  have : Nonempty (Pt K b) := ⟨i⟩
  have gG := (π.gro_GG i).mul (π.gro_GG j)
  obtain ⟨C, N, hC, H⟩ := id gG
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = N.factorial * Real.exp 1 * Real.exp (Λ / π.τH) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have Ig0 : 0 ≤ ∫ g, Real.exp ‖g‖ ∂stdTable K b := integral_nonneg fun g => (Real.exp_pos _).le
  refine ⟨C * A * ((∫ g, Real.exp ‖g‖ ∂stdTable K b) * (Fintype.card (Typ K b) * (2 * Real.exp 1))), by positivity,
    fun p hp ϑ hϑ => ?_⟩
  have e0 : 0 ≤ eps p := by unfold eps; positivity
  have ea := abs_eps_le hp
  have iD : Integrable (fun q : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => C * A * (Real.exp ‖q.1‖ * Real.exp ‖cnt q.2‖))
      ((stdTable K b).prod (signLaw p K b)) := (integrable_exp_normal.mul_prod (integrable_exp_cnt p)).const_mul _
  have iF : ∀ ε, |ε| ≤ 1 → Integrable (fun q : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) =>
      π.GG ε (cnt q.2) (wv π ϑ q.1) i * π.GG ε (cnt q.2) (wv π ϑ q.1) j) ((stdTable K b).prod (signLaw p K b)) := fun ε hε =>
    integrable_gro gG hπ.τH_pos ϑ hε (measurable_draw ((π.measurable_GG ε i).mul (π.measurable_GG ε j)) p ϑ)
  rw [jj_mean hπ hL hp, ← zero_mean hπ hL hp ϑ i j, ← integral_sub (iF _ ea) (iF 0 (by simp))]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (ae_of_all _ fun q => abs_nonneg _)
    (iD.const_mul (eps p)) (ae_of_all _ fun q => ?_)).trans ?_)
  · have h1 := (H (eps p) (cnt q.2) (wv π ϑ q.1) ea).2
    rw [abs_of_nonneg e0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ e0)
    rw [hA, mul_assoc C]; exact mul_le_mul_of_nonneg_left (sz_wv_le hπ.τH_pos hϑ N q.1 q.2) hC
  · rw [integral_const_mul, integral_const_mul, integral_prod_mul (fun g : Pt K b → ℝ => Real.exp ‖g‖)
      fun ζ : Fin p → Pt K b → ℝ => Real.exp ‖cnt ζ‖]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (integral_exp_cnt p) Ig0) (mul_nonneg hC A0)) e0

end Hard

/-! ## `D_n` and `C_n` of the hard family -/

section Bridge
open Prm (oo sum_oo)
variable {h : ℕ} {π : Prm h} {K b p : ℕ} {η ν' : ℝ} {ω : Fin h → ℝ}

lemma mkSmp_hard (ϑ : ℝ) (w : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)) :
    mkSmp ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀) w = smp ν' w.1 (res0 π p ϑ w.2.1) w.2.2 := by
  have er : (fun j => π.r₀ - eps p * ϑ - eps p * π.σ₀ * w.2.1 j) = res0 π p ϑ w.2.1 := by
    funext j; unfold res0; ring
  unfold mkSmp; rw [er]; simp only [one_mul]

lemma resid_hard (hω : ∀ l, ω l ≠ 0) (hc : cst η ν' ω = π.cst K b p) (ϑ : ℝ)
    {w : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)} (hy : ∀ j, w.1 j ^ 2 = 1) (i : Pt K b) :
    resid (openRule p η ω) (hardPop π p ν' ϑ) (mkSmp ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀) w) i = jj π p ϑ w.2 i := by
  unfold resid hardPop
  rw [mkSmp_hard, lossTable_smp η ν' _ _ hω hy, foldRisk_pop η ν' _ _ _ hω hy, hc]
  unfold jj riskK
  rw [one_pow, one_mul]

lemma integral_resid_hard (hb : 1 ≤ b) (hω : ∀ l, ω l ≠ 0) (hc : cst η ν' ω = π.cst K b p) (ϑ : ℝ) (i j : Pt K b) :
    ∫ x, resid (openRule p η ω) (hardPop π p ν' ϑ) x i * resid (openRule p η ω) (hardPop π p ν' ϑ) x j
        ∂sampleLaw K b (hardPop π p ν' ϑ)
      = ∫ q, jj π p ϑ q i * jj π p ϑ q j ∂((stdTable K b).prod (signLaw p K b)) := by
  have mT := measurable_openTable (K := K) (b := b) (p := p) η ω
  have mr : ∀ i : Pt K b, Measurable fun x => resid (openRule p η ω) (hardPop π p ν' ϑ) x i := fun i => by
    unfold resid
    exact ((measurable_pi_apply i).comp mT).sub (measurable_foldRisk_gen hb mT i.1)
  have e0 : sampleLaw K b (hardPop π p ν' ϑ)
      = (srcLaw K b p).map (mkSmp ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀)) := sampleLaw_pop _ _ _ _
  have mm : Measurable fun x => resid (openRule p η ω) (hardPop π p ν' ϑ) x i * resid (openRule p η ω) (hardPop π p ν' ϑ) x j :=
    (mr i).mul (mr j)
  rw [e0, integral_map (measurable_mkSmp _ _ _ _).aemeasurable mm.aestronglyMeasurable]
  have e : ∀ᵐ w ∂srcLaw K b p,
      resid (openRule p η ω) (hardPop π p ν' ϑ) (mkSmp ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀) w) i
        * resid (openRule p η ω) (hardPop π p ν' ϑ) (mkSmp ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀) w) j
      = jj π p ϑ w.2 i * jj π p ϑ w.2 j := by
    filter_upwards [srcLaw_ae] with w hw
    rw [resid_hard hω hc ϑ hw, resid_hard hω hc ϑ hw]
  rw [integral_congr_ae e]
  unfold srcLaw
  have := integral_fun_snd (μ := labelLaw K b) (ν := (stdTable K b).prod (signLaw p K b))
    fun q : (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => jj π p ϑ q i * jj π p ϑ q j
  rw [this, probReal_univ, one_smul]

/-- **`D_n` and `C_n` of the hard family**: `p D_n → 4 λ₀² D` and `p C_n → 4 λ₀² C` at rate `p^{-1/2}`, uniformly for
bounded locations and for every choice of step size and starting point that gives the constants of `π`. -/
theorem hard_moments (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (Λ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℕ, 1 ≤ p → ∀ (η ν' : ℝ) (ω : Fin h → ℝ), (∀ l, ω l ≠ 0) → cst η ν' ω = π.cst K b p →
      ∀ ϑ : ℝ, |ϑ| ≤ Λ →
        |p * Dn K b (openRule p η ω) (hardPop π p ν' ϑ) - 4 * π.lam0 ^ 2 * π.D K b| ≤ eps p * B ∧
        |p * Cn K b (openRule p η ω) (hardPop π p ν' ϑ) - 4 * π.lam0 ^ 2 * π.C K b| ≤ eps p * B := by
  choose B B0 hB using fun i j : Pt K b => jj_moment hπ hK hb Λ i j
  have hn : (1 : ℝ) ≤ (K : ℝ) * b := by exact_mod_cast Nat.mul_pos (by omega : 0 < K) hb
  have hn0 : (0 : ℝ) < (K : ℝ) * b := by linarith
  have card : ((Fintype.card (Pt K b) : ℕ) : ℝ) = (K : ℝ) * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  refine ⟨∑ i, ∑ j, B i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => B0 i j, ?_⟩
  intro p hp η ν' ω hω hc ϑ hϑ
  have e0 : 0 ≤ eps p := by unfold eps; positivity
  have I := fun i j => integral_resid_hard (K := K) hb hω hc ϑ i j
  have H := fun i j => hB i j p hp ϑ hϑ
  -- a sum of errors divided by `n`
  have fin : ∀ f : Pt K b → ℝ, (∀ i, |f i| ≤ ∑ j, eps p * B i j) → |(∑ i, f i) / ((K : ℝ) * b)| ≤ eps p * ∑ i, ∑ j, B i j :=
    fun f hf => by
      rw [abs_div, abs_of_pos hn0]
      refine (div_le_self (abs_nonneg _) hn).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hf i).trans (le_of_eq (Finset.mul_sum _ _ _).symm)
  constructor
  · have e : p * Dn K b (openRule p η ω) (hardPop π p ν' ϑ) - 4 * π.lam0 ^ 2 * π.D K b
        = (∑ i, (p * ∫ q, jj π p ϑ q i * jj π p ϑ q i ∂((stdTable K b).prod (signLaw p K b))
            - 4 * π.lam0 ^ 2 * π.smom i i)) / ((K : ℝ) * b) := by
      have e1 : ∀ i : Pt K b, π.smom i i = π.D K b := fun i => by unfold Prm.smom; rw [ite_eq_left rfl]
      unfold Dn
      simp only [pow_two (resid _ _ _ _), I, e1]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card]
      field_simp
    rw [e]
    refine fin _ fun i => (H i i).trans ?_
    exact Finset.single_le_sum (f := fun j => eps p * B i j) (fun j _ => mul_nonneg e0 (B0 i j)) (Finset.mem_univ i)
  · have e : p * Cn K b (openRule p η ω) (hardPop π p ν' ϑ) - 4 * π.lam0 ^ 2 * π.C K b
        = (∑ i, ∑ j, oo i j * (p * ∫ q, jj π p ϑ q i * jj π p ϑ q j ∂((stdTable K b).prod (signLaw p K b))
            - 4 * π.lam0 ^ 2 * π.smom i j)) / ((K : ℝ) * b) := by
      have e1 : ∀ i j : Pt K b, oo i j * π.smom i j = oo i j * (π.aw ^ 2 * (((K - 2) * b).choose (2 * h) : ℝ)) := fun i j => by
        unfold oo Prm.smom
        by_cases h1 : j.1 = i.1
        · simp [h1]
        · rw [ite_eq_right (fun e => h1 (by rw [e]) : ¬i = j), ite_eq_right (fun e => h1 e.symm : ¬i.1 = j.1)]
      have e2 : ∀ i j : Pt K b, oo i j * (p * ∫ q, jj π p ϑ q i * jj π p ϑ q j ∂((stdTable K b).prod (signLaw p K b))
          - 4 * π.lam0 ^ 2 * π.smom i j) = p * (if i.1 = j.1 then 0 else
            ∫ q, jj π p ϑ q i * jj π p ϑ q j ∂((stdTable K b).prod (signLaw p K b)))
          - 4 * π.lam0 ^ 2 * (π.aw ^ 2 * (((K - 2) * b).choose (2 * h) : ℝ)) * oo i j := fun i j => by
        have := e1 i j
        have h2 : oo i j * ∫ q, jj π p ϑ q i * jj π p ϑ q j ∂((stdTable K b).prod (signLaw p K b))
            = if i.1 = j.1 then 0 else ∫ q, jj π p ϑ q i * jj π p ϑ q j ∂((stdTable K b).prod (signLaw p K b)) := by
          unfold oo; by_cases h1 : i.1 = j.1
          · simp [h1]
          · rw [ite_eq_right fun e => h1 e.symm, ite_eq_right h1, one_mul]
        linear_combination (p : ℝ) * h2 - 4 * π.lam0 ^ 2 * this
      unfold Cn
      simp only [I, e2, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_oo, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card]
      unfold Prm.C
      field_simp
    rw [e]
    refine fin _ fun i => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (H i j)
    unfold oo; split_ifs <;> simp

/-- **On the hard family the cross-fold covariance is, in the limit, the multiple `C / D` of the variance.** -/
theorem hard_ratio (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (Λ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ (η ν' : ℝ) (ω : Fin h → ℝ), (∀ l, ω l ≠ 0) → cst η ν' ω = π.cst K b p →
      ∀ ϑ : ℝ, |ϑ| ≤ Λ → 0 < Dn K b (openRule p η ω) (hardPop π p ν' ϑ) ∧
        |Cn K b (openRule p η ω) (hardPop π p ν' ϑ) / Dn K b (openRule p η ω) (hardPop π p ν' ϑ) - π.C K b / π.D K b| < δ := by
  have l0 : 0 < π.lam0 := mul_pos hπ.r₀_pos (by linarith [hπ.cb_lt])
  have D0 := Prm.D_pos hπ
  have d0 : 0 < 4 * π.lam0 ^ 2 * π.D K b := by positivity
  obtain ⟨B, _, hB⟩ := hard_moments hπ hK hb Λ
  have ct : ContinuousAt (fun z : ℝ × ℝ => z.2 / z.1) (4 * π.lam0 ^ 2 * π.D K b, 4 * π.lam0 ^ 2 * π.C K b) :=
    continuousAt_snd.div continuousAt_fst d0.ne'
  have ev := (ct.eventually (Metric.ball_mem_nhds _ hδ)).and (continuousAt_fst.eventually (lt_mem_nhds d0))
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff.1 ev
  have lim : Tendsto (fun p => eps p * B) atTop (𝓝 0) := by
    unfold eps
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const B
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds ρ0)).and (eventually_ge_atTop 1))
  refine ⟨p₀, fun p hp η ν' ω hω hc ϑ hϑ => ?_⟩
  obtain ⟨h1, h2⟩ := hp₀ p hp
  obtain ⟨a, c⟩ := hB p h2 η ν' ω hω hc ϑ hϑ
  have hp' : (0 : ℝ) < p := by exact_mod_cast h2
  obtain ⟨u, w⟩ := @hρ (p * Dn K b (openRule p η ω) (hardPop π p ν' ϑ), p * Cn K b (openRule p η ω) (hardPop π p ν' ϑ))
    (max_lt (by rw [Real.dist_eq]; exact a.trans_lt h1) (by rw [Real.dist_eq]; exact c.trans_lt h1))
  refine ⟨(mul_pos_iff_of_pos_left hp').1 w, ?_⟩
  rw [Real.dist_eq] at u
  rwa [← mul_div_mul_left _ _ hp'.ne', ← mul_div_mul_left (π.C K b) (π.D K b) (by positivity : 4 * π.lam0 ^ 2 ≠ 0)]

/-- The loss table of the hard family is square integrable. -/
lemma memLp_hard (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (hp : 1 ≤ p) (hω : ∀ l, ω l ≠ 0) (hc : cst η ν' ω = π.cst K b p)
    (ϑ : ℝ) (i : Pt K b) : MemLp (fun x => lossTable (openRule p η ω) x i) 2 (sampleLaw K b (hardPop π p ν' ϑ)) := by
  have : Nonempty (Pt K b) := ⟨i⟩
  have mT : Measurable fun x : Pt K b → Feat p × ℝ => lossTable (openRule p η ω) x i :=
    (measurable_pi_apply i).comp (measurable_openTable η ω)
  have mF := measurable_draw (π := π) (((π.measurable_YY (eps p) i).const_mul (eps p)).const_sub π.lam0 |>.pow_const 2) p ϑ
  have L := ((memLp_two_iff_integrable_sq mF.aestronglyMeasurable).2 (integrable_gro
    ((Gro.const π.lam0).sub (Gro.eps.mul (π.gro_YY i))).sq.sq hπ.τH_pos ϑ (abs_eps_le hp) (mF.pow_const 2))).comp_measurePreserving
      (measurePreserving_snd (μ := labelLaw K b) (ν := (stdTable K b).prod (signLaw p K b)))
  have e0 : sampleLaw K b (hardPop π p ν' ϑ)
      = (srcLaw K b p).map (mkSmp ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀)) := sampleLaw_pop _ _ _ _
  rw [e0, memLp_map_measure_iff mT.aestronglyMeasurable (measurable_mkSmp _ _ _ _).aemeasurable]
  refine L.ae_eq ?_
  have s2 : ∀ᵐ w ∂srcLaw K b p, ∀ u j, w.2.2 u j = 1 ∨ w.2.2 u j = -1 :=
    (Measure.quasiMeasurePreserving_snd (μ := labelLaw K b)).ae
      ((Measure.quasiMeasurePreserving_snd (μ := stdTable K b)).ae (signLaw_ae p))
  filter_upwards [srcLaw_ae, s2] with w hw hs
  show (π.lam0 - eps p * π.YY (eps p) (cnt w.2.2) (wv π ϑ w.2.1) i) ^ 2 = lossTable (openRule p η ω) (mkSmp _ _ _ _ w) i
  rw [mkSmp_hard, lossTable_smp η ν' _ _ hω hw, hc, res0_eq hπ.τH_pos, resOut_eq π (Lr_pos hK hb) hp hs]

/-- Two points of one fold: the product of their centred losses has mean exactly `0`, for every number of features. -/
theorem hard_same_fold (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (hp : 1 ≤ p) (hω : ∀ l, ω l ≠ 0)
    (hc : cst η ν' ω = π.cst K b p) (ϑ : ℝ) {i j : Pt K b} (hij : i ≠ j) (hf : i.1 = j.1) :
    ∫ x, resid (openRule p η ω) (hardPop π p ν' ϑ) x i * resid (openRule p η ω) (hardPop π p ν' ϑ) x j
      ∂sampleLaw K b (hardPop π p ν' ϑ) = 0 :=
  Mpq_same_fold (sqInt_of_table (by omega) hb (measurable_openTable η ω) (memLp_hard hπ hK hb hp hω hc ϑ)) hij hf

/-- **The textbook standard error on the hard family**: the mean squared error of the cross-validation estimate, divided by
the value `D_n / n` for uncorrelated held-out losses, tends to `1 + C / D`. -/
theorem hard_mse (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (Λ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ (η ν' : ℝ) (ω : Fin h → ℝ), (∀ l, ω l ≠ 0) → cst η ν' ω = π.cst K b p →
      ∀ ϑ : ℝ, |ϑ| ≤ Λ → 0 < Dn K b (openRule p η ω) (hardPop π p ν' ϑ) ∧
        |(∫ x, (Rhat (lossTable (openRule p η ω) x) - Rbar (openRule p η ω) (hardPop π p ν' ϑ) x) ^ 2
            ∂sampleLaw K b (hardPop π p ν' ϑ)) / (Dn K b (openRule p η ω) (hardPop π p ν' ϑ) / ((K : ℝ) * b))
          - (1 + π.C K b / π.D K b)| < δ := by
  obtain ⟨p₀, H⟩ := hard_ratio hπ hK hb Λ hδ
  refine ⟨max p₀ 1, fun p hp η ν' ω hω hc ϑ hϑ => ?_⟩
  obtain ⟨a, c⟩ := H p ((le_max_left _ _).trans hp) η ν' ω hω hc ϑ hϑ
  refine ⟨a, ?_⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [mse_eq (by omega) hb (measurable_openTable η ω) (memLp_hard hπ hK hb ((le_max_right _ _).trans hp) hω hc ϑ)]
  convert c using 2
  field_simp
  ring

end Bridge

end OpenPrice
