import PriceLean.Sharp
import PriceLean.MuShape
import PriceLean.TwoSteps.Network
import PriceLean.TwoSteps.SignPolynomial
import PriceLean.TwoSteps.Monomials
/-! # Two steps of gradient descent on a deep linear network attain the covariance bound

`K` folds, a deep linear network with one neuron per layer, two full-batch gradient steps on the
average squared loss from a zero output weight, scored with the same squared loss. With `h` hidden
layers and suitable layer scales and step size, `C = (L C((K-2)b, 2h) / C(L, 2h+1)) D`. For even `K` and
`h = (K-2)/2` this is `C = μ_{K,b} D`, the largest value that any symmetric learning rule can have. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace TwoStepNetwork
open PriceOfTable

/-- The population: inputs and labels take the values `1` and `-1` and are uncorrelated. -/
structure SignData (P : Measure (ℝ × ℝ)) : Prop where
  input : ∀ᵐ z ∂P, z.1 = 1 ∨ z.1 = -1
  label : ∀ᵐ z ∂P, z.2 = 1 ∨ z.2 = -1
  uncorrelated : ∫ z, z.1 * z.2 ∂P = 0

/-! ## Choice of the step size and of the layer scales -/

/-- For `1 < κ < 2`, `L > 0` and positive numbers `u_l` there are a step size and layer scales with
`2 η (ω_1 ⋯ ω_h)² = κ` and `4 η² (κ-1) (ω_1 ⋯ ω_h)² / ω_l² = L² / u_l`. -/
lemma exists_scales {h : ℕ} {κ L : ℝ} (h1 : 1 < κ) (hL : 0 < L) {u : Fin h → ℝ} (hu : ∀ l, 0 < u l) :
    ∃ (η : ℝ) (ω : Fin h → ℝ), 0 < η ∧ (∀ l, 0 < ω l) ∧ κ = 2 * η * (∏ l, ω l) ^ 2 ∧
      ∀ l, (2 * η) ^ 2 * (κ - 1) * (∏ i, ω i) ^ 2 / ω l ^ 2 = L ^ 2 / u l := by
  have k0 : 0 < κ := by linarith
  have k1 : 0 < κ - 1 := by linarith
  have pu : 0 < ∏ l, u l := Finset.prod_pos fun l _ => hu l
  set A : ℝ := κ / ((κ * (κ - 1) / L ^ 2) ^ h * ∏ l, u l) with hA
  have A0 : 0 < A := by positivity
  set s : ℝ := A ^ ((((h + 1 : ℕ) : ℝ))⁻¹) with hs
  have s0 : 0 < s := Real.rpow_pos_of_pos A0 _
  have sp : s ^ (h + 1) = A := Real.rpow_inv_natCast_pow A0.le (by omega)
  have w0 : ∀ l, 0 < s * (κ * (κ - 1)) * u l / L ^ 2 := fun l => by have := hu l; positivity
  have sq : ∀ l, √(s * (κ * (κ - 1)) * u l / L ^ 2) ^ 2 = s * (κ * (κ - 1)) * u l / L ^ 2 := fun l =>
    Real.sq_sqrt (w0 l).le
  have pr : (∏ l, √(s * (κ * (κ - 1)) * u l / L ^ 2)) ^ 2 = κ / s := by
    rw [← Finset.prod_pow]
    simp only [sq]
    have e : ∀ l, s * (κ * (κ - 1)) * u l / L ^ 2 = (s * (κ * (κ - 1) / L ^ 2)) * u l := fun l => by ring
    simp only [e]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, eq_div_iff s0.ne']
    have : s ^ h * (κ * (κ - 1) / L ^ 2) ^ h * (∏ l, u l) * s = s ^ (h + 1) * ((κ * (κ - 1) / L ^ 2) ^ h * ∏ l, u l) := by
      ring
    rw [this, sp, hA]
    field_simp
  refine ⟨s / 2, fun l => √(s * (κ * (κ - 1)) * u l / L ^ 2), by positivity, fun l => Real.sqrt_pos.2 (w0 l), ?_, fun l => ?_⟩
  · rw [pr]; field_simp
  · have := hu l
    rw [pr, sq]; field_simp

/-! ## The trained slope is an elementary symmetric polynomial -/

/-- On a sample of `N` signs the slope after two steps is a fixed nonzero multiple of the elementary symmetric
polynomial of degree `2 h + 1` in the products `x y`, for every step size and layer scales with the two properties of
`exists_scales`. -/
theorem slope_eq_esymm {h N : ℕ} (hN : 0 < N) {κ : ℝ} (h1 : 1 < κ) (h2 : κ < 2) {u : Fin h → ℝ} (hu : ∀ l, 0 < u l)
    (hf : ∀ t : ℝ, signPoly (N : ℝ) t (2 * h + 1) = t * ∏ l, (t ^ 2 - u l)) {η : ℝ} {ω : Fin h → ℝ} (h4 : ∀ l, 0 < ω l)
    (h5 : κ = 2 * η * (∏ l, ω l) ^ 2) (h6 : ∀ l, (2 * η) ^ 2 * (κ - 1) * (∏ i, ω i) ^ 2 / ω l ^ 2 = (N : ℝ) ^ 2 / u l) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ S : Multiset (ℝ × ℝ), Multiset.card S = N →
      (∀ z ∈ S, (z.1 = 1 ∨ z.1 = -1) ∧ (z.2 = 1 ∨ z.2 = -1)) →
        ∏ l, gdStep η S (gdStep η S (start ω)) l = c * (S.map fun z => z.1 * z.2).esymm (2 * h + 1) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨κ * (2 - κ) / N * (∏ l, (-(u l)⁻¹)) * ((2 * h + 1).factorial : ℝ), ?_, fun S hS hz => ?_⟩
  · have a1 : κ * (2 - κ) / N ≠ 0 := by
      have : 0 < κ * (2 - κ) / N := div_pos (mul_pos (by linarith) (by linarith)) N0
      exact this.ne'
    have a2 : ∏ l, (-(u l)⁻¹) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => neg_ne_zero.2 (inv_ne_zero (hu l).ne')
    exact mul_ne_zero (mul_ne_zero a1 a2) (by positivity)
  · have hB : avgXX S = 1 := by
      have : (S.map fun z : ℝ × ℝ => z.1 ^ 2) = S.map fun _ => (1 : ℝ) := Multiset.map_congr rfl fun z hz' => by
        rcases (hz z hz').1 with e | e <;> rw [e] <;> norm_num
      unfold avgXX
      rw [this, Multiset.map_const', Multiset.sum_replicate, hS]
      simp [N0.ne']
    have sq : ∀ a ∈ (S.map fun z : ℝ × ℝ => z.1 * z.2), a ^ 2 = 1 := fun a ha => by
      obtain ⟨z, hz', rfl⟩ := Multiset.mem_map.1 ha
      obtain ⟨e1, e2⟩ := hz z hz'
      rcases e1 with e | e <;> rcases e2 with e' | e' <;> rw [e, e'] <;> norm_num
    have hE := esymm_eq_signPoly sq (2 * h + 1)
    rw [Multiset.card_map, hS] at hE
    set T := (S.map fun z : ℝ × ℝ => z.1 * z.2).sum with hT
    have hM : avgXY S = T / N := by unfold avgXY; rw [hS]
    rw [step_two (fun l => (h4 l).ne') hB h5, hM]
    simp only [h6]
    have e : ∀ l, 1 - (N : ℝ) ^ 2 / u l * (T / N) ^ 2 = (-(u l)⁻¹) * (T ^ 2 - u l) := fun l => by
      have := (hu l).ne'
      field_simp; ring
    simp only [e]
    rw [Finset.prod_mul_distrib, mul_assoc _ ((2 * h + 1).factorial : ℝ), hE, hf]
    ring

/-! ## The centred losses -/

section Resid
variable {K b h : ℕ} {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma SignData.sq (hP : SignData P) : ∀ᵐ z ∂P, z.1 ^ 2 = 1 ∧ z.2 ^ 2 = 1 := by
  filter_upwards [hP.input, hP.label] with z h1 h2
  constructor
  · rcases h1 with e | e <;> rw [e] <;> norm_num
  · rcases h2 with e | e <;> rw [e] <;> norm_num

lemma SignData.memLp (hP : SignData P) : MemLp (fun z : ℝ × ℝ => z.1 * z.2) 2 P := by
  refine MemLp.of_bound (measurable_fst.mul measurable_snd).aestronglyMeasurable 1 ?_
  filter_upwards [hP.sq] with z hz
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, mul_pow, hz.1, hz.2]; norm_num

lemma SignData.second (hP : SignData P) : ∫ z, (z.1 * z.2) ^ 2 ∂P = 1 := by
  have : ∀ᵐ z ∂P, (z.1 * z.2) ^ 2 = (1 : ℝ) := by
    filter_upwards [hP.sq] with z hz
    rw [mul_pow, hz.1, hz.2, one_mul]
  rw [integral_congr_ae this]; simp

/-- The risk of the linear predictor `β x` is `1 + β²`. -/
lemma SignData.risk (hP : SignData P) (β : ℝ) : ∫ z, (z.2 - β * z.1) ^ 2 ∂P = 1 + β ^ 2 := by
  have : ∀ᵐ z ∂P, (z.2 - β * z.1) ^ 2 = (1 + β ^ 2) - 2 * β * (z.1 * z.2) := by
    filter_upwards [hP.sq] with z hz
    linear_combination hz.2 + β ^ 2 * hz.1
  have hi : Integrable (fun z : ℝ × ℝ => z.1 * z.2) P := hP.memLp.integrable one_le_two
  rw [integral_congr_ae this, integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul, hP.uncorrelated]
  simp

omit [IsProbabilityMeasure P] in
/-- Almost every sample consists of signs. -/
lemma SignData.sample [IsProbabilityMeasure P] (hP : SignData P) : ∀ᵐ x ∂sampleLaw K b P,
    ∀ p : Pt K b, ((x p).1 = 1 ∨ (x p).1 = -1) ∧ ((x p).2 = 1 ∨ (x p).2 = -1) :=
  eventually_all.2 fun _ => (Measure.tendsto_eval_ae_ae (μ := fun _ : Pt K b => P)).eventually (hP.input.and hP.label)

/-- The centred loss of the network after two steps: `-2 c` times the sum of the monomials of degree `2h+1` in the
training points, times the value at the test point. -/
lemma resid_two_steps (hP : SignData P) {η c : ℝ} {ω : Fin h → ℝ}
    (H : ∀ S : Multiset (ℝ × ℝ), Multiset.card S = (K - 1) * b →
      (∀ z ∈ S, (z.1 = 1 ∨ z.1 = -1) ∧ (z.2 = 1 ∨ z.2 = -1)) →
        ∏ l, gdStep η S (gdStep η S (start ω)) l = c * (S.map fun z => z.1 * z.2).esymm (2 * h + 1)) (p : Pt K b) :
    ∀ᵐ x ∂sampleLaw K b P, resid (twoStepRule η (start ω)) P x p
      = (-2 * c) * ∑ E ∈ (outFold K b p.1).powersetCard (2 * h + 1), ∏ i ∈ insert p E, ((x i).1 * (x i).2) := by
  filter_upwards [hP.sample (K := K) (b := b)] with x hx
  have hS := H (trainSet x p.1) (by unfold trainSet; rw [Multiset.card_map]; exact card_outFold p.1) fun z hz => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact hx i
  have e2 : ((trainSet x p.1).map fun z : ℝ × ℝ => z.1 * z.2).esymm (2 * h + 1)
      = ∑ E ∈ (outFold K b p.1).powersetCard (2 * h + 1), ∏ i ∈ E, ((x i).1 * (x i).2) := by
    unfold trainSet
    rw [Multiset.map_map]
    exact Finset.esymm_map_val (fun i => (x i).1 * (x i).2) (outFold K b p.1) (2 * h + 1)
  have e3 : ∑ E ∈ (outFold K b p.1).powersetCard (2 * h + 1), ∏ i ∈ insert p E, ((x i).1 * (x i).2)
      = ((x p).1 * (x p).2) * ∑ E ∈ (outFold K b p.1).powersetCard (2 * h + 1), ∏ i ∈ E, ((x i).1 * (x i).2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [Finset.prod_insert fun h => notMem_outFold p ((Finset.mem_powersetCard.1 hE).1 h)]
  rw [e3, ← e2]
  set β := ∏ l, gdStep η (trainSet x p.1) (gdStep η (trainSet x p.1) (start ω)) l with hβ
  have e4 : foldRisk (twoStepRule η (start ω)) P x p.1 = 1 + β ^ 2 := hP.risk β
  have e5 : lossTable (twoStepRule η (start ω)) x p = ((x p).2 - β * (x p).1) ^ 2 := rfl
  unfold resid
  rw [e4, e5, hS]
  have a1 : (x p).1 ^ 2 = 1 := by rcases (hx p).1 with e | e <;> rw [e] <;> norm_num
  have a2 : (x p).2 ^ 2 = 1 := by rcases (hx p).2 with e | e <;> rw [e] <;> norm_num
  linear_combination a2 + (c * ((trainSet x p.1).map fun z : ℝ × ℝ => z.1 * z.2).esymm (2 * h + 1)) ^ 2 * a1

end Resid

/-! ## The theorem -/

/-- The conclusion for one choice of the parameters: `D > 0` and `C = (L C((K-2)b, 2h) / C(L, 2h+1)) D` for all populations of
uncorrelated signs. -/
lemma exact_of_scales {K b h : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hh : 2 * h + 1 ≤ (K - 1) * b) {κ : ℝ} (h1 : 1 < κ) (h2 : κ < 2)
    {u : Fin h → ℝ} (hu : ∀ l, 0 < u l)
    (hf : ∀ t : ℝ, signPoly (((K - 1) * b : ℕ) : ℝ) t (2 * h + 1) = t * ∏ l, (t ^ 2 - u l)) {η : ℝ} {ω : Fin h → ℝ}
    (h4 : ∀ l, 0 < ω l) (h5 : κ = 2 * η * (∏ l, ω l) ^ 2)
    (h6 : ∀ l, (2 * η) ^ 2 * (κ - 1) * (∏ i, ω i) ^ 2 / ω l ^ 2 = (((K - 1) * b : ℕ) : ℝ) ^ 2 / u l)
    (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] (hP : SignData P) :
    0 < Dn K b (twoStepRule η (start ω)) P ∧
      Cn K b (twoStepRule η (start ω)) P
        = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (2 * h) / ((K - 1) * b).choose (2 * h + 1)
          * Dn K b (twoStepRule η (start ω)) P := by
  obtain ⟨c, h7, H⟩ := slope_eq_esymm (by omega) h1 h2 hu hf h4 h5 h6
  obtain ⟨d, e⟩ := mono_Dn_Cn (r := 2 * h) hK hb hP.memLp hP.uncorrelated hP.second fun p => resid_two_steps hP H p
  have cp : (0 : ℝ) < ((K - 1) * b).choose (2 * h + 1) := by exact_mod_cast Nat.choose_pos hh
  have c2 : 0 < (-2 * c) ^ 2 := by positivity
  rw [d, e]
  exact ⟨by positivity, by field_simp⟩

/-- **Two steps, any odd degree.** `K ≥ 2` folds of size `b ≥ 1`, `L = (K-1) b`, and `h` hidden layers with `2h+1 ≤ L`. For
every `κ` between `1` and `2` there are a step size `η > 0` and layer scales `ω_l > 0` with `2 η (ω_1 ⋯ ω_h)² = κ` such that
for all populations of uncorrelated signs the network trained by two gradient steps has `D > 0` and `C = (L C((K-2)b, 2h) /
C(L, 2h+1)) D`. -/
theorem two_steps_exact {K b h : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hh : 2 * h + 1 ≤ (K - 1) * b) {κ : ℝ} (h1 : 1 < κ) (h2 : κ < 2) :
    ∃ (η : ℝ) (ω : Fin h → ℝ), 0 < η ∧ (∀ l, 0 < ω l) ∧ κ = 2 * η * (∏ l, ω l) ^ 2 ∧
      ∀ (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P], SignData P →
        0 < Dn K b (twoStepRule η (start ω)) P ∧
        Cn K b (twoStepRule η (start ω)) P
          = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (2 * h) / ((K - 1) * b).choose (2 * h + 1)
            * Dn K b (twoStepRule η (start ω)) P := by
  have N0 : (0 : ℝ) < (((K - 1) * b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (K - 1) * b)
  obtain ⟨u, hu, hf⟩ := signPoly_factor (N := (K - 1) * b) (h := h) (by omega)
  obtain ⟨η, ω, h3, h4, h5, h6⟩ := exists_scales h1 N0 hu
  exact ⟨η, ω, h3, h4, h5, fun P _ hP => exact_of_scales hK hb hh h1 h2 hu hf h4 h5 h6 P hP⟩

/-- **The explicit parameters.** Let `r_1, …, r_h > 0` be the positive roots of the polynomial `p_{2h+1}` (`signPoly`; `p_q(T) / q!` is
the elementary symmetric polynomial of degree `q` of `L` signs with the sum `T`), that is `p_{2h+1}(T) = T ∏ (T² - r_l²)`. Every step
size `η > 0` and layer scales `ω_l > 0` with `(2η)^{h+1} = κ L^{2h} / ((κ(κ-1))^h ∏ r_l²)` and `ω_l² = 2 η κ (κ-1) r_l² / L²` have the
property of `two_steps_exact`. (For the loss `½ (y - f)²` in training the step size is `2 η`.) -/
theorem two_steps_explicit {K b h : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hh : 2 * h + 1 ≤ (K - 1) * b) {κ : ℝ} (h1 : 1 < κ) (h2 : κ < 2)
    {r : Fin h → ℝ} (hr : ∀ l, 0 < r l)
    (hf : ∀ t : ℝ, signPoly (((K - 1) * b : ℕ) : ℝ) t (2 * h + 1) = t * ∏ l, (t ^ 2 - r l ^ 2)) {η : ℝ} (hη : 0 < η)
    {ω : Fin h → ℝ} (hω : ∀ l, 0 < ω l)
    (e1 : (2 * η) ^ (h + 1) = κ * (((K - 1) * b : ℕ) : ℝ) ^ (2 * h) / ((κ * (κ - 1)) ^ h * ∏ l, r l ^ 2))
    (e2 : ∀ l, ω l ^ 2 = 2 * η * (κ * (κ - 1)) * r l ^ 2 / (((K - 1) * b : ℕ) : ℝ) ^ 2)
    (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] (hP : SignData P) :
    κ = 2 * η * (∏ l, ω l) ^ 2 ∧ 0 < Dn K b (twoStepRule η (start ω)) P ∧
      Cn K b (twoStepRule η (start ω)) P
        = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (2 * h) / ((K - 1) * b).choose (2 * h + 1)
          * Dn K b (twoStepRule η (start ω)) P := by
  have N0 : (0 : ℝ) < (((K - 1) * b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (K - 1) * b)
  set L : ℝ := (((K - 1) * b : ℕ) : ℝ) with hL
  have k1 : 0 < κ - 1 := by linarith
  have k0 : 0 < κ := by linarith
  have pr : 0 < ∏ l, r l ^ 2 := Finset.prod_pos fun l _ => by have := hr l; positivity
  have h5 : κ = 2 * η * (∏ l, ω l) ^ 2 := by
    rw [← Finset.prod_pow]
    simp only [e2]
    have e : ∀ l, 2 * η * (κ * (κ - 1)) * r l ^ 2 / L ^ 2 = (2 * η * (κ * (κ - 1)) / L ^ 2) * r l ^ 2 := fun l => by ring
    simp only [e]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have a : 2 * η * ((2 * η * (κ * (κ - 1)) / L ^ 2) ^ h * ∏ l, r l ^ 2)
        = (2 * η) ^ (h + 1) * ((κ * (κ - 1)) ^ h * ∏ l, r l ^ 2) / L ^ (2 * h) := by
      rw [div_pow, mul_pow, ← pow_mul]; ring
    rw [a, e1]
    field_simp
  have h6 : ∀ l, (2 * η) ^ 2 * (κ - 1) * (∏ i, ω i) ^ 2 / ω l ^ 2 = L ^ 2 / r l ^ 2 := fun l => by
    have h7 : (∏ i, ω i) ^ 2 = κ / (2 * η) := by rw [eq_div_iff (by positivity)]; linarith
    have := hr l
    rw [h7, e2]; field_simp
  exact ⟨h5, exact_of_scales hK hb hh h1 h2 (fun l => by have := hr l; positivity) hf hω h5 h6 P hP⟩

end TwoStepNetwork
