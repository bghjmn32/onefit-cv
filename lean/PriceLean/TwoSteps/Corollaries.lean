import PriceLean.TwoSteps.Main
/-! # Fair coins, even and odd numbers of folds, and sharpness

The populations: a fair label with an independent sign as input, or with the constant input `1`. For even `K` the
two-step network has `C = μ_{K,b} D`, so the bound `C ≤ μ_{K,b} D`, which holds for every symmetric learning rule, is
already sharp for this one architecture and this one population. For odd `K` the ratio tends to `μ_K`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace TwoStepNetwork
open PriceOfTable

/-! ## Populations -/

/-- A fair coin with the values `1` and `-1`. -/
noncomputable def signCoin : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1)

instance : IsProbabilityMeasure signCoin := ⟨by simp [signCoin, ENNReal.inv_two_add_inv_two]⟩

lemma signCoin_ae : ∀ᵐ y ∂signCoin, y = 1 ∨ y = -1 := by
  unfold signCoin
  rw [ae_add_measure_iff]
  constructor
  · exact Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact Or.inl rfl) _
  · exact Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact Or.inr rfl) _

lemma integral_signCoin (f : ℝ → ℝ) : ∫ y, f y ∂signCoin = (f 1 + f (-1)) / 2 := by
  have hf : ∀ y : ℝ, Integrable f (Measure.dirac y) := fun y => integrable_dirac (by simp)
  have h2 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  unfold signCoin
  rw [integral_add_measure ((hf 1).smul_measure h2) ((hf (-1)).smul_measure h2), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Any law of signs as input and an independent fair label. -/
theorem signData_prod {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x = 1 ∨ x = -1) :
    SignData (ν.prod signCoin) where
  input := by
    have h := Measure.quasiMeasurePreserving_fst (μ := ν) (ν := signCoin)
    exact h.ae hν
  label := by
    have h := Measure.quasiMeasurePreserving_snd (μ := ν) (ν := signCoin)
    exact h.ae signCoin_ae
  uncorrelated := by
    rw [integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y), integral_signCoin]; norm_num

/-- Two independent fair coins: input and label. -/
noncomputable def twoCoins : Measure (ℝ × ℝ) := signCoin.prod signCoin

instance : IsProbabilityMeasure twoCoins := by unfold twoCoins; infer_instance

theorem signData_twoCoins : SignData twoCoins := signData_prod signCoin_ae

/-- The constant input `1` and a fair label. -/
theorem signData_const : SignData ((Measure.dirac 1).prod signCoin) :=
  signData_prod (by rw [ae_dirac_eq]; exact Or.inl rfl)

/-! ## Even number of folds: the constant `μ_{K,b}` is attained -/

/-- **Even `K`.** With `(K-2)/2` hidden layers, that is `K/2` layers in all, the network trained by two gradient steps has
`C = μ_{K,b} D` and `D > 0`, for every fold size `b ≥ 1`. -/
theorem two_steps_attain_mu {K b : ℕ} (hK : 2 ≤ K) (hKe : Even K) (hb : 1 ≤ b) {κ : ℝ} (h1 : 1 < κ) (h2 : κ < 2) :
    ∃ (η : ℝ) (ω : Fin ((K - 2) / 2) → ℝ), 0 < η ∧ (∀ l, 0 < ω l) ∧ κ = 2 * η * (∏ l, ω l) ^ 2 ∧
      ∀ (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P], SignData P →
        0 < Dn K b (twoStepRule η (start ω)) P ∧
        Cn K b (twoStepRule η (start ω)) P = mu K b * Dn K b (twoStepRule η (start ω)) P := by
  obtain ⟨j, hj⟩ := hKe
  have e1 : 2 * ((K - 2) / 2) = K - 2 := by omega
  have e2 : 2 * ((K - 2) / 2) + 1 = K - 1 := by omega
  have hh : 2 * ((K - 2) / 2) + 1 ≤ (K - 1) * b := by rw [e2]; exact Nat.le_mul_of_pos_right _ hb
  obtain ⟨η, ω, h3, h4, h5, H⟩ := two_steps_exact hK hb hh h1 h2
  refine ⟨η, ω, h3, h4, h5, fun P _ hP => ?_⟩
  have := H P hP
  rwa [e2, e1, ← mu_eq_count hK hb] at this

/-! ## The two-step rule is measurable and square integrable on signs -/

section Regular
variable {h : ℕ}

/-- One step as a function of the two sample averages. -/
noncomputable def stepF (η : ℝ) (q : ℝ × ℝ) (v : Fin (h + 1) → ℝ) : Fin (h + 1) → ℝ := fun l =>
  v l + 2 * η * (q.1 - q.2 * ∏ j, v j) * ∏ j ∈ Finset.univ.erase l, v j

lemma gdStep_eq (η : ℝ) (S : Multiset (ℝ × ℝ)) (θ : Params h) :
    (gdStep η S θ).ofLp = stepF η (avgXY S, avgXX S) θ.ofLp := funext fun l => gdStep_apply η S θ l

lemma measurable_avg {K b : ℕ} (k : Fin K) (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
    Measurable fun x : Pt K b → ℝ × ℝ => ((trainSet x k).map f).sum / Multiset.card (trainSet x k) := by
  have e : (fun x : Pt K b → ℝ × ℝ => ((trainSet x k).map f).sum / Multiset.card (trainSet x k))
      = fun x => (∑ i ∈ outFold K b k, f (x i)) / Multiset.card (outFold K b k).val := by
    funext x; unfold trainSet; rw [Multiset.map_map, Multiset.card_map]; rfl
  rw [e]
  exact (Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)).div_const _

lemma measurable_table {K b : ℕ} (η : ℝ) (θ₀ : Params h) :
    Measurable (lossTable (K := K) (b := b) (twoStepRule η θ₀)) := by
  refine Measurable.of_eval fun p => ?_
  have e : (fun x : Pt K b → ℝ × ℝ => lossTable (twoStepRule η θ₀) x p) = fun x =>
      ((x p).2 - (∏ l, stepF η (avgXY (trainSet x p.1), avgXX (trainSet x p.1))
        (stepF η (avgXY (trainSet x p.1), avgXX (trainSet x p.1)) θ₀.ofLp) l) * (x p).1) ^ 2 := by
    funext x
    unfold lossTable twoStepRule net
    rw [gdStep_eq, gdStep_eq]
  rw [e]
  have m1 : Measurable fun x : Pt K b → ℝ × ℝ => avgXY (trainSet x p.1) :=
    measurable_avg p.1 _ (measurable_fst.mul measurable_snd)
  have m2 : Measurable fun x : Pt K b → ℝ × ℝ => avgXX (trainSet x p.1) :=
    measurable_avg p.1 _ (measurable_fst.pow_const 2)
  have c : Continuous fun q : ℝ × ℝ => ∏ l, stepF η q (stepF η q θ₀.ofLp) l := by unfold stepF; fun_prop
  have m3 : Measurable fun x : Pt K b → ℝ × ℝ => ∏ l, stepF η (avgXY (trainSet x p.1), avgXX (trainSet x p.1))
        (stepF η (avgXY (trainSet x p.1), avgXX (trainSet x p.1)) θ₀.ofLp) l := c.measurable.comp (m1.prodMk m2)
  exact ((measurable_snd.comp (measurable_pi_apply p)).sub (m3.mul (measurable_fst.comp (measurable_pi_apply p)))).pow_const 2

/-- On signs every measurable function of the sample is bounded, hence square integrable. -/
lemma memLp_of_signs {K b : ℕ} {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P] (hP : SignData P) {f : (Pt K b → ℝ × ℝ) → ℝ}
    (hf : Measurable f) : MemLp f 2 (sampleLaw K b P) := by
  set F : Set (Pt K b → ℝ × ℝ) := Set.pi univ fun _ => ({1, -1} : Set ℝ) ×ˢ ({1, -1} : Set ℝ) with hF
  have fin : F.Finite := Set.Finite.pi fun _ => (Set.toFinite _).prod (Set.toFinite _)
  obtain ⟨C, hC⟩ := (fin.image fun x => ‖f x‖).bddAbove
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [hP.sample (K := K) (b := b)] with x hx
  exact hC ⟨x, fun p _ => ⟨(hx p).1, (hx p).2⟩, rfl⟩

end Regular

/-! ## Sharpness -/

/-- **The bound is sharp for two gradient steps of one network.** For even `K`, among the rules "`K/2`-layer linear network,
two gradient steps with step size `η` from the parameters `θ₀`, squared loss", on two independent fair coins, the least
constant `c` with `C ≤ c D` for all `η` and `θ₀` is `μ_{K,b}`. -/
theorem two_steps_sharp {K b : ℕ} (hK : 2 ≤ K) (hKe : Even K) (hb : 1 ≤ b) :
    IsLeast {c : ℝ | ∀ (η : ℝ) (θ₀ : Params ((K - 2) / 2)),
      Cn K b (twoStepRule η θ₀) twoCoins ≤ c * Dn K b (twoStepRule η θ₀) twoCoins} (mu K b) := by
  refine ⟨fun η θ₀ => ?_, fun c hc => ?_⟩
  · have m := measurable_table (K := K) (b := b) η θ₀
    exact (Cn_le_mu hK hb m fun p => memLp_of_signs signData_twoCoins ((measurable_pi_apply p).comp m)).2
  · obtain ⟨η, ω, -, -, -, H⟩ := two_steps_attain_mu (b := b) hK hKe hb (κ := 3 / 2) (by norm_num) (by norm_num)
    obtain ⟨hD, hC⟩ := H twoCoins signData_twoCoins
    have := hc η (start ω)
    rw [hC] at this
    exact le_of_mul_le_mul_right this hD

/-! ## Odd number of folds: the ratio tends to `μ_K` -/

/-- The factor for degree `K - 2`. -/
lemma factor_eq_wt {K b k : ℕ} (hk : 1 ≤ k) (hkL : k ≤ (K - 1) * b) :
    (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (k - 1) / ((K - 1) * b).choose k = wt K b k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M, (K - 1) * b = M + 1 := ⟨(K - 1) * b - 1, by omega⟩
  unfold wt
  rw [hM, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have c := Nat.add_one_mul_choose_eq M j
  have c' : ((M : ℝ) + 1) * M.choose j = (M + 1).choose (j + 1) * ((j : ℝ) + 1) := by exact_mod_cast c
  have p1 : (0 : ℝ) < M.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℝ) < (M + 1).choose (j + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_eq_div_iff p2.ne' p1.ne']
  push_cast
  linear_combination (((K - 2) * b).choose j : ℝ) * c'

/-- For `K ≥ 3` the factors of degree `K - 2` tend to `μ_K` as the fold size grows. -/
theorem factor_tendsto {K : ℕ} (hK : 3 ≤ K) :
    Tendsto (fun b : ℕ => (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (K - 3) / ((K - 1) * b).choose (K - 2)) atTop
      (𝓝 (muLim K)) := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 3 := ⟨K - 3, by omega⟩
  have key : ∀ b : ℕ, 1 ≤ b → (((j + 3 - 1) * b : ℕ) : ℝ) * ((j + 3 - 2) * b).choose (j + 3 - 3) / ((j + 3 - 1) * b).choose (j + 3 - 2)
      = mu (j + 3) b * (((j : ℝ) + 1) * ((j + 2) * b - (j + 1)) / ((j + 2) * ((j + 1) * b - j))) := fun b hb => by
    have hL : j + 2 ≤ (j + 3 - 1) * b := by
      rw [show j + 3 - 1 = j + 2 by omega]; exact Nat.le_mul_of_pos_right _ hb
    have h1 := factor_eq_wt (K := j + 3) (b := b) (k := j + 1) (by omega) (by omega)
    have h2 := wt_succ (K := j + 3) (b := b) (k := j + 1) (by omega) (by omega)
    rw [mu_eq (by omega) hb, show j + 3 - 1 = j + 2 by omega] at *
    rw [show j + 3 - 2 = j + 1 by omega, show j + 3 - 3 = j by omega] at *
    rw [Nat.add_sub_cancel] at h1
    rw [h1]
    push_cast at h2
    have b1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have d1 : (0 : ℝ) < (j + 1) * b - j := by nlinarith
    have d2 : (0 : ℝ) < ((j : ℝ) + 2) * ((j + 1) * b - j) := by positivity
    rw [← mul_div_assoc, eq_div_iff d2.ne']
    linear_combination -h2
  have lim1 := mu_tendsto (K := j + 3) (by omega)
  have inv0 : Tendsto (fun b : ℕ => ((b : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have lim2 : Tendsto (fun b : ℕ => ((j : ℝ) + 1) * ((j + 2) * b - (j + 1)) / ((j + 2) * ((j + 1) * b - j))) atTop (𝓝 1) := by
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have l1 : Tendsto (fun b : ℕ => ((j : ℝ) + 1) * ((j + 2) - (j + 1) * (b : ℝ)⁻¹) / ((j + 2) * ((j + 1) - j * (b : ℝ)⁻¹))) atTop
        (𝓝 (((j : ℝ) + 1) * ((j + 2) - (j + 1) * 0) / ((j + 2) * ((j + 1) - j * 0)))) := by
      refine Tendsto.div ?_ ?_ (by simp only [mul_zero, sub_zero]; positivity)
      · exact (tendsto_const_nhds.sub (inv0.const_mul _)).const_mul _
      · exact (tendsto_const_nhds.sub (inv0.const_mul _)).const_mul _
    have e1 : ((j : ℝ) + 1) * ((j + 2) - (j + 1) * 0) / ((j + 2) * ((j + 1) - j * 0)) = 1 := by
      simp only [mul_zero, sub_zero]; field_simp
    rw [e1] at l1
    refine l1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with b hb
    have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have n1 : ((j : ℝ) + 1) * ((j + 2) - (j + 1) * (b : ℝ)⁻¹) = (((j : ℝ) + 1) * ((j + 2) * b - (j + 1))) * (b : ℝ)⁻¹ := by
      field_simp
    have n2 : ((j : ℝ) + 2) * ((j + 1) - j * (b : ℝ)⁻¹) = (((j : ℝ) + 2) * ((j + 1) * b - j)) * (b : ℝ)⁻¹ := by
      field_simp
    rw [n1, n2, mul_div_mul_right _ _ (inv_ne_zero hb0)]
  have lim3 := lim1.mul lim2
  rw [mul_one] at lim3
  refine lim3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  exact (key b hb).symm

end TwoStepNetwork
