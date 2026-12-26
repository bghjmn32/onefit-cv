import BlindFit.AEcho
import OneFit.Base
/-! # One more fit reads the ratio of the two parts of the variance

The group size is `⌈n^(4/5)⌉` with `n = K b`. The error of the ratio is of the order `log^(3/2) (e n) / n^(1/5)`. The reading uses the
held-out losses of fold `k` and the additional model, but not the model of fold `q` from the `K`-fold run. The within-fold part can be
estimated from the folds other than `q`. So the additional model can take the place of the model of fold `q`, and `K` fits are enough. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace OneFit
universe u

/-- The group size `⌈n^(4/5)⌉` with `n = K b`. -/
noncomputable def size (K b : ℕ) : ℕ := ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ)⌉₊

namespace BlkF

/-- The fifth root `β` of the sample size: `β ≥ 1`, `β ^ 5 = n`, `n^(4/5) = β ^ 4`. -/
theorem root_facts {n : ℝ} (hn : 1 ≤ n) :
    1 ≤ n ^ (1 / 5 : ℝ) ∧ (n ^ (1 / 5 : ℝ)) ^ 5 = n ∧ n ^ (4 / 5 : ℝ) = (n ^ (1 / 5 : ℝ)) ^ 4 := by
  have h0 : 0 ≤ n := by linarith
  refine ⟨Real.one_le_rpow hn (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num

theorem size_ge (K b : ℕ) : ((K : ℝ) * b) ^ (4 / 5 : ℝ) ≤ size K b := Nat.le_ceil _

theorem size_le {K b : ℕ} (hn : 1 ≤ (K : ℝ) * b) : (size K b : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (4 / 5 : ℝ) := by
  have h1 : 1 ≤ ((K : ℝ) * b) ^ (4 / 5 : ℝ) := Real.one_le_rpow hn (by norm_num)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ ((K : ℝ) * b) ^ (4 / 5 : ℝ) by linarith)
  unfold size
  linarith

theorem sqrt_le_size {K b : ℕ} (hn : 1 ≤ (K : ℝ) * b) : √((K : ℝ) * b) ≤ size K b := by
  refine le_trans ?_ (size_ge K b)
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

/-- The group size is of smaller order than the fold size. -/
theorem eventually_size {K : ℕ} (hK : 0 < K) (m : ℕ) : ∀ᶠ b : ℕ in atTop, m * size K b ≤ b := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : Tendsto (fun b : ℕ => (b : ℝ) ^ (1 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop (m * (2 * (K : ℝ) ^ (4 / 5 : ℝ))), eventually_ge_atTop 1] with b h2 hb
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨r1, r2, r3⟩ := root_facts hb'
  set β : ℝ := (b : ℝ) ^ (1 / 5 : ℝ) with hβ
  have h3 := size_le (K := K) (b := b) (by nlinarith)
  rw [Real.mul_rpow hK'.le (by linarith), r3] at h3
  have h4 : (m : ℝ) * size K b ≤ b := by
    calc (m : ℝ) * size K b ≤ m * (2 * ((K : ℝ) ^ (4 / 5 : ℝ) * β ^ 4)) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg m)
      _ = m * (2 * (K : ℝ) ^ (4 / 5 : ℝ)) * β ^ 4 := by ring
      _ ≤ β * β ^ 4 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = b := by rw [← r2]; ring
  exact_mod_cast h4

/-- **The rate at the group size `⌈n^(4/5)⌉`**, and the rate of the within-fold part. -/
theorem rate_size_le {K b : ℕ} (hn : 1 ≤ (K : ℝ) * b) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    rate K b (size K b) ℓ ≤ 3 * (ℓ ^ 3 / ((K : ℝ) * b) ^ (1 / 5 : ℝ)) ∧
      ℓ ^ 2 / √((K : ℝ) * b) ≤ ℓ ^ 3 / ((K : ℝ) * b) ^ (1 / 5 : ℝ) := by
  obtain ⟨r1, r2, r3⟩ := root_facts hn
  have h1 := size_ge K b
  have h2 := size_le hn
  unfold rate
  set h : ℝ := (size K b : ℝ) with hh
  set n : ℝ := (K : ℝ) * b with hnn
  set β : ℝ := n ^ (1 / 5 : ℝ) with hβ
  rw [r3] at h1 h2
  have hβ0 : 0 < β := by linarith
  have hn0 : 0 < n := by linarith
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) h1
  have hℓ3 : 1 ≤ ℓ ^ 3 := one_le_pow₀ hℓ
  have h3 : β ^ 2 ≤ √h := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h1)
  have a1 : n / (h * √h) ≤ ℓ ^ 3 / β := by
    rw [div_le_div_iff₀ (by positivity) hβ0]
    calc n * β = 1 * (β ^ 4 * β ^ 2) := by rw [← r2]; ring
      _ ≤ ℓ ^ 3 * (h * √h) := mul_le_mul hℓ3 (mul_le_mul h1 h3 (by positivity) hh0.le) (by positivity) (by positivity)
  have a2 : ℓ ^ 3 * h / n ≤ 2 * (ℓ ^ 3 / β) := by
    rw [mul_div_assoc', div_le_div_iff₀ hn0 hβ0]
    calc ℓ ^ 3 * h * β ≤ ℓ ^ 3 * (2 * β ^ 4) * β := by gcongr
      _ = 2 * ℓ ^ 3 * n := by rw [← r2]; ring
  refine ⟨by linarith, ?_⟩
  have h4 : β ≤ √n := by
    refine Real.le_sqrt_of_sq_le ?_
    calc β ^ 2 ≤ β ^ 5 := pow_le_pow_right₀ r1 (by norm_num)
      _ = n := r2
  exact div_le_div₀ (by positivity) (pow_le_pow_right₀ hℓ (by norm_num)) hβ0 h4

/-- `(κ √Λ)³ = κ³ Λ^(3/2)`. -/
theorem cube_eq {κ Λ : ℝ} (hΛ : 0 ≤ Λ) : (κ * √Λ) ^ 3 = κ ^ 3 * Λ ^ (3 / 2 : ℝ) := by
  rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (Λ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hΛ]
  norm_num

/-- Error of a quotient of two estimates. -/
theorem quot_error {D C d c σ d₀ κ : ℝ} (hd₀ : 0 < d₀) (hD : d₀ ≤ D) (hC : |C| ≤ κ * D) (hσ : σ ≤ d₀ / 2)
    (h1 : |d - D| ≤ σ) (h2 : |c - C| ≤ σ) : |c / d - C / D| ≤ 2 * (1 + κ) / d₀ * σ := by
  have hD0 : 0 < D := by linarith
  have hd : d₀ / 2 ≤ d := by have := (abs_le.mp h1).1; linarith
  have hd0 : 0 < d := by linarith
  have hq : |C / D| ≤ κ := by rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]; exact hC
  have hκ : 0 ≤ κ := (abs_nonneg _).trans hq
  have hσ0 : 0 ≤ σ := (abs_nonneg _).trans h1
  have e : c / d - C / D = ((c - C) + C / D * (D - d)) / d := by field_simp; ring
  rw [e, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  have h3 : |C / D * (D - d)| ≤ κ * σ := by
    rw [abs_mul, abs_sub_comm D d]
    exact mul_le_mul hq h1 (abs_nonneg _) hκ
  calc |(c - C) + C / D * (D - d)| ≤ |c - C| + |C / D * (D - d)| := abs_add_le _ _
    _ ≤ (1 + κ) * σ := by linarith
    _ = 2 * (1 + κ) / d₀ * σ * (d₀ / 2) := by field_simp
    _ ≤ 2 * (1 + κ) / d₀ * σ * d := mul_le_mul_of_nonneg_left hd (by positivity)

/-- **Markov's inequality for a quotient of two estimates**: the first estimate is a function of the data and of random numbers, the
second one a function of the data. -/
theorem ratio_markov {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] {Q : Measure Y}
    [IsProbabilityMeasure Q] {Ĉ : X × Y → ℝ} {Dh : X → ℝ} {C D R₁ R₂ d₀ κ : ℝ} (hd₀ : 0 < d₀) (hκ : 0 ≤ κ) (hD : d₀ ≤ D)
    (hC : |C| ≤ κ * D) (H : EchoFit.MeanClose μ Q Ĉ C R₁) (bD : CVNet.BM Dh) (h2 : ∫ x, |Dh x - D| ∂μ ≤ R₂) {t : ℝ} (ht : 0 < t) :
    (μ.prod Q).real {y | t < |Ĉ y / Dh y.1 - C / D|} ≤ 2 * (1 + κ) / d₀ * (R₁ + R₂) * (1 + 1 / t) := by
  set M : ℝ := 2 * (1 + κ) / d₀ with hM
  have hM0 : 0 < M := by positivity
  have hM2 : 2 / d₀ ≤ M := by rw [hM]; exact div_le_div_of_nonneg_right (by linarith) hd₀.le
  set σ : ℝ := min (t / M) (d₀ / 2) with hσ
  have hσ0 : 0 < σ := lt_min (by positivity) (by positivity)
  have hσ1 : 1 / σ ≤ M * (1 + 1 / t) := by
    have e1 : 0 ≤ M * (1 / t) := by positivity
    rcases min_choice (t / M) (d₀ / 2) with h | h
    · rw [hσ, h, one_div_div, div_eq_mul_one_div]; linarith
    · rw [hσ, h, one_div_div]; linarith
  have hsub : {y : X × Y | t < |Ĉ y / Dh y.1 - C / D|} ⊆ {y | y.1 ∈ {x | σ < |Dh x - D|}} ∪ {y | σ < |Ĉ y - C|} := by
    intro y hy
    have hy' : t < |Ĉ y / Dh y.1 - C / D| := hy
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    have h3 : |Dh y.1 - D| ≤ σ := not_lt.mp hcon.1
    have h4 : |Ĉ y - C| ≤ σ := not_lt.mp hcon.2
    have h5 := quot_error hd₀ hD hC (min_le_right _ _) h3 h4
    have h6 : M * σ ≤ t := (mul_le_mul_of_nonneg_left (min_le_left _ _) hM0.le).trans (by field_simp; exact le_rfl)
    linarith
  have p1 : (μ.prod Q).real {y | y.1 ∈ {x | σ < |Dh x - D|}} ≤ R₂ / σ := by
    rw [EchoFit.prod_real_fst]
    exact (EchoFit.markov_lt (bD.sub (CVNet.BM.const _)).abs (fun _ => abs_nonneg _) hσ0).trans
      (div_le_div_of_nonneg_right h2 hσ0.le)
  have p2 : (μ.prod Q).real {y | σ < |Ĉ y - C|} ≤ R₁ / σ :=
    (EchoFit.markov_lt H.bm (fun _ => abs_nonneg _) hσ0).trans (div_le_div_of_nonneg_right H.mean hσ0.le)
  have hR1 : 0 ≤ R₁ := (integral_nonneg fun _ => abs_nonneg _).trans H.mean
  have hR2 : 0 ≤ R₂ := (integral_nonneg fun _ => abs_nonneg _).trans h2
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ((add_le_add p1 p2).trans ?_))
  calc R₂ / σ + R₁ / σ = (R₁ + R₂) * (1 / σ) := by ring
    _ ≤ (R₁ + R₂) * (M * (1 + 1 / t)) := mul_le_mul_of_nonneg_left hσ1 (by positivity)
    _ = _ := by ring

end BlkF

/-! ### The within-fold part from the folds other than `q` -/

section Off
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- Sample variance of the held-out losses of fold `l`. -/
noncomputable def foldVar (A : CVNet.CVArray Z K b) (l : Fin K) (x : CVNet.Pt K b → Z) : ℝ :=
  (∑ i : Fin b, (A.loss x (l, i) ∅ - (∑ u : Fin b, A.loss x (l, u) ∅) / b) ^ 2) / ((b : ℝ) - 1)

/-- Average of the sample variances over the folds other than `q`. The model of fold `q` is not used. -/
noncomputable def withinOff (A : CVNet.CVArray Z K b) (q : Fin K) (x : CVNet.Pt K b → Z) : ℝ :=
  (∑ l ∈ univ.erase q, foldVar A l x) / ((K : ℝ) - 1)

/-- All models have the same average loss variance at a new point. -/
def EqualFolds (A : CVNet.CVArray Z K b) (P : Measure Z) : Prop :=
  ∀ k l : Fin K, ∫ x, A.condVar P x k ∅ ∂CVNet.sampleLaw K b P = ∫ x, A.condVar P x l ∅ ∂CVNet.sampleLaw K b P

/-- This holds for every learner that treats all folds alike. -/
theorem equalFolds_of_foldSymmetric (A : CVNet.CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P]
    (hA : EchoFit.FoldSymmetric A) : EqualFolds A P := by
  intro k l
  have hv : ∀ (x : CVNet.Pt K b → Z), A.condVar P (fun p => x (Equiv.swap k l p.1, p.2)) k ∅ = A.condVar P x l ∅ := fun x => by
    unfold CVNet.CVArray.condVar CVNet.CVArray.risk
    simp only [hA (Equiv.swap k l) x k, Equiv.swap_apply_left]
  have h := EchoFit.BlkD.integral_relabel P (Equiv.swap k l) fun x => A.condVar P x k ∅
  simp only [hv] at h
  exact h.symm

namespace BlkF
variable {A : CVNet.CVArray Z K b} {P : Measure Z} {A₀ c₀ Cω ℓ : ℝ}

/-- The learner that keeps the losses of one fold only: its within-fold part is that of the fold, divided by `K`. -/
theorem keep_Dhat (l : Fin K) (x : CVNet.Pt K b → Z) : (EchoFit.keep A l l).Dhat x = foldVar A l x / K := by
  unfold CVNet.CVArray.Dhat foldVar
  rw [Finset.sum_eq_single l]
  · simp only [EchoFit.keep_loss (A := A) (k := l) (q := l) (p := (l, _)) (Or.inl rfl)]
  · intro m _ hm
    have e : ∀ i, (EchoFit.keep A l l).loss x (m, i) ∅ = 0 := fun i =>
      EchoFit.keep_loss_zero (A := A) (k := l) (q := l) (p := (m, i)) (by simpa using hm) x ∅
    simp [e]
  · simp

theorem keep_Dn (l : Fin K) : (EchoFit.keep A l l).Dn P = (∫ x, A.condVar P x l ∅ ∂CVNet.sampleLaw K b P) / K := by
  unfold CVNet.CVArray.Dn
  rw [Finset.sum_eq_single l]
  · refine congrArg (· / (K : ℝ)) (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    have e : ∀ ζ, (EchoFit.keep A l l).φ x l ∅ ζ = A.φ x l ∅ ζ := fun ζ => by
      show (if l = l ∨ l = l then A.φ x l ∅ ζ else 0) = _
      simp
    simp only [CVNet.CVArray.condVar, CVNet.CVArray.risk, e]
  · intro m _ hm
    have e : ∀ x ζ, (EchoFit.keep A l l).φ x m ∅ ζ = 0 := fun x ζ => by
      show (if m = l ∨ m = l then A.φ x m ∅ ζ else 0) = _
      simp [hm]
    simp [CVNet.CVArray.condVar, CVNet.CVArray.risk, e]
  · simp

/-- The sample variance of one fold is close in mean to the average loss variance of its model. -/
theorem integral_abs_foldVar_sub [IsProbabilityMeasure P] (T : A.DeletionTables P A₀ c₀ Cω ℓ) (hK : 2 ≤ K) (hb : 2 ≤ b)
    (hC : 0 ≤ Cω) (l : Fin K) : CVNet.BM (foldVar A l) ∧
    ∫ x, |foldVar A l x - ∫ y, A.condVar P y l ∅ ∂CVNet.sampleLaw K b P| ∂CVNet.sampleLaw K b P
      ≤ K * ((EchoFit.cD K A₀ Cω + 1) / 2 * (ℓ ^ 2 / √((K : ℝ) * b))) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have T' := EchoFit.keepTables T (T.A₀_nonneg hK hb) l l
  have h := EchoFit.integral_abs_Dhat_sub_Dn T' hK hb hC
  have e1 : ∀ x, foldVar A l x = K * (EchoFit.keep A l l).Dhat x := fun x => by rw [keep_Dhat]; field_simp
  have e2 : ∫ y, A.condVar P y l ∅ ∂CVNet.sampleLaw K b P = K * (EchoFit.keep A l l).Dn P := by rw [keep_Dn]; field_simp
  refine ⟨?_, ?_⟩
  · rw [show foldVar A l = fun x => K * (EchoFit.keep A l l).Dhat x from funext e1]
    exact ((EchoFit.keep A l l).bm_Dhat T'.bdd).const_mul _
  · rw [e2]
    simp only [e1, ← mul_sub, abs_mul, abs_of_pos hK0]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h hK0.le

/-- **The within-fold part from `K - 1` folds.** -/
theorem integral_abs_withinOff_sub [IsProbabilityMeasure P] (T : A.DeletionTables P A₀ c₀ Cω ℓ) (hK : 2 ≤ K) (hb : 2 ≤ b)
    (hC : 0 ≤ Cω) (hF : EqualFolds A P) (q : Fin K) : CVNet.BM (withinOff A q) ∧
    ∫ x, |withinOff A q x - A.Dn P| ∂CVNet.sampleLaw K b P ≤ K * ((EchoFit.cD K A₀ Cω + 1) / 2 * (ℓ ^ 2 / √((K : ℝ) * b))) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have card : ((univ.erase q).card : ℝ) = (K : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
  have eD : ∀ l : Fin K, ∫ y, A.condVar P y l ∅ ∂CVNet.sampleLaw K b P = A.Dn P := fun l => by
    unfold CVNet.CVArray.Dn
    rw [Finset.sum_congr rfl fun k _ => hF k l, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have H := fun l : Fin K => integral_abs_foldVar_sub T hK hb hC l
  simp only [eD] at H
  set B : ℝ := K * ((EchoFit.cD K A₀ Cω + 1) / 2 * (ℓ ^ 2 / √((K : ℝ) * b))) with hB
  have bO : CVNet.BM (withinOff A q) := (CVNet.BM.sum (univ.erase q) fun l _ => (H l).1).div_const _
  have bS : ∀ l, CVNet.BM fun x => |foldVar A l x - A.Dn P| := fun l => ((H l).1.sub (CVNet.BM.const _)).abs
  refine ⟨bO, ?_⟩
  have hle : ∀ x, |withinOff A q x - A.Dn P| ≤ (∑ l ∈ univ.erase q, |foldVar A l x - A.Dn P|) / ((K : ℝ) - 1) := fun x => by
    have e : withinOff A q x - A.Dn P = (∑ l ∈ univ.erase q, (foldVar A l x - A.Dn P)) / ((K : ℝ) - 1) := by
      unfold withinOff
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card]
      field_simp
    rw [e, abs_div, abs_of_pos hK1]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hK1.le
  refine (integral_mono (bO.sub (CVNet.BM.const _)).abs.integrable
    ((CVNet.BM.sum (univ.erase q) fun l _ => bS l).div_const _).integrable hle).trans ?_
  rw [integral_div, integral_finsetSum _ fun l _ => (bS l).integrable, div_le_iff₀ hK1]
  refine (Finset.sum_le_sum fun l _ => (H l).2).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card, mul_comm]

/-- The missing term is at most `K - 1` times the within-fold part in absolute value, and the within-fold part is not small. -/
theorem part_facts [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 1 ≤ b) (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀) (hs : c₀ ≤ A.s2 P) :
    c₀ / K ≤ A.Dn P ∧ |A.Cn P| ≤ K * A.Dn P := by
  obtain ⟨h1, h2⟩ := CVNet.s2_decomp hK hb P A hM
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h3 : 0 ≤ A.s2 P := mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  have h4 : 0 ≤ A.Dn P := by
    by_contra h6
    nlinarith [not_le.mp h6]
  refine ⟨by rw [div_le_iff₀ (by linarith)]; linarith, abs_le.mpr ⟨by nlinarith, by linarith⟩⟩

end BlkF

end Off

open BlkF

/-- **One more fit reads the ratio of the two parts of the variance.** The group is chosen after the held-out losses of the folds have
been seen. First statement: the within-fold part is estimated from all `K` folds, and `K + 1` models are trained in total. Second
statement: it is estimated from the folds other than `q`, and `K` models are trained in total, since the model of fold `q` of the
`K`-fold run is not used. -/
theorem one_fit_ratio {K : ℕ} (hK : 2 ≤ K) {s A₀ c₀ Cω : ℝ} (hc : 0 < c₀) (hP : PairMean.{u} K s A₀ Cω) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b) (ℓ : ℝ), 2 ≤ b →
      EchoFit.DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → EchoFit.EqualPairs A P → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      ∀ k q : Fin K, k ≠ q → ∀ t : ℝ, 0 < t →
        ((CVNet.sampleLaw K b P).prod (dice b)).real {y | t < |Cone A s A₀ h k q y.1 y.2 / A.Dhat y.1 - A.Cn P / A.Dn P|}
          ≤ C * rate K b h ℓ * (1 + 1 / t) ∧
        (EqualFolds A P →
          ((CVNet.sampleLaw K b P).prod (dice b)).real {y | t < |Cone A s A₀ h k q y.1 y.2 / withinOff A q y.1 - A.Cn P / A.Dn P|}
            ≤ C * rate K b h ℓ * (1 + 1 / t)) := by
  obtain ⟨Cp, hCp0, hCp⟩ := hP
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  set CD : ℝ := (EchoFit.cD K A₀ (max Cω 0) + 1) / 2 with hCD
  have hCD0 : 0 ≤ CD := by have := EchoFit.cD_nonneg (K := K) (A₀ := A₀) (le_max_right Cω 0); positivity
  refine ⟨2 * (1 + K) / (c₀ / K) * (Cp + K * CD), by positivity, ?_⟩
  intro Z _ P _ b h A ℓ hb T hE hh h4 k q hkq t ht
  have hn1 : 1 ≤ (K : ℝ) * b := by exact_mod_cast Nat.mul_pos (show 0 < K by omega) (show 0 < b by omega)
  have hs1 : 1 ≤ √((K : ℝ) * b) := Real.one_le_sqrt.mpr hn1
  have hhr : (1 : ℝ) ≤ h := hs1.trans hh
  have hh1 : 1 ≤ h := by exact_mod_cast hhr
  have T1 : A.DeletionTables P A₀ c₀ (max Cω 0) ℓ := (T.weaken le_rfl (le_max_left Cω 0)).toTables (by omega)
  have H := hCp Z P b h A c₀ ℓ hb T hh h4 k q hkq
  rw [← EchoFit.Cn_eq_pairTarget hK (by omega) A P T.bdd hE hkq] at H
  obtain ⟨f1, f2⟩ := part_facts hK (by omega) T.bdd T.nondeg
  have hℓ := T.one_le
  have g : ℓ ^ 2 / √((K : ℝ) * b) ≤ rate K b h ℓ := by
    have g1 : ℓ ^ 2 / √((K : ℝ) * b) ≤ ℓ ^ 3 * h / ((K : ℝ) * b) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      calc ℓ ^ 2 * ((K : ℝ) * b) = ℓ ^ 2 * (√((K : ℝ) * b) * √((K : ℝ) * b)) := by rw [Real.mul_self_sqrt (by linarith)]
        _ ≤ ℓ ^ 3 * (h * √((K : ℝ) * b)) := mul_le_mul (pow_le_pow_right₀ hℓ (by norm_num))
          (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)) (by positivity) (by positivity)
        _ = ℓ ^ 3 * h * √((K : ℝ) * b) := by ring
    have g2 : 0 ≤ (K : ℝ) * b / (h * √(h : ℝ)) := by positivity
    unfold rate
    linarith
  have hr0 : 0 ≤ rate K b h ℓ := le_trans (by positivity) g
  have hd₀ : 0 < c₀ / K := by positivity
  have hCDK : CD ≤ K * CD := le_mul_of_one_le_left hCD0 (by linarith)
  have fin : ∀ {R : ℝ}, R ≤ K * CD * rate K b h ℓ →
      2 * (1 + (K : ℝ)) / (c₀ / K) * (Cp * rate K b h ℓ + R) * (1 + 1 / t)
        ≤ 2 * (1 + (K : ℝ)) / (c₀ / K) * (Cp + K * CD) * rate K b h ℓ * (1 + 1 / t) := fun {R} hR => by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  refine ⟨?_, fun hF => ?_⟩
  · refine (ratio_markov hd₀ hK0.le f1 f2 H (A.bm_Dhat T.bdd) (EchoFit.integral_abs_Dhat_sub_Dn T1 hK hb (le_max_right _ _))
      ht).trans (fin ?_)
    exact mul_le_mul hCDK g (by positivity) (by positivity)
  · obtain ⟨o1, o2⟩ := integral_abs_withinOff_sub T1 hK hb (le_max_right _ _) hF q
    refine (ratio_markov hd₀ hK0.le f1 f2 H o1 o2 ht).trans (fin ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left g (by positivity)

/-- **The rate for the group size `⌈n^(4/5)⌉`**: the error of the ratio is of the order `log^(3/2) (e n) / n^(1/5)`. -/
theorem ratio_rate_one {K : ℕ} (hK : 2 ≤ K) {s A₀ c₀ Cω : ℝ} (hc : 0 < c₀) (hP : PairMean.{u} K s A₀ Cω) (κ : ℝ) :
    ∃ (C : ℝ) (b₀ : ℕ), 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (A : CVNet.CVArray Z K b), b₀ ≤ b →
      Nonempty (EchoFit.DeletionTablesUpTo A P A₀ c₀ Cω (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) b) →
      EchoFit.EqualPairs A P → ∀ k q : Fin K, k ≠ q → ∀ t : ℝ, 0 < t →
        ((CVNet.sampleLaw K b P).prod (dice b)).real
            {y | t < |Cone A s A₀ (size K b) k q y.1 y.2 / A.Dhat y.1 - A.Cn P / A.Dn P|}
          ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * (1 + 1 / t) ∧
        (EqualFolds A P → ((CVNet.sampleLaw K b P).prod (dice b)).real
            {y | t < |Cone A s A₀ (size K b) k q y.1 y.2 / withinOff A q y.1 - A.Cn P / A.Dn P|}
          ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * (1 + 1 / t)) := by
  obtain ⟨C₁, hC0, hC⟩ := one_fit_ratio.{u} hK hc hP
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.mp (eventually_size (K := K) (by omega) 4)
  refine ⟨C₁ * 3 * |κ| ^ 3, max b₁ 2, by positivity, ?_⟩
  intro Z _ P _ b A hb ⟨T⟩ hE k q hkq t ht
  have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
  have h4 := hb₁ b ((le_max_left _ _).trans hb)
  have hn1 : 1 ≤ (K : ℝ) * b := by exact_mod_cast Nat.mul_pos (show 0 < K by omega) (show 0 < b by omega)
  have hΛ : 1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) := EchoFit.BlkD.one_le_logE (by omega) (by omega)
  obtain ⟨g1, -⟩ := rate_size_le hn1 T.one_le
  have H := hC Z P b (size K b) A _ hb2 (BlindFit.BlkA.fewer T (by omega)) hE (sqrt_le_size hn1) h4 k q hkq t ht
  have fin : C₁ * rate K b (size K b) (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) * (1 + 1 / t)
      ≤ C₁ * 3 * |κ| ^ 3 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * (1 + 1 / t) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left g1 hC0).trans ?_
    rw [cube_eq (by linarith)]
    have h5 : κ ^ 3 ≤ |κ| ^ 3 := by rw [← abs_pow]; exact le_abs_self _
    have h6 : 0 ≤ C₁ * 3 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) := by positivity
    calc C₁ * (3 * (κ ^ 3 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ)))
        = C₁ * 3 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * κ ^ 3 := by ring
      _ ≤ C₁ * 3 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * |κ| ^ 3 :=
        mul_le_mul_of_nonneg_left h5 h6
      _ = _ := by ring
  exact ⟨H.1.trans fin, fun hF => (H.2 hF).trans fin⟩

end OneFit
