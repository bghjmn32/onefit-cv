import NoSignal.NMean

/-! # The nearest-mean rule: an explicit bound -/

namespace NoSignal
open MeasureTheory ProbabilityTheory Finset
open NetPrice (gs dot c4 c4_nonneg integral_sqrt_le measurable_dot dot_comm)
open PolyPrice (Mo m4 m4_eq one_le_m4)
open PriceOfTable (gaussCoord)

section det
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- mean number of rows that may be bad -/
noncomputable def zOne (h : ι → ι → ℝ) (s η : ℝ) : ℝ :=
  (4 * ∑ i, devV h s i + 4 / η ^ 4 * ∑ i, devD h s i) / Fintype.card ι + η ^ (1 / 4 : ℝ)

/-- bound for the mean squared correlation of reciprocal pairs -/
noncomputable def zTwo (fold : ι → κ) (h : ι → ι → ℝ) (s τ : ℝ) : ℝ :=
  (4 * ∑ j, devV h s j + τ * ∑ i, devD h s i +
    (1 / τ) * (Fintype.card ι * (4 * ∑ i, devV h s i) +
      4 * ∑ i, ∑ j, if fold i = fold j then 0 else devN h s i j ^ 2)) / Fintype.card ι

/-- deterministic bound for the variance factor of a symmetric rule with nearly equal row norms -/
theorem symmetric_bound [Nonempty ι] (hK : 2 ≤ Fintype.card κ) (fold : ι → κ) {h : ι → ι → ℝ}
    (hh : ∀ i j, fold i = fold j → h i j = 0) (hsym : ∀ i j, h i j = h j i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → Ω → ℝ}
    (hy : FairSigns P y) {s η τ : ℝ} (hs : 0 < s) (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 0 < τ) :
    |4 * Fintype.card ι * variance (fun ω => errRate h (fun i => y i ω)) P - (1 + 2 / Real.pi)| ≤
      21 * Fintype.card κ * √(zOne h s η) + 2 / Real.pi *
        (√(Fintype.card κ) * √(zTwo fold h s τ) + 3 * ((∑ i, devV h s i) / Fintype.card ι)) := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨G, hG1, hG2⟩ := card_bad_le (h := h) hs hη
  have h1 := variance_bound hK fold h hh hy η hη hη1 G hG1
  have h2 : √((#(univ \ G) : ℝ) / Fintype.card ι + η ^ (1 / 4 : ℝ)) ≤ √(zOne h s η) := by
    refine Real.sqrt_le_sqrt ?_
    unfold zOne
    gcongr
  have h3 := abs_factorA_sub_le hh
  have h4 : √((∑ i, ∑ j, (nrm h j i * corr (nrm h) i j) ^ 2) / Fintype.card ι) ≤
      √(zTwo fold h s τ) := by
    refine Real.sqrt_le_sqrt ?_
    unfold zTwo
    exact div_le_div_of_nonneg_right (sum_corr_le hh hsym hs hτ) hn.le
  have h5 := card_sub_sum_mul_le hsym hs
  have h6 := sum_mul_le_card h
  set A0 := (∑ i, ∑ j, nrm h i j * nrm h j i) / Fintype.card ι with hA0
  have h7 : |A0 - 1| ≤ 3 * ((∑ i, devV h s i) / Fintype.card ι) := by
    have e : A0 - 1 = -((Fintype.card ι - ∑ i, ∑ j, nrm h i j * nrm h j i) / Fintype.card ι) := by
      rw [hA0]; field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hn.le), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h5 hn.le
  have h8 : |factorA h - 1| ≤ √(Fintype.card κ) * √(zTwo fold h s τ) +
      3 * ((∑ i, devV h s i) / Fintype.card ι) := by
    have e : factorA h - 1 = (factorA h - A0) + (A0 - 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (h3.trans ?_) h7)
    exact mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)
  have hpi : 0 < 2 / Real.pi := by positivity
  set Q := 4 * Fintype.card ι * variance (fun ω => errRate h (fun i => y i ω)) P with hQ
  have e : Q - (1 + 2 / Real.pi) = (Q - 1 - 2 / Real.pi * factorA h) +
      2 / Real.pi * (factorA h - 1) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add (h1.trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · rw [abs_mul, abs_of_pos hpi]
    exact mul_le_mul_of_nonneg_left h8 hpi.le

end det

section measurability

lemma measurable_sgn : Measurable sgn := by
  have : sgn = fun z : ℝ => if 0 < z then 1 else if z < 0 then -1 else 0 := by
    funext z
    unfold sgn
    rcases lt_trichotomy z 0 with h | h | h
    · rw [sign_neg h, ite_eq_right h.not_gt, ite_eq_left h]; simp
    · rw [h]; simp
    · rw [sign_pos h, ite_eq_left h]; simp
  rw [this]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

lemma abs_sgn_le_one (z : ℝ) : |sgn z| ≤ 1 := by
  unfold sgn
  rcases lt_trichotomy z 0 with h | h | h
  · rw [sign_neg h]; simp
  · rw [h]; simp
  · rw [sign_pos h]; simp

end measurability

variable {K b p : ℕ}

lemma measurable_meanRule (i j : Fin K × Fin b) :
    Measurable fun X : Fin K × Fin b → Fin p → ℝ => meanRule X i j := by
  unfold meanRule
  by_cases h : i.1 = j.1
  · simp only [ite_eq_left h]; exact measurable_const
  · simp only [ite_eq_right h]; unfold NetPrice.dot; fun_prop

/-- the conditional variance is a measurable function of the features -/
lemma measurable_condVar [Nonempty (Fin K × Fin b)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {y : Fin K × Fin b → Ω → ℝ} (hy : FairSigns P y) :
    Measurable fun X : Fin K × Fin b → Fin p → ℝ => 4 * (Fintype.card (Fin K × Fin b) : ℝ) *
      variance (fun ω => errRate (meanRule X) (fun i => y i ω)) P := by
  have e : (fun X : Fin K × Fin b → Fin p → ℝ => 4 * (Fintype.card (Fin K × Fin b) : ℝ) *
      variance (fun ω => errRate (meanRule X) (fun i => y i ω)) P) = fun X =>
      avg (fun s => (∑ i, sg (s i) * sgn (∑ j, meanRule X i j * sg (s j))) ^ 2) /
        Fintype.card (Fin K × Fin b) := by
    funext X
    rw [(variance_errRate (fold := Prod.fst) (meanRule_same X) hy).2]
    congr 2
    funext s
    congr 1
    refine sum_congr rfl fun i _ => ?_
    unfold pred; rw [sgn_lin_nrm]; rfl
  rw [e]
  unfold avg
  refine Measurable.div_const (Measurable.div_const (Finset.measurable_sum _ fun s _ => ?_) _) _
  refine Measurable.pow_const (Finset.measurable_sum _ fun i _ => ?_) _
  refine Measurable.const_mul (measurable_sgn.comp (Finset.measurable_sum _ fun j _ => ?_)) _
  exact (measurable_meanRule i j).mul_const _

/-- explicit error of the nearest-mean theorem -/
noncomputable def nmErr (K b p : ℕ) (η : ℝ) : ℝ :=
  21 * K * √(4 * smq K b p + 4 * cst / (trn K b * η ^ 4) + η ^ (1 / 4 : ℝ)) + 2 / Real.pi *
    (√K * √(4 * smq K b p + (2 * cst + 8) * √(smq K b p)) + 3 * smq K b p)

lemma mo_devV (s : ℝ) (i : Fin K × Fin b) :
    Mo (gaussCoord (Fin K × Fin b) (Fin p)) (fun X => devV (meanRule X) s i) := by
  refine Mo.congr' ((((Mo.sum univ fun j => (mo_meanRule i j).pow 2).cmul (1 / s)).sub
    (Mo.const 1)).pow 2) fun X => ?_
  unfold devV; ring

lemma mo_devD (s : ℝ) (i : Fin K × Fin b) :
    Mo (gaussCoord (Fin K × Fin b) (Fin p)) (fun X => devD (meanRule X) s i) := by
  refine Mo.congr' ((Mo.sum univ fun j => (mo_meanRule i j).pow 4).cmul (1 / s ^ 2)) fun X => ?_
  unfold devD; ring

lemma mo_devN (s : ℝ) (i j : Fin K × Fin b) :
    Mo (gaussCoord (Fin K × Fin b) (Fin p))
      (fun X => if i.1 = j.1 then 0 else devN (meanRule X) s i j ^ 2) := by
  by_cases h : i.1 = j.1
  · simp only [ite_eq_left h]; exact Mo.const 0
  · simp only [ite_eq_right h]
    refine Mo.congr' (((Mo.sum univ fun m => (mo_meanRule i m).mul (mo_meanRule j m)).cmul
      (1 / s)).pow 2) fun X => ?_
    unfold devN; ring

/-- **explicit form of the nearest-mean theorem**: the conditional variance factor is
`1 + 2/π` up to `nmErr`, on average over the features -/
theorem nearest_mean_bound (hK : 2 ≤ K) (hb : 1 ≤ b) (hp : 1 ≤ p) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {y : Fin K × Fin b → Ω → ℝ} (hy : FairSigns P y)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    Integrable (fun X => |4 * (K * b : ℝ) * variance (fun ω => errRate (meanRule X) (fun i => y i ω)) P
        - (1 + 2 / Real.pi)|) (gaussCoord (Fin K × Fin b) (Fin p)) ∧
    ∫ X, |4 * (K * b : ℝ) * variance (fun ω => errRate (meanRule X) (fun i => y i ω)) P
        - (1 + 2 / Real.pi)| ∂gaussCoord (Fin K × Fin b) (Fin p) ≤ nmErr K b p η := by
  have hne : Nonempty (Fin K × Fin b) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hcard : (Fintype.card (Fin K × Fin b) : ℝ) = K * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  have hn : (0:ℝ) < K * b := by rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hL := trn_pos hK hb
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hq := smq_pos hK hb hp
  have hnL := card_le_two_trn hK hb
  have hC := one_le_cst
  set s := trn K b * p with hs
  have hs0 : 0 < s := by positivity
  set q := smq K b p with hqdef
  set n : ℝ := K * b with hndef
  set τ := n * √q with hτ
  have hsq : 0 < √q := Real.sqrt_pos.2 hq
  have hτ0 : 0 < τ := by positivity
  set μ := gaussCoord (Fin K × Fin b) (Fin p) with hμ
  -- the three sums and their means
  have mV : Mo μ (fun X => ∑ i, devV (meanRule X) s i) := Mo.sum univ fun i => mo_devV s i
  have mD : Mo μ (fun X => ∑ i, devD (meanRule X) s i) := Mo.sum univ fun i => mo_devD s i
  have mN : Mo μ (fun X => ∑ i : Fin K × Fin b, ∑ j : Fin K × Fin b,
      if i.1 = j.1 then 0 else devN (meanRule X) s i j ^ 2) :=
    Mo.sum univ fun i => Mo.sum univ fun j => mo_devN s i j
  have eV : ∫ X, ∑ i, devV (meanRule X) s i ∂μ ≤ n * q := by
    rw [integral_finsetSum _ fun i _ => (mo_devV s i).int]
    refine (sum_le_sum fun i _ => integral_devV_le hK hb hp i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, hcard]
  have eD : ∫ X, ∑ i, devD (meanRule X) s i ∂μ ≤ n * (cst / trn K b) := by
    rw [integral_finsetSum _ fun i _ => (mo_devD s i).int]
    refine (sum_le_sum fun i _ => integral_devD_le hK hb hp i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, hcard]
  have eN : ∫ X, (∑ i : Fin K × Fin b, ∑ j : Fin K × Fin b,
      if i.1 = j.1 then 0 else devN (meanRule X) s i j ^ 2) ∂μ ≤ n * (n * q) := by
    rw [integral_finsetSum _ fun i _ => (Mo.sum univ fun j => mo_devN s i j).int]
    have hi : ∀ i : Fin K × Fin b, ∫ X, (∑ j : Fin K × Fin b,
        if i.1 = j.1 then 0 else devN (meanRule X) s i j ^ 2) ∂μ ≤ n * q := by
      intro i
      rw [integral_finsetSum _ fun j _ => (mo_devN s i j).int]
      refine (sum_le_sum fun j _ => integral_devN_sq_le hK hb hp i j).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul, hcard]
    calc _ ≤ ∑ i : Fin K × Fin b, n * q := sum_le_sum fun i _ => hi i
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hcard]
  have hη4 : 0 < η ^ 4 := by positivity
  have hηq : 0 ≤ η ^ (1 / 4 : ℝ) := by positivity
  -- first bracket
  have m1 : Mo μ (fun X => zOne (meanRule X) s η) := by
    refine Mo.congr' ((((mV.cmul 4).add (mD.cmul (4 / η ^ 4))).cmul (1 / n)).add
      (Mo.const (η ^ (1 / 4 : ℝ)))) fun X => ?_
    unfold zOne; rw [hcard]; ring
  have i1 : ∫ X, zOne (meanRule X) s η ∂μ ≤
      4 * q + 4 * cst / (trn K b * η ^ 4) + η ^ (1 / 4 : ℝ) := by
    have e : ∀ X : Fin K × Fin b → Fin p → ℝ, zOne (meanRule X) s η = 1 / n * (4 * (∑ i, devV (meanRule X) s i) +
        4 / η ^ 4 * ∑ i, devD (meanRule X) s i) + η ^ (1 / 4 : ℝ) := by
      intro X; unfold zOne; rw [hcard]; ring
    simp_rw [e]
    rw [integral_add (((mV.cmul 4).add (mD.cmul (4 / η ^ 4))).cmul (1 / n)).int
      (integrable_const _), integral_const_mul, integral_add (mV.cmul 4).int
      (mD.cmul (4 / η ^ 4)).int, integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul]
    have h1 : 1 / n * (4 * (∫ X, ∑ i, devV (meanRule X) s i ∂μ) +
        4 / η ^ 4 * ∫ X, ∑ i, devD (meanRule X) s i ∂μ) ≤
        1 / n * (4 * (n * q) + 4 / η ^ 4 * (n * (cst / trn K b))) := by gcongr
    have h2 : 1 / n * (4 * (n * q) + 4 / η ^ 4 * (n * (cst / trn K b))) =
        4 * q + 4 * cst / (trn K b * η ^ 4) := by field_simp
    linarith
  -- second bracket
  have m2 : Mo μ (fun X => zTwo Prod.fst (meanRule X) s τ) := by
    refine Mo.congr' ((((mV.cmul 4).add (mD.cmul τ)).add (((mV.cmul (n * 4)).add
      (mN.cmul 4)).cmul (1 / τ))).cmul (1 / n)) fun X => ?_
    unfold zTwo; rw [hcard]; ring
  have i2 : ∫ X, zTwo Prod.fst (meanRule X) s τ ∂μ ≤ 4 * q + (2 * cst + 8) * √q := by
    have e : ∀ X : Fin K × Fin b → Fin p → ℝ, zTwo Prod.fst (meanRule X) s τ = 1 / n * ((4 * (∑ i, devV (meanRule X) s i) +
        τ * ∑ i, devD (meanRule X) s i) + 1 / τ * (n * 4 * (∑ i, devV (meanRule X) s i) +
          4 * ∑ i : Fin K × Fin b, ∑ j : Fin K × Fin b,
            if i.1 = j.1 then 0 else devN (meanRule X) s i j ^ 2)) := by
      intro X; unfold zTwo; rw [hcard]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_add ((mV.cmul 4).add (mD.cmul τ)).int
      (((mV.cmul (n * 4)).add (mN.cmul 4)).cmul (1 / τ)).int, integral_add (mV.cmul 4).int
      (mD.cmul τ).int, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add (mV.cmul (n * 4)).int (mN.cmul 4).int, integral_const_mul, integral_const_mul]
    have h1 : 1 / n * ((4 * (∫ X, ∑ i, devV (meanRule X) s i ∂μ) +
        τ * ∫ X, ∑ i, devD (meanRule X) s i ∂μ) + 1 / τ * (n * 4 * (∫ X, ∑ i, devV (meanRule X) s i ∂μ)
          + 4 * ∫ X, (∑ i : Fin K × Fin b, ∑ j : Fin K × Fin b,
            if i.1 = j.1 then 0 else devN (meanRule X) s i j ^ 2) ∂μ)) ≤
        1 / n * ((4 * (n * q) + τ * (n * (cst / trn K b))) + 1 / τ * (n * 4 * (n * q) +
          4 * (n * (n * q)))) := by gcongr
    have h2 : 1 / n * ((4 * (n * q) + τ * (n * (cst / trn K b))) + 1 / τ * (n * 4 * (n * q) +
          4 * (n * (n * q)))) = 4 * q + n / trn K b * cst * √q + 8 * (q / √q) := by
      rw [hτ]; field_simp; ring
    have h3 : q / √q = √q := Real.div_sqrt
    have h4 : n / trn K b ≤ 2 := by rw [div_le_iff₀ hL]; exact hnL
    have h5 : n / trn K b * cst * √q ≤ 2 * cst * √q := by gcongr
    rw [h2, h3] at h1
    linarith
  -- nonnegativity
  have z1 : ∀ X : Fin K × Fin b → Fin p → ℝ, 0 ≤ zOne (meanRule X) s η := by
    intro X
    have h1 : 0 ≤ ∑ i, devV (meanRule X) s i := sum_nonneg fun i _ => devV_nonneg _ _ _
    have h2 : 0 ≤ ∑ i, devD (meanRule X) s i := sum_nonneg fun i _ => devD_nonneg _ _ _
    unfold zOne; positivity
  have z2 : ∀ X : Fin K × Fin b → Fin p → ℝ, 0 ≤ zTwo Prod.fst (meanRule X) s τ := by
    intro X
    have h1 : 0 ≤ ∑ i, devV (meanRule X) s i := sum_nonneg fun i _ => devV_nonneg _ _ _
    have h2 : 0 ≤ ∑ i, devD (meanRule X) s i := sum_nonneg fun i _ => devD_nonneg _ _ _
    have h3 : 0 ≤ ∑ i : Fin K × Fin b, ∑ j : Fin K × Fin b,
        if i.1 = j.1 then 0 else devN (meanRule X) s i j ^ 2 :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => by split_ifs <;> positivity
    unfold zTwo; positivity
  obtain ⟨s1, s2⟩ := integral_sqrt_le μ m1.int z1
  obtain ⟨s3, s4⟩ := integral_sqrt_le μ m2.int z2
  have hpi : 0 < 2 / Real.pi := by positivity
  -- the majorant
  have hin : Integrable (fun X => √(K:ℝ) * √(zTwo Prod.fst (meanRule X) s τ) +
      3 / n * ∑ i, devV (meanRule X) s i) μ := (s3.const_mul _).add (mV.cmul (3 / n)).int
  have hg : Integrable (fun X => 21 * (K:ℝ) * √(zOne (meanRule X) s η) + 2 / Real.pi *
      (√(K:ℝ) * √(zTwo Prod.fst (meanRule X) s τ) + 3 / n * ∑ i, devV (meanRule X) s i)) μ :=
    (s1.const_mul _).add (hin.const_mul _)
  have hbound : ∀ X : Fin K × Fin b → Fin p → ℝ, |4 * n * variance (fun ω => errRate (meanRule X) (fun i => y i ω)) P
        - (1 + 2 / Real.pi)| ≤ 21 * (K:ℝ) * √(zOne (meanRule X) s η) + 2 / Real.pi *
      (√(K:ℝ) * √(zTwo Prod.fst (meanRule X) s τ) + 3 / n * ∑ i, devV (meanRule X) s i) := by
    intro X
    have h := symmetric_bound (κ := Fin K) (by rw [Fintype.card_fin]; exact hK) Prod.fst
      (meanRule_same X) (meanRule_symm X) hy hs0 hη hη1 hτ0
    rw [Fintype.card_fin, hcard] at h
    refine h.trans (le_of_eq ?_)
    ring
  have hmeas : AEStronglyMeasurable (fun X => |4 * n * variance (fun ω => errRate (meanRule X)
      (fun i => y i ω)) P - (1 + 2 / Real.pi)|) μ := by
    have h := measurable_condVar (p := p) hy
    rw [hcard] at h
    exact ((h.sub_const _).abs).aestronglyMeasurable
  have hint : Integrable (fun X => |4 * n * variance (fun ω => errRate (meanRule X)
      (fun i => y i ω)) P - (1 + 2 / Real.pi)|) μ := by
    refine hg.mono' hmeas (ae_of_all _ fun X => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact hbound X
  refine ⟨hint, (integral_mono hint hg hbound).trans ?_⟩
  rw [integral_add (s1.const_mul _) (hin.const_mul _),
    integral_const_mul, integral_const_mul, integral_add (s3.const_mul _) (mV.cmul (3 / n)).int,
    integral_const_mul, integral_const_mul]
  unfold nmErr
  have f1 : ∫ X, √(zOne (meanRule X) s η) ∂μ ≤
      √(4 * q + 4 * cst / (trn K b * η ^ 4) + η ^ (1 / 4 : ℝ)) := s2.trans (Real.sqrt_le_sqrt i1)
  have f2 : ∫ X, √(zTwo Prod.fst (meanRule X) s τ) ∂μ ≤ √(4 * q + (2 * cst + 8) * √q) :=
    s4.trans (Real.sqrt_le_sqrt i2)
  have f3 : 3 / n * ∫ X, ∑ i, devV (meanRule X) s i ∂μ ≤ 3 * q := by
    have h1 := mul_le_mul_of_nonneg_left eV (show 0 ≤ 3 / n by positivity)
    have h2 : 3 / n * (n * q) = 3 * q := by field_simp
    linarith
  gcongr

end NoSignal
