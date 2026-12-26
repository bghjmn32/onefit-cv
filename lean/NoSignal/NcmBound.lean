import NoSignal.NcmMom
import NoSignal.NcmErrDef

/-! Nearest class mean with random class counts and midpoint cut: explicit bound. -/

namespace NoSignal
open MeasureTheory ProbabilityTheory Finset NetPrice PolyPrice PriceOfTable

section general
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → Ω → ℝ}

/-- two fold-blind rules: the variances differ by the root of the average squared difference of
the signs -/
lemma variance_sub_le [Nonempty ι] (fold : ι → κ) (h : ι → ι → ℝ)
    (hh : ∀ i j, fold i = fold j → h i j = 0) {f : ι → (ι → ℝ) → ℝ} (hf : OwnBlind fold f)
    (hy : FairSigns P y) :
    |4 * Fintype.card ι * variance (fun ω => errOf f (fun i => y i ω)) P -
        4 * Fintype.card ι * variance (fun ω => errRate h (fun i => y i ω)) P| ≤
      2 * (Fintype.card κ + 1) * √((∑ i, avg fun s : ι → Bool =>
        (sgn (f i fun j => sg (s j)) - sgn (∑ j, h i j * sg (s j))) ^ 2) / Fintype.card ι) := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨hb, -, hv⟩ := variance_errOf hf hy
  have hw : ∀ i j, fold i = fold j → nrm h i j = 0 := by
    intro i j hij; unfold nrm; rw [hh i j hij, zero_div]
  have h2 := perturb_le hb (pred_blind hw) (fun i s => abs_sgn_le_one _) (fun i s => abs_sgn_le_one _)
  have hpe : ∀ i (s : ι → Bool), pred (nrm h) i s = sgn (∑ j, h i j * sg (s j)) := by
    intro i s; unfold pred; rw [sgn_lin_nrm]; rfl
  set D := ∑ i, avg fun s : ι → Bool =>
        (sgn (f i fun j => sg (s j)) - sgn (∑ j, h i j * sg (s j))) ^ 2 with hD
  have hD' : ∑ i, avg (fun s : ι → Bool => (sgn (f i fun j => sg (s j)) - pred (nrm h) i s) ^ 2) = D := by
    simp_rw [hpe]; rfl
  rw [hD'] at h2
  rw [hv, (variance_errRate hh hy).2]
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine h2.trans (le_of_eq ?_)
  rw [Real.sqrt_div' _ hn.le]
  have hs : √n * √n = n := Real.mul_self_sqrt hn.le
  have hs0 : √n ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  calc 2 * ((Fintype.card κ : ℝ) + 1) * (√n * √D) =
        2 * (Fintype.card κ + 1) * (√D / √n * (√n * √n)) := by field_simp
    _ = _ := by rw [hs]; ring

end general

variable {K b p : ℕ}

/-- **nearest class mean in `K`-fold cross-validation**: at point `i`, the squared distance to the
mean of the training points labelled `-1` minus that to the mean of those labelled `+1` -/
noncomputable def ncmRule (X : Fin K × Fin b → Fin p → ℝ) (i : Fin K × Fin b)
    (y : Fin K × Fin b → ℝ) : ℝ := ncmScore (off i) X (X i) y

lemma ncmRule_blind (X : Fin K × Fin b → Fin p → ℝ) : OwnBlind Prod.fst (ncmRule X) := by
  intro i j hij v x
  have hj : j ∉ off i := by simp [off, hij]
  have e : ∀ k ∈ off i, Function.update v j x k = v k := by
    intro k hk
    have hne : k ≠ j := by rintro rfl; exact hj hk
    exact Function.update_of_ne hne _ _
  have s1 : ∀ l, ∑ k ∈ off i, (1 - Function.update v j x k) / 2 * X k l =
      ∑ k ∈ off i, (1 - v k) / 2 * X k l := fun l => sum_congr rfl fun k hk => by rw [e k hk]
  have s2 : ∀ l, ∑ k ∈ off i, (1 + Function.update v j x k) / 2 * X k l =
      ∑ k ∈ off i, (1 + v k) / 2 * X k l := fun l => sum_congr rfl fun k hk => by rw [e k hk]
  have s3 : ∑ k ∈ off i, (1 - Function.update v j x k) / 2 = ∑ k ∈ off i, (1 - v k) / 2 :=
    sum_congr rfl fun k hk => by rw [e k hk]
  have s4 : ∑ k ∈ off i, (1 + Function.update v j x k) / 2 = ∑ k ∈ off i, (1 + v k) / 2 :=
    sum_congr rfl fun k hk => by rw [e k hk]
  unfold ncmRule ncmScore
  simp_rw [s1, s2, s3, s4]

lemma meanRule_score (X : Fin K × Fin b → Fin p → ℝ) (i : Fin K × Fin b) (y : Fin K × Fin b → ℝ) :
    ∑ j, meanRule X i j * y j = dot (vS (off i) X y) (X i) := by
  rw [dot_vS]
  unfold off
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  unfold meanRule
  by_cases h : i.1 = j.1
  · rw [ite_eq_left h, ite_eq_right (not_not.2 h.symm), zero_mul]
  · rw [ite_eq_right h, ite_eq_left (Ne.symm h), dot_comm]

/-- average squared difference of the two signs, for fixed features -/
noncomputable def disag (X : Fin K × Fin b → Fin p → ℝ) : ℝ :=
  ∑ i, avg fun s : Fin K × Fin b → Bool =>
    (sgn (ncmRule X i fun j => sg (s j)) - sgn (∑ j, meanRule X i j * sg (s j))) ^ 2

lemma card_off' (i : Fin K × Fin b) : (#(off i) : ℝ) = trn K b := by
  rw [card_off]; unfold trn; push_cast; rfl

lemma disag_le (hK : 2 ≤ K) (hb : 1 ≤ b) (hp : 1 ≤ p) (X : Fin K × Fin b → Fin p → ℝ) {η τ : ℝ}
    (hη : 0 < η) (hτ : 0 < τ) :
    disag X ≤ 4 * (4 * ∑ i, devV (meanRule X) (trn K b * p) i +
        4 / η ^ 4 * ∑ i, devD (meanRule X) (trn K b * p) i) +
      (K * b : ℝ) * (8 * (τ * √(2 * Real.pi) / 2 + 3 * η ^ 2 / τ ^ 4)) +
      ∑ i, restN (off i) (τ * √(trn K b * p / 2)) X (X i) := by
  have hL := trn_pos hK hb
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hs : 0 < trn K b * p := by positivity
  have ht : 0 < τ * √(trn K b * p / 2) := mul_pos hτ (Real.sqrt_pos.2 (by positivity))
  obtain ⟨G, hG, hGc⟩ := card_bad_le' (h := meanRule X) hs hη
  set c := 8 * (τ * √(2 * Real.pi) / 2 + 3 * η ^ 2 / τ ^ 4) with hc
  have hc0 : 0 ≤ c := by positivity
  have hrow : ∀ i, avg (fun s : Fin K × Fin b → Bool => (sgn (ncmRule X i fun j => sg (s j)) -
      sgn (∑ j, meanRule X i j * sg (s j))) ^ 2) ≤ (c + if i ∈ univ \ G then 4 else 0) +
        restN (off i) (τ * √(trn K b * p / 2)) X (X i) := by
    intro i
    have hr := restN_nonneg (off i) ht X (X i)
    by_cases hi : i ∈ G
    · rw [ite_eq_right (by simp [hi]), add_zero]
      have h1 := avg_row_le (off i) (by rw [card_off']; exact hL) X (X i) ht
      have h2 := avg_small_ball (h := meanRule X) (i := i) hs hτ (hG i hi).1 (hG i hi).2
      simp_rw [meanRule_score] at h2 ⊢
      unfold ncmRule
      linarith
    · rw [ite_eq_left (by simp [hi])]
      have h1 : avg (fun s : Fin K × Fin b → Bool => (sgn (ncmRule X i fun j => sg (s j)) -
          sgn (∑ j, meanRule X i j * sg (s j))) ^ 2) ≤ 4 :=
        (avg_mono fun s => sgn_diff_sq_le _ _).trans (le_of_eq (avg_const 4))
      linarith
  unfold disag
  refine (sum_le_sum fun i _ => hrow i).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter,
    sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin K × Fin b) : ℝ) = K * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  have hf : (univ.filter fun i => i ∈ univ \ G) = univ \ G := by ext i; simp
  rw [hcard, hf]
  linarith

/-- expectation over the features -/
lemma disag_major (hK : 2 ≤ K) (hb : 1 ≤ b) (hp : 1 ≤ p) {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) :
    ∃ M : (Fin K × Fin b → Fin p → ℝ) → ℝ, Mo (gaussCoord (Fin K × Fin b) (Fin p)) M ∧
      (∀ X, disag X / (K * b : ℝ) ≤ M X) ∧
      ∫ X, M X ∂gaussCoord (Fin K × Fin b) (Fin p) ≤ ncmErr K b p η τ := by
  have hL := trn_pos hK hb
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  have hcard : (Fintype.card (Fin K × Fin b) : ℝ) = K * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  set n : ℝ := K * b with hn
  have hn0 : 0 < n := by positivity
  set s := trn K b * p with hs
  set t := τ * √(trn K b * p / 2) with ht'
  have ht : 0 < t := mul_pos hτ (Real.sqrt_pos.2 (by positivity))
  set c := 8 * (τ * √(2 * Real.pi) / 2 + 3 * η ^ 2 / τ ^ 4) with hc
  set μ := gaussCoord (Fin K × Fin b) (Fin p) with hμ
  have mV : Mo μ (fun X => ∑ i, devV (meanRule X) s i) := Mo.sum univ fun i => mo_devV s i
  have mD : Mo μ (fun X => ∑ i, devD (meanRule X) s i) := Mo.sum univ fun i => mo_devD s i
  have hr : ∀ i : Fin K × Fin b, Mo μ (fun X => restN (off i) t X (X i)) ∧
      ∫ X, restN (off i) t X (X i) ∂μ ≤ ncmRest (trn K b) p t := by
    intro i
    have h := int_restN (p := p) (not_mem_off i) (by rw [card_off']; exact hL) ht
    rw [card_off'] at h
    exact h
  have mR : Mo μ (fun X => ∑ i, restN (off i) t X (X i)) := Mo.sum univ fun i => (hr i).1
  have eV : ∫ X, ∑ i, devV (meanRule X) s i ∂μ ≤ n * smq K b p := by
    rw [integral_finsetSum _ fun i _ => (mo_devV s i).int]
    refine (sum_le_sum fun i _ => integral_devV_le hK hb hp i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, hcard]
  have eD : ∫ X, ∑ i, devD (meanRule X) s i ∂μ ≤ n * (cst / trn K b) := by
    rw [integral_finsetSum _ fun i _ => (mo_devD s i).int]
    refine (sum_le_sum fun i _ => integral_devD_le hK hb hp i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, hcard]
  have eR : ∫ X, ∑ i, restN (off i) t X (X i) ∂μ ≤ n * ncmRest (trn K b) p t := by
    rw [integral_finsetSum _ fun i _ => (hr i).1.int]
    refine (sum_le_sum fun i _ => (hr i).2).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, hcard]
  have m1 : Mo μ (fun X => 16 / n * (∑ i, devV (meanRule X) s i) +
      16 / (η ^ 4 * n) * ∑ i, devD (meanRule X) s i) :=
    (mV.cmul (16 / n)).add (mD.cmul (16 / (η ^ 4 * n)))
  have m2 : Mo μ (fun X => 16 / n * (∑ i, devV (meanRule X) s i) +
      16 / (η ^ 4 * n) * (∑ i, devD (meanRule X) s i) + c) := m1.add (Mo.const c)
  have m3 : Mo μ (fun X => 16 / n * (∑ i, devV (meanRule X) s i) +
      16 / (η ^ 4 * n) * (∑ i, devD (meanRule X) s i) + c +
      1 / n * ∑ i, restN (off i) t X (X i)) := m2.add (mR.cmul (1 / n))
  have eM : ∫ X, (16 / n * (∑ i, devV (meanRule X) s i) +
      16 / (η ^ 4 * n) * (∑ i, devD (meanRule X) s i) + c +
      1 / n * ∑ i, restN (off i) t X (X i)) ∂μ =
      16 / n * (∫ X, ∑ i, devV (meanRule X) s i ∂μ) +
      16 / (η ^ 4 * n) * (∫ X, ∑ i, devD (meanRule X) s i ∂μ) + c +
      1 / n * ∫ X, ∑ i, restN (off i) t X (X i) ∂μ := by
    rw [integral_add m2.int (mR.cmul (1 / n)).int, integral_add m1.int (Mo.const c).int,
      integral_add (mV.cmul (16 / n)).int (mD.cmul (16 / (η ^ 4 * n))).int]
    have hcc : ∫ _X : Fin K × Fin b → Fin p → ℝ, c ∂μ = c := by simp
    rw [hcc, integral_const_mul, integral_const_mul, integral_const_mul]
  refine ⟨_, m3, fun X => ?_, ?_⟩
  · have h := disag_le hK hb hp X hη hτ
    rw [← hc, ← ht', ← hs, ← hn] at h
    rw [div_le_iff₀ hn0]
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  · rw [eM]
    have b1 : 16 / n * ∫ X, ∑ i, devV (meanRule X) s i ∂μ ≤ 16 * smq K b p := by
      have h1 := mul_le_mul_of_nonneg_left eV (show 0 ≤ 16 / n by positivity)
      have h2 : 16 / n * (n * smq K b p) = 16 * smq K b p := by field_simp
      linarith
    have b2 : 16 / (η ^ 4 * n) * ∫ X, ∑ i, devD (meanRule X) s i ∂μ ≤
        16 * cst / (trn K b * η ^ 4) := by
      have h1 := mul_le_mul_of_nonneg_left eD (show 0 ≤ 16 / (η ^ 4 * n) by positivity)
      have h2 : 16 / (η ^ 4 * n) * (n * (cst / trn K b)) = 16 * cst / (trn K b * η ^ 4) := by
        field_simp
      linarith
    have b3 : 1 / n * ∫ X, ∑ i, restN (off i) t X (X i) ∂μ ≤ ncmRest (trn K b) p t := by
      have h1 := mul_le_mul_of_nonneg_left eR (show 0 ≤ 1 / n by positivity)
      have h2 : 1 / n * (n * ncmRest (trn K b) p t) = ncmRest (trn K b) p t := by field_simp
      linarith
    unfold ncmErr
    rw [← ht', ← hc]
    linarith

lemma measurable_ncm (i : Fin K × Fin b) (v : Fin K × Fin b → ℝ) :
    Measurable fun X : Fin K × Fin b → Fin p → ℝ => ncmRule X i v := by
  unfold ncmRule ncmScore; fun_prop

lemma measurable_condVar_ncm [Nonempty (Fin K × Fin b)] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {y : Fin K × Fin b → Ω → ℝ} (hy : FairSigns P y) :
    Measurable fun X : Fin K × Fin b → Fin p → ℝ => 4 * (Fintype.card (Fin K × Fin b) : ℝ) *
      variance (fun ω => errOf (ncmRule X) (fun i => y i ω)) P := by
  have e : (fun X : Fin K × Fin b → Fin p → ℝ => 4 * (Fintype.card (Fin K × Fin b) : ℝ) *
      variance (fun ω => errOf (ncmRule X) (fun i => y i ω)) P) = fun X =>
      avg (fun s => (∑ i, sg (s i) * sgn (ncmRule X i fun j => sg (s j))) ^ 2) /
        Fintype.card (Fin K × Fin b) := by
    funext X; exact (variance_errOf (ncmRule_blind X) hy).2.2
  rw [e]
  unfold avg
  refine Measurable.div_const (Measurable.div_const (Finset.measurable_sum _ fun s _ => ?_) _) _
  refine Measurable.pow_const (Finset.measurable_sum _ fun i _ => ?_) _
  exact Measurable.const_mul (measurable_sgn.comp (measurable_ncm i _)) _

/-- **explicit form of the nearest class mean theorem** -/
theorem ncm_bound (hK : 2 ≤ K) (hb : 1 ≤ b) (hp : 1 ≤ p) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {y : Fin K × Fin b → Ω → ℝ} (hy : FairSigns P y)
    {η τ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 0 < τ) :
    Integrable (fun X => |4 * (K * b : ℝ) * variance (fun ω => errOf (ncmRule X) (fun i => y i ω)) P
        - (1 + 2 / Real.pi)|) (gaussCoord (Fin K × Fin b) (Fin p)) ∧
    ∫ X, |4 * (K * b : ℝ) * variance (fun ω => errOf (ncmRule X) (fun i => y i ω)) P
        - (1 + 2 / Real.pi)| ∂gaussCoord (Fin K × Fin b) (Fin p) ≤
      nmErr K b p η + 2 * (K + 1) * √(ncmErr K b p η τ) := by
  have hne : Nonempty (Fin K × Fin b) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hcard : (Fintype.card (Fin K × Fin b) : ℝ) = K * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  obtain ⟨i0, b0⟩ := nearest_mean_bound hK hb hp hy hη hη1
  obtain ⟨M, mM, hM, iM⟩ := disag_major hK hb hp hη hτ
  set μ := gaussCoord (Fin K × Fin b) (Fin p) with hμ
  have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  have hM0 : ∀ X, 0 ≤ M X := fun X => by
    refine le_trans ?_ (hM X)
    refine div_nonneg (sum_nonneg fun i _ => avg_nonneg fun s => sq_nonneg _) (by positivity)
  obtain ⟨s1, s2⟩ := integral_sqrt_le μ mM.int hM0
  have hpt : ∀ X, |4 * (K * b : ℝ) * variance (fun ω => errOf (ncmRule X) (fun i => y i ω)) P
        - (1 + 2 / Real.pi)| ≤
      |4 * (K * b : ℝ) * variance (fun ω => errRate (meanRule X) (fun i => y i ω)) P
        - (1 + 2 / Real.pi)| + 2 * (K + 1) * √(M X) := by
    intro X
    have h := variance_sub_le Prod.fst (meanRule X) (meanRule_same X) (ncmRule_blind X) hy
    rw [hcard, Fintype.card_fin] at h
    have h1 : √(disag X / (K * b : ℝ)) ≤ √(M X) := Real.sqrt_le_sqrt (hM X)
    have h2 : 2 * ((K:ℝ) + 1) * √(disag X / (K * b : ℝ)) ≤ 2 * (K + 1) * √(M X) := by gcongr
    have h3 := h.trans h2
    set a := 4 * (K * b : ℝ) * variance (fun ω => errOf (ncmRule X) (fun i => y i ω)) P
    set c := 4 * (K * b : ℝ) * variance (fun ω => errRate (meanRule X) (fun i => y i ω)) P
    have e : a - (1 + 2 / Real.pi) = (c - (1 + 2 / Real.pi)) + (a - c) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add le_rfl h3)
  have hg := i0.add (s1.const_mul (2 * ((K:ℝ) + 1)))
  have hmeas : AEStronglyMeasurable (fun X => |4 * (K * b : ℝ) * variance (fun ω =>
      errOf (ncmRule X) (fun i => y i ω)) P - (1 + 2 / Real.pi)|) μ := by
    have h := measurable_condVar_ncm (p := p) hy
    rw [hcard] at h
    exact ((h.sub_const _).abs).aestronglyMeasurable
  have hint : Integrable (fun X => |4 * (K * b : ℝ) * variance (fun ω =>
      errOf (ncmRule X) (fun i => y i ω)) P - (1 + 2 / Real.pi)|) μ := by
    refine hg.mono' hmeas (ae_of_all _ fun X => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact hpt X
  refine ⟨hint, (integral_mono hint hg hpt).trans ?_⟩
  have e : ∫ X, (|4 * (K * b : ℝ) * variance (fun ω => errRate (meanRule X) (fun i => y i ω)) P
        - (1 + 2 / Real.pi)| + 2 * (K + 1) * √(M X)) ∂μ =
      (∫ X, |4 * (K * b : ℝ) * variance (fun ω => errRate (meanRule X) (fun i => y i ω)) P
        - (1 + 2 / Real.pi)| ∂μ) + 2 * (K + 1) * ∫ X, √(M X) ∂μ := by
    rw [integral_add i0 (s1.const_mul _), integral_const_mul]
  refine (le_of_eq e).trans (add_le_add b0 ?_)
  have h4 : ∫ X, √(M X) ∂μ ≤ √(ncmErr K b p η τ) := s2.trans (Real.sqrt_le_sqrt iM)
  gcongr

end NoSignal
