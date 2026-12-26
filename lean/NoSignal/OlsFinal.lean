import NoSignal.OlsMom
import NoSignal.NcmErr

/-! Least squares without intercept, `p² / n → 0`: the limit `1 + 2/π`. -/

namespace NoSignal
open MeasureTheory ProbabilityTheory Finset Filter Topology NetPrice PolyPrice PriceOfTable

variable {K b p : ℕ}

/-- `θ i v` is a least squares solution (normal equations) for the training points of `i` with
labels `v` -/
def IsOls (X : Fin K × Fin b → Fin p → ℝ)
    (θ : Fin K × Fin b → (Fin K × Fin b → ℝ) → Fin p → ℝ) : Prop :=
  ∀ i v l, ∑ j ∈ off i, (v j - dot (X j) (θ i v)) * X j l = 0

/-- remainder of the comparison, averaged over the labels -/
noncomputable def restO (S : Finset (Fin K × Fin b)) (a c : ℝ) (X : Fin K × Fin b → Fin p → ℝ)
    (x : Fin p → ℝ) : ℝ :=
  16 / (#S : ℝ) ^ 2 * fro S X + 4 / a * dot (exV S X x) (exV S X x) +
    4 / c * avg fun s : Fin K × Fin b → Bool =>
      dot (vS S X fun j => sg (s j)) (vS S X fun j => sg (s j))

lemma restO_nonneg (S : Finset (Fin K × Fin b)) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (X : Fin K × Fin b → Fin p → ℝ) (x : Fin p → ℝ) : 0 ≤ restO S a c X x := by
  have h1 := fro_nonneg S X
  have h2 := dot_self_nonneg' (exV S X x)
  have h3 : 0 ≤ avg fun s : Fin K × Fin b → Bool =>
      dot (vS S X fun j => sg (s j)) (vS S X fun j => sg (s j)) :=
    avg_nonneg fun s => dot_self_nonneg' _
  unfold restO; positivity

lemma avg_ols_row {X : Fin K × Fin b → Fin p → ℝ}
    {θ : Fin K × Fin b → (Fin K × Fin b → ℝ) → Fin p → ℝ} (hθ : IsOls X θ) (i : Fin K × Fin b)
    (hL : 0 < (#(off i) : ℝ)) {t a c : ℝ} (ht : 0 < t) (ha : 0 < a) (hc : 0 < c)
    (hac : a * c = (#(off i) : ℝ) ^ 2 * t ^ 2 / 4) :
    avg (fun s : Fin K × Fin b → Bool => (sgn (dot (X i) (θ i fun j => sg (s j))) -
      sgn (∑ j, meanRule X i j * sg (s j))) ^ 2) ≤
      4 * avg (fun s : Fin K × Fin b → Bool =>
        if |∑ j, meanRule X i j * sg (s j)| ≤ t then (1:ℝ) else 0) +
        restO (off i) a c X (X i) := by
  have e : ∀ s : Fin K × Fin b → Bool,
      4 * (if |dot (vS (off i) X fun j => sg (s j)) (X i)| ≤ t then (1:ℝ) else 0) +
        16 * fro (off i) X / (#(off i) : ℝ) ^ 2 +
        4 * dot (exV (off i) X (X i)) (exV (off i) X (X i)) / a +
        4 * dot (vS (off i) X fun j => sg (s j)) (vS (off i) X fun j => sg (s j)) / c =
      4 * (if |dot (vS (off i) X fun j => sg (s j)) (X i)| ≤ t then (1:ℝ) else 0) +
        ((16 / (#(off i) : ℝ) ^ 2 * fro (off i) X +
          4 / a * dot (exV (off i) X (X i)) (exV (off i) X (X i))) +
        4 / c * dot (vS (off i) X fun j => sg (s j)) (vS (off i) X fun j => sg (s j))) := by
    intro s; ring
  have h := avg_mono fun s : Fin K × Fin b → Bool =>
    ols_row_bound (hθ i fun j => sg (s j)) (X i) hL ht ha hc hac
  simp_rw [e] at h
  rw [avg_add, avg_add, avg_const, avg_const_mul, avg_const_mul] at h
  simp_rw [meanRule_score]
  unfold restO
  exact h

lemma disag_gen_le (hK : 2 ≤ K) (hb : 1 ≤ b) (hp : 1 ≤ p) (X : Fin K × Fin b → Fin p → ℝ)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) {f : Fin K × Fin b → (Fin K × Fin b → ℝ) → ℝ}
    {r : Fin K × Fin b → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hf : ∀ i, avg (fun s : Fin K × Fin b → Bool => (sgn (f i fun j => sg (s j)) -
      sgn (∑ j, meanRule X i j * sg (s j))) ^ 2) ≤
      4 * avg (fun s : Fin K × Fin b → Bool =>
        if |∑ j, meanRule X i j * sg (s j)| ≤ τ * √(trn K b * p / 2) then (1:ℝ) else 0) + r i) :
    ∑ i, avg (fun s : Fin K × Fin b → Bool => (sgn (f i fun j => sg (s j)) -
      sgn (∑ j, meanRule X i j * sg (s j))) ^ 2) ≤
      4 * (4 * ∑ i, devV (meanRule X) (trn K b * p) i +
        4 / η ^ 4 * ∑ i, devD (meanRule X) (trn K b * p) i) +
      (K * b : ℝ) * (8 * (τ * √(2 * Real.pi) / 2 + 3 * η ^ 2 / τ ^ 4)) + ∑ i, r i := by
  have hL := trn_pos hK hb
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hs : 0 < trn K b * p := by positivity
  obtain ⟨G, hG, hGc⟩ := card_bad_le' (h := meanRule X) hs hη
  set c := 8 * (τ * √(2 * Real.pi) / 2 + 3 * η ^ 2 / τ ^ 4) with hc
  have hc0 : 0 ≤ c := by positivity
  have hrow : ∀ i, avg (fun s : Fin K × Fin b → Bool => (sgn (f i fun j => sg (s j)) -
      sgn (∑ j, meanRule X i j * sg (s j))) ^ 2) ≤ (c + if i ∈ univ \ G then 4 else 0) + r i := by
    intro i
    by_cases hi : i ∈ G
    · rw [ite_eq_right (by simp [hi]), add_zero]
      have h2 := avg_small_ball (h := meanRule X) (i := i) hs hτ (hG i hi).1 (hG i hi).2
      linarith [hf i]
    · rw [ite_eq_left (by simp [hi])]
      have h1 : avg (fun s : Fin K × Fin b → Bool => (sgn (f i fun j => sg (s j)) -
          sgn (∑ j, meanRule X i j * sg (s j))) ^ 2) ≤ 4 :=
        (avg_mono fun s => sgn_diff_sq_le _ _).trans (le_of_eq (avg_const 4))
      linarith [hr i]
  refine (sum_le_sum fun i _ => hrow i).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter,
    sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin K × Fin b) : ℝ) = K * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  have hf' : (univ.filter fun i => i ∈ univ \ G) = univ \ G := by ext i; simp
  rw [hcard, hf']
  linarith

/-- explicit bound on the average squared difference of the two signs -/
noncomputable def olsErr (K b p : ℕ) (η τ : ℝ) : ℝ :=
  16 * smq K b p + 16 * cst / (trn K b * η ^ 4) +
    8 * (τ * √(2 * Real.pi) / 2 + 3 * η ^ 2 / τ ^ 4) +
    (16 * m4 * ((p:ℝ) ^ 2 / trn K b) + 4 * (m4 + 1) / τ * √(8 * ((p:ℝ) ^ 2 / trn K b)))

lemma ols_major (hK : 2 ≤ K) (hb : 1 ≤ b) (hp : 1 ≤ p) {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) :
    ∃ M : (Fin K × Fin b → Fin p → ℝ) → ℝ, Mo (gaussCoord (Fin K × Fin b) (Fin p)) M ∧
      (∀ X, 0 ≤ M X) ∧ ∫ X, M X ∂gaussCoord (Fin K × Fin b) (Fin p) ≤ olsErr K b p η τ ∧
      ∀ X θ, IsOls X θ → (∑ i, avg (fun s : Fin K × Fin b → Bool =>
        (sgn (dot (X i) (θ i fun j => sg (s j))) - sgn (∑ j, meanRule X i j * sg (s j))) ^ 2)) /
          (K * b : ℝ) ≤ M X := by
  have hL := trn_pos hK hb
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  have hm4 : 0 ≤ m4 := by linarith [one_le_m4]
  have hcard : (Fintype.card (Fin K × Fin b) : ℝ) = K * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  set n : ℝ := K * b with hn
  have hn0 : 0 < n := by positivity
  set L := trn K b with hLd
  set s := L * p with hs
  set t := τ * √(L * p / 2) with ht'
  have ht : 0 < t := mul_pos hτ (Real.sqrt_pos.2 (by positivity))
  set lam := τ * √(L / 8) / p with hlam
  have hsq8 : 0 < √(L / 8) := Real.sqrt_pos.2 (by positivity)
  have hl0 : 0 < lam := by positivity
  set a := lam * L * (p:ℝ) ^ 2 with ha'
  set c1 := lam * L * p with hc1
  have ha : 0 < a := by positivity
  have hc : 0 < c1 := by positivity
  have hac : a * c1 = L ^ 2 * t ^ 2 / 4 := by
    rw [ha', hc1, ht', mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : lam ^ 2 = τ ^ 2 * (L / 8) / (p:ℝ) ^ 2 := by
      rw [hlam, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc lam * L * (p:ℝ) ^ 2 * (lam * L * p) = lam ^ 2 * (L ^ 2 * (p:ℝ) ^ 3) := by ring
      _ = _ := by rw [h1]; field_simp; ring
  set c := 8 * (τ * √(2 * Real.pi) / 2 + 3 * η ^ 2 / τ ^ 4) with hcd
  have hc0 : 0 ≤ c := by positivity
  set μ := gaussCoord (Fin K × Fin b) (Fin p) with hμ
  have mV : Mo μ (fun X => ∑ i, devV (meanRule X) s i) := Mo.sum univ fun i => mo_devV s i
  have mD : Mo μ (fun X => ∑ i, devD (meanRule X) s i) := Mo.sum univ fun i => mo_devD s i
  -- the remainder terms
  have hrr : ∀ i : Fin K × Fin b, Mo μ (fun X => restO (off i) a c1 X (X i)) ∧
      ∫ X, restO (off i) a c1 X (X i) ∂μ ≤
        16 * m4 * ((p:ℝ) ^ 2 / L) + 4 * (m4 + 1) / τ * √(8 * ((p:ℝ) ^ 2 / L)) := by
    intro i
    have f1 := int_fro (p := p) (off i)
    have f2 := int_exV (p := p) (not_mem_off i)
    have f3 := int_avg_vS (p := p) (off i)
    rw [card_off'] at f1 f3
    have m12 : Mo μ (fun X => 16 / L ^ 2 * fro (off i) X +
        4 / a * dot (exV (off i) X (X i)) (exV (off i) X (X i))) :=
      (f1.1.cmul (16 / L ^ 2)).add (f2.1.cmul (4 / a))
    have eq1 : ∀ X : Fin K × Fin b → Fin p → ℝ, restO (off i) a c1 X (X i) =
        16 / L ^ 2 * fro (off i) X + 4 / a * dot (exV (off i) X (X i)) (exV (off i) X (X i)) +
        4 / c1 * avg fun s : Fin K × Fin b → Bool =>
          dot (vS (off i) X fun j => sg (s j)) (vS (off i) X fun j => sg (s j)) := by
      intro X; unfold restO; rw [card_off']
    refine ⟨Mo.congr' (m12.add (f3.1.cmul (4 / c1))) fun X => (eq1 X).symm, ?_⟩
    simp_rw [eq1]
    rw [integral_add m12.int (f3.1.cmul (4 / c1)).int,
      integral_add (f1.1.cmul (16 / L ^ 2)).int (f2.1.cmul (4 / a)).int, integral_const_mul,
      integral_const_mul, integral_const_mul, f2.2, f3.2]
    have g1 := mul_le_mul_of_nonneg_left f1.2 (show 0 ≤ 16 / L ^ 2 by positivity)
    have g2 := mul_le_mul_of_nonneg_left f1.2 (show 0 ≤ 4 / a by positivity)
    have k1 : 16 / L ^ 2 * ((p:ℝ) ^ 2 * (L * m4)) = 16 * m4 * ((p:ℝ) ^ 2 / L) := by field_simp
    have k2 : 4 / a * ((p:ℝ) ^ 2 * (L * m4)) = 4 * m4 * (1 / lam) := by rw [ha']; field_simp
    have k3 : 4 / c1 * (L * p) = 4 * (1 / lam) := by rw [hc1]; field_simp
    have k4 : 1 / lam = 1 / τ * √(8 * ((p:ℝ) ^ 2 / L)) := by
      have h1 : √(8 * ((p:ℝ) ^ 2 / L)) = p / √(L / 8) := by
        have h2 : (p / √(L / 8)) ^ 2 = 8 * ((p:ℝ) ^ 2 / L) := by
          rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
        rw [← h2, Real.sqrt_sq (by positivity)]
      rw [h1, hlam]; field_simp
    have k5 : 4 * (m4 + 1) / τ * √(8 * ((p:ℝ) ^ 2 / L)) = 4 * m4 * (1 / lam) + 4 * (1 / lam) := by
      rw [k4]; ring
    rw [k5]
    linarith
  have mR : Mo μ (fun X => ∑ i, restO (off i) a c1 X (X i)) := Mo.sum univ fun i => (hrr i).1
  have eV : ∫ X, ∑ i, devV (meanRule X) s i ∂μ ≤ n * smq K b p := by
    rw [integral_finsetSum _ fun i _ => (mo_devV s i).int]
    refine (sum_le_sum fun i _ => integral_devV_le hK hb hp i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, hcard]
  have eD : ∫ X, ∑ i, devD (meanRule X) s i ∂μ ≤ n * (cst / L) := by
    rw [integral_finsetSum _ fun i _ => (mo_devD s i).int]
    refine (sum_le_sum fun i _ => integral_devD_le hK hb hp i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, hcard]
  set E := 16 * m4 * ((p:ℝ) ^ 2 / L) + 4 * (m4 + 1) / τ * √(8 * ((p:ℝ) ^ 2 / L)) with hE
  have eR : ∫ X, ∑ i, restO (off i) a c1 X (X i) ∂μ ≤ n * E := by
    rw [integral_finsetSum _ fun i _ => (hrr i).1.int]
    refine (sum_le_sum fun i _ => (hrr i).2).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, hcard]
  have m1 : Mo μ (fun X => 16 / n * (∑ i, devV (meanRule X) s i) +
      16 / (η ^ 4 * n) * ∑ i, devD (meanRule X) s i) :=
    (mV.cmul (16 / n)).add (mD.cmul (16 / (η ^ 4 * n)))
  have m2 : Mo μ (fun X => 16 / n * (∑ i, devV (meanRule X) s i) +
      16 / (η ^ 4 * n) * (∑ i, devD (meanRule X) s i) + c) := m1.add (Mo.const c)
  have m3 : Mo μ (fun X => 16 / n * (∑ i, devV (meanRule X) s i) +
      16 / (η ^ 4 * n) * (∑ i, devD (meanRule X) s i) + c +
      1 / n * ∑ i, restO (off i) a c1 X (X i)) := m2.add (mR.cmul (1 / n))
  refine ⟨_, m3, fun X => ?_, ?_, fun X θ hθ => ?_⟩
  · have h1 : 0 ≤ ∑ i, devV (meanRule X) s i := sum_nonneg fun i _ => devV_nonneg _ _ _
    have h2 : 0 ≤ ∑ i, devD (meanRule X) s i := sum_nonneg fun i _ => devD_nonneg _ _ _
    have h3 : 0 ≤ ∑ i, restO (off i) a c1 X (X i) := sum_nonneg fun i _ => restO_nonneg _ ha hc _ _
    positivity
  · rw [integral_add m2.int (mR.cmul (1 / n)).int, integral_add m1.int (Mo.const c).int,
      integral_add (mV.cmul (16 / n)).int (mD.cmul (16 / (η ^ 4 * n))).int]
    have hcc : ∫ _X : Fin K × Fin b → Fin p → ℝ, c ∂μ = c := by simp
    rw [hcc, integral_const_mul, integral_const_mul, integral_const_mul]
    have b1 : 16 / n * ∫ X, ∑ i, devV (meanRule X) s i ∂μ ≤ 16 * smq K b p := by
      have h1 := mul_le_mul_of_nonneg_left eV (show 0 ≤ 16 / n by positivity)
      have h2 : 16 / n * (n * smq K b p) = 16 * smq K b p := by field_simp
      linarith
    have b2 : 16 / (η ^ 4 * n) * ∫ X, ∑ i, devD (meanRule X) s i ∂μ ≤ 16 * cst / (L * η ^ 4) := by
      have h1 := mul_le_mul_of_nonneg_left eD (show 0 ≤ 16 / (η ^ 4 * n) by positivity)
      have h2 : 16 / (η ^ 4 * n) * (n * (cst / L)) = 16 * cst / (L * η ^ 4) := by field_simp
      linarith
    have b3 : 1 / n * ∫ X, ∑ i, restO (off i) a c1 X (X i) ∂μ ≤ E := by
      have h1 := mul_le_mul_of_nonneg_left eR (show 0 ≤ 1 / n by positivity)
      have h2 : 1 / n * (n * E) = E := by field_simp
      linarith
    unfold olsErr
    rw [← hLd, ← hE, ← hcd]
    linarith
  · have h := disag_gen_le hK hb hp X hη hτ (f := fun i v => dot (X i) (θ i v))
      (r := fun i => restO (off i) a c1 X (X i)) (fun i => restO_nonneg _ ha hc _ _)
      (fun i => avg_ols_row hθ i (by rw [card_off']; exact hL) ht ha hc (by rw [card_off']; exact hac))
    rw [← hcd, ← hLd, ← hs, ← hn] at h
    rw [div_le_iff₀ hn0]
    refine h.trans (le_of_eq ?_)
    field_simp
    ring

end NoSignal
