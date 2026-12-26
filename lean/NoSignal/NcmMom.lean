import NoSignal.NcmAvg

/-! Nearest class mean: expectation over the standard normal features. -/

namespace NoSignal
open MeasureTheory ProbabilityTheory Finset NetPrice PolyPrice PriceOfTable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

lemma int_dot_zero (u : Fin p → ℝ) : ∫ x, dot u x ∂gs (Fin p) = 0 := by
  have h0 : ∀ i, ∫ x : Fin p → ℝ, x i ∂gs (Fin p) = 0 := fun i =>
    (mp_int (measurePreserving_eval (fun _ : Fin p => gaussianReal 0 1) i) mo_gauss.aes).trans
      integral_id_gaussianReal
  unfold dot
  rw [integral_finsetSum _ fun i _ => ((mo_gs i).cmul (u i)).int]
  refine sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, h0, mul_zero]

lemma int_lin_row {i : ι} {T : Finset ι} (hi : i ∉ T) :
    ∫ X, (∑ k ∈ T, dot (X i) (X k)) ^ 2 ∂gaussCoord ι (Fin p) = #T * p := by
  have hF : Mo (gaussCoord ι (Fin p)) (fun X => (∑ k ∈ T, dot (X i) (X k)) ^ 2) :=
    (Mo.sum T fun k => mo_dot_rows i k).pow 2
  rw [integral_split i hF]
  have h1 : ∀ x : Fin p → ℝ, ∫ X, (∑ k ∈ T, dot (Function.update X i x i)
      (Function.update X i x k)) ^ 2 ∂gaussCoord ι (Fin p) = #T * dot x x := by
    intro x
    have e : ∀ X : ι → Fin p → ℝ, (∑ k ∈ T, dot (Function.update X i x i)
        (Function.update X i x k)) ^ 2 = (∑ k ∈ T, (fun z => dot x z) (X k)) ^ 2 := by
      intro X
      congr 1
      refine sum_congr rfl fun k hk => ?_
      have hne : k ≠ i := fun h => hi (h ▸ hk)
      rw [Function.update_self, Function.update_of_ne hne]
    simp_rw [e]
    rw [iid_sum_sq (mo_dot x), integral_dot_sq, int_dot_zero]
    ring
  simp_rw [h1]
  rw [integral_const_mul, (integral_dot_self (Fin p)).2, Fintype.card_fin]

lemma int_rows (j k : ι) :
    ∫ X, dot (X j) (X k) ∂gaussCoord ι (Fin p) = if j = k then (p:ℝ) else 0 := by
  by_cases h : j = k
  · subst h
    rw [ite_eq_left rfl, int_row1 (p := p) mo_len j, (integral_dot_self (Fin p)).2, Fintype.card_fin]
  · rw [ite_eq_right h, integral_split j (mo_dot_rows j k)]
    have e : ∀ x : Fin p → ℝ, ∫ X, dot (Function.update X j x j) (Function.update X j x k)
        ∂gaussCoord ι (Fin p) = 0 := by
      intro x
      simp_rw [Function.update_self, Function.update_of_ne (Ne.symm h)]
      rw [int_row1 (p := p) (mo_dot x) k, int_dot_zero]
    simp_rw [e]; simp

lemma int_vS_sq (S : Finset ι) (y : ι → ℝ) :
    Mo (gaussCoord ι (Fin p)) (fun X => dot (vS S X y) (vS S X y)) ∧
    ∫ X, dot (vS S X y) (vS S X y) ∂gaussCoord ι (Fin p) = (∑ j ∈ S, y j ^ 2) * p := by
  have e : ∀ X : ι → Fin p → ℝ, dot (vS S X y) (vS S X y) =
      ∑ j ∈ S, ∑ k ∈ S, y k * y j * dot (X k) (X j) := by
    intro X
    rw [dot_vS]
    refine sum_congr rfl fun j _ => ?_
    rw [dot_comm, dot_vS, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  have hm : ∀ j k : ι, Mo (gaussCoord ι (Fin p)) (fun X => y k * y j * dot (X k) (X j)) :=
    fun j k => (mo_dot_rows k j).cmul _
  refine ⟨Mo.congr' (Mo.sum S fun j => Mo.sum S fun k => hm j k) fun X => (e X).symm, ?_⟩
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => (Mo.sum S fun k => hm j k).int, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ fun k _ => (hm j k).int]
  have h2 : ∀ k ∈ S, ∫ X, y k * y j * dot (X k) (X j) ∂gaussCoord ι (Fin p) =
      if k = j then y j ^ 2 * p else 0 := by
    intro k _
    rw [integral_const_mul, int_rows]
    by_cases h : k = j
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [sum_congr rfl h2, sum_ite_eq' S j, ite_eq_left hj]

lemma vS_one_dot (S : Finset ι) (X : ι → Fin p → ℝ) (u : Fin p → ℝ) :
    dot (vS S X fun _ => 1) u = ∑ k ∈ S, dot u (X k) := by
  rw [dot_vS]; exact sum_congr rfl fun k _ => by rw [mul_one, dot_comm]

lemma int_own_row {j : ι} {S : Finset ι} (hj : j ∈ S) :
    Mo (gaussCoord ι (Fin p)) (fun X => dot (X j) (vS S X fun _ => 1) ^ 2) ∧
    ∫ X, dot (X j) (vS S X fun _ => 1) ^ 2 ∂gaussCoord ι (Fin p) ≤
      2 * ((p:ℝ) ^ 2 + c4 * p) + 2 * (#S * p) := by
  have e : ∀ X : ι → Fin p → ℝ, dot (X j) (vS S X fun _ => 1) =
      dot (X j) (X j) + ∑ k ∈ S.erase j, dot (X j) (X k) := by
    intro X
    rw [dot_comm, vS_one_dot, add_sum_erase S (fun k => dot (X j) (X k)) hj]
  have m1 : Mo (gaussCoord ι (Fin p)) (fun X => dot (X j) (X j)) := mo_dot_rows j j
  have m2 : Mo (gaussCoord ι (Fin p)) (fun X => ∑ k ∈ S.erase j, dot (X j) (X k)) :=
    Mo.sum _ fun k => mo_dot_rows j k
  have m0 : Mo (gaussCoord ι (Fin p)) (fun X => dot (X j) (vS S X fun _ => 1) ^ 2) :=
    Mo.congr' ((m1.add m2).pow 2) fun X => by rw [e]
  refine ⟨m0, ?_⟩
  have h1 : ∫ X, dot (X j) (X j) ^ 2 ∂gaussCoord ι (Fin p) = (p:ℝ) ^ 2 + c4 * p := by
    rw [int_row1 (p := p) (mo_len.pow 2) j, integral_len4, Fintype.card_fin]
  have h2 : ∫ X, (∑ k ∈ S.erase j, dot (X j) (X k)) ^ 2 ∂gaussCoord ι (Fin p) ≤ #S * p := by
    rw [int_lin_row (notMem_erase j S)]
    have : (#(S.erase j) : ℝ) ≤ #S := by exact_mod_cast card_le_card (erase_subset j S)
    gcongr
  calc _ ≤ ∫ X, (2 * dot (X j) (X j) ^ 2 + 2 * (∑ k ∈ S.erase j, dot (X j) (X k)) ^ 2)
          ∂gaussCoord ι (Fin p) := by
        refine integral_mono m0.int (((m1.pow 2).cmul 2).add ((m2.pow 2).cmul 2)).int fun X => ?_
        show dot (X j) (vS S X fun _ => 1) ^ 2 ≤ _
        rw [e]
        nlinarith [sq_nonneg (dot (X j) (X j) - ∑ k ∈ S.erase j, dot (X j) (X k))]
    _ = 2 * ((p:ℝ) ^ 2 + c4 * p) + 2 * ∫ X, (∑ k ∈ S.erase j, dot (X j) (X k)) ^ 2
          ∂gaussCoord ι (Fin p) := by
        rw [integral_add ((m1.pow 2).cmul 2).int ((m2.pow 2).cmul 2).int, integral_const_mul,
          integral_const_mul, h1]
    _ ≤ _ := by linarith

lemma avg_abs_sum_le (S : Finset ι) :
    avg (fun s : ι → Bool => |∑ j ∈ S, sg (s j)|) ≤ √(#S : ℝ) := by
  have h := abs_avg_mul_le (fun s : ι → Bool => |∑ j ∈ S, sg (s j)|) fun _ => 1
  simp only [mul_one, one_pow, sq_abs, avg_const, Real.sqrt_one, avg_sum_sg_sq] at h
  exact (le_abs_self _).trans h

/-- expectation of the remainder terms -/
lemma int_restN {i : ι} {S : Finset ι} (hi : i ∉ S) (hL : 0 < (#S : ℝ)) {t : ℝ} (ht : 0 < t) :
    Mo (gaussCoord ι (Fin p)) (fun X => restN S t X (X i)) ∧
    ∫ X, restN S t X (X i) ∂gaussCoord ι (Fin p) ≤
      16 / #S + 36 / (#S * t ^ 2) * (#S * p) +
        144 / ((#S : ℝ) ^ 2 * t ^ 2) * (#S * (2 * ((p:ℝ) ^ 2 + c4 * p) + 2 * (#S * p))) +
        24 / ((#S : ℝ) ^ 2 * t) * (√(#S : ℝ) * (2 * (#S * p))) := by
  set μ := gaussCoord ι (Fin p) with hμ
  have m1 : Mo μ (fun X => dot (vS S X fun _ => 1) (X i) ^ 2) :=
    Mo.congr' ((Mo.sum S fun k => mo_dot_rows i k).pow 2) fun X => by rw [vS_one_dot]
  have i1 : ∫ X, dot (vS S X fun _ => 1) (X i) ^ 2 ∂μ = #S * p := by
    simp_rw [vS_one_dot]; exact int_lin_row hi
  have m2 : Mo μ (fun X => ∑ j ∈ S, dot (X j) (vS S X fun _ => 1) ^ 2) := by
    classical
    have e : (fun X : ι → Fin p → ℝ => ∑ j ∈ S, dot (X j) (vS S X fun _ => 1) ^ 2) =
        fun X => ∑ j ∈ S, (∑ k ∈ S, dot (X j) (X k)) ^ 2 := by
      funext X; exact sum_congr rfl fun j _ => by rw [dot_comm, vS_one_dot]
    rw [e]
    exact Mo.sum S fun j => (Mo.sum S fun k => mo_dot_rows j k).pow 2
  have i2 : ∫ X, ∑ j ∈ S, dot (X j) (vS S X fun _ => 1) ^ 2 ∂μ ≤
      #S * (2 * ((p:ℝ) ^ 2 + c4 * p) + 2 * (#S * p)) := by
    rw [integral_finsetSum _ fun j hj => (int_own_row hj).1.int]
    refine (sum_le_sum fun j hj => (int_own_row hj).2).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  set F : (ι → Bool) → (ι → Fin p → ℝ) → ℝ := fun s X => |∑ j ∈ S, sg (s j)| *
      (dot (vS S X fun j => sg (s j)) (vS S X fun j => sg (s j)) +
        dot (vS S X fun _ => 1) (vS S X fun _ => 1)) with hF
  have mF : ∀ s, Mo μ (F s) := fun s =>
    ((int_vS_sq S fun j => sg (s j)).1.add (int_vS_sq S fun _ => 1).1).cmul _
  have iF : ∀ s, ∫ X, F s X ∂μ = |∑ j ∈ S, sg (s j)| * (2 * (#S * p)) := by
    intro s
    rw [hF]
    simp only
    rw [integral_const_mul, integral_add (int_vS_sq S fun j => sg (s j)).1.int
      (int_vS_sq S fun _ => 1).1.int, (int_vS_sq S fun j => sg (s j)).2, (int_vS_sq S fun _ => 1).2]
    have h1 : ∀ j, sg (s j) ^ 2 = 1 := fun j => by cases s j <;> norm_num [sg]
    simp_rw [h1]
    simp only [one_pow, sum_const, nsmul_eq_mul, mul_one]
    ring
  have m3 : Mo μ (fun X => avg fun s => F s X) := by
    refine Mo.congr' ((Mo.sum univ fun s => mF s).cmul (1 / 2 ^ Fintype.card ι)) fun X => ?_
    unfold avg; ring
  have i3 : ∫ X, avg (fun s => F s X) ∂μ ≤ √(#S : ℝ) * (2 * (#S * p)) := by
    have e : ∫ X, avg (fun s => F s X) ∂μ = avg fun s => ∫ X, F s X ∂μ := by
      unfold avg
      rw [integral_div, integral_finsetSum _ fun s _ => (mF s).int]
    rw [e]
    simp_rw [iF]
    rw [avg_mul_const]
    exact mul_le_mul_of_nonneg_right (avg_abs_sum_le S) (by positivity)
  have hmo : Mo μ (fun X => restN S t X (X i)) :=
    (((Mo.const (16 / (#S : ℝ))).add (m1.cmul (36 / (#S * t ^ 2)))).add
      (m2.cmul (144 / ((#S : ℝ) ^ 2 * t ^ 2)))).add (m3.cmul (24 / ((#S : ℝ) ^ 2 * t)))
  refine ⟨hmo, ?_⟩
  have e : ∫ X, restN S t X (X i) ∂μ = 16 / #S + 36 / (#S * t ^ 2) * (#S * p) +
        144 / ((#S : ℝ) ^ 2 * t ^ 2) * (∫ X, ∑ j ∈ S, dot (X j) (vS S X fun _ => 1) ^ 2 ∂μ) +
        24 / ((#S : ℝ) ^ 2 * t) * ∫ X, avg (fun s => F s X) ∂μ := by
    unfold restN
    rw [integral_add (((Mo.const (16 / (#S : ℝ))).add (m1.cmul (36 / (#S * t ^ 2)))).add
      (m2.cmul (144 / ((#S : ℝ) ^ 2 * t ^ 2)))).int (m3.cmul (24 / ((#S : ℝ) ^ 2 * t))).int,
      integral_add ((Mo.const (16 / (#S : ℝ))).add (m1.cmul (36 / (#S * t ^ 2)))).int
      (m2.cmul (144 / ((#S : ℝ) ^ 2 * t ^ 2))).int,
      integral_add (Mo.const (16 / (#S : ℝ))).int (m1.cmul (36 / (#S * t ^ 2))).int,
      integral_const_mul, integral_const_mul, integral_const_mul, i1]
    simp [hF]
  rw [e]
  have c1 : 0 ≤ 144 / ((#S : ℝ) ^ 2 * t ^ 2) := by positivity
  have c2 : 0 ≤ 24 / ((#S : ℝ) ^ 2 * t) := by positivity
  gcongr

end NoSignal
