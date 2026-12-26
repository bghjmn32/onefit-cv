import OneFit.CRisk
/-! # The tables of the centred losses

The centred loss is the loss minus the risk of the same model. The deletion differences of the risk are averages over a new
point of the deletion differences of the loss, so that their tables are bounded as soon as the conditional probability of the
bad event given the points outside the fold is small. This holds outside an event of probability of the order `n⁻⁴`. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 d2 cross unif pick emb DeletionTablesUpTo)

namespace OneFit

universe u

namespace BlkC

/-- The square of a mean is at most the mean of the square. -/
theorem sq_integral_le {Y : Type*} [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] {f : Y → ℝ}
    (hf : CVNet.BM f) : (∫ y, f y ∂P) ^ 2 ≤ ∫ y, f y ^ 2 ∂P := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ y, f y ∂P := ⟨_, rfl⟩
  have h : ∫ y, (2 * m * f y - m ^ 2) ∂P ≤ ∫ y, f y ^ 2 ∂P :=
    integral_mono ((hf.const_mul (2 * m)).sub (CVNet.BM.const _)).integrable (hf.pow 2).integrable fun y => by
      show 2 * m * f y - m ^ 2 ≤ f y ^ 2
      nlinarith [sq_nonneg (f y - m)]
  rw [integral_sub (hf.const_mul (2 * m)).integrable (CVNet.BM.const _).integrable, integral_const_mul, ← hm] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  rw [← hm]; nlinarith

variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P]
  {A₀ c₀ Cω ℓ : ℝ} {m : ℕ}

/-- First-order differences of the centred loss: those of the loss minus their average over a new point. -/
theorem d1_crossJ (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀) (x : CVNet.Pt K b → Z) (q k : Fin K) (B : Finset (Fin b))
    (r j : Fin b) :
    d1 (crossJ A P x q k) B r j = d1 (cross A x q k) B r j - ∫ ζ, d1 (fresh A x q k) B r ζ ∂P := by
  have hb : ∀ B, CVNet.BM fun ζ => fresh A x q k B ζ := fun B =>
    (bm_fresh hM q k B).comp (measurable_const.prodMk measurable_id)
  have e : ∫ ζ, d1 (fresh A x q k) B r ζ ∂P
      = A.risk P x q (B.map (emb k)) - A.risk P x q ((insert r B).map (emb k)) :=
    integral_sub (hb B).integrable (hb (insert r B)).integrable
  rw [e]
  show (cross A x q k B j - A.risk P x q (B.map (emb k)))
      - (cross A x q k (insert r B) j - A.risk P x q ((insert r B).map (emb k)))
    = (cross A x q k B j - cross A x q k (insert r B) j)
      - (A.risk P x q (B.map (emb k)) - A.risk P x q ((insert r B).map (emb k)))
  ring

/-- Second-order differences of the centred loss: those of the loss minus their average over a new point. -/
theorem d2_crossJ (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀) (x : CVNet.Pt K b → Z) (q k : Fin K) (B : Finset (Fin b))
    (j r i : Fin b) :
    d2 (crossJ A P x q k) B j r i = d2 (cross A x q k) B j r i - ∫ ζ, d2 (fresh A x q k) B j r ζ ∂P := by
  have hb : ∀ B, CVNet.BM fun ζ => d1 (fresh A x q k) B j ζ := fun B =>
    (bm_d1_fresh hM q k B j).comp (measurable_const.prodMk measurable_id)
  have e : ∫ ζ, d2 (fresh A x q k) B j r ζ ∂P
      = ∫ ζ, d1 (fresh A x q k) B j ζ ∂P - ∫ ζ, d1 (fresh A x q k) (insert r B) j ζ ∂P :=
    integral_sub (hb B).integrable (hb (insert r B)).integrable
  rw [e]
  show d1 (crossJ A P x q k) B j i - d1 (crossJ A P x q k) (insert r B) j i
    = (d1 (cross A x q k) B j i - d1 (cross A x q k) (insert r B) j i) - _
  rw [d1_crossJ hM, d1_crossJ hM]
  ring

/-- **The centred losses form a tame set function** at every sample of the good event at which the conditional probability of
the bad event given the points outside the fold is small. -/
theorem tame_crossJ (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ m) (hb : 0 < b) {k q : Fin K} (hkq : k ≠ q)
    {x : CVNet.Pt K b → Z} (hx : x ∈ T.good) (hs : 16 * A₀ ^ 2 * (b : ℝ) ^ 3 * CVNet.foldProb P T.goodᶜ q x ≤ 1) :
    Tame (crossJ A P x q k) (2 * A₀) (3 * ℓ) m := by
  have hqk := Ne.symm hkq
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hℓ := T.one_le
  have hℓ2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ
  have hf0 := CVNet.foldProb_nonneg P T.goodᶜ q x
  have Tχ := T.tame hb hx hqk
  have hS0 : ∀ c : Fin b → ℝ, 0 ≤ ∑ r, c r ^ 2 := fun c => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs1 : 4 * A₀ ^ 2 * (b : ℝ) ^ 2 * CVNet.foldProb P T.goodᶜ q x ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hf0) hs
    have h1 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 := pow_le_pow_right₀ hb1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * A₀ ^ 2)
    have h3 : 0 ≤ A₀ ^ 2 * (b : ℝ) ^ 3 := by positivity
    linarith
  have bf1 : ∀ B r, CVNet.BM fun ζ => d1 (fresh A x q k) B r ζ := fun B r =>
    (bm_d1_fresh T.bdd q k B r).comp (measurable_const.prodMk measurable_id)
  have bf2 : ∀ B j r, CVNet.BM fun ζ => d2 (fresh A x q k) B j r ζ := fun B j r =>
    (bm_d2_fresh T.bdd q k B j r).comp (measurable_const.prodMk measurable_id)
  have hfirst : ∀ B : Finset (Fin b), B.card ≤ m → ∀ c : Fin b → ℝ,
      b * (∑ r, c r * ∫ ζ, d1 (fresh A x q k) B r ζ ∂P) ^ 2 ≤ 2 * ℓ ^ 2 * ∑ r, c r ^ 2 := by
    intro B hB c
    have e : ∑ r, c r * ∫ ζ, d1 (fresh A x q k) B r ζ ∂P = ∫ ζ, ∑ r, c r * d1 (fresh A x q k) B r ζ ∂P := by
      rw [integral_finsetSum _ fun r _ => ((bf1 B r).const_mul (c r)).integrable]
      simp only [integral_const_mul]
    have h1 := sq_integral_le P (CVNet.BM.sum univ fun r _ => (bf1 B r).const_mul (c r))
    have h2 := fresh_first T hb hqk hB c x
    rw [e]
    refine (mul_le_mul_of_nonneg_left h1 hb'.le).trans (h2.trans (mul_le_mul_of_nonneg_right ?_ (hS0 c)))
    linarith
  have hsecond : ∀ B : Finset (Fin b), B.card ≤ m → ∀ c : Fin b → ℝ,
      b * ∑ j, (∑ r ∈ univ.filter (fun r => r ≠ j), c r * ∫ ζ, d2 (fresh A x q k) B j r ζ ∂P) ^ 2
        ≤ 2 * ℓ ^ 2 * ∑ r, c r ^ 2 := by
    intro B hB c
    have bs : ∀ j, CVNet.BM fun ζ => ∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 (fresh A x q k) B j r ζ := fun j =>
      CVNet.BM.sum _ fun r _ => (bf2 B j r).const_mul (c r)
    have h1 : ∑ j, (∑ r ∈ univ.filter (fun r => r ≠ j), c r * ∫ ζ, d2 (fresh A x q k) B j r ζ ∂P) ^ 2
        ≤ ∫ ζ, ∑ j, (∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 (fresh A x q k) B j r ζ) ^ 2 ∂P := by
      rw [integral_finsetSum _ fun j _ => ((bs j).pow 2).integrable]
      refine Finset.sum_le_sum fun j _ => ?_
      have e : ∑ r ∈ univ.filter (fun r => r ≠ j), c r * ∫ ζ, d2 (fresh A x q k) B j r ζ ∂P
          = ∫ ζ, ∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 (fresh A x q k) B j r ζ ∂P := by
        rw [integral_finsetSum _ fun r _ => ((bf2 B j r).const_mul (c r)).integrable]
        simp only [integral_const_mul]
      rw [e]
      exact sq_integral_le P (bs j)
    have h2 := fresh_second T hb hqk hB c x
    refine (mul_le_mul_of_nonneg_left h1 hb'.le).trans (h2.trans (mul_le_mul_of_nonneg_right ?_ (hS0 c)))
    linarith
  refine ⟨fun B i => A.abs_J_le P T.bdd x (q, i) (B.map (emb k)), ?_, ?_, ?_⟩
  · intro B hB j i
    have h1 := Tχ.entry B hB j i
    have h2 : (b : ℝ) * (∫ ζ, d1 (fresh A x q k) B j ζ ∂P) ^ 2 ≤ 2 * ℓ ^ 2 := by
      have h := hfirst B hB (fun r => if r = j then 1 else 0)
      simpa using h
    have hr : 0 < √(b : ℝ) := Real.sqrt_pos.mpr hb'
    have h3 : |∫ ζ, d1 (fresh A x q k) B j ζ ∂P| ≤ 2 * ℓ / √(b : ℝ) := by
      rw [le_div_iff₀ hr]
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, sq_abs, Real.sq_sqrt hb'.le]
      nlinarith
    rw [d1_crossJ T.bdd]
    refine (abs_sub _ _).trans ((add_le_add h1 h3).trans (le_of_eq ?_))
    ring
  · intro B hB c
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ r, c r * ∫ ζ, d1 (fresh A x q k) B r ζ ∂P := ⟨_, rfl⟩
    have h1 := Tχ.first B hB c
    have h2 := hfirst B hB c
    rw [← hM] at h2
    have e : ∀ i, ∑ j, c j * d1 (crossJ A P x q k) B j i = ∑ j, c j * d1 (cross A x q k) B j i - M := fun i => by
      rw [hM, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [d1_crossJ T.bdd]; ring
    have h3 : ∀ i ∈ (univ : Finset (Fin b)), (∑ j, c j * d1 (crossJ A P x q k) B j i) ^ 2
        ≤ 2 * (∑ j, c j * d1 (cross A x q k) B j i) ^ 2 + 2 * M ^ 2 := fun i _ => by
      rw [e]; nlinarith [sq_nonneg (∑ j, c j * d1 (cross A x q k) B j i + M)]
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4 : 0 ≤ ℓ ^ 2 * ∑ r, c r ^ 2 := mul_nonneg (by positivity) (hS0 c)
    have e2 : (3 * ℓ) ^ 2 * ∑ r, c r ^ 2 = 9 * (ℓ ^ 2 * ∑ r, c r ^ 2) := by ring
    rw [e2]
    linarith
  · intro B hB c
    obtain ⟨M, hM⟩ : ∃ M : Fin b → ℝ, ∀ j, M j = ∑ r ∈ univ.filter (fun r => r ≠ j), c r * ∫ ζ, d2 (fresh A x q k) B j r ζ ∂P :=
      ⟨_, fun _ => rfl⟩
    have h1 := Tχ.second B hB c
    have h2 := hsecond B hB c
    simp only [← hM] at h2
    have e : ∀ i j, ∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 (crossJ A P x q k) B j r i
        = ∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 (cross A x q k) B j r i - M j := fun i j => by
      rw [hM, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [d2_crossJ T.bdd]; ring
    have h3 : ∀ i ∈ (univ : Finset (Fin b)), ∑ j, (∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 (crossJ A P x q k) B j r i) ^ 2
        ≤ 2 * ∑ j, (∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 (cross A x q k) B j r i) ^ 2 + 2 * ∑ j, M j ^ 2 := fun i _ => by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [e]
      nlinarith [sq_nonneg (∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 (cross A x q k) B j r i + M j)]
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4 : 0 ≤ ℓ ^ 2 * ∑ r, c r ^ 2 := mul_nonneg (by positivity) (hS0 c)
    have e2 : (3 * ℓ) ^ 2 * ∑ r, c r ^ 2 = 9 * (ℓ ^ 2 * ∑ r, c r ^ 2) := by ring
    rw [e2]
    linarith

end BlkC

/-- **The centred losses are tame on an event of probability at least `1 - C n⁻⁴`.** -/
theorem blockTables {K : ℕ} (hK : 2 ≤ K) (A₀ Cω : ℝ) : BlockTables.{u} K A₀ Cω := by
  refine ⟨(16 * A₀ ^ 2 + 2) * |Cω|, by positivity, ?_⟩
  intro Z _ P _ b h A c₀ ℓ hb _ T k q hkq
  have hb0 : 0 < b := by omega
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb0
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = 16 * A₀ ^ 2 * (b : ℝ) ^ 3 + 1 := ⟨_, rfl⟩
  have hV0 : 0 < V := by rw [hV]; positivity
  have hf := CVNet.bm_foldProb P T.measurable_good.compl q
  have hf0 : ∀ x, 0 ≤ CVNet.foldProb P T.goodᶜ q x := CVNet.foldProb_nonneg P T.goodᶜ q
  refine ⟨T.good ∩ {x | V * CVNet.foldProb P T.goodᶜ q x ≤ 1},
    T.measurable_good.inter (measurableSet_le (hf.const_mul V).1 measurable_const), Set.inter_subset_left, ?_, ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (K : ℝ) * b := ⟨_, rfl⟩
    have hbn : (b : ℝ) ≤ n := by rw [hn]; exact le_mul_of_one_le_left (by linarith) hK1
    have hn1 : 1 ≤ n := hb1.trans hbn
    obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (CVNet.sampleLaw K b P).real T.goodᶜ := ⟨_, rfl⟩
    have hp0 : 0 ≤ p := by rw [hp]; exact measureReal_nonneg
    have hp1 : p ≤ |Cω| / n ^ 8 := by
      rw [hp, hn]; exact T.prob.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
    have h1 : (CVNet.sampleLaw K b P).real {x | (1 : ℝ) ≤ V * CVNet.foldProb P T.goodᶜ q x} ≤ V * p := by
      have h := mul_meas_ge_le_integral_of_nonneg (μ := CVNet.sampleLaw K b P)
        (Filter.Eventually.of_forall fun x => mul_nonneg hV0.le (hf0 x)) (hf.const_mul V).integrable 1
      rw [one_mul, integral_const_mul, CVNet.integral_foldProb P T.measurable_good.compl, ← hp] at h
      exact h
    have h2 : (T.good ∩ {x | V * CVNet.foldProb P T.goodᶜ q x ≤ 1})ᶜ
        ⊆ T.goodᶜ ∪ {x | (1 : ℝ) ≤ V * CVNet.foldProb P T.goodᶜ q x} := by
      intro x hx
      by_cases hg : x ∈ T.good
      · right
        have h3 : ¬ V * CVNet.foldProb P T.goodᶜ q x ≤ 1 := fun h => hx ⟨hg, h⟩
        exact (not_le.mp h3).le
      · exact Or.inl hg
    have h3 := (measureReal_mono (μ := CVNet.sampleLaw K b P) h2).trans (measureReal_union_le _ _)
    rw [← hp] at h3
    rw [← hn]
    have hV2 : 1 + V ≤ (16 * A₀ ^ 2 + 2) * n ^ 4 := by
      have h4 : (b : ℝ) ^ 3 ≤ n ^ 4 := (pow_le_pow_left₀ (by linarith) hbn 3).trans (pow_le_pow_right₀ hn1 (by norm_num))
      have h5 : 1 ≤ n ^ 4 := one_le_pow₀ hn1
      have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 16 * A₀ ^ 2)
      rw [hV]
      linarith
    calc _ ≤ p + V * p := h3.trans (by linarith)
      _ = (1 + V) * p := by ring
      _ ≤ ((16 * A₀ ^ 2 + 2) * n ^ 4) * (|Cω| / n ^ 8) := mul_le_mul hV2 hp1 hp0 (by positivity)
      _ = _ := by field_simp
  · rintro x ⟨hx, hx2⟩
    refine BlkC.tame_crossJ T hb0 hkq hx (le_trans (mul_le_mul_of_nonneg_right ?_ (hf0 x)) hx2)
    rw [hV]; linarith

end OneFit
