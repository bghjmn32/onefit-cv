import CVNet.AnyLearner.Comparison
/-! # The Stein factor concentrates

`Λ = n⁻¹ ∑ J_i (J_i + ∑_j Δ_{ji})` satisfies `E(Λ - s²)² ≤ C ℓ⁴ / n`. This is derived from the interface.
The cross term is split over the folds; inside a fold only pairs of points of the same fold
interact, and for them the change under a deletion is a combination of first-order differences with
coefficients independent of the held-out point. The second-order table is not needed here. -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

/-- Second moment of a sum of terms that are centred given all other observations, for a family of
terms attached to distinct coordinates `e j`. -/
theorem second_moment_orthogonal {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {Z : Type*} [MeasurableSpace Z] (μ : Measure (ι → Z)) [IsFiniteMeasure μ] (e : κ → ι)
    (m : κ → (ι → Z) → ℝ) (m' : κ → κ → (ι → Z) → ℝ)
    (hm : ∀ j, BM (m j)) (hm' : ∀ j j', BM (m' j j'))
    (h1 : ∀ j j', j ≠ j' → ∀ x z, m' j j' (Function.update x (e j') z) = m' j j' x)
    (h2 : ∀ j (g : (ι → Z) → ℝ), BM g → (∀ x z, g (Function.update x (e j) z) = g x) →
      ∫ x, m j x * g x ∂μ = 0)
    (h3 : ∀ j j', j ≠ j' → ∀ g : (ι → Z) → ℝ, BM g → (∀ x z, g (Function.update x (e j) z) = g x) →
      ∫ x, m' j j' x * g x ∂μ = 0) :
    ∫ x, (∑ j, m j x) ^ 2 ∂μ ≤ ∑ j, ∫ x, m j x ^ 2 ∂μ
      + ∑ j, ∑ j' ∈ univ.erase j, ∫ x, (m j x - m' j j' x) ^ 2 ∂μ := by
  have hpair : ∀ j j', j ≠ j' → ∫ x, m j x * m j' x ∂μ
      ≤ (1 / 2) * ∫ x, (m j x - m' j j' x) ^ 2 ∂μ + (1 / 2) * ∫ x, (m j' x - m' j' j x) ^ 2 ∂μ := by
    intro j j' hjj
    have b1 := hm j
    have b2 := hm j'
    have b3 := hm' j j'
    have b4 := hm' j' j
    have a1 : ∫ x, m' j j' x * m j' x ∂μ = 0 := by
      rw [← h2 j' (m' j j') b3 (h1 j j' hjj)]
      exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    have a2 : ∫ x, m j x * m' j' j x ∂μ = 0 := h2 j (m' j' j) b4 (h1 j' j hjj.symm)
    have a3 : ∫ x, m' j j' x * m' j' j x ∂μ = 0 := h3 j j' hjj (m' j' j) b4 (h1 j' j hjj.symm)
    have a4 : ∫ x, m j x * m j' x ∂μ = ∫ x, (m j x - m' j j' x) * (m j' x - m' j' j x) ∂μ := by
      have e : ∀ x, (m j x - m' j j' x) * (m j' x - m' j' j x)
          = m j x * m j' x - m j x * m' j' j x - m' j j' x * m j' x + m' j j' x * m' j' j x := by
        intro x; ring
      simp_rw [e]
      rw [integral_add (((b1.mul b2).sub (b1.mul b4)).sub (b3.mul b2)).integrable (b3.mul b4).integrable,
        integral_sub ((b1.mul b2).sub (b1.mul b4)).integrable (b3.mul b2).integrable,
        integral_sub (b1.mul b2).integrable (b1.mul b4).integrable, a1, a2, a3]
      ring
    have c1 := (b1.sub b3).pow 2
    have c2 := (b2.sub b4).pow 2
    rw [a4, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (c1.const_mul _).integrable (c2.const_mul _).integrable]
    refine integral_mono ((b1.sub b3).mul (b2.sub b4)).integrable
      ((c1.const_mul _).add (c2.const_mul _)).integrable fun x => ?_
    show (m j x - m' j j' x) * (m j' x - m' j' j x) ≤ 1 / 2 * (m j x - m' j j' x) ^ 2
      + 1 / 2 * (m j' x - m' j' j x) ^ 2
    nlinarith [sq_nonneg ((m j x - m' j j' x) - (m j' x - m' j' j x))]
  have e1 : ∀ x, (∑ j, m j x) ^ 2 = ∑ j, (m j x ^ 2 + ∑ j' ∈ univ.erase j, m j x * m j' x) := by
    intro x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ j), mul_add, Finset.mul_sum, sq]
  have hswap : ∑ j, ∑ j' ∈ univ.erase j, ∫ x, (m j' x - m' j' j x) ^ 2 ∂μ
      = ∑ j, ∑ j' ∈ univ.erase j, ∫ x, (m j x - m' j j' x) ^ 2 ∂μ := by
    refine Finset.sum_comm' fun a c => ?_
    simp [eq_comm]
  have b0 : ∀ j, BM fun x => ∑ j' ∈ univ.erase j, m j x * m j' x := fun j =>
    BM.sum _ fun i _ => (hm j).mul (hm i)
  calc ∫ x, (∑ j, m j x) ^ 2 ∂μ
      = ∑ j, (∫ x, m j x ^ 2 ∂μ + ∑ j' ∈ univ.erase j, ∫ x, m j x * m j' x ∂μ) := by
        simp_rw [e1]
        rw [integral_finsetSum _ fun j _ => (((hm j).pow 2).add (b0 j)).integrable]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_add ((hm j).pow 2).integrable (b0 j).integrable,
          integral_finsetSum _ fun i _ => ((hm j).mul (hm i)).integrable]
    _ ≤ ∑ j, (∫ x, m j x ^ 2 ∂μ + ∑ j' ∈ univ.erase j,
          ((1 / 2) * ∫ x, (m j x - m' j j' x) ^ 2 ∂μ + (1 / 2) * ∫ x, (m j' x - m' j' j x) ^ 2 ∂μ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine add_le_add le_rfl (Finset.sum_le_sum fun j' hj' => ?_)
        exact hpair j j' (Finset.ne_of_mem_erase hj').symm
    _ = _ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hswap]; ring

namespace CVArray.DeletionTables
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVArray Z K b} {P : Measure Z}
  [IsProbabilityMeasure P] {A₀ c₀ Cω ℓ : ℝ} (T : A.DeletionTables P A₀ c₀ Cω ℓ)
include T

theorem Cω_nonneg (hK : 2 ≤ K) (hb : 2 ≤ b) : 0 ≤ Cω := by
  have hn := T.size_pos hK hb
  have h : 0 ≤ Cω / ((K : ℝ) * b) ^ 8 := measureReal_nonneg.trans T.prob
  by_contra hc
  push Not at hc
  exact absurd h (not_le.mpr (div_neg_of_neg_of_pos hc (by positivity)))

/-- **Readout with coefficients that do not depend on the held-out point.** No such bound is assumed;
it follows from the operator norm of the first-order table. -/
theorem integral_comb_sq_le (hK : 2 ≤ K) (hb : 2 ≤ b) (j : Pt K b) (c : Pt K b → (Pt K b → Z) → ℝ)
    (hc : ∀ i, BM (c i))
    (hup : ∀ i : Pt K b, i.1 ≠ j.1 → ∀ x z, c i (Function.update x j z) = c i x) :
    b * ∫ x, (∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), c i x * A.dJ P x j i ∅) ^ 2 ∂sampleLaw K b P
      ≤ ∫ x, (ℓ ^ 2 + 4 * A₀ ^ 2 * ((K : ℝ) * b) ^ 2 * slack P T.good x)
          * ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), c i x ^ 2 ∂sampleLaw K b P := by
  have bF : BM fun x => (∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), c i x * A.dJ P x j i ∅) ^ 2 :=
    (BM.sum _ fun i _ => (hc i).mul (A.bm_dJ P T.bdd j i ∅)).pow 2
  have bs := bm_slack P T.measurable_good
  have bR : BM fun x => (ℓ ^ 2 + 4 * A₀ ^ 2 * ((K : ℝ) * b) ^ 2 * slack P T.good x)
      * ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), c i x ^ 2 :=
    ((BM.const _).add (bs.const_mul _)).mul (BM.sum _ fun i _ => (hc i).pow 2)
  unfold sampleLaw
  rw [integral_resample P j bF, ← integral_const_mul]
  refine integral_mono ((BM.integral_right (F := fun q : (Pt K b → Z) × Z =>
      (∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), c i (Function.update q.1 j q.2)
        * A.dJ P (Function.update q.1 j q.2) j i ∅) ^ 2) (bF.comp measurable_update') P).const_mul _).integrable
    bR.integrable fun x => ?_
  have bg : ∀ i, BM (A.dphi x j.1 i ∅) := fun i =>
    (T.bm_dphi j.1 i ∅).comp (measurable_const.prodMk measurable_id)
  have bG : BM fun ζ => ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), c i x * A.dphi x j.1 i ∅ ζ :=
    BM.sum _ fun i _ => (bg i).const_mul _
  have hup2 : ∀ (i : Pt K b) (z : Z), A.dphi (Function.update x j z) j.1 i ∅ = A.dphi x j.1 i ∅ := by
    intro i z; funext ζ
    simp only [CVArray.dphi, A.phi_update x j.1 _ j z (Or.inl rfl)]
  have h1 : ∀ z, (∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), c i (Function.update x j z)
        * A.dJ P (Function.update x j z) j i ∅) ^ 2
      = (∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), c i x * A.dphi x j.1 i ∅ z
        - ∫ ζ, ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), c i x * A.dphi x j.1 i ∅ ζ ∂P) ^ 2 := by
    intro z
    congr 1
    rw [integral_finsetSum _ fun i _ => ((bg i).const_mul _).integrable, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi
    rw [hup i hi, T.dJ_eq, hup2, Function.update_self, integral_const_mul]
    ring
  simp only [h1]
  refine (mul_le_mul_of_nonneg_left (integral_sq_sub_mean_le P bG 0) (Nat.cast_nonneg _)).trans ?_
  simp only [sub_zero]
  exact T.comb_new_point hK hb x j.1 fun i => c i x

/-- The diagonal terms. -/
theorem integral_mm_sq_le (hK : 2 ≤ K) (hb : 2 ≤ b) (j : Pt K b) :
    ∫ x, NormalApprox.mm A P j x ^ 2 ∂sampleLaw K b P
      ≤ 4 * A₀ ^ 2 * K * (1 + 4 * A₀ ^ 2 * ((1 + K) * Cω)) * ℓ ^ 2 := by
  have hC := T.Cω_nonneg hK hb
  have hn := four_le_size hK hb
  have hs2 := T.pow_mul_slack_le hK hb hC (j := 2) (by norm_num)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h := T.integral_comb_sq_le hK hb j (fun i x => A.J P x i {j}) (fun i => A.bm_J P T.bdd i {j})
    fun i hi x z => A.J_update P x i {j} j z (fun e => hi (e ▸ rfl)) (Or.inr (mem_singleton_self j))
  have e : ∀ x, NormalApprox.mm A P j x
      = ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), A.J P x i {j} * A.dJ P x j i ∅ := fun x =>
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [e]
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  set μ := sampleLaw K b P with hμ
  have bs := bm_slack P T.measurable_good
  have hpt : ∀ x, (ℓ ^ 2 + 4 * A₀ ^ 2 * n ^ 2 * slack P T.good x)
      * ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), A.J P x i {j} ^ 2
      ≤ (n * (4 * A₀ ^ 2)) * (ℓ ^ 2 + 4 * A₀ ^ 2 * n ^ 2 * slack P T.good x) := by
    intro x
    have h0 := slack_nonneg P (E := T.good) x
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (Finset.sum_le_sum fun i _ => ?_).trans (NormalApprox.sum_filter_const_le _ (by positivity))
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (A.abs_J_le P T.bdd x i {j}) 2
    rw [sq_abs] at h1
    linarith [h1, (by ring : (2 * A₀) ^ 2 = 4 * A₀ ^ 2)]
  have h2 := integral_mono (μ := μ) (((BM.const (ℓ ^ 2)).add (bs.const_mul (4 * A₀ ^ 2 * n ^ 2))).mul
    (BM.sum _ fun i _ => (A.bm_J P T.bdd i {j}).pow 2)).integrable
    (((BM.const (ℓ ^ 2)).add (bs.const_mul (4 * A₀ ^ 2 * n ^ 2))).const_mul (n * (4 * A₀ ^ 2))).integrable hpt
  rw [integral_const_mul, integral_add (BM.const _).integrable (bs.const_mul _).integrable,
    integral_const_mul] at h2
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h2
  have h3 : 4 * A₀ ^ 2 * n ^ 2 * ∫ x, slack P T.good x ∂μ ≤ 4 * A₀ ^ 2 * ((1 + K) * Cω * ℓ ^ 2) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hs2.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) (by linarith)) (by positivity)
  have h4 := h.trans h2
  have h5 : n * (4 * A₀ ^ 2) * (ℓ ^ 2 + 4 * A₀ ^ 2 * n ^ 2 * ∫ x, slack P T.good x ∂μ)
      ≤ b * (4 * A₀ ^ 2 * K * (1 + 4 * A₀ ^ 2 * ((1 + K) * Cω)) * ℓ ^ 2) := by
    calc _ ≤ n * (4 * A₀ ^ 2) * (ℓ ^ 2 + 4 * A₀ ^ 2 * ((1 + K) * Cω * ℓ ^ 2)) := by gcongr
      _ = _ := by rw [hnd]; ring
  exact le_of_mul_le_mul_left (h4.trans h5) hb0

/-- The terms that measure the interaction of two held-out points of the same fold. -/
theorem integral_mm_sub_sq_le (hK : 2 ≤ K) (hb : 2 ≤ b) {j j' : Pt K b} (_hne : j ≠ j') (hjj : j'.1 = j.1) :
    ∫ x, (NormalApprox.mm A P j x - NormalApprox.mm' A P j j' x) ^ 2 ∂sampleLaw K b P
      ≤ K * (4 + (1 + K) * Cω * (32 * A₀ ^ 2 + 64 * A₀ ^ 4 * (1 + K))) * ℓ ^ 4 / ((K : ℝ) * b) := by
  have hC := T.Cω_nonneg hK hb
  have hn := four_le_size hK hb
  have hs1 := T.pow_mul_slack_le hK hb hC (j := 1) (by norm_num)
  have hs2 := T.pow_mul_slack_le hK hb hC (j := 2) (by norm_num)
  have hs3 := T.pow_mul_slack_le hK hb hC (j := 3) (by norm_num)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h := T.integral_comb_sq_le hK hb j (fun i x => A.dJ P x i j' {j}) (fun i => A.bm_dJ P T.bdd i j' {j})
    fun i hi x z => NormalApprox.dJ_update A P x i j' {j} j z (fun e => hi (e ▸ rfl))
      (Or.inr (mem_singleton_self j))
  have hfil : univ.filter (fun i : Pt K b => i.1 ≠ j.1 ∧ i ≠ j')
      = univ.filter (fun i : Pt K b => i.1 ≠ j.1) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hi => hi.1, fun hi => ⟨hi, fun h2 => hi (h2 ▸ hjj)⟩⟩
  have e : ∀ x, NormalApprox.mm A P j x - NormalApprox.mm' A P j j' x
      = ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), A.dJ P x i j' {j} * A.dJ P x j i ∅ := by
    intro x
    rw [NormalApprox.diff_same A P j j' hjj, hfil]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : A.J P x j {j'} = A.J P x j ∅ := A.J_insert_same P x j ∅ j' hjj
    have h3 : A.J P x j (insert i {j'}) = A.J P x j {i} := by
      rw [Finset.pair_comm]; exact A.J_insert_same P x j {i} j' hjj
    have h4 : A.dJ P x j i {j'} = A.dJ P x j i ∅ := by
      rw [CVArray.dJ, CVArray.dJ, h2, h3]; simp
    have h5 : A.dJ P x i j' {j} = A.J P x i {j} - A.J P x i {j, j'} := by
      rw [CVArray.dJ, Finset.pair_comm j j']
    rw [h4, h5]
  simp only [e]
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  set μ := sampleLaw K b P with hμ
  have bs := bm_slack P T.measurable_good
  set σ := ∫ x, slack P T.good x ∂μ with hσ
  have hpt : ∀ x, (ℓ ^ 2 + 4 * A₀ ^ 2 * n ^ 2 * slack P T.good x)
      * ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), A.dJ P x i j' {j} ^ 2
      ≤ 4 * ℓ ^ 4 + (16 * A₀ ^ 2 * ℓ ^ 2 * n + 16 * A₀ ^ 2 * ℓ ^ 2 * n ^ 2
        + 64 * A₀ ^ 4 * (1 + K) * n ^ 3) * slack P T.good x := by
    intro x
    have h0 := slack_nonneg P (E := T.good) x
    have h1 := slack_le P T.measurable_good x
    set θ := slack P T.good x
    have h2 : ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), A.dJ P x i j' {j} ^ 2
        ≤ n * (4 * ℓ ^ 2 / n + 16 * A₀ ^ 2 * θ) := by
      refine (Finset.sum_le_sum fun i hi => ?_).trans (NormalApprox.sum_filter_const_le _ (by positivity))
      simp only [mem_filter, mem_univ, true_and] at hi
      exact T.dJ_sq_pointwise hK hb x i j' {j} (fun h => hi (h.trans hjj)) (by simp)
    have h3 : n * (4 * ℓ ^ 2 / n + 16 * A₀ ^ 2 * θ) = 4 * ℓ ^ 2 + 16 * A₀ ^ 2 * n * θ := by field_simp
    rw [h3] at h2
    have h4 : θ * θ ≤ (1 + K) * θ := mul_le_mul_of_nonneg_right h1 h0
    calc _ ≤ (ℓ ^ 2 + 4 * A₀ ^ 2 * n ^ 2 * θ) * (4 * ℓ ^ 2 + 16 * A₀ ^ 2 * n * θ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * ℓ ^ 4 + (16 * A₀ ^ 2 * ℓ ^ 2 * n + 16 * A₀ ^ 2 * ℓ ^ 2 * n ^ 2) * θ
          + 64 * A₀ ^ 4 * n ^ 3 * (θ * θ) := by ring
      _ ≤ 4 * ℓ ^ 4 + (16 * A₀ ^ 2 * ℓ ^ 2 * n + 16 * A₀ ^ 2 * ℓ ^ 2 * n ^ 2) * θ
          + 64 * A₀ ^ 4 * n ^ 3 * ((1 + K) * θ) := by gcongr
      _ = _ := by ring
  have h2 := integral_mono (μ := μ) (((BM.const (ℓ ^ 2)).add (bs.const_mul (4 * A₀ ^ 2 * n ^ 2))).mul
    (BM.sum _ fun i _ => (A.bm_dJ P T.bdd i j' {j}).pow 2)).integrable
    ((BM.const (4 * ℓ ^ 4)).add (bs.const_mul _)).integrable hpt
  have hint : ∫ x, (16 * A₀ ^ 2 * ℓ ^ 2 * n + 16 * A₀ ^ 2 * ℓ ^ 2 * n ^ 2
      + 64 * A₀ ^ 4 * (1 + K) * n ^ 3) * slack P T.good x ∂μ
      = (16 * A₀ ^ 2 * ℓ ^ 2 * n + 16 * A₀ ^ 2 * ℓ ^ 2 * n ^ 2 + 64 * A₀ ^ 4 * (1 + K) * n ^ 3) * σ :=
    integral_const_mul _ _
  rw [integral_add (BM.const _).integrable (bs.const_mul _).integrable, hint] at h2
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h2
  rw [pow_one] at hs1
  have hl2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ T.one_le
  have hq : ℓ ^ 2 / n ≤ ℓ ^ 2 := div_le_self (by positivity) (by linarith)
  have h3 : (16 * A₀ ^ 2 * ℓ ^ 2 * n + 16 * A₀ ^ 2 * ℓ ^ 2 * n ^ 2 + 64 * A₀ ^ 4 * (1 + K) * n ^ 3) * σ
      ≤ (1 + K) * Cω * (32 * A₀ ^ 2 + 64 * A₀ ^ 4 * (1 + K)) * ℓ ^ 4 := by
    have a1 : n * σ ≤ (1 + K) * Cω * ℓ ^ 2 := hs1.trans (mul_le_mul_of_nonneg_left hq (by positivity))
    have a2 : n ^ 2 * σ ≤ (1 + K) * Cω * ℓ ^ 2 := hs2.trans (mul_le_mul_of_nonneg_left hq (by positivity))
    have a3 : n ^ 3 * σ ≤ (1 + K) * Cω * ℓ ^ 4 :=
      hs3.trans (mul_le_mul_of_nonneg_left (hq.trans (pow_le_pow_right₀ T.one_le (by norm_num))) (by positivity))
    calc _ = 16 * A₀ ^ 2 * ℓ ^ 2 * (n * σ) + 16 * A₀ ^ 2 * ℓ ^ 2 * (n ^ 2 * σ)
          + 64 * A₀ ^ 4 * (1 + K) * (n ^ 3 * σ) := by ring
      _ ≤ 16 * A₀ ^ 2 * ℓ ^ 2 * ((1 + K) * Cω * ℓ ^ 2) + 16 * A₀ ^ 2 * ℓ ^ 2 * ((1 + K) * Cω * ℓ ^ 2)
          + 64 * A₀ ^ 4 * (1 + K) * ((1 + K) * Cω * ℓ ^ 4) := by gcongr
      _ = _ := by ring
  have h4 := h.trans h2
  rw [le_div_iff₀ hn0]
  calc _ = K * (b * ∫ x, (∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1),
        A.dJ P x i j' {j} * A.dJ P x j i ∅) ^ 2 ∂μ) := by rw [hnd]; ring
    _ ≤ K * (4 * ℓ ^ 4 + (1 + K) * Cω * (32 * A₀ ^ 2 + 64 * A₀ ^ 4 * (1 + K)) * ℓ ^ 4) := by
        refine mul_le_mul_of_nonneg_left (h4.trans ?_) hKr.le
        linarith
    _ = _ := by ring

/-- The cross term of the Stein factor against the quadratic form. -/
theorem integral_sum_mm_sq_le (hK : 2 ≤ K) (hb : 2 ≤ b) :
    ∫ x, (∑ j, NormalApprox.mm A P j x) ^ 2 ∂sampleLaw K b P
      ≤ (K * (4 * A₀ ^ 2 * K * (1 + 4 * A₀ ^ 2 * ((1 + K) * Cω)))
          + K * (4 + (1 + K) * Cω * (32 * A₀ ^ 2 + 64 * A₀ ^ 4 * (1 + K)))) * ℓ ^ 4 * ((K : ℝ) * b) := by
  have hC := T.Cω_nonneg hK hb
  have hn := four_le_size hK hb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  set C₁ : ℝ := 4 * A₀ ^ 2 * K * (1 + 4 * A₀ ^ 2 * ((1 + K) * Cω)) with hC₁
  set C₂ : ℝ := K * (4 + (1 + K) * Cω * (32 * A₀ ^ 2 + 64 * A₀ ^ 4 * (1 + K))) with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  have bJ := A.bm_J P T.bdd
  have bd := A.bm_dJ P T.bdd
  have bm : ∀ j, BM (NormalApprox.mm A P j) := fun j => BM.sum _ fun i _ => (bd j i ∅).mul (bJ i {j})
  have bm' : ∀ j j', BM (NormalApprox.mm' A P j j') := fun j j' =>
    BM.sum _ fun i _ => (bd j i {j'}).mul (bJ i {j, j'})
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  have hl4 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ T.one_le (by norm_num)
  have hfold : ∀ k : Fin K, ∫ x, (∑ i : Fin b, NormalApprox.mm A P (k, i) x) ^ 2 ∂sampleLaw K b P
      ≤ b * (C₁ * ℓ ^ 4) + b * (b * (C₂ * ℓ ^ 4 / n)) := by
    intro k
    have hne : ∀ i i' : Fin b, i ≠ i' → ((k, i) : Pt K b) ≠ (k, i') := fun i i' h e => h (congrArg Prod.snd e)
    refine (second_moment_orthogonal (sampleLaw K b P) (fun i : Fin b => ((k, i) : Pt K b))
      (fun i => NormalApprox.mm A P (k, i)) (fun i i' => NormalApprox.mm' A P (k, i) (k, i'))
      (fun i => bm _) (fun i i' => bm' _ _) ?_ ?_ ?_).trans ?_
    · intro j j' hjj x z
      unfold NormalApprox.mm'
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [mem_filter, mem_univ, true_and] at hi
      rw [NormalApprox.dJ_update A P x (k, j) i {(k, j')} (k, j') z (hne _ _ (Ne.symm hjj))
        (Or.inr (mem_singleton_self _)), A.J_update P x i {(k, j), (k, j')} (k, j') z hi.2.symm (Or.inr (by simp))]
    · intro j g hg hup
      unfold NormalApprox.mm
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum _ fun i _ => ((bd (k, j) i ∅).mul ((bJ i {(k, j)}).mul hg)).integrable]
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [mem_filter, mem_univ, true_and] at hi
      refine NormalApprox.dJ_mean A P T.bdd (k, j) i ∅ ((bJ i {(k, j)}).mul hg) fun x z => ?_
      rw [hup, A.J_update P x i {(k, j)} (k, j) z (fun h => hi (h ▸ rfl)) (Or.inr (mem_singleton_self _))]
    · intro j j' _ g hg hup
      unfold NormalApprox.mm'
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum _ fun i _ => ((bd (k, j) i {(k, j')}).mul ((bJ i {(k, j), (k, j')}).mul hg)).integrable]
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [mem_filter, mem_univ, true_and] at hi
      refine NormalApprox.dJ_mean A P T.bdd (k, j) i {(k, j')} ((bJ i {(k, j), (k, j')}).mul hg) fun x z => ?_
      rw [hup, A.J_update P x i {(k, j), (k, j')} (k, j) z (fun h => hi.1 (h ▸ rfl)) (Or.inr (mem_insert_self _ _))]
    · refine add_le_add ?_ ?_
      · calc _ ≤ ∑ _j : Fin b, C₁ * ℓ ^ 4 := Finset.sum_le_sum fun j _ =>
              (T.integral_mm_sq_le hK hb (k, j)).trans (mul_le_mul_of_nonneg_left hl4 hC₁0)
          _ = _ := by simp
      · calc _ ≤ ∑ _j : Fin b, b * (C₂ * ℓ ^ 4 / n) := by
              refine Finset.sum_le_sum fun j _ => ?_
              refine (Finset.sum_le_sum fun j' hj' => T.integral_mm_sub_sq_le hK hb
                (hne j j' (Finset.ne_of_mem_erase hj').symm) rfl).trans ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast (Finset.card_le_univ _).trans (by simp)
          _ = _ := by simp
  simp only [Fintype.sum_prod_type (γ := ℝ) (α₁ := Fin K) (α₂ := Fin b)]
  refine (integral_sq_sum_le _ fun k _ => BM.sum _ fun i _ => bm (k, i)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hfold k) (Nat.cast_nonneg _)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : (K : ℝ) * (K * (b * (C₁ * ℓ ^ 4) + b * (b * (C₂ * ℓ ^ 4 / n)))) = (K * C₁ + C₂) * ℓ ^ 4 * n := by
    rw [hnd]; field_simp
  exact e.le

end CVArray.DeletionTables

/-! ## Assembly -/

/-- Constant for `Var D̂`. -/
noncomputable def constD (K : ℕ) (A₀ Cω : ℝ) : ℝ :=
  4 * (2 * A₀ ^ 2 + 2 * K) * (12 * A₀ ^ 2 + 6 * K) + 16 * A₀ ^ 4 * Cω

/-- Constant for the variance of the centred quadratic form. -/
noncomputable def constQ (K : ℕ) (A₀ Cω : ℝ) : ℝ :=
  16 * (6 + 3 * K) * (24 + 9 * K) + 1024 * A₀ ^ 4 * Cω

/-- Constant for the cost of centring the table by its row means. -/
noncomputable def constS (K : ℕ) (A₀ Cω : ℝ) : ℝ :=
  72 * K * (4 + 16 * A₀ ^ 2 * (1 + K) * Cω) + 144 * A₀ ^ 2 * (4 + 16 * A₀ ^ 2 * (1 + K)) * ((1 + K) * Cω)

/-- Constant for the cross term of the Stein factor. -/
noncomputable def constM (K : ℕ) (A₀ Cω : ℝ) : ℝ :=
  K * (4 * A₀ ^ 2 * K * (1 + 4 * A₀ ^ 2 * ((1 + K) * Cω)))
    + K * (4 + (1 + K) * Cω * (32 * A₀ ^ 2 + 64 * A₀ ^ 4 * (1 + K)))

/-- Constant of the variance theorem. -/
noncomputable def varianceConst (K : ℕ) (A₀ Cω : ℝ) : ℝ :=
  2 * (6 * (252 * K * A₀ ^ 4) + 4 * constD K A₀ Cω) + 2 * (6 * constS K A₀ Cω + 4 * constQ K A₀ Cω)

/-- Constant for the concentration of the Stein factor. -/
noncomputable def steinConst (K : ℕ) (A₀ Cω : ℝ) : ℝ :=
  4 * (16 * K * A₀ ^ 4 + (2 * (252 * K * A₀ ^ 4) + 2 * constD K A₀ Cω) + constM K A₀ Cω
    + (2 * constS K A₀ Cω + 2 * constQ K A₀ Cω))

section Const
variable {K : ℕ} {A₀ Cω : ℝ} (hC : 0 ≤ Cω)
include hC

theorem constD_nonneg : 0 ≤ constD K A₀ Cω := by unfold constD; positivity
theorem constQ_nonneg : 0 ≤ constQ K A₀ Cω := by unfold constQ; positivity
theorem constS_nonneg : 0 ≤ constS K A₀ Cω := by unfold constS; positivity
theorem constM_nonneg : 0 ≤ constM K A₀ Cω := by unfold constM; positivity
theorem varianceConst_nonneg : 0 ≤ varianceConst K A₀ Cω := by
  have h1 := constD_nonneg (K := K) (A₀ := A₀) hC
  have h2 := constQ_nonneg (K := K) (A₀ := A₀) hC
  have h3 := constS_nonneg (K := K) (A₀ := A₀) hC
  unfold varianceConst; positivity
theorem steinConst_nonneg : 0 ≤ steinConst K A₀ Cω := by
  have h1 := constD_nonneg (K := K) (A₀ := A₀) hC
  have h2 := constQ_nonneg (K := K) (A₀ := A₀) hC
  have h3 := constS_nonneg (K := K) (A₀ := A₀) hC
  have h4 := constM_nonneg (K := K) (A₀ := A₀) hC
  unfold steinConst; positivity

end Const

namespace CVArray.DeletionTables
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVArray Z K b} {P : Measure Z}
  [IsProbabilityMeasure P] {A₀ c₀ Cω ℓ : ℝ} (T : A.DeletionTables P A₀ c₀ Cω ℓ)
include T

theorem integral_Dhat_sub_Dstar_sq' (hK : 2 ≤ K) (hb : 2 ≤ b) :
    ∫ x, (A.Dhat x - A.Dstar P x) ^ 2 ∂sampleLaw K b P ≤ 252 * K * A₀ ^ 4 * ℓ ^ 4 / ((K : ℝ) * b) := by
  have hn := T.size_pos hK hb
  refine (A.integral_Dhat_sub_Dstar_sq P T.bdd (T.A₀_nonneg hK hb) hK hb).trans ?_
  have h : (1 : ℝ) ≤ ℓ ^ 4 := one_le_pow₀ T.one_le
  refine div_le_div_of_nonneg_right ?_ hn.le
  exact le_mul_of_one_le_right (by positivity) h

/-- The average conditional variance concentrates around its mean. -/
theorem integral_Dstar_sub_sq (hK : 2 ≤ K) (hb : 2 ≤ b) :
    ∫ x, (A.Dstar P x - A.Dn P) ^ 2 ∂sampleLaw K b P
      ≤ (2 * (252 * K * A₀ ^ 4) + 2 * constD K A₀ Cω) * ℓ ^ 4 / ((K : ℝ) * b) := by
  have hC := T.Cω_nonneg hK hb
  have h := variance_le_of_close (μ := sampleLaw K b P) (A.bm_Dstar P T.bdd) (A.bm_Dhat T.bdd)
  rw [A.integral_Dstar P T.bdd] at h
  have h1 := T.integral_Dhat_sub_Dstar_sq' hK hb
  have h2 := T.var_Dhat hK hb hC
  refine h.trans ?_
  calc _ ≤ 2 * (252 * K * A₀ ^ 4 * ℓ ^ 4 / ((K : ℝ) * b)) + 2 * (constD K A₀ Cω * ℓ ^ 4 / ((K : ℝ) * b)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = _ := by ring

/-- The quadratic form of the deletion table concentrates around its mean. -/
theorem integral_QDelta_sub_sq (hK : 2 ≤ K) (hb : 2 ≤ b) :
    ∫ x, (Qform (A.Delta P x) - A.Cn P) ^ 2 ∂sampleLaw K b P
      ≤ (2 * constS K A₀ Cω + 2 * constQ K A₀ Cω) * ℓ ^ 4 / ((K : ℝ) * b) := by
  have hC := T.Cω_nonneg hK hb
  have h := variance_le_of_close (μ := sampleLaw K b P) (A.bm_QΔ P T.bdd) (A.bm_Qcenter T.bdd)
  rw [← A.Cn_eq_Delta P] at h
  have h1 := T.integral_Qcenter_sub_sq hK hb hC
  have h2 := T.var_Qcenter hK hb hC
  refine h.trans ?_
  calc _ ≤ 2 * (constS K A₀ Cω * ℓ ^ 4 / ((K : ℝ) * b)) + 2 * (constQ K A₀ Cω * ℓ ^ 4 / ((K : ℝ) * b)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = _ := by ring

/-- **The variance estimate is accurate in mean square.** -/
theorem integral_Vhat_sub_sq (hK : 2 ≤ K) (hb : 2 ≤ b) :
    ∫ x, (A.Vhat x - A.s2 P) ^ 2 ∂sampleLaw K b P ≤ varianceConst K A₀ Cω * ℓ ^ 4 / ((K : ℝ) * b) := by
  have hC := T.Cω_nonneg hK hb
  have hs2 := (s2_decomp hK (by omega : 1 ≤ b) P A T.bdd).1
  have bD := A.bm_Dhat T.bdd
  have bQ := A.bm_Qcenter T.bdd
  have b1 := (bD.sub (BM.const (A.Dn P))).pow 2
  have b2 := (bQ.sub (BM.const (A.Cn P))).pow 2
  have h1 : ∫ x, (A.Dhat x - A.Dn P) ^ 2 ∂sampleLaw K b P
      ≤ (6 * (252 * K * A₀ ^ 4) + 4 * constD K A₀ Cω) * ℓ ^ 4 / ((K : ℝ) * b) := by
    refine (integral_sq_sub_le_two bD (A.bm_Dstar P T.bdd) _).trans ?_
    calc _ ≤ 2 * (252 * K * A₀ ^ 4 * ℓ ^ 4 / ((K : ℝ) * b))
          + 2 * ((2 * (252 * K * A₀ ^ 4) + 2 * constD K A₀ Cω) * ℓ ^ 4 / ((K : ℝ) * b)) :=
          add_le_add (mul_le_mul_of_nonneg_left (T.integral_Dhat_sub_Dstar_sq' hK hb) (by norm_num))
            (mul_le_mul_of_nonneg_left (T.integral_Dstar_sub_sq hK hb) (by norm_num))
      _ = _ := by ring
  have h2 : ∫ x, (Qform (center (A.delTable x)) - A.Cn P) ^ 2 ∂sampleLaw K b P
      ≤ (6 * constS K A₀ Cω + 4 * constQ K A₀ Cω) * ℓ ^ 4 / ((K : ℝ) * b) := by
    refine (integral_sq_sub_le_two bQ (A.bm_QΔ P T.bdd) _).trans ?_
    calc _ ≤ 2 * (constS K A₀ Cω * ℓ ^ 4 / ((K : ℝ) * b))
          + 2 * ((2 * constS K A₀ Cω + 2 * constQ K A₀ Cω) * ℓ ^ 4 / ((K : ℝ) * b)) :=
          add_le_add (mul_le_mul_of_nonneg_left (T.integral_Qcenter_sub_sq hK hb hC) (by norm_num))
            (mul_le_mul_of_nonneg_left (T.integral_QDelta_sub_sq hK hb) (by norm_num))
      _ = _ := by ring
  have h3 := integral_mono (μ := sampleLaw K b P) (((bD.add bQ).sub (BM.const (A.s2 P))).pow 2).integrable
    ((b1.const_mul 2).add (b2.const_mul 2)).integrable fun x => by
      show (A.Dhat x + Qform (center (A.delTable x)) - A.s2 P) ^ 2
        ≤ 2 * (A.Dhat x - A.Dn P) ^ 2 + 2 * (Qform (center (A.delTable x)) - A.Cn P) ^ 2
      rw [hs2]
      nlinarith [sq_nonneg ((A.Dhat x - A.Dn P) - (Qform (center (A.delTable x)) - A.Cn P))]
  rw [integral_add (b1.const_mul 2).integrable (b2.const_mul 2).integrable, integral_const_mul,
    integral_const_mul] at h3
  refine (show ∫ x, (A.Vhat x - A.s2 P) ^ 2 ∂sampleLaw K b P ≤ _ from h3).trans ?_
  calc _ ≤ 2 * ((6 * (252 * K * A₀ ^ 4) + 4 * constD K A₀ Cω) * ℓ ^ 4 / ((K : ℝ) * b))
        + 2 * ((6 * constS K A₀ Cω + 4 * constQ K A₀ Cω) * ℓ ^ 4 / ((K : ℝ) * b)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = _ := by unfold varianceConst; ring

/-- Squares of centred single-fold losses against their conditional variances. -/
theorem integral_sq_sum_J_sq (_hK : 2 ≤ K) :
    ∫ x, (∑ j : Pt K b, (A.J P x j ∅ ^ 2 - A.condVar P x j.1 ∅)) ^ 2 ∂sampleLaw K b P
      ≤ 16 * K * A₀ ^ 4 * ((K : ℝ) * b) := by
  simp only [Fintype.sum_prod_type (γ := ℝ) (α₁ := Fin K) (α₂ := Fin b)]
  refine (integral_sq_sum_le _ fun k _ => BM.sum _ fun i _ =>
    ((A.bm_J P T.bdd (k, i) ∅).pow 2).sub (A.bm_condVar P T.bdd k ∅)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
    A.integral_sq_sum_Jsq P T.bdd k) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The Stein factor concentrates around the true variance.** -/
theorem integral_Lam_sub_sq (hK : 2 ≤ K) (hb : 2 ≤ b) :
    ∫ x, (NormalApprox.Lam A P x - A.s2 P) ^ 2 ∂sampleLaw K b P
      ≤ steinConst K A₀ Cω * ℓ ^ 4 / ((K : ℝ) * b) := by
  have hC := T.Cω_nonneg hK hb
  have hn := T.size_pos hK hb
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hbr : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hs2 := (s2_decomp hK (by omega : 1 ≤ b) P A T.bdd).1
  have t1 := T.integral_sq_sum_J_sq (b := b) hK
  have t2 := T.integral_Dstar_sub_sq hK hb
  have t3 := T.integral_sum_mm_sq_le hK hb
  have t4 := T.integral_QDelta_sub_sq hK hb
  let a1 : (Pt K b → Z) → ℝ := fun x => ∑ j : Pt K b, (A.J P x j ∅ ^ 2 - A.condVar P x j.1 ∅)
  let a3 : (Pt K b → Z) → ℝ := fun x => ∑ j : Pt K b, NormalApprox.mm A P j x
  have b1 : BM a1 := BM.sum _ fun j _ => ((A.bm_J P T.bdd j ∅).pow 2).sub (A.bm_condVar P T.bdd j.1 ∅)
  have b2 : BM fun x => A.Dstar P x - A.Dn P := (A.bm_Dstar P T.bdd).sub (BM.const _)
  have b3 : BM a3 := BM.sum _ fun j _ => BM.sum _ fun i _ => (A.bm_dJ P T.bdd j i ∅).mul (A.bm_J P T.bdd i {j})
  have b4 : BM fun x => Qform (A.Delta P x) - A.Cn P := (A.bm_QΔ P T.bdd).sub (BM.const _)
  have key : ∀ x, NormalApprox.Lam A P x - A.s2 P
      = a1 x / ((K : ℝ) * b) + (A.Dstar P x - A.Dn P) + a3 x / ((K : ℝ) * b)
        + (Qform (A.Delta P x) - A.Cn P) := by
    intro x
    have e1 : a1 x = ∑ j, A.J P x j ∅ ^ 2 - (b : ℝ) * ∑ k, A.condVar P x k ∅ := by
      simp only [a1]
      rw [Finset.sum_sub_distrib, NormalApprox.sum_fst (fun k => A.condVar P x k ∅)]
    have e2 : A.Dstar P x = (∑ k, A.condVar P x k ∅) / K := rfl
    have e3 : a3 x = ∑ i, A.J P x i ∅ * NormalApprox.TT A P i x - ((K : ℝ) * b) * Qform (A.Delta P x) :=
      NormalApprox.sum_mm A P hK hb x
    have e4 : NormalApprox.Lam A P x
        = (∑ i, A.J P x i ∅ ^ 2 + ∑ i, A.J P x i ∅ * NormalApprox.TT A P i x) / ((K : ℝ) * b) := by
      rw [NormalApprox.Lam, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e1, e2, e3, e4, hs2]
    field_simp
    ring
  have hsq : ∀ x, (NormalApprox.Lam A P x - A.s2 P) ^ 2
      ≤ 4 * (a1 x / ((K : ℝ) * b)) ^ 2 + 4 * (A.Dstar P x - A.Dn P) ^ 2
        + 4 * (a3 x / ((K : ℝ) * b)) ^ 2 + 4 * (Qform (A.Delta P x) - A.Cn P) ^ 2 := by
    intro x
    rw [key]
    set p := a1 x / ((K : ℝ) * b)
    set q := A.Dstar P x - A.Dn P
    set r := a3 x / ((K : ℝ) * b)
    set s := Qform (A.Delta P x) - A.Cn P
    nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - s), sq_nonneg (q - r),
      sq_nonneg (q - s), sq_nonneg (r - s)]
  have i1 : BM (fun x => 4 * (a1 x / ((K : ℝ) * b)) ^ 2) := ((b1.div_const _).pow 2).const_mul _
  have i2 : BM (fun x => 4 * (A.Dstar P x - A.Dn P) ^ 2) := (b2.pow 2).const_mul _
  have i3 : BM (fun x => 4 * (a3 x / ((K : ℝ) * b)) ^ 2) := ((b3.div_const _).pow 2).const_mul _
  have i4 : BM (fun x => 4 * (Qform (A.Delta P x) - A.Cn P) ^ 2) := (b4.pow 2).const_mul _
  have hl : (1 : ℝ) ≤ ℓ ^ 4 := one_le_pow₀ T.one_le
  have j1 : ∫ x, 4 * (a1 x / ((K : ℝ) * b)) ^ 2 ∂sampleLaw K b P
      ≤ 4 * (16 * K * A₀ ^ 4 * ℓ ^ 4 / ((K : ℝ) * b)) := by
    simp_rw [div_pow]
    rw [integral_const_mul, integral_div]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ (by positivity) hn]
    calc _ ≤ 16 * K * A₀ ^ 4 * ((K : ℝ) * b) * ((K : ℝ) * b) := mul_le_mul_of_nonneg_right t1 hn.le
      _ = 16 * K * A₀ ^ 4 * 1 * ((K : ℝ) * b) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have j2 : ∫ x, 4 * (A.Dstar P x - A.Dn P) ^ 2 ∂sampleLaw K b P
      ≤ 4 * ((2 * (252 * K * A₀ ^ 4) + 2 * constD K A₀ Cω) * ℓ ^ 4 / ((K : ℝ) * b)) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left t2 (by norm_num)
  have j3 : ∫ x, 4 * (a3 x / ((K : ℝ) * b)) ^ 2 ∂sampleLaw K b P
      ≤ 4 * (constM K A₀ Cω * ℓ ^ 4 / ((K : ℝ) * b)) := by
    simp_rw [div_pow]
    rw [integral_const_mul, integral_div]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ (by positivity) hn]
    calc _ ≤ constM K A₀ Cω * ℓ ^ 4 * ((K : ℝ) * b) * ((K : ℝ) * b) := mul_le_mul_of_nonneg_right t3 hn.le
      _ = _ := by ring
  have j4 : ∫ x, 4 * (Qform (A.Delta P x) - A.Cn P) ^ 2 ∂sampleLaw K b P
      ≤ 4 * ((2 * constS K A₀ Cω + 2 * constQ K A₀ Cω) * ℓ ^ 4 / ((K : ℝ) * b)) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left t4 (by norm_num)
  have bL : BM fun x => NormalApprox.Lam A P x := NormalApprox.BM_Lam A P T.bdd
  have h := integral_mono (μ := sampleLaw K b P) ((bL.sub (BM.const (A.s2 P))).pow 2).integrable
    (((i1.add i2).add i3).add i4).integrable hsq
  rw [integral_add ((i1.add i2).add i3).integrable i4.integrable,
    integral_add (i1.add i2).integrable i3.integrable, integral_add i1.integrable i2.integrable] at h
  refine h.trans ((add_le_add (add_le_add (add_le_add j1 j2) j3) j4).trans (le_of_eq ?_))
  unfold steinConst
  ring

end CVArray.DeletionTables

/-- **The variance estimate `D̂ + Q(P_b d)` is accurate for every learner.** On the class described by the
interface, `E (V̂ - s²)² ≤ C ℓ⁴ / n` with `C` depending only on the number of folds, the loss bound
and the constant of the rare event. -/
theorem any_learner_variance (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ)
      (A : CVArray Z K b) (ℓ : ℝ), 2 ≤ b → A.DeletionTables P A₀ c₀ Cω ℓ →
        ∫ x, (A.Vhat x - A.s2 P) ^ 2 ∂sampleLaw K b P ≤ C * ℓ ^ 4 / ((K : ℝ) * b) := by
  refine ⟨varianceConst K A₀ (max Cω 0), varianceConst_nonneg (le_max_right _ _), ?_⟩
  intro Z _ P _ b A ℓ hb T
  exact (T.weaken le_rfl (le_max_left Cω 0)).integral_Vhat_sub_sq hK hb

end CVNet
