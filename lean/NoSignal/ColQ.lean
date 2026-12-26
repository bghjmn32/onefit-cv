import NoSignal.Col
import NoSignal.Binom

/-! The cross-fold covariance of the linear score is at most `μ_{K,b} / L`. -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory
open PolyPrice (mp_int mp_update)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ν : Measure ℝ} [IsProbabilityMeasure ν] {fold : ι → κ} {T : κ → (ι → ℝ) → ℝ}

/-- Walsh coefficient of `s ↦ T k (s · w)` -/
noncomputable def cf (T : κ → (ι → ℝ) → ℝ) (k : κ) (B : Finset ι) (w : ι → ℝ) : ℝ :=
  wal (fun s => T k (sflip s w)) B

/-- its second moment -/
noncomputable def cfa (ν : Measure ℝ) (T : κ → (ι → ℝ) → ℝ) (k : κ) (B : Finset ι) : ℝ :=
  ∫ w, cf T k B w ^ 2 ∂colLaw ι ν

lemma cfa_nonneg (k : κ) (B : Finset ι) : 0 ≤ cfa ν T k B := integral_nonneg fun _ => sq_nonneg _

lemma avg_comp_perm (e : Equiv.Perm ι) (H : (ι → Bool) → ℝ) :
    avg (fun s => H (s ∘ e)) = avg H := by
  unfold avg
  congr 1
  exact Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ fun s => by
    congr 1

section
variable (hν : SymLaw ν) (hT : SelRule fold ν T)
include hT

lemma T_sflip_update {k : κ} {i : ι} (hi : fold i = k) (s : ι → Bool) (b : Bool) (w : ι → ℝ) :
    T k (sflip (Function.update s i b) w) = T k (sflip s w) := by
  have : sflip (Function.update s i b) w = Function.update (sflip s w) i (sg b * w i) := by
    funext l
    unfold sflip
    by_cases h : l = i
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  rw [this, hT.blind _ _ _ _ hi]

lemma cf_update {k : κ} {i : ι} (hi : fold i = k) (B : Finset ι) (w : ι → ℝ) (x : ℝ) :
    cf T k B (Function.update w i x) = cf T k B w := by
  unfold cf
  congr 1; funext s
  have : sflip s (Function.update w i x) = Function.update (sflip s w) i (sg (s i) * x) := by
    funext l
    unfold sflip
    by_cases h : l = i
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  rw [this, hT.blind _ _ _ _ hi]

lemma measurable_cf (k : κ) (B : Finset ι) : Measurable (cf T k B) := by
  unfold cf wal avg
  refine Measurable.div_const (Finset.measurable_sum _ fun s _ => ?_) _
  exact ((hT.meas k).comp (measurable_sflip s)).mul_const _

lemma cf_eq_zero {k : κ} {B : Finset ι} {i : ι} (hi : fold i = k) (hB : i ∈ B) (w : ι → ℝ) :
    cf T k B w = 0 :=
  wal_eq_zero (fun s b => T_sflip_update hT hi s b w) hB

lemma cf_swap {k : κ} {x y : ι} (hx : fold x ≠ k) (hy : fold y ≠ k) (B : Finset ι) (w : ι → ℝ) :
    cf T k (B.image (Equiv.swap x y)) w = cf T k B (w ∘ Equiv.swap x y) := by
  unfold cf wal
  rw [← avg_comp_perm (Equiv.swap x y) (fun s => T k (sflip s (w ∘ Equiv.swap x y)) * chi B s)]
  congr 1; funext s
  congr 1
  · show T k (sflip s w) = _
    rw [← hT.symm k (sflip s w) x y ⟨fun h => absurd h hx, fun h => absurd h hy⟩]
    rfl
  · unfold chi
    rw [prod_image fun a _ c _ h => (Equiv.swap x y).injective h]
    rfl

lemma cfa_swap {k : κ} {x y : ι} (hx : fold x ≠ k) (hy : fold y ≠ k) (B : Finset ι) :
    cfa ν T k (B.image (Equiv.swap x y)) = cfa ν T k B := by
  unfold cfa
  rw [← mp_int (mp_perm (ν := ν) (Equiv.swap x y))
    ((measurable_cf hT k B).pow_const 2).aestronglyMeasurable]
  congr 1; funext w; rw [cf_swap hT hx hy]

/-- the second moment depends on the size of the set only -/
lemma cfa_card {k : κ} {B B' : Finset ι} (hB : ∀ l ∈ B, fold l ≠ k) (hB' : ∀ l ∈ B', fold l ≠ k)
    (hc : #B = #B') : cfa ν T k B = cfa ν T k B' := by
  induction hn : #(B \ B') using Nat.strong_induction_on generalizing B with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have h1 : B ⊆ B' := by
        rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]; omega
      rw [eq_of_subset_of_card_le h1 hc.ge]
    · have h1 : #(B' \ B) = #(B \ B') := by
        have e1 := card_sdiff_add_card_inter B B'
        have e2 := card_sdiff_add_card_inter B' B
        rw [inter_comm] at e2; omega
      obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #(B \ B'))
      obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < #(B' \ B))
      obtain ⟨hxB, hxB'⟩ := mem_sdiff.1 hx
      obtain ⟨hyB', hyB⟩ := mem_sdiff.1 hy
      have hmem : ∀ m ∈ B.image (Equiv.swap x y), m = y ∨ (m ∈ B ∧ m ≠ x) := by
        intro m hm
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hm
        by_cases hzx : z = x
        · left; rw [hzx, Equiv.swap_apply_left]
        · right
          have hzy : z ≠ y := fun h => hyB (h ▸ hz)
          rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
          exact ⟨hz, hzx⟩
      rw [← cfa_swap hT (hB x hxB) (hB' y hyB') B]
      refine ih #(B.image (Equiv.swap x y) \ B') ?_ ?_ ?_ rfl
      · rw [← hn]
        refine card_lt_card ⟨fun m hm => ?_, fun h => ?_⟩
        · obtain ⟨h2, h3⟩ := mem_sdiff.1 hm
          rcases hmem m h2 with h4 | h4
          · exact absurd (h4 ▸ hyB') h3
          · exact mem_sdiff.2 ⟨h4.1, h3⟩
        · have h2 := (mem_sdiff.1 (h hx)).1
          rcases hmem x h2 with h4 | h4
          · exact hyB (h4 ▸ hxB)
          · exact h4.2 rfl
      · intro m hm
        rcases hmem m hm with h4 | h4
        · rw [h4]; exact hB' y hyB'
        · exact hB m h4.1
      · rw [card_image_of_injective _ (Equiv.swap x y).injective, hc]

include hν

lemma integrable_T_sflip_sq (k : κ) (s : ι → Bool) :
    Integrable (fun w => T k (sflip s w) ^ 2) (colLaw ι ν) :=
  (mp_sflip hν s).integrable_comp_of_integrable (hT.sq k)

lemma cf_sq_le (k : κ) (B : Finset ι) (w : ι → ℝ) :
    cf T k B w ^ 2 ≤ avg (fun s => T k (sflip s w) ^ 2) := by
  have h := parseval (fun s => T k (sflip s w)) (fun s => T k (sflip s w))
  have h1 : cf T k B w ^ 2 ≤ ∑ C : Finset ι, wal (fun s => T k (sflip s w)) C *
      wal (fun s => T k (sflip s w)) C := by
    rw [sq]
    exact single_le_sum (f := fun C => wal (fun s => T k (sflip s w)) C *
      wal (fun s => T k (sflip s w)) C) (fun C _ => mul_self_nonneg _) (mem_univ B)
  rw [h] at h1
  simpa [sq] using h1

lemma integrable_avg_T (k : κ) :
    Integrable (fun w => avg (fun s => T k (sflip s w) ^ 2)) (colLaw ι ν) := by
  unfold avg
  exact (integrable_finsetSum _ fun s _ => integrable_T_sflip_sq hν hT k s).div_const _

lemma integral_avg_T (k : κ) :
    ∫ w, avg (fun s => T k (sflip s w) ^ 2) ∂colLaw ι ν = 1 := by
  unfold avg
  rw [integral_div, integral_finsetSum _ fun s _ => integrable_T_sflip_sq hν hT k s]
  have h1 : ∀ s : ι → Bool, ∫ w, T k (sflip s w) ^ 2 ∂colLaw ι ν = 1 := by
    intro s
    rw [mp_int (mp_sflip hν s) (F := fun w => T k w ^ 2) (hT.sq k).aestronglyMeasurable, hT.one]
  simp_rw [h1]
  simp

lemma integrable_cf_sq (k : κ) (B : Finset ι) :
    Integrable (fun w => cf T k B w ^ 2) (colLaw ι ν) := by
  refine (integrable_avg_T hν hT k).mono' ((measurable_cf hT k B).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact cf_sq_le hν hT k B w

/-- Parseval for the averaged coefficients -/
lemma sum_cfa_le (k : κ) (S : Finset (Finset ι)) : ∑ B ∈ S, cfa ν T k B ≤ 1 := by
  unfold cfa
  rw [← integral_finsetSum _ fun B _ => integrable_cf_sq hν hT k B, ← integral_avg_T hν hT k]
  refine integral_mono (integrable_finsetSum _ fun B _ => integrable_cf_sq hν hT k B)
    (integrable_avg_T hν hT k) fun w => ?_
  have h := parseval (fun s => T k (sflip s w)) (fun s => T k (sflip s w))
  have h1 : ∑ B ∈ S, cf T k B w ^ 2 ≤ ∑ C : Finset ι, wal (fun s => T k (sflip s w)) C *
      wal (fun s => T k (sflip s w)) C := by
    calc _ = ∑ B ∈ S, wal (fun s => T k (sflip s w)) B * wal (fun s => T k (sflip s w)) B :=
          sum_congr rfl fun B _ => by rw [sq]; rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun C _ _ => mul_self_nonneg _
  rw [h] at h1
  simpa [sq] using h1

/-- multiplying by the square of a coordinate of the own fold does not change the second moment -/
lemma int_own_mul_cf {k : κ} {i : ι} (hi : fold i = k) (B : Finset ι) :
    Integrable (fun w => w i ^ 2 * cf T k B w ^ 2) (colLaw ι ν) ∧
      ∫ w, w i ^ 2 * cf T k B w ^ 2 ∂colLaw ι ν = cfa ν T k B := by
  have hm : Measurable fun w : ι → ℝ => w i ^ 2 * cf T k B w ^ 2 :=
    ((measurable_pi_apply i).pow_const 2).mul ((measurable_cf hT k B).pow_const 2)
  have h1 := (integrable_cf_sq hν hT k B).mul_prod (integrable_id_sq hν)
  have e : ∀ q : (ι → ℝ) × ℝ, Function.update q.1 i q.2 i ^ 2 *
      cf T k B (Function.update q.1 i q.2) ^ 2 = cf T k B q.1 ^ 2 * q.2 ^ 2 := by
    intro q; rw [Function.update_self, cf_update hT hi]; ring
  constructor
  · refine ((mp_update ν i).integrable_comp hm.aestronglyMeasurable).1 (h1.congr (ae_of_all _ fun q => ?_))
    exact (e q).symm
  · rw [← mp_int (mp_update ν i) hm.aestronglyMeasurable]
    simp_rw [e]
    rw [integral_prod_mul (fun w => cf T k B w ^ 2) (fun x : ℝ => x ^ 2), hν.var, mul_one]
    rfl

/-- sizes of the training sets -/
lemma card_training {k b : ℕ} (hK : Fintype.card κ = k + 2) (hcard : ∀ l, #{i | fold i = l} = b)
    {l l' : κ} (hl : l ≠ l') : #{i | fold i ≠ l} = (k + 1) * b ∧
      #(univ \ (univ.filter (fun i => fold i = l) ∪ univ.filter fun i => fold i = l')) = k * b := by
  have h1 : Fintype.card ι = (k + 2) * b := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fold) (t := univ) fun _ _ => mem_univ _]
    simp_rw [hcard]
    rw [sum_const, card_univ, hK, smul_eq_mul]
  constructor
  · have h2 := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => fold i = l)
    rw [hcard, card_univ, h1] at h2
    have h3 : (k + 2) * b = b + (k + 1) * b := by ring
    rw [h3] at h2
    exact Nat.add_left_cancel h2
  · have hd : Disjoint (univ.filter fun i => fold i = l) (univ.filter fun i => fold i = l') := by
      rw [disjoint_left]
      intro i hi hi'
      exact hl ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hi').2)
    rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hd, hcard, hcard, card_univ, h1]
    have : (k + 2) * b = b + b + k * b := by ring
    omega

/-- averaged coefficients of one rule against the combinatorial constant -/
lemma sum_insert_le {k b : ℕ} (hb : 1 ≤ b) (hK : Fintype.card κ = k + 2)
    (hcard : ∀ l, #{i | fold i = l} = b) {l l' : κ} (hl : l ≠ l') {j : ι} (hj : fold j = l') :
    (((k + 1) * b : ℕ) : ℝ) * ∑ B ∈ (univ \ (univ.filter (fun i => fold i = l) ∪
      univ.filter fun i => fold i = l')).powerset, cfa ν T l (insert j B) ≤ muB k b := by
  classical
  obtain ⟨c1, c2⟩ := card_training hν hT hK hcard hl
  set S : Finset ι := univ.filter (fun i => fold i ≠ l) with hS
  set S' : Finset ι := univ \ (univ.filter (fun i => fold i = l) ∪
    univ.filter fun i => fold i = l') with hS'
  set α : ℕ → ℝ := fun m => if h : m ≤ #S then
    cfa ν T l (Classical.choose (exists_subset_card_eq h)) else 0 with hα
  have hα0 : ∀ m, 0 ≤ α m := by
    intro m; simp only [hα]; split_ifs
    · exact cfa_nonneg _ _
    · exact le_rfl
  have hαB : ∀ B ⊆ S, cfa ν T l B = α #B := by
    intro B hB
    have h1 : #B ≤ #S := card_le_card hB
    simp only [hα, dite_eq_left h1]
    have h2 := Classical.choose_spec (exists_subset_card_eq h1)
    exact cfa_card hT (fun m hm => (mem_filter.1 (hB hm)).2)
      (fun m hm => (mem_filter.1 (h2.1 hm)).2) h2.2.symm
  have h1 : ∑ B ∈ S'.powerset, cfa ν T l (insert j B) =
      ∑ m ∈ range (k * b + 1), ((k * b).choose m : ℝ) * α (m + 1) := by
    have h2 : ∀ B ∈ S'.powerset, cfa ν T l (insert j B) = α (#B + 1) := by
      intro B hB
      rw [mem_powerset] at hB
      have hjB : j ∉ B := by
        intro h
        have := (mem_sdiff.1 (hB h)).2
        exact this (mem_union_right _ (mem_filter.2 ⟨mem_univ _, hj⟩))
      rw [← card_insert_of_notMem hjB]
      refine hαB _ fun m hm => ?_
      rcases mem_insert.1 hm with h | h
      · rw [h]; exact mem_filter.2 ⟨mem_univ _, by rw [hj]; exact hl.symm⟩
      · refine mem_filter.2 ⟨mem_univ _, fun h3 => ?_⟩
        exact (mem_sdiff.1 (hB h)).2 (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h3⟩))
    rw [sum_congr rfl h2, sum_powerset_apply_card (fun m => α (m + 1)), c2]
    simp_rw [nsmul_eq_mul]
  have h3 : ∑ m ∈ range ((k + 1) * b + 1), (((k + 1) * b).choose m : ℝ) * α m ≤ 1 := by
    have h4 := sum_powerset_apply_card (x := S) α
    rw [c1] at h4
    simp_rw [nsmul_eq_mul] at h4
    rw [← h4]
    calc ∑ B ∈ S.powerset, α #B = ∑ B ∈ S.powerset, cfa ν T l B :=
          sum_congr rfl fun B hB => (hαB B (mem_powerset.1 hB)).symm
      _ ≤ 1 := sum_cfa_le hν hT l _
  rw [h1]
  have hmu : 0 ≤ muB k b := by unfold muB; positivity
  calc _ ≤ muB k b * ∑ m ∈ range ((k + 1) * b + 1), (((k + 1) * b).choose m : ℝ) * α m :=
        sum_choose_le k b hb α hα0
    _ ≤ muB k b * 1 := mul_le_mul_of_nonneg_left h3 hmu
    _ = _ := mul_one _

/-- **covariance bound**: `L E[A_i A_j] ≤ μ_{K,b}` for points of different folds -/
theorem cov_le_muB {k b : ℕ} (hb : 1 ≤ b) (hK : Fintype.card κ = k + 2)
    (hcard : ∀ l, #{i | fold i = l} = b) {i j : ι} (hij : fold i ≠ fold j) :
    (((k + 1) * b : ℕ) : ℝ) * ∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν ≤ muB k b := by
  set P : Finset ι := {l | fold l = fold i} with hP
  set Q : Finset ι := {l | fold l = fold j} with hQ
  have hPQ : Disjoint P Q := by
    rw [disjoint_left]
    intro l hl hl'
    exact hij ((mem_filter.1 hl).2.symm.trans (mem_filter.1 hl').2)
  have hAint : Integrable (fun w => Ac fold T i w * Ac fold T j w) (colLaw ι ν) :=
    (memLp_Ac hν hT i).integrable_mul (memLp_Ac hν hT j)
  have hflip : ∀ s : ι → Bool, Integrable (fun w => Ac fold T i (sflip s w) * Ac fold T j (sflip s w))
      (colLaw ι ν) := fun s => (mp_sflip hν s).integrable_comp_of_integrable hAint
  have h1 : ∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν =
      ∫ w, avg (fun s => Ac fold T i (sflip s w) * Ac fold T j (sflip s w)) ∂colLaw ι ν := by
    unfold avg
    rw [integral_div, integral_finsetSum _ fun s _ => hflip s]
    have h2 : ∀ s : ι → Bool, ∫ w, Ac fold T i (sflip s w) * Ac fold T j (sflip s w) ∂colLaw ι ν =
        ∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν := fun s =>
      mp_int (mp_sflip hν s) (F := fun w => Ac fold T i w * Ac fold T j w) hAint.aestronglyMeasurable
    simp_rw [h2]
    simp
  have h3 : ∀ w, avg (fun s => Ac fold T i (sflip s w) * Ac fold T j (sflip s w)) ≤
      ∑ B ∈ (univ \ (P ∪ Q)).powerset, (1 / 2 * (w i ^ 2 * cf T (fold i) (insert j B) w ^ 2) +
        1 / 2 * (w j ^ 2 * cf T (fold j) (insert i B) w ^ 2)) := by
    intro w
    have e : ∀ s : ι → Bool, Ac fold T i (sflip s w) * Ac fold T j (sflip s w) =
        (w i * w j) * ((sg (s i) * T (fold i) (sflip s w)) * (sg (s j) * T (fold j) (sflip s w))) := by
      intro s; unfold Ac sflip; ring
    simp_rw [e]
    rw [avg_const_mul, avg_pair_eq hPQ (i := i) (j := j) (by simp [hP]) (by simp [hQ])
      (f := fun s => T (fold i) (sflip s w)) (g := fun s => T (fold j) (sflip s w))
      (fun l hl s b => T_sflip_update hT (mem_filter.1 hl).2 s b w)
      (fun l hl s b => T_sflip_update hT (mem_filter.1 hl).2 s b w), mul_sum]
    refine sum_le_sum fun B _ => ?_
    show w i * w j * (cf T (fold i) (insert j B) w * cf T (fold j) (insert i B) w) ≤ _
    nlinarith [sq_nonneg (w i * cf T (fold i) (insert j B) w - w j * cf T (fold j) (insert i B) w)]
  have i1 : ∀ B, Integrable (fun w => 1 / 2 * (w i ^ 2 * cf T (fold i) (insert j B) w ^ 2))
      (colLaw ι ν) := fun B => (int_own_mul_cf hν hT rfl _).1.const_mul _
  have i2 : ∀ B, Integrable (fun w => 1 / 2 * (w j ^ 2 * cf T (fold j) (insert i B) w ^ 2))
      (colLaw ι ν) := fun B => (int_own_mul_cf hν hT rfl _).1.const_mul _
  have i3 : ∀ B, Integrable (fun w => 1 / 2 * (w i ^ 2 * cf T (fold i) (insert j B) w ^ 2) +
      1 / 2 * (w j ^ 2 * cf T (fold j) (insert i B) w ^ 2)) (colLaw ι ν) := fun B => (i1 B).add (i2 B)
  have h4 : ∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν ≤
      1 / 2 * ∑ B ∈ (univ \ (P ∪ Q)).powerset, cfa ν T (fold i) (insert j B) +
        1 / 2 * ∑ B ∈ (univ \ (P ∪ Q)).powerset, cfa ν T (fold j) (insert i B) := by
    rw [h1]
    refine (integral_mono ?_ (integrable_finsetSum _ fun B _ => i3 B) h3).trans (le_of_eq ?_)
    · unfold avg
      exact (integrable_finsetSum _ fun s _ => hflip s).div_const _
    · rw [integral_finsetSum _ fun B _ => i3 B, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun B _ => ?_
      rw [integral_add (i1 B) (i2 B), integral_const_mul, integral_const_mul,
        (int_own_mul_cf hν hT rfl _).2, (int_own_mul_cf hν hT rfl _).2]
  have h5 := sum_insert_le hν hT hb hK hcard hij (j := j) rfl
  have h6 := sum_insert_le hν hT hb hK hcard hij.symm (j := i) rfl
  rw [union_comm] at h6
  have h7 := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ (((k + 1) * b : ℕ) : ℝ) by positivity)
  linarith

end

end NoSignal
