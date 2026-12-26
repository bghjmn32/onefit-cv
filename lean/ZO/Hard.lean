import PriceLean.Class
import ZO.Moments01
import ZO.Ideal
/-! # Base errors on the hard side: switches indexed by tuples -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

/-- Nonempty sets of points, used as indices of the switches. -/
abbrev Tup (K b : ℕ) := {E : Finset (Pt K b) // E.Nonempty}

/-- The tuple formed by the point `i` and the set `A` of points outside its fold. -/
def mkT {K b : ℕ} (i : Pt K b) (A : Finset (Pt K b)) : Tup K b := ⟨insert i A, Finset.insert_nonempty i A⟩

/-- All tuples used by the point `i`. -/
def fam {K b : ℕ} (i : Pt K b) : Finset (Tup K b) := ((outFold K b i.1).powersetCard (K - 1)).image (mkT i)

section
variable {K b : ℕ}

lemma mem_fam {i : Pt K b} {E : Tup K b} :
    E ∈ fam i ↔ ∃ A ∈ (outFold K b i.1).powersetCard (K - 1), insert i A = E.1 := by
  unfold fam
  rw [Finset.mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩; exact ⟨A, hA, rfl⟩
  · rintro ⟨A, hA, h⟩; exact ⟨A, hA, Subtype.ext h⟩

lemma self_notMem {i : Pt K b} {A : Finset (Pt K b)} (hA : A ∈ (outFold K b i.1).powersetCard (K - 1)) : i ∉ A :=
  fun h => by
    have := (Finset.mem_powersetCard.1 hA).1 h
    simp [outFold] at this

lemma mkT_inj {i : Pt K b} {A A' : Finset (Pt K b)} (hA : A ∈ (outFold K b i.1).powersetCard (K - 1))
    (hA' : A' ∈ (outFold K b i.1).powersetCard (K - 1)) (h : mkT i A = mkT i A') : A = A' := by
  have h1 : insert i A = insert i A' := congrArg Subtype.val h
  rw [← Finset.erase_insert (self_notMem hA), h1, Finset.erase_insert (self_notMem hA')]

lemma card_fam (i : Pt K b) : (fam i).card = ((K - 1) * b).choose (K - 1) := by
  unfold fam
  rw [Finset.card_image_of_injOn fun A hA A' hA' h => mkT_inj hA hA' h, Finset.card_powersetCard, card_outFold]

lemma card_inter_fam (hK : 2 ≤ K) (i j : Pt K b) :
    ((fam i ∩ fam j).card : ℝ) = if i = j then (((K - 1) * b).choose (K - 1) : ℝ)
        else if i.1 = j.1 then 0 else (((K - 2) * b).choose (K - 2) : ℝ) := by
  classical
  rw [← count_shared hK i j]
  have inner : ∀ G ∈ (outFold K b i.1).powersetCard (K - 1),
      ∑ G' ∈ (outFold K b j.1).powersetCard (K - 1), (if insert i G = insert j G' then (1 : ℝ) else 0)
        = if mkT i G ∈ fam j then 1 else 0 := fun G _ => by
    by_cases h : mkT i G ∈ fam j
    · obtain ⟨A, hA, e⟩ := mem_fam.1 h
      rw [ite_eq_left h, Finset.sum_eq_single A]
      · rw [ite_eq_left]; exact e.symm
      · intro A' hA' hne
        rw [ite_eq_right]
        intro h'
        refine hne (mkT_inj hA' hA (Subtype.ext ?_))
        show insert j A' = insert j A
        rw [← h']; exact e.symm
      · intro h'; exact absurd hA h'
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun A' hA' => ?_
      rw [ite_eq_right]
      intro h'
      exact h (mem_fam.2 ⟨A', hA', h'.symm⟩)
  rw [Finset.sum_congr rfl inner]
  have e : fam i ∩ fam j = (((outFold K b i.1).powersetCard (K - 1)).filter fun G => mkT i G ∈ fam j).image (mkT i) := by
    ext E
    simp only [fam, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, h⟩; exact ⟨A, ⟨hA, h⟩, rfl⟩
    · rintro ⟨A, ⟨hA, h⟩, rfl⟩; exact ⟨⟨A, hA, rfl⟩, h⟩
  rw [e, Finset.card_image_of_injOn, Finset.card_filter]
  · push_cast; rfl
  · intro A hA A' hA' h
    have a := (Finset.mem_filter.1 hA).1
    have a' := (Finset.mem_filter.1 hA').1
    exact mkT_inj a a' h

lemma disjoint_fam (hK : 2 ≤ K) {i j : Pt K b} (hij : i ≠ j) (hf : i.1 = j.1) : Disjoint (fam i) (fam j) := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  have := card_inter_fam hK i j
  rw [ite_eq_right hij, ite_eq_left hf] at this
  exact_mod_cast this

/-- How often every tuple is used. -/
noncomputable def mult (E : Tup K b) : ℝ := ∑ i : Pt K b, if E ∈ fam i then 1 else 0

lemma mult_nonneg (E : Tup K b) : 0 ≤ mult E := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma mult_le (hK : 2 ≤ K) (E : Tup K b) : |mult E| ≤ K := by
  classical
  rw [abs_of_nonneg (mult_nonneg E)]
  unfold mult
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun i : Pt K b => E ∈ fam i) with h | ⟨i, hi⟩
  · rw [h]; simp
  · have hi' : E ∈ fam i := (Finset.mem_filter.1 hi).2
    obtain ⟨A, hA, e⟩ := mem_fam.1 hi'
    have c : E.1.card = K := by
      rw [← e, Finset.card_insert_of_notMem (self_notMem hA), (Finset.mem_powersetCard.1 hA).2]; omega
    have sub : (Finset.univ.filter fun i : Pt K b => E ∈ fam i) ⊆ E.1 := fun j hj => by
      obtain ⟨A', _, e'⟩ := mem_fam.1 (Finset.mem_filter.1 hj).2
      rw [← e']; exact Finset.mem_insert_self _ _
    have := Finset.card_le_card sub
    rw [c] at this
    exact_mod_cast this

lemma sum_fam (f : Tup K b → ℝ) : ∑ i : Pt K b, ∑ E ∈ fam i, f E = ∑ E, mult E * f E := by
  classical
  have : ∀ i : Pt K b, ∑ E ∈ fam i, f E = ∑ E, (if E ∈ fam i then 1 else 0) * f E := fun i => by
    simp [Finset.sum_ite_mem]
  simp_rw [this]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun E _ => by unfold mult; rw [Finset.sum_mul]

lemma sum_mult_sq (hK : 2 ≤ K) : ∑ E : Tup K b, mult E ^ 2
    = (K * b) * (((K - 1) * b).choose (K - 1) + ((K - 1) * b : ℕ) * ((K - 2) * b).choose (K - 2)) := by
  classical
  have h1 : ∑ E : Tup K b, mult E ^ 2 = ∑ i : Pt K b, ∑ j : Pt K b, ((fam i ∩ fam j).card : ℝ) := by
    have : ∀ E : Tup K b, mult E ^ 2 = ∑ i : Pt K b, ∑ j : Pt K b, if E ∈ fam i ∩ fam j then (1 : ℝ) else 0 := fun E => by
      unfold mult
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases a : E ∈ fam i <;> by_cases c : E ∈ fam j <;> simp [a, c]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h1]
  have h2 : ∀ i : Pt K b, ∑ j : Pt K b, ((fam i ∩ fam j).card : ℝ)
      = ((K - 1) * b).choose (K - 1) + ((K - 1) * b : ℕ) * ((K - 2) * b).choose (K - 2) := fun i => by
    simp_rw [card_inter_fam hK]
    have : ∀ j : Pt K b, (if i = j then (((K - 1) * b).choose (K - 1) : ℝ)
        else if i.1 = j.1 then 0 else (((K - 2) * b).choose (K - 2) : ℝ))
        = (if i = j then (((K - 1) * b).choose (K - 1) : ℝ) else 0)
          + (if j ∈ outFold K b i.1 then (((K - 2) * b).choose (K - 2) : ℝ) else 0) := fun j => by
      by_cases h : i = j
      · subst h; simp [outFold]
      · by_cases h' : i.1 = j.1
        · have : j ∉ outFold K b i.1 := by simp [outFold, h']
          simp [h, h', outFold]
        · have h'' : j.1 ≠ i.1 := fun e => h' e.symm
          simp [h, h', outFold, h'']
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, card_outFold, nsmul_eq_mul]
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

end

/-- A switch: on if `x < q`. -/
noncomputable def sw (q x : ℝ) : ℝ := if x < q then 1 else 0

lemma measurable_sw (q : ℝ) : Measurable (sw q) := Measurable.ite measurableSet_Iio measurable_const measurable_const
lemma sw_01 (q x : ℝ) : sw q x = 0 ∨ sw q x = 1 := by unfold sw; split_ifs <;> simp
lemma integral_sw {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) : ∫ x, sw q x ∂unif = q := by
  have : sw q = (Iio q).indicator 1 := by funext v; simp [sw, indicator_apply]
  rw [this, integral_indicator_one measurableSet_Iio, unif_Iio q0 q1]

/-- Base errors on the hard side. -/
noncomputable def zHard (K b : ℕ) (q : ℝ) (x : Tup K b → ℝ) : Pt K b → ℝ := fun i => any (sw q) (fam i) x

/-- Base errors on the easy side: an individual coin for every point. -/
noncomputable def zEasy (K b : ℕ) (p : ℝ) (y : Pt K b → ℝ) : Pt K b → ℝ := fun i => sw p (y i)

/-- Law of the switches. -/
noncomputable def swLaw (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => unif

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (swLaw ι) := by unfold swLaw; infer_instance

section
variable {K b : ℕ} {q : ℝ}

/-- Number of tuples per point. -/
noncomputable def mm (K b : ℕ) : ℕ := ((K - 1) * b).choose (K - 1)
/-- Number of tuples shared by two points of different folds. -/
noncomputable def cc (K b : ℕ) : ℕ := ((K - 2) * b).choose (K - 2)

lemma mm_pos (hb : 0 < b) : 0 < mm K b := Nat.choose_pos (Nat.le_mul_of_pos_right _ hb)

/-- Probability of a base error. -/
noncomputable def pp (K b : ℕ) (q : ℝ) : ℝ := 1 - (1 - q) ^ mm K b

lemma pp_le (_q0 : 0 ≤ q) (q1 : q ≤ 1) : pp K b q ≤ mm K b * q := by
  have b := one_add_mul_le_pow (a := -q) (by linarith) (mm K b)
  unfold pp
  have e2 : (1 + -q) = 1 - q := by ring
  rw [e2] at b; linarith

lemma pp_nonneg (q0 : 0 ≤ q) (q1 : q ≤ 1) : 0 ≤ pp K b q := by
  have : (1 - q) ^ mm K b ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  unfold pp; linarith

lemma pp_ge (q0 : 0 ≤ q) (q1 : q ≤ 1) (h : mm K b * q ≤ 1) : mm K b * q - (mm K b * q) ^ 2 ≤ pp K b q := by
  have h1 : (1 - q) ^ mm K b ≤ Real.exp (-(mm K b * q)) := by
    calc (1 - q) ^ mm K b ≤ Real.exp (-q) ^ mm K b := by
          have := Real.add_one_le_exp (-q)
          exact pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have h2 := (abs_le.1 (exp_one (y := mm K b * q) (by positivity) h)).2
  unfold pp; linarith

lemma measurable_zHard : Measurable (zHard K b q) :=
  Measurable.of_eval fun i => measurable_any (measurable_sw q) (fam i)

lemma measurable_zEasy {p : ℝ} : Measurable (zEasy K b p) :=
  Measurable.of_eval fun i => (measurable_sw p).comp (measurable_pi_apply i)

lemma zHard_mean (q0 : 0 ≤ q) (q1 : q ≤ 1) (i : Pt K b) : ∫ x, zHard K b q x i ∂swLaw (Tup K b) = pp K b q := by
  unfold zHard swLaw pp mm
  rw [integral_any (measurable_sw q) (sw_01 q) (integral_sw q0 q1), card_fam]

lemma zHard_cov (q0 : 0 ≤ q) (q1 : q ≤ 1) (i j : Pt K b) :
    ∫ x, (zHard K b q x i - pp K b q) * (zHard K b q x j - pp K b q) ∂swLaw (Tup K b)
      = (1 - q) ^ (fam i ∪ fam j).card - (1 - q) ^ (2 * mm K b) := by
  classical
  have := cov_any (P := unif) (measurable_sw q) (sw_01 q) (integral_sw q0 q1) (fam i) (fam j)
  rw [card_fam, card_fam] at this
  rw [two_mul]
  exact this

lemma zHard_fold (hK : 2 ≤ K) (q0 : 0 ≤ q) (q1 : q ≤ 1) (t : Fin K) :
    ∫ x, (∑ i, zHard K b q x (t, i) - b * pp K b q) ^ 2 ∂swLaw (Tup K b) ≤ b * pp K b q := by
  classical
  have p0 := pp_nonneg (K := K) (b := b) q0 q1
  have p1 : pp K b q ≤ 1 := by
    unfold pp; have : 0 ≤ (1 - q) ^ mm K b := pow_nonneg (by linarith) _; linarith
  have e : ∀ x : Tup K b → ℝ, ∑ i, zHard K b q x (t, i) - b * pp K b q
      = ∑ i : Fin b, (zHard K b q x (t, i) - pp K b q) := fun x => by
    rw [Finset.sum_sub_distrib]; simp
  simp_rw [e]
  have two : ∀ x i, zHard K b q x i = 0 ∨ zHard K b q x i = 1 := fun x i => any_01 (sw_01 q) _ x
  rw [sq_sum_orth (μ := swLaw (Tup K b)) Finset.univ (fun i x => zHard K b q x (t, i) - pp K b q)
    (fun i => ((measurable_pi_apply (t, i)).comp measurable_zHard).sub_const _) (M := 1)
    (fun i x => by rw [abs_le]; rcases two x (t, i) with h | h <;> rw [h] <;> constructor <;> linarith)]
  · have : ∀ i : Fin b, ∫ x, (zHard K b q x (t, i) - pp K b q) ^ 2 ∂swLaw (Tup K b) ≤ pp K b q := fun i => by
      have h := zHard_cov (K := K) (b := b) q0 q1 (t, i) (t, i)
      simp_rw [← sq] at h
      rw [h, Finset.union_self, card_fam]
      have e1 : (1 - q) ^ (((K - 1) * b).choose (K - 1)) = 1 - pp K b q := by unfold pp mm; ring
      have e2 : (1 - q) ^ (2 * mm K b) = (1 - pp K b q) ^ 2 := by unfold pp; rw [mul_comm, pow_mul]; ring
      rw [e1, e2]; nlinarith
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    simp
  · intro i _ j _ hij
    have hne : ((t, i) : Pt K b) ≠ (t, j) := fun h => hij (Prod.ext_iff.1 h).2
    have h := zHard_cov (K := K) (b := b) q0 q1 (t, i) (t, j)
    rw [h, Finset.card_union_of_disjoint (disjoint_fam hK hne rfl), card_fam, card_fam, two_mul]
    unfold mm; ring

/-- Centred version of "number minus the event of at least one". -/
noncomputable def dev (K b : ℕ) (q : ℝ) (i : Pt K b) (x : Tup K b → ℝ) : ℝ :=
  (tot (sw q) (fam i) x - any (sw q) (fam i) x) - (mm K b * q - pp K b q)

lemma measurable_dev (i : Pt K b) : Measurable (dev K b q i) :=
  ((measurable_tot (measurable_sw q) _).sub (measurable_any (measurable_sw q) _)).sub_const _

lemma diff_bdd (i : Pt K b) (x : Tup K b → ℝ) :
    |tot (sw q) (fam i) x - any (sw q) (fam i) x| ≤ mm K b + 1 := by
  have a := tot_bound (sw_01 q) (fam i) x
  rw [card_fam] at a
  have a2 : tot (sw q) (fam i) x ≤ mm K b := a.2
  rw [abs_le]
  rcases any_01 (sw_01 q) (fam i) x with h | h <;> rw [h] <;> constructor <;> linarith [a.1]

lemma dev_bdd (i : Pt K b) (x : Tup K b → ℝ) : |dev K b q i x| ≤ mm K b + 1 + |mm K b * q - pp K b q| := by
  unfold dev
  exact (abs_sub _ _).trans (add_le_add (diff_bdd i x) le_rfl)

lemma integrable_diff (i : Pt K b) :
    Integrable (fun x => tot (sw q) (fam i) x - any (sw q) (fam i) x) (swLaw (Tup K b)) :=
  Integrable.of_bound ((measurable_tot (measurable_sw q) _).sub (measurable_any (measurable_sw q) _)).aestronglyMeasurable
    (mm K b + 1) (Eventually.of_forall fun x => diff_bdd i x)

lemma integrable_diff_sq (i : Pt K b) :
    Integrable (fun x => (tot (sw q) (fam i) x - any (sw q) (fam i) x) ^ 2) (swLaw (Tup K b)) := by
  refine Integrable.of_bound (((measurable_tot (measurable_sw q) _).sub
    (measurable_any (measurable_sw q) _)).pow_const 2).aestronglyMeasurable (((mm K b : ℝ) + 1) ^ 2)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have := diff_bdd (q := q) i x
  gcongr

lemma diff_mean (q0 : 0 ≤ q) (q1 : q ≤ 1) (i : Pt K b) :
    ∫ x, (tot (sw q) (fam i) x - any (sw q) (fam i) x) ∂swLaw (Tup K b) = mm K b * q - pp K b q := by
  have hq := integral_sw q0 q1
  have it : Integrable (tot (sw q) (fam i)) (swLaw (Tup K b)) :=
    integrable_finsetSum _ fun j _ => integrable_coord (measurable_sw q) (sw_01 q) hq j
  have ia : Integrable (any (sw q) (fam i)) (swLaw (Tup K b)) :=
    integrable_two (measurable_any (measurable_sw q) _) fun x => any_01 (sw_01 q) _ x
  have a1 := integral_tot (P := unif) (measurable_sw q) (sw_01 q) hq (fam i)
  have a2 := integral_any (P := unif) (measurable_sw q) (sw_01 q) hq (fam i)
  rw [card_fam] at a1 a2
  rw [integral_sub it ia]
  unfold swLaw
  rw [a1, a2]
  rfl

lemma dev_mean (q0 : 0 ≤ q) (q1 : q ≤ 1) (i : Pt K b) : ∫ x, dev K b q i x ∂swLaw (Tup K b) = 0 := by
  unfold dev
  rw [integral_sub (integrable_diff i) (integrable_const _), diff_mean q0 q1]
  simp

lemma dev_sq (q0 : 0 ≤ q) (q1 : q ≤ 1) (i : Pt K b) :
    ∫ x, dev K b q i x ^ 2 ∂swLaw (Tup K b) ≤ (mm K b * q) ^ 2 := by
  have h : ∫ x, (tot (sw q) (fam i) x - any (sw q) (fam i) x) ^ 2 ∂swLaw (Tup K b) ≤ ((fam i).card * q) ^ 2 :=
    sq_diff_le (P := unif) (measurable_sw q) (sw_01 q) (integral_sw q0 q1) q0 q1 (fam i)
  rw [card_fam] at h
  refine le_trans ?_ h
  set r : ℝ := mm K b * q - pp K b q with hr
  have e3 : ∀ x, dev K b q i x ^ 2 = 1 * (tot (sw q) (fam i) x - any (sw q) (fam i) x) ^ 2
      + (-2 * r) * (tot (sw q) (fam i) x - any (sw q) (fam i) x)
      + 0 * (tot (sw q) (fam i) x - any (sw q) (fam i) x) + r ^ 2 := fun x => by
    unfold dev; rw [← hr]; ring
  simp_rw [e3]
  rw [integral_lin3 (integrable_diff_sq i) (integrable_diff i) (integrable_diff i), diff_mean q0 q1, ← hr]
  nlinarith [sq_nonneg r]

lemma dev_orth (hK : 2 ≤ K) (q0 : 0 ≤ q) (q1 : q ≤ 1) {i j : Pt K b} (hij : i ≠ j) (hf : i.1 = j.1) :
    ∫ x, dev K b q i x * dev K b q j x ∂swLaw (Tup K b) = 0 := by
  have mfun : Measurable (Function.uncurry fun (a c : ℝ) => (a - (1 - c)) - (mm K b * q - pp K b q)) := by
    unfold Function.uncurry; fun_prop
  have h : ∫ x, dev K b q i x * dev K b q j x ∂swLaw (Tup K b)
      = (∫ x, dev K b q i x ∂swLaw (Tup K b)) * ∫ x, dev K b q j x ∂swLaw (Tup K b) :=
    cov_disjoint (P := unif) (measurable_sw q) (sw_01 q) (integral_sw q0 q1)
      (fun a c => (a - (1 - c)) - (mm K b * q - pp K b q))
      (fun a c => (a - (1 - c)) - (mm K b * q - pp K b q)) mfun mfun (disjoint_fam hK hij hf)
  rw [h, dev_mean q0 q1, zero_mul]

lemma dev_fold (hK : 2 ≤ K) (q0 : 0 ≤ q) (q1 : q ≤ 1) (t : Fin K) :
    ∫ x, (∑ i : Fin b, dev K b q (t, i) x) ^ 2 ∂swLaw (Tup K b) ≤ b * (mm K b * q) ^ 2 := by
  rw [sq_sum_orth (μ := swLaw (Tup K b)) Finset.univ (fun i x => dev K b q (t, i) x) (fun i => measurable_dev _)
    (fun i x => dev_bdd _ x)]
  · refine (Finset.sum_le_sum fun i _ => dev_sq q0 q1 (t, i)).trans ?_
    simp
  · intro i _ j _ hij
    exact dev_orth hK q0 q1 (fun h => hij (Prod.ext_iff.1 h).2) rfl

lemma integrable_dev_fold (t : Fin K) :
    Integrable (fun x => (∑ i : Fin b, dev K b q (t, i) x) ^ 2) (swLaw (Tup K b)) := by
  have mF : Measurable fun x => (∑ i : Fin b, dev K b q (t, i) x) ^ 2 := by
    have := fun i => measurable_dev (q := q) ((t, i) : Pt K b)
    fun_prop
  refine Integrable.of_bound mF.aestronglyMeasurable ((b * (mm K b + 1 + |mm K b * q - pp K b q|)) ^ 2)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have : |∑ i : Fin b, dev K b q (t, i) x| ≤ b * (mm K b + 1 + |mm K b * q - pp K b q|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => dev_bdd (t, i) x).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  gcongr

lemma near_eq (θ : ℝ) (x : Tup K b → ℝ) :
    θ * (∑ i, zHard K b q x i - K * b * pp K b q) - wsum (sw q) q θ mult x
      = -θ * ∑ t : Fin K, ∑ i : Fin b, dev K b q (t, i) x := by
  have h1 : ∑ E, mult E * (sw q (x E) - q) = ∑ i : Pt K b, (tot (sw q) (fam i) x - mm K b * q) := by
    rw [← sum_fam]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_fam, nsmul_eq_mul]
    rfl
  have h2 : ∑ t : Fin K, ∑ i : Fin b, dev K b q (t, i) x = ∑ i : Pt K b, dev K b q i x :=
    (Fintype.sum_prod_type (fun i : Pt K b => dev K b q i x)).symm
  unfold wsum
  rw [h1, h2]
  unfold dev zHard
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma zHard_near (hK : 2 ≤ K) (q0 : 0 ≤ q) (q1 : q ≤ 1) (θ : ℝ) :
    ∫ x, (θ * (∑ i, zHard K b q x i - K * b * pp K b q) - wsum (sw q) q θ mult x) ^ 2 ∂swLaw (Tup K b)
      ≤ θ ^ 2 * K ^ 2 * b * (mm K b * q) ^ 2 := by
  simp_rw [near_eq]
  have ptw : ∀ x, (-θ * ∑ t : Fin K, ∑ i : Fin b, dev K b q (t, i) x) ^ 2
      ≤ θ ^ 2 * (K * ∑ t : Fin K, (∑ i : Fin b, dev K b q (t, i) x) ^ 2) := fun x => by
    rw [mul_pow, neg_sq]
    have := sq_sum_le (Finset.univ : Finset (Fin K)) fun t => ∑ i : Fin b, dev K b q (t, i) x
    rw [Finset.card_univ, Fintype.card_fin] at this
    gcongr
  have iR : Integrable (fun x => θ ^ 2 * (K * ∑ t : Fin K, (∑ i : Fin b, dev K b q (t, i) x) ^ 2)) (swLaw (Tup K b)) :=
    ((integrable_finsetSum _ fun t _ => integrable_dev_fold t).const_mul _).const_mul _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) iR (Eventually.of_forall ptw)).trans ?_
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun t _ => integrable_dev_fold t]
  calc θ ^ 2 * (K * ∑ t : Fin K, ∫ x, (∑ i : Fin b, dev K b q (t, i) x) ^ 2 ∂swLaw (Tup K b))
      ≤ θ ^ 2 * (K * ∑ _t : Fin K, b * (mm K b * q) ^ 2) := by gcongr with t _; exact dev_fold hK q0 q1 t
    _ = _ := by simp; ring

end

end PriceOfTable.ZO
