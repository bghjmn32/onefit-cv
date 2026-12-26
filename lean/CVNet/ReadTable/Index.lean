import CVNet.ReadTable.Measurable
/-! # Index sets for a design of sources -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

/-- Index of a source design. -/
structure SrcIx (I : Inst.{u} κ) where
  h : ℕ
  a : Fin κ.K → Finset (Fin I.b)
  w : ℝ
  all : Bool
  one_le : 1 ≤ h
  h_le : h ≤ I.b
  card_a : ∀ l, (a l).card = h
  hw : |w - 1| ≤ 2 * h / I.b

theorem tbl_mem_srcPts {K b : ℕ} {a : Fin K → Finset (Fin b)} {p : Pt K b} :
    p ∈ srcPts a ↔ p.2 ∈ a p.1 := by simp [srcPts]

theorem tbl_sum_src {K b : ℕ} {V : Type*} [AddCommMonoid V] (l : Fin K) (s : Finset (Fin b))
    (g : Pt K b → V) : (∑ p : Pt K b, if p.1 = l ∧ p.2 ∈ s then g p else 0) = ∑ j ∈ s, g (l, j) := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l (fun k _ hk => ?_) (fun h => absurd (mem_univ l) h)]
  · simp only [true_and]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp
  · exact Finset.sum_eq_zero fun i _ => by simp [hk]

theorem tbl_card_srcPts {K b : ℕ} (a : Fin K → Finset (Fin b)) :
    (srcPts a).card = ∑ l, (a l).card := by
  unfold srcPts
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext i; simp

theorem tbl_card_remSet {I : Inst.{u} κ} (q : SrcIx I) (l : Fin κ.K) :
    (remSet q.all q.a l).card ≤ κ.K * q.h := by
  have h1 : (remSet q.all q.a l).card ≤ (srcPts q.a).card := Finset.card_filter_le _ _
  rw [tbl_card_srcPts] at h1
  simpa [q.card_a] using h1

theorem tbl_mem_remSet {K b : ℕ} (all : Bool) (a : Fin K → Finset (Fin b)) (p : Pt K b)
    (hp : p ∈ srcPts a) : p ∈ remSet all a p.1 := by
  unfold remSet
  exact Finset.mem_filter.2 ⟨hp, Or.inr rfl⟩

/-- Index of the tangent trajectory built from a source design and a cross-fold pair (test point,
source). -/
def tbl_tanIx {I : Inst.{u} κ} (q : SrcIx I) (i j : Pt κ.K I.b) (hij : i.1 ≠ j.1)
    (hj : j ∈ srcPts q.a) : TanIx I where
  k := i.1
  j := j
  G := remSet q.all q.a j.1
  h := q.h
  w := q.w
  hj := hij.symm
  jG := tbl_mem_remSet q.all q.a j hj
  one_le := q.one_le
  h_le := q.h_le
  card_le := tbl_card_remSet q j.1
  hw := q.hw

namespace SrcIx
variable {I : Inst.{u} κ} (q : SrcIx I)

include q in
theorem tbl_b_pos : (0 : ℝ) < I.b := by exact_mod_cast lt_of_lt_of_le one_pos (q.one_le.trans q.h_le)

theorem tbl_h_pos : (0 : ℝ) < q.h := by exact_mod_cast q.one_le

theorem tbl_ratio_pos : (0 : ℝ) < (q.h : ℝ) / I.b := div_pos q.tbl_h_pos q.tbl_b_pos

theorem tbl_ratio_le_one : (q.h : ℝ) / I.b ≤ 1 :=
  (div_le_one q.tbl_b_pos).2 (by exact_mod_cast q.h_le)

theorem tbl_sqrt_ratio_pos : 0 < √((q.h : ℝ) / I.b) := Real.sqrt_pos.2 q.tbl_ratio_pos

theorem tbl_sqrt_ratio_le_one : √((q.h : ℝ) / I.b) ≤ 1 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt q.tbl_ratio_le_one

theorem tbl_inv_sqrt_ratio_le : (√((q.h : ℝ) / I.b))⁻¹ ≤ √I.n := by
  rw [← Real.sqrt_inv, inv_div]
  refine Real.sqrt_le_sqrt ?_
  have hb := q.tbl_b_pos
  have h1 : (1 : ℝ) ≤ q.h := by exact_mod_cast q.one_le
  have h2 : (I.b : ℝ) / q.h ≤ I.b := div_le_self hb.le h1
  have hK : (1 : ℝ) ≤ κ.K := by exact_mod_cast one_le_two.trans κ.two_le_K
  refine h2.trans ?_
  unfold Inst.n
  nlinarith

theorem tbl_abs_w_le : |q.w| ≤ 3 := by
  have h1 := q.hw
  have h2 : 2 * (q.h : ℝ) / I.b ≤ 2 := by
    have := q.tbl_ratio_le_one
    calc 2 * (q.h : ℝ) / I.b = 2 * ((q.h : ℝ) / I.b) := by ring
      _ ≤ 2 := by linarith
  have h3 : |q.w| ≤ |q.w - 1| + |(1 : ℝ)| := by
    have := abs_add_le (q.w - 1) 1
    rwa [sub_add_cancel] at this
  rw [abs_one] at h3
  linarith

end SrcIx

end CVNet
