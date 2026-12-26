import OneFit.ARate
import OneFit.APair
/-! # The reading for every data set and the target in mean

Without any bound on the deletion tables the reading is at most of the order `(b / h)²`. The second part turns the form of the
pair into the contribution of the pair, in mean over the data. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 cross unif pick emb pairForm pairTarget DeletionTablesUpTo keep cQ)

namespace OneFit
namespace BlkA

universe u

/-- The reciprocal of the slope. -/
theorem inv_slope {s M : ℝ} {b h : ℕ} (hs0 : 0 < s) (hM : 0 < M) (hb : 0 < b) (hh : 0 < h) :
    1 / slope s M b h = (1 + s) * M / s * ((b : ℝ) / h) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have h1 : (1 : ℝ) + s ≠ 0 := by positivity
  unfold slope base
  field_simp

/-- Constant of the bound for every data set. -/
noncomputable def crudeC (K : ℕ) (s M : ℝ) : ℝ := ((K : ℝ) - 1) * ((1 + s) * M / s) * (2 * M + 2 * M * (1 + s) / (1 - s))

/-- This constant is not negative. -/
theorem crudeC_nonneg {K : ℕ} {s M : ℝ} (hK : 1 ≤ K) (hs0 : 0 < s) (hs1 : s < 1) (hM : 0 < M) : 0 ≤ crudeC K s M := by
  have hK' : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h1 : 0 < 1 - s := by linarith
  unfold crudeC; positivity

/-- The reading of bounded losses, without any condition on the deletion tables. -/
theorem abs_reading_le {K b h : ℕ} {s M : ℝ} (hK : 1 ≤ K) (hs0 : 0 < s) (hs1 : s < 1) (hM : 0 < M) (hh : 0 < h) (hhb : h ≤ b)
    {old new back : Fin b → ℝ} (h1 : ∀ i, |old i| ≤ M) (h2 : ∀ i, |new i| ≤ M) (h3 : ∀ i, |back i| ≤ M) (D : Finset (Fin b)) :
    |reading s M K h old new back D| ≤ crudeC K s M * ((b : ℝ) / h) ^ 2 := by
  have hb : 0 < b := by omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hs2 : 0 < 1 - s := by linarith
  have hK' : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  set t : ℝ := (b : ℝ) / h with ht
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hh', one_mul]; exact_mod_cast hhb
  have hπ := base_pos (b := b) (h := h) hs0 hb hh
  have hγ := slope_pos (b := b) (h := h) hs0 hM hb hh
  have ave : ∀ F : Fin b → ℝ, (∀ i, |F i| ≤ M) → |(∑ i, F i) / b| ≤ M := fun F hF => by
    rw [abs_div, abs_of_pos hb', div_le_iff₀ hb']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hF i).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hq : 0 < (1 - s) * base s b h := mul_pos hs2 hπ
  have a3 : |(∑ i ∈ D, (back i - old i) / incl s M b h (old i)) / b| ≤ 2 * M * (1 + s) / (1 - s) * t := by
    have b1 : ∀ i, |(back i - old i) / incl s M b h (old i)| ≤ 2 * M / ((1 - s) * base s b h) := fun i => by
      have c1 := (incl_mem (b := b) (h := h) hs0 hM hb (h1 i)).1
      rw [abs_div, abs_of_pos (hq.trans_le c1)]
      exact div_le_div₀ (by positivity) ((abs_sub _ _).trans (by linarith [h1 i, h3 i])) hq c1
    have b2 : |∑ i ∈ D, (back i - old i) / incl s M b h (old i)| ≤ b * (2 * M / ((1 - s) * base s b h)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => b1 i).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := Finset.card_le_univ D
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    rw [abs_div, abs_of_pos hb', div_le_iff₀ hb']
    refine b2.trans (le_of_eq ?_)
    have h4 : (1 : ℝ) + s ≠ 0 := by positivity
    rw [ht]; unfold base; field_simp
  have a4 : |(∑ j, new j) / b - (∑ i, old i) / b - (∑ i ∈ D, (back i - old i) / incl s M b h (old i)) / b|
      ≤ (2 * M + 2 * M * (1 + s) / (1 - s)) * t := by
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (ave _ h2) (ave _ h1))) a3).trans ?_)
    have : M + M ≤ 2 * M * t := by nlinarith
    linarith
  have a5 : |-(((K : ℝ) - 1) / slope s M b h)| = ((K : ℝ) - 1) * ((1 + s) * M / s) * t := by
    rw [abs_neg, abs_of_nonneg (div_nonneg hK' hγ.le), div_eq_mul_one_div, inv_slope hs0 hM hb hh]; ring
  unfold reading
  rw [abs_mul, a5]
  calc _ ≤ ((K : ℝ) - 1) * ((1 + s) * M / s) * t * ((2 * M + 2 * M * (1 + s) / (1 - s)) * t) :=
        mul_le_mul_of_nonneg_left a4 (by positivity)
    _ = _ := by unfold crudeC; ring

section Learner
variable {Z : Type u} [MeasurableSpace Z] {K b h : ℕ} (A : CVNet.CVArray Z K b)

/-- The number `Ĉ₁` for every data set and every outcome of the uniform numbers. -/
theorem abs_Cone_le {s M : ℝ} (hK : 1 ≤ K) (hs0 : 0 < s) (hs1 : s < 1) (hM : 0 < M) (hh : 0 < h) (hhb : h ≤ b)
    (hA : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (k q : Fin K) (x : CVNet.Pt K b → Z) (t : Fin b → ℝ) :
    |Cone A s M h k q x t| ≤ crudeC K s M * ((b : ℝ) / h) ^ 2 :=
  abs_reading_le hK hs0 hs1 hM hh hhb (fun _ => hA x k _ _) (fun _ => hA x q _ _) (fun _ => hA x q _ _) _

/-- **The form of the pair against the contribution of the pair**, in mean over the data. -/
theorem pairForm_target {A : CVNet.CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P] {A₀ c₀ Cω ℓ : ℝ}
    (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h))
    (hK : 2 ≤ K) (hb : 2 ≤ b) (hh : 0 < h) (hC : 0 ≤ Cω) {k q : Fin K} (hkq : k ≠ q) :
    ∃ g : (CVNet.Pt K b → Z) → ℝ, CVNet.BM g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x ∈ T.good, |pairForm K (cross A x k q) (cross A x q k) - pairTarget A P k q| ≤ g x) ∧
      ∫ x, g x ∂CVNet.sampleLaw K b P
        ≤ (K : ℝ) * ((K : ℝ) - 1) / 2 * ((cQ K A₀ Cω + 1) / 2 * (ℓ ^ 2 / √((K : ℝ) * b))) + 20 * ((K : ℝ) - 1) * ℓ ^ 2 / b := by
  have T1 := T.toTables (by omega)
  have hA := T1.A₀_nonneg hK hb
  have hℓ : 0 ≤ ℓ := by linarith [T.one_le]
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have hb0 : 0 < b := by omega
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb0
  set κ : ℝ := (K : ℝ) * ((K : ℝ) - 1) / 2 with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; nlinarith
  set Q : (CVNet.Pt K b → Z) → ℝ := fun x => CVNet.Qform (CVNet.center ((keep A k q).delTable x)) with hQ
  set c' : ℝ := 20 * ((K : ℝ) - 1) * ℓ ^ 2 / b with hc'
  have hc0 : 0 ≤ c' := by
    have : 0 ≤ (K : ℝ) - 1 := by linarith
    positivity
  have htar : pairTarget A P k q = κ * (keep A k q).Cn P := EchoFit.pairTarget_eq hK hb0 A P hA T1.bdd hkq
  have T' := EchoFit.keepTables T1 hA k q
  have bW : CVNet.BM fun x => κ * |Q x - (keep A k q).Cn P| :=
    ((((keep A k q).bm_Qcenter T'.bdd).sub (CVNet.BM.const _)).abs).const_mul κ
  refine ⟨fun x => κ * |Q x - (keep A k q).Cn P| + c', bW.add (CVNet.BM.const c'), fun x => by positivity, ?_, ?_⟩
  · intro x hx
    have h1 := EchoFit.pairForm_sub_le (K := K) (by omega) hb hℓ (T.tame hb0 hx hkq) (T.tame hb0 hx hkq.symm)
    have h2 : κ * Q x = ((K : ℝ) - 1) / b * (((b : ℝ) / ((b : ℝ) - 1)) ^ 2 * EchoFit.twoSided (cross A x k q) (cross A x q k)) := by
      show κ * CVNet.Qform (CVNet.center ((keep A k q).delTable x)) = _
      rw [EchoFit.Qform_keep hb hkq x, hκ]
      field_simp
    rw [← h2] at h1
    have h3 : |pairForm K (cross A x k q) (cross A x q k) - pairTarget A P k q|
        ≤ |pairForm K (cross A x k q) (cross A x q k) - κ * Q x| + κ * |Q x - (keep A k q).Cn P| := by
      rw [htar, ← abs_of_nonneg hκ0, ← abs_mul, abs_of_nonneg hκ0]
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      congr 1; ring
    show _ ≤ κ * |Q x - (keep A k q).Cn P| + c'
    linarith
  · rw [integral_add bW.integrable (CVNet.BM.const c').integrable, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (EchoFit.integral_abs_Qkeep_sub_Cn T1 hK hb hC k q) hκ0) le_rfl

/-- The constant in the probability of the bad event cannot be negative. -/
theorem Cω_nonneg {A : CVNet.CVArray Z K b} {P : Measure Z} {A₀ c₀ Cω ℓ : ℝ} {m : ℕ} (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ m)
    (hK : 2 ≤ K) (hb : 2 ≤ b) : 0 ≤ Cω := by
  have h1 : 0 < (K : ℝ) * b := by
    have h2 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have h3 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    positivity
  have h4 := measureReal_nonneg.trans T.prob
  by_contra h5
  exact absurd h4 (not_le.mpr (div_neg_of_neg_of_pos (not_le.mp h5) (by positivity)))

end Learner

end BlkA
end OneFit
