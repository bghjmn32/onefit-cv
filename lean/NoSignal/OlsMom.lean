import NoSignal.Ols

/-! Least squares: expectations over the features. -/

namespace NoSignal
open MeasureTheory ProbabilityTheory Finset NetPrice PolyPrice PriceOfTable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- resampling row `i`, the new row integrated first -/
lemma integral_split' (i : ι) {F : (ι → Fin p → ℝ) → ℝ} (hF : Mo (gaussCoord ι (Fin p)) F) :
    ∫ X, F X ∂gaussCoord ι (Fin p) =
      ∫ X, (∫ x, F (Function.update X i x) ∂gs (Fin p)) ∂gaussCoord ι (Fin p) := by
  have h : MeasurePreserving (fun q : (ι → Fin p → ℝ) × (Fin p → ℝ) => Function.update q.1 i q.2)
      ((gaussCoord ι (Fin p)).prod (gs (Fin p))) (gaussCoord ι (Fin p)) :=
    mp_update (S := ι) (gs (Fin p)) i
  have h1 := mp_int h hF.aes
  have h2 : Integrable (fun q : (ι → Fin p → ℝ) × (Fin p → ℝ) => F (Function.update q.1 i q.2))
      ((gaussCoord ι (Fin p)).prod (gs (Fin p))) := h.integrable_comp_of_integrable hF.int
  rw [← h1]
  exact integral_prod _ h2

lemma int_exG (S : Finset ι) (l m : Fin p) :
    Mo (gaussCoord ι (Fin p)) (fun X => exG S X l m) ∧
    ∫ X, exG S X l m ^ 2 ∂gaussCoord ι (Fin p) ≤ #S * m4 := by
  set d : ℝ := if l = m then 1 else 0 with hd
  have hm : Mo (gs (Fin p)) (fun z : Fin p → ℝ => z l * z m) := (mo_gs l).mul (mo_gs m)
  have hf : Mo (gs (Fin p)) (fun z : Fin p → ℝ => z l * z m - d) := hm.sub (Mo.const d)
  have i1 : ∫ z : Fin p → ℝ, z l * z m ∂gs (Fin p) = d := by
    have h := int_dot_mul (fun j : Fin p => if j = l then (1:ℝ) else 0)
      (fun j => if j = m then (1:ℝ) else 0)
    simp_rw [dot_single] at h
    rw [h]
  have i2 : ∫ z : Fin p → ℝ, (z l * z m) ^ 2 ∂gs (Fin p) ≤ m4 := by
    have h := int_dot_mul_sq_le (fun j : Fin p => if j = l then (1:ℝ) else 0)
      (fun j => if j = m then (1:ℝ) else 0)
    simp_rw [dot_single] at h
    simpa using h
  have i3 : ∫ z : Fin p → ℝ, (z l * z m - d) ∂gs (Fin p) = 0 := by
    rw [integral_sub hm.int (integrable_const _), i1]; simp
  have i4 : ∫ z : Fin p → ℝ, (z l * z m - d) ^ 2 ∂gs (Fin p) ≤ m4 := by
    have e : ∀ z : Fin p → ℝ, (z l * z m - d) ^ 2 =
        (z l * z m) ^ 2 - (2 * d * (z l * z m) - d ^ 2) := fun z => by ring
    simp_rw [e]
    rw [integral_sub (hm.pow 2).int ((hm.cmul (2 * d)).sub (Mo.const (d ^ 2))).int,
      integral_sub (hm.cmul (2 * d)).int (integrable_const _), integral_const_mul, i1]
    simp only [integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg d]
  refine ⟨Mo.sum S fun j => ((mo_gc j l).mul (mo_gc j m)).sub (Mo.const d), ?_⟩
  have h := iid_sum_sq hf S
  rw [i3] at h
  have h2 : ∫ X, exG S X l m ^ 2 ∂gaussCoord ι (Fin p) =
      ∫ X, (∑ j ∈ S, (fun z : Fin p → ℝ => z l * z m - d) (X j)) ^ 2 ∂gaussCoord ι (Fin p) := rfl
  rw [h2, h]
  have h3 : (0:ℝ) ≤ #S := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_left i4 h3
  linarith

lemma int_fro (S : Finset ι) :
    Mo (gaussCoord ι (Fin p)) (fun X => fro S X) ∧
    ∫ X, fro S X ∂gaussCoord ι (Fin p) ≤ (p:ℝ) ^ 2 * (#S * m4) := by
  have e : ∀ X : ι → Fin p → ℝ, fro S X = ∑ l, ∑ m, exG S X l m ^ 2 := fun X => by
    unfold fro dot; exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => (sq _).symm
  have hm : Mo (gaussCoord ι (Fin p)) (fun X => ∑ l, ∑ m, exG S X l m ^ 2) :=
    Mo.sum univ fun l => Mo.sum univ fun m => (int_exG S l m).1.pow 2
  refine ⟨Mo.congr' hm fun X => (e X).symm, ?_⟩
  simp_rw [e]
  rw [integral_finsetSum _ fun l _ => (Mo.sum univ fun m => (int_exG S l m).1.pow 2).int]
  calc _ ≤ ∑ _l : Fin p, ∑ _m : Fin p, (#S * m4 : ℝ) := by
        refine sum_le_sum fun l _ => ?_
        rw [integral_finsetSum _ fun m _ => ((int_exG S l m).1.pow 2).int]
        exact sum_le_sum fun m _ => (int_exG S l m).2
    _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma int_exV {i : ι} {S : Finset ι} (hi : i ∉ S) :
    Mo (gaussCoord ι (Fin p)) (fun X => dot (exV S X (X i)) (exV S X (X i))) ∧
    ∫ X, dot (exV S X (X i)) (exV S X (X i)) ∂gaussCoord ι (Fin p) =
      ∫ X, fro S X ∂gaussCoord ι (Fin p) := by
  have hm1 : ∀ l, Mo (gaussCoord ι (Fin p)) (fun X => exV S X (X i) l) := fun l =>
    Mo.sum univ fun m => (int_exG S l m).1.mul (mo_gc i m)
  have hm : Mo (gaussCoord ι (Fin p)) (fun X => dot (exV S X (X i)) (exV S X (X i))) :=
    Mo.sum univ fun l => (hm1 l).mul (hm1 l)
  refine ⟨hm, ?_⟩
  rw [integral_split' i hm]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  show ∫ x, dot (exV S (Function.update X i x) (Function.update X i x i))
    (exV S (Function.update X i x) (Function.update X i x i)) ∂gs (Fin p) = fro S X
  have hG : ∀ x l, exG S (Function.update X i x) l = exG S X l := by
    intro x l; funext m; unfold exG
    refine sum_congr rfl fun j hj => ?_
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    rw [Function.update_of_ne hne]
  have e : ∀ x : Fin p → ℝ, dot (exV S (Function.update X i x) (Function.update X i x i))
      (exV S (Function.update X i x) (Function.update X i x i)) = ∑ l, dot (exG S X l) x ^ 2 := by
    intro x
    rw [Function.update_self]
    show ∑ l, dot (exG S (Function.update X i x) l) x * dot (exG S (Function.update X i x) l) x = _
    exact sum_congr rfl fun l _ => by rw [hG, sq]
  simp_rw [e]
  rw [integral_finsetSum _ fun l _ => ((mo_dot (exG S X l)).pow 2).int]
  simp_rw [integral_dot_sq]; rfl

/-- average over the labels of the squared length of the label-weighted sum -/
lemma int_avg_vS (S : Finset ι) :
    Mo (gaussCoord ι (Fin p)) (fun X => avg fun s : ι → Bool =>
      dot (vS S X fun j => sg (s j)) (vS S X fun j => sg (s j))) ∧
    ∫ X, avg (fun s : ι → Bool => dot (vS S X fun j => sg (s j)) (vS S X fun j => sg (s j)))
      ∂gaussCoord ι (Fin p) = #S * p := by
  have mF := fun s : ι → Bool => int_vS_sq (p := p) S fun j => sg (s j)
  refine ⟨?_, ?_⟩
  · refine Mo.congr' ((Mo.sum univ fun s => (mF s).1).cmul (1 / 2 ^ Fintype.card ι)) fun X => ?_
    unfold avg; ring
  · have e : ∫ X, avg (fun s : ι → Bool => dot (vS S X fun j => sg (s j)) (vS S X fun j => sg (s j)))
        ∂gaussCoord ι (Fin p) = avg fun s : ι → Bool => ∫ X, dot (vS S X fun j => sg (s j))
          (vS S X fun j => sg (s j)) ∂gaussCoord ι (Fin p) := by
      unfold avg
      rw [integral_div, integral_finsetSum _ fun s _ => (mF s).1.int]
    rw [e]
    have h1 : ∀ s : ι → Bool, ∫ X, dot (vS S X fun j => sg (s j)) (vS S X fun j => sg (s j))
        ∂gaussCoord ι (Fin p) = #S * p := by
      intro s; rw [(mF s).2]; simp
    simp_rw [h1]; exact avg_const _

end NoSignal
