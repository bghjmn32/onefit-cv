import Secret.NormHeight
/-! # Most hidden constants have bounded norms, uniformly in the dimension -/

open MeasureTheory ProbabilityTheory Finset
open NetPrice (gs dot)
open scoped ENNReal NNReal

namespace Secret

/-- Some coordinates of a standard normal vector, picked by an injective map. -/
theorem gs_comp {ι H : Type} [Fintype ι] [Fintype H] {e : ι → H} (he : Function.Injective e) :
    (gs H).map (fun y i => y (e i)) = gs ι := by
  classical
  have h := NetPrice.map_dot_eq (ι := H) (ι' := ι) (fun i : ι => fun j => if j = e i then (1 : ℝ) else 0)
    (fun i : ι => fun j => if j = i then (1 : ℝ) else 0) fun s t => by
      rw [NetPrice.dot_single, NetPrice.dot_single]
      by_cases hst : s = t
      · subst hst; simp
      · rw [ite_eq_right hst, ite_eq_right fun h => hst (he h)]
  simp only [NetPrice.dot_single] at h
  rw [h]
  exact Measure.map_id

/-- One height works for all dimensions and for every way of indexing the coefficients. -/
theorem form_tail {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η) : ∃ B : ℝ, 0 < B ∧ ∀ d : ℕ, 1 ≤ d → ∀ (H : Type) [Fintype H]
    (e : (Fin m → Fin d) → H), Function.Injective e →
      (gs H).real {y | ¬ ∀ v : Fin m → Fin d → ℝ, |sc d * ∑ J, y (e J) * ten v J| ≤ B * ∏ s, √(dot (v s) (v s))} ≤ η := by
  obtain ⟨B, hB, hBd⟩ := exists_height m hm hη
  refine ⟨B, hB, fun d hd H _ e he => ?_⟩
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hsub : {y : H → ℝ | ¬ ∀ v : Fin m → Fin d → ℝ, |sc d * ∑ J, y (e J) * ten v J| ≤ B * ∏ s, √(dot (v s) (v s))}
      ⊆ (fun (y : H → ℝ) J => y (e J)) ⁻¹' {Y | B * √(d : ℝ) ≤ ‖mform Y‖} := by
    intro y hy
    by_contra hcon
    refine hy fun v => ?_
    have hlt : ‖mform fun J => y (e J)‖ < B * √(d : ℝ) := not_le.1 hcon
    have h1 := (mform fun J => y (e J)).le_opNorm fun s => WithLp.toLp 2 (v s)
    rw [mform_apply, Real.norm_eq_abs] at h1
    have h2 : ∀ s, ‖(WithLp.toLp 2 (v s) : EuclideanSpace ℝ (Fin d))‖ = √(dot (v s) (v s)) := fun s => by
      rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (v s) : EuclideanSpace ℝ (Fin d))), ← dot_eq_norm_sq]
    have h3 : dot (ten v) (fun J => y (e J)) = ∑ J, y (e J) * ten v J := Finset.sum_congr rfl fun J _ => mul_comm _ _
    simp only [h2] at h1
    change |dot (ten v) fun J => y (e J)| ≤ _ at h1
    rw [h3] at h1
    have hP : 0 ≤ ∏ s, √(dot (v s) (v s)) := Finset.prod_nonneg fun s _ => Real.sqrt_nonneg _
    unfold sc
    rw [abs_mul, abs_of_pos (inv_pos.2 hsd), inv_mul_le_iff₀ hsd]
    calc _ ≤ _ := h1
      _ ≤ B * √(d : ℝ) * ∏ s, √(dot (v s) (v s)) := mul_le_mul_of_nonneg_right hlt.le hP
      _ = _ := by ring
  have hmeas : Measurable fun (y : H → ℝ) (J : Fin m → Fin d) => y (e J) := Measurable.of_eval fun J => measurable_pi_apply _
  calc _ ≤ (gs H).real ((fun (y : H → ℝ) J => y (e J)) ⁻¹' {Y | B * √(d : ℝ) ≤ ‖mform Y‖}) := measureReal_mono hsub
    _ ≤ ((gs H).map fun (y : H → ℝ) J => y (e J)).real {Y | B * √(d : ℝ) ≤ ‖mform Y‖} := by
        have : IsProbabilityMeasure ((gs H).map fun (y : H → ℝ) (J : Fin m → Fin d) => y (e J)) :=
          (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
        exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hmeas.aemeasurable _)
    _ ≤ η := by
        rw [gs_comp he]
        exact (norm_tail hm hd hB).trans (hBd d hd)

section Pieces
variable {K d : ℕ}

theorem sum_fin_two (F : Fin d → Fin d → ℝ) : ∑ J : Fin 2 → Fin d, F (J 0) (J 1) = ∑ i, ∑ j, F i j := by
  rw [← (finTwoArrowEquiv (Fin d)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_fin_one (F : Fin d → ℝ) : ∑ J : Fin 1 → Fin d, F (J 0) = ∑ i, F i := by
  rw [← (Equiv.funUnique (Fin 1) (Fin d)).symm.sum_comp]
  rfl

/-- A bound on a vector from the bound on the linear form it defines. -/
theorem sqrt_le_of_form {B : ℝ} (hB : 0 ≤ B) {g : Fin d → ℝ}
    (h : |sc d * ∑ J : Fin 1 → Fin d, g (J 0) * ten (fun _ i => sc d * g i) J| ≤ B * ∏ _s : Fin 1, √(dot (fun i => sc d * g i) fun i => sc d * g i)) :
    √(dot (fun i => sc d * g i) fun i => sc d * g i) ≤ B := by
  have e : sc d * ∑ J : Fin 1 → Fin d, g (J 0) * ten (fun _ i => sc d * g i) J = dot (fun i => sc d * g i) fun i => sc d * g i := by
    simp only [ten, Fin.prod_univ_one]
    rw [sum_fin_one fun i => g i * (sc d * g i), Finset.mul_sum]
    unfold dot
    exact Finset.sum_congr rfl fun i _ => by ring
  have h0 := NetPrice.dot_self_nonneg fun i => sc d * g i
  rw [e, Fin.prod_univ_one, abs_of_nonneg h0] at h
  set N := √(dot (fun i => sc d * g i) fun i => sc d * g i) with hN
  have h1 : N * N = dot (fun i => sc d * g i) fun i => sc d * g i := Real.mul_self_sqrt h0
  rw [← h1] at h
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  rcases hN0.eq_or_lt with h2 | h2
  · rw [← h2]; exact hB
  · exact le_of_mul_le_mul_right h h2

theorem bilin_le {B : ℝ} {g : Fin d → Fin d → ℝ} (w a : Fin d → ℝ)
    (h : ∀ v : Fin 2 → Fin d → ℝ, |sc d * ∑ J : Fin 2 → Fin d, g (J 0) (J 1) * ten v J| ≤ B * ∏ s, √(dot (v s) (v s))) :
    |sc d * ∑ i, ∑ j, g i j * (w i * a j)| ≤ B * (√(dot w w) * √(dot a a)) := by
  have h1 := h ![w, a]
  simp only [ten, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  rwa [sum_fin_two fun i j => g i j * (w i * a j)] at h1

end Pieces

theorem prior_fst (K d : ℕ) (S : Set (Hid K d → ℝ)) : (prior K d).real {h | h.1 ∈ S} ≤ (gs (Hid K d)).real S := by
  have h : (prior K d).map Prod.fst = gs (Hid K d) := measurePreserving_fst.map_eq
  have h1 := Measure.le_map_apply (μ := prior K d) measurable_fst.aemeasurable S
  rw [h] at h1
  exact ENNReal.toReal_mono (measure_ne_top _ _) h1

theorem prior_snd (K d : ℕ) (S : Set (Fin d → ℝ)) : (prior K d).real {h | h.2 ∈ S} ≤ (gs (Fin d)).real S := by
  have h : (prior K d).map Prod.snd = gs (Fin d) := measurePreserving_snd.map_eq
  have h1 := Measure.le_map_apply (μ := prior K d) measurable_snd.aemeasurable S
  rw [h] at h1
  exact ENNReal.toReal_mono (measure_ne_top _ _) h1

/-- **Norm block.** -/
theorem normBlock : NormBlock := by
  intro K hK ρ hρ
  have hη : 0 < ρ / (K + 4) := by positivity
  obtain ⟨B1, hB1, h1⟩ := form_tail (m := K) (by omega) hη
  obtain ⟨B2, hB2, h2⟩ := form_tail (m := 2) (by norm_num) hη
  obtain ⟨B3, hB3, h3⟩ := form_tail (m := 1) le_rfl hη
  set B := max B1 (max B2 B3) with hB
  have b1 : B1 ≤ B := le_max_left _ _
  have b2 : B2 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have b3 : B3 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, fun d hd => ?_⟩
  have t1 := fun l : Fin K => h1 d hd (Hid K d) (fun J => Sum.inl (l, J)) fun J J' h => (Prod.ext_iff.1 (Sum.inl.inj h)).2
  have t2 := h2 d hd (Hid K d) (fun J => Sum.inr (Sum.inl (J 0, J 1))) fun J J' h => by
    have h' := Prod.ext_iff.1 (Sum.inl.inj (Sum.inr.inj h))
    funext s; fin_cases s
    · exact h'.1
    · exact h'.2
  have t3 := h2 d hd (Hid K d) (fun J => Sum.inr (Sum.inr (Sum.inl (J 0, J 1)))) fun J J' h => by
    have h' := Prod.ext_iff.1 (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))
    funext s; fin_cases s
    · exact h'.1
    · exact h'.2
  have t4 := h3 d hd (Hid K d) (fun J => Sum.inr (Sum.inr (Sum.inr (J 0)))) fun J J' h => by
    have h' := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))
    funext s; fin_cases s
    exact h'
  have t5 := h3 d hd (Fin d) (fun J => J 0) fun J J' h => by
    funext s; fin_cases s
    exact h
  set S1 : Fin K → Set (Hid K d → ℝ) := fun l => {y | ¬ ∀ v : Fin K → Fin d → ℝ,
    |sc d * ∑ J, y (Sum.inl (l, J)) * ten v J| ≤ B1 * ∏ s, √(dot (v s) (v s))} with hS1
  set S2 : Set (Hid K d → ℝ) := {y | ¬ ∀ v : Fin 2 → Fin d → ℝ,
    |sc d * ∑ J : Fin 2 → Fin d, y (Sum.inr (Sum.inl (J 0, J 1))) * ten v J| ≤ B2 * ∏ s, √(dot (v s) (v s))} with hS2
  set S3 : Set (Hid K d → ℝ) := {y | ¬ ∀ v : Fin 2 → Fin d → ℝ,
    |sc d * ∑ J : Fin 2 → Fin d, y (Sum.inr (Sum.inr (Sum.inl (J 0, J 1)))) * ten v J| ≤ B2 * ∏ s, √(dot (v s) (v s))} with hS3
  set S4 : Set (Hid K d → ℝ) := {y | ¬ ∀ v : Fin 1 → Fin d → ℝ,
    |sc d * ∑ J : Fin 1 → Fin d, y (Sum.inr (Sum.inr (Sum.inr (J 0)))) * ten v J| ≤ B3 * ∏ s, √(dot (v s) (v s))} with hS4
  set S5 : Set (Fin d → ℝ) := {y | ¬ ∀ v : Fin 1 → Fin d → ℝ,
    |sc d * ∑ J : Fin 1 → Fin d, y (J 0) * ten v J| ≤ B3 * ∏ s, √(dot (v s) (v s))} with hS5
  have hsub : {h : Secrets K d | ¬ NormGood B h}
      ⊆ (⋃ l, {h | h.1 ∈ S1 l}) ∪ ({h | h.1 ∈ S2} ∪ ({h | h.1 ∈ S3} ∪ ({h | h.1 ∈ S4} ∪ {h | h.2 ∈ S5}))) := by
    intro h hh
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, hS1, hS2, hS3, hS4, hS5, not_not] at hcon
    obtain ⟨c1, c2, c3, c4, c5⟩ := hcon
    refine hh ⟨fun l v => (c1 l v).trans ?_, fun w a => ?_, fun w a => ?_, ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right b1 (Finset.prod_nonneg fun s _ => Real.sqrt_nonneg _)
    · exact (bilin_le (g := fun i j => h.1 (Sum.inr (Sum.inl (i, j)))) w a c2).trans
        (mul_le_mul_of_nonneg_right b2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    · exact (bilin_le (g := fun i j => h.1 (Sum.inr (Sum.inr (Sum.inl (i, j))))) w a c3).trans
        (mul_le_mul_of_nonneg_right b2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    · exact (sqrt_le_of_form hB3.le (g := fun i => h.1 (Sum.inr (Sum.inr (Sum.inr i)))) (c4 _)).trans b3
    · exact (sqrt_le_of_form hB3.le (g := h.2) (c5 _)).trans b3
  have u1 : (prior K d).real (⋃ l, {h : Secrets K d | h.1 ∈ S1 l}) ≤ K * (ρ / (K + 4)) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc _ ≤ ∑ _l : Fin K, ρ / (K + 4) := Finset.sum_le_sum fun l _ => (prior_fst K d (S1 l)).trans (t1 l)
      _ = _ := by simp
  have u2 := (prior_fst K d S2).trans t2
  have u3 := (prior_fst K d S3).trans t3
  have u4 := (prior_fst K d S4).trans t4
  have u5 := (prior_snd K d S5).trans t5
  have tot : (K : ℝ) * (ρ / (K + 4)) + (ρ / (K + 4) + (ρ / (K + 4) + (ρ / (K + 4) + ρ / (K + 4)))) = ρ := by
    field_simp; ring
  refine (measureReal_mono hsub).trans (le_trans ?_ tot.le)
  refine (measureReal_union_le _ _).trans (add_le_add u1 ?_)
  refine (measureReal_union_le _ _).trans (add_le_add u2 ?_)
  refine (measureReal_union_le _ _).trans (add_le_add u3 ?_)
  exact (measureReal_union_le _ _).trans (add_le_add u4 u5)

end Secret
