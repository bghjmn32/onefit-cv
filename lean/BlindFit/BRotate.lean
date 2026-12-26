import BlindFit.BCols
/-! # What `r` combinations of the columns of the table reveal

The rows of `V` span a space with an orthonormal basis of at most `r` vectors, so the combinations of the columns that
belong to `V` are a fixed function of the orthonormal combinations. -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable NetPrice

namespace BlindFit
namespace BlkB
variable {d N r : ℕ}

/-- `r` vectors are combinations of at most `r` orthonormal vectors. -/
theorem exists_orthonormal_rows (V : Fin r → Fin N → ℝ) :
    ∃ (d : ℕ) (u : Fin d → Fin N → ℝ) (R : Fin r → Fin d → ℝ), d ≤ r ∧
      (∀ s t, ∑ c, u s c * u t c = if s = t then 1 else 0) ∧ ∀ s c, V s c = ∑ t, R s t * u t c := by
  set v : Fin r → EuclideanSpace ℝ (Fin N) := fun s => WithLp.toLp 2 (V s) with hv
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (Set.range v) with hW
  set e := stdOrthonormalBasis ℝ W with he
  have hd : Module.finrank ℝ W ≤ r := by
    have h := finrank_range_le_card (R := ℝ) v
    rwa [Fintype.card_fin] at h
  have hmem : ∀ s, v s ∈ W := fun s => Submodule.subset_span ⟨s, rfl⟩
  refine ⟨Module.finrank ℝ W, fun t c => (e t : EuclideanSpace ℝ (Fin N)) c, fun s t => e.repr ⟨v s, hmem s⟩ t, hd, ?_, ?_⟩
  · intro s t
    have h := e.inner_eq_ite s t
    rw [Submodule.coe_inner, PiLp.inner_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun c _ => by simp [mul_comm]
  · intro s c
    have h := congrArg (fun w : W => (w : EuclideanSpace ℝ (Fin N)) c) (e.sum_repr ⟨v s, hmem s⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [show V s c = v s c from rfl, ← h]
    simp

/-- The product over all independent coordinates: only the small block contributes. -/
theorem prod_sc {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∏ i : Idx d N, (√(1 - (sc ρ i ^ 2 - 1) ^ 2))⁻¹ = ((√(1 - ρ ^ 2))⁻¹) ^ (d * d) := by
  have e1 : ∀ q : Fin d × Fin d, (√(1 - (sc ρ (.inl q : Idx d N) ^ 2 - 1) ^ 2))⁻¹ = (√(1 - ρ ^ 2))⁻¹ := fun q => by
    simp only [sc, vr]
    split_ifs
    · rw [Real.sq_sqrt (by linarith)]; congr 3; ring
    · rw [Real.sq_sqrt (by linarith)]; congr 3; ring
  have e2 : ∀ q : Fin d × Fin N, (√(1 - (sc ρ (.inr q : Idx d N) ^ 2 - 1) ^ 2))⁻¹ = 1 := fun q => by simp [sc]
  rw [Fintype.prod_sum_type]
  simp only [e1, e2, Finset.prod_const, one_pow, mul_one, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

theorem sc_pos {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (i : Idx d N) : 0 < sc ρ i := by
  rcases i with q | q
  · simp only [sc, vr]
    split_ifs
    · exact Real.sqrt_pos.2 (by linarith)
    · exact Real.sqrt_pos.2 (by linarith)
  · simp [sc]

theorem sc_lt {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (i : Idx d N) : (sc ρ i ^ 2 - 1) ^ 2 < 1 := by
  rcases i with q | q
  · simp only [sc, vr]
    split_ifs
    · rw [Real.sq_sqrt (by linarith)]; nlinarith
    · rw [Real.sq_sqrt (by linarith)]; nlinarith
  · simp [sc]

theorem sc_zero (i : Idx d N) : sc 0 i = 1 := by
  rcases i with q | q
  · simp [sc, vr]
  · simp [sc]

/-- The independent coordinates at the correlation `ρ` and at the correlation zero. -/
theorem tvLe_sc {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) (h : 2 * ρ * d ≤ 1) :
    TVLe ((gs (Idx d N)).map fun z i => sc ρ i * z i) ((gs (Idx d N)).map fun z i => sc 0 i * z i) (1 / 5) := by
  have e : (gs (Idx d N)).map (fun z i => sc 0 i * z i) = gs (Idx d N) := by
    simp only [sc_zero, one_mul]
    exact Measure.map_id
  rw [e]
  have k := tvLe_scale_sharp (sc (d := d) (N := N) ρ) (sc_pos h0 (by linarith)) (sc_lt h0 (by linarith))
  rw [prod_sc h0 (by linarith)] at k
  exact k.mono (half_sqrt_le h0 h1 h)

/-- The orthonormal combinations of the columns at the correlation `ρ` and at the correlation zero. -/
theorem tvLe_cols {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) (h : 2 * ρ * d ≤ 1) (u : Fin d → Fin N → ℝ)
    (hu : ∀ s t, ∑ c, u s c * u t c = if s = t then 1 else 0) :
    TVLe ((tabLaw N ρ).map fun G (x : Fin d × Fin N) => ∑ c, u x.1 c * G x.2 c)
      ((tabLaw N 0).map fun G (x : Fin d × Fin N) => ∑ c, u x.1 c * G x.2 c) (1 / 5) := by
  rw [map_cols h0 (by linarith) u hu, map_cols le_rfl zero_le_one u hu]
  exact (tvLe_sc h0 h1 h).map (Measurable.of_eval fun x => measurable_dot _)

end BlkB

open BlkB in
/-- **What the models reveal.** Any `r` combinations of the columns of the table, given as whole vectors, have nearly the
same law whether the correlation is `ρ` or zero, when `2 ρ r ≤ 1`. -/
theorem blockSeen : BlockSeen := by
  intro N r ρ h0 h V
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have e : (fun (G : Tab N) (s : Fin 0) (a : Fin N) => ∑ c, V s c * G a c) = fun _ s => s.elim0 := by
      funext G s; exact s.elim0
    rw [e, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
    exact TVLe.refl _ (by norm_num)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : ρ ≤ 1 / 2 := by nlinarith
  obtain ⟨d, u, R, hd, hu, hV⟩ := exists_orthonormal_rows V
  have hd' : 2 * ρ * d ≤ 1 := by
    have : (d : ℝ) ≤ r := by exact_mod_cast hd
    nlinarith
  have k := tvLe_cols h0 h1 hd' u hu
  set F : (Fin d × Fin N → ℝ) → Fin r → Fin N → ℝ := fun z s a => ∑ t, R s t * z (t, a) with hF
  have mF : Measurable F := by unfold F; fun_prop
  have mu : Measurable (fun (G : Tab N) (x : Fin d × Fin N) => ∑ c, u x.1 c * G x.2 c) := by fun_prop
  have e : (fun (G : Tab N) (s : Fin r) (a : Fin N) => ∑ c, V s c * G a c)
      = F ∘ fun G x => ∑ c, u x.1 c * G x.2 c := by
    funext G s a
    simp only [hF, Function.comp, hV, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => by ring
  have k2 := k.map mF
  rwa [Measure.map_map mF mu, Measure.map_map mF mu, ← e] at k2

end BlindFit
