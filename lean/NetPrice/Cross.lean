import NetPrice.Stat
/-! # The easy side: the cross-fold covariance is `O(1/L)` -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace NetPrice
open PriceOfTable CVNet

section
variable {ι : Type*} [Fintype ι]

lemma bm_sin (s : ℝ) (c : ι → ℝ) : BM fun y : ι → ℝ => Real.sin (s * dot c y) :=
  ⟨by fun_prop, 1, fun y => Real.abs_sin_le_one _⟩

theorem integral_four (s : ℝ) (c c' k k' : ι → ℝ) (r r' π : ℝ) (h1 : dot c c = r + dot k k) (h2 : dot c' c' = r' + dot k' k')
    (h3 : dot c k' = π + dot k k') (h4 : dot k c' = π + dot k k') (h5 : dot c c' = 2 * π + dot k k') :
    ∫ y, (Real.sin (s * dot c y) - Real.sin (s * dot k y) * Real.exp (-(s ^ 2 * r / 2)))
        * (Real.sin (s * dot c' y) - Real.sin (s * dot k' y) * Real.exp (-(s ^ 2 * r' / 2))) ∂gs ι
      = Real.exp (-(s ^ 2 * (dot c c + dot c' c') / 2))
          * (2 * Real.sinh (s ^ 2 * (π + dot k k')) * (Real.cosh (s ^ 2 * π) - 1)) := by
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(s ^ 2 * r / 2)) := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = Real.exp (-(s ^ 2 * r' / 2)) := ⟨_, rfl⟩
  rw [← hE, ← hE']
  have e : ∀ y, (Real.sin (s * dot c y) - Real.sin (s * dot k y) * E) * (Real.sin (s * dot c' y) - Real.sin (s * dot k' y) * E')
      = (Real.sin (s * dot c y) * Real.sin (s * dot c' y) - E' * (Real.sin (s * dot c y) * Real.sin (s * dot k' y)))
        - (E * (Real.sin (s * dot k y) * Real.sin (s * dot c' y))
          - E * E' * (Real.sin (s * dot k y) * Real.sin (s * dot k' y))) := fun y => by ring
  have b1 := fun u v : ι → ℝ => (bm_sin s u).mul (bm_sin s v)
  have i1 : Integrable (fun y => Real.sin (s * dot c y) * Real.sin (s * dot c' y)) (gs ι) := (b1 c c').integrable
  have i2 : Integrable (fun y => E' * (Real.sin (s * dot c y) * Real.sin (s * dot k' y))) (gs ι) :=
    (b1 c k').integrable.const_mul _
  have i3 : Integrable (fun y => E * (Real.sin (s * dot k y) * Real.sin (s * dot c' y))) (gs ι) :=
    (b1 k c').integrable.const_mul _
  have i4 : Integrable (fun y => E * E' * (Real.sin (s * dot k y) * Real.sin (s * dot k' y))) (gs ι) :=
    (b1 k k').integrable.const_mul _
  have i5 : Integrable (fun y => Real.sin (s * dot c y) * Real.sin (s * dot c' y)
      - E' * (Real.sin (s * dot c y) * Real.sin (s * dot k' y))) (gs ι) := i1.sub i2
  have i6 : Integrable (fun y => E * (Real.sin (s * dot k y) * Real.sin (s * dot c' y))
      - E * E' * (Real.sin (s * dot k y) * Real.sin (s * dot k' y))) (gs ι) := i3.sub i4
  simp only [e]
  rw [integral_sub i5 i6, integral_sub i1 i2, integral_sub i3 i4, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sin_sin, integral_sin_sin, integral_sin_sin, integral_sin_sin, h3, h4, h5]
  obtain ⟨G, hG⟩ : ∃ G, G = Real.exp (-(s ^ 2 * (dot c c + dot c' c') / 2)) := ⟨_, rfl⟩
  have g1 : E' * Real.exp (-(s ^ 2 * (dot c c + dot k' k') / 2)) = G := by
    rw [hE', hG, ← Real.exp_add, h2]; congr 1; ring
  have g2 : E * Real.exp (-(s ^ 2 * (dot k k + dot c' c') / 2)) = G := by
    rw [hE, hG, ← Real.exp_add, h1]; congr 1; ring
  have g3 : E * E' * Real.exp (-(s ^ 2 * (dot k k + dot k' k') / 2)) = G := by
    rw [hE, hE', hG, ← Real.exp_add, ← Real.exp_add, h1, h2]; congr 1; ring
  have key := sinh_second (s ^ 2 * (π + dot k k')) (s ^ 2 * π)
  have a1 : s ^ 2 * (π + dot k k') + s ^ 2 * π = s ^ 2 * (2 * π + dot k k') := by ring
  have a2 : s ^ 2 * (π + dot k k') - s ^ 2 * π = s ^ 2 * dot k k' := by ring
  rw [a1, a2] at key
  rw [← hG, ← mul_assoc E', g1, ← mul_assoc E, g2, ← mul_assoc (E * E'), g3]
  linear_combination G * key

lemma four_le {s π c x : ℝ} (hx : 0 ≤ x) (h1 : |s ^ 2 * (π + c)| ≤ 1) (h2 : |s ^ 2 * π| ≤ 1) :
    |Real.exp (-x) * (2 * Real.sinh (s ^ 2 * (π + c)) * (Real.cosh (s ^ 2 * π) - 1))| ≤ 4 * (s ^ 2 * π) ^ 2 := by
  have a1 := abs_sinh_le h1
  have a2 := cosh_sub_one_le h2
  have a3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_two]
  have a4 : 2 * |Real.sinh (s ^ 2 * (π + c))| * |Real.cosh (s ^ 2 * π) - 1| ≤ 2 * 2 * (s ^ 2 * π) ^ 2 :=
    mul_le_mul (by linarith) a2 (abs_nonneg _) (by norm_num)
  have a5 : 0 ≤ 2 * |Real.sinh (s ^ 2 * (π + c))| * |Real.cosh (s ^ 2 * π) - 1| := by positivity
  calc _ ≤ 1 * (2 * |Real.sinh (s ^ 2 * (π + c))| * |Real.cosh (s ^ 2 * π) - 1|) := mul_le_mul_of_nonneg_right a3 a5
    _ ≤ _ := by linarith

end

section
variable {d K b : ℕ} {ι : Type*} [Fintype ι]

lemma dot_cU_two (α α' : Pt K b → ℝ) (cT : Pt K b → ι → ℝ) (s s' β g : ℝ) (p q : Pt K b) :
    dot (cU α cT s β g p) (cU α' cT s' β g q) = α p * α' q * dot (cT p) (cT q)
      + (s * s' * ide p q + (s + s') * (β * ((Lr K b)⁻¹ * dif p q)) + (β ^ 2 + g ^ 2) * ((Lr K b)⁻¹ ^ 2 * cnt p q)) := by
  rw [dot_sum_type, dot_sum_type]
  simp only [cU, Sum.elim_inl, Sum.elim_inr]
  rw [dot_smul_left, dot_smul_right]
  have e1 : dot (fun r => s * ide r p + β * ((Lr K b)⁻¹ * dif r p)) (fun r => s' * ide r q + β * ((Lr K b)⁻¹ * dif r q))
      = s * s' * ide p q + (s + s') * (β * ((Lr K b)⁻¹ * dif p q)) + β ^ 2 * ((Lr K b)⁻¹ ^ 2 * cnt p q) := by
    rw [dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left]
    have a1 : dot (fun r => ide r p) (fun r => s' * ide r q + β * ((Lr K b)⁻¹ * dif r q))
        = s' * ide p q + β * ((Lr K b)⁻¹ * dif p q) := by unfold dot; rw [sum_ide_mul]
    have a2 : dot (fun r => dif r p) (fun r => s' * ide r q + β * ((Lr K b)⁻¹ * dif r q))
        = s' * dif p q + β * ((Lr K b)⁻¹ * cnt p q) := by
      rw [dot_add_right, dot_smul_right, dot_smul_right, dot_smul_right]
      congr 2
      rw [dot_comm]; unfold dot; rw [sum_ide_mul, dif_comm]
    rw [a1, a2]; ring
  have e2 : dot (fun r => g * ((Lr K b)⁻¹ * dif r p)) (fun r => g * ((Lr K b)⁻¹ * dif r q))
      = g ^ 2 * ((Lr K b)⁻¹ ^ 2 * cnt p q) := by
    rw [dot_smul_left, dot_smul_left, dot_smul_right, dot_smul_right]; unfold dot cnt; ring
  rw [e1, e2]; ring

lemma cnt_nonneg (p q : Pt K b) : 0 ≤ cnt p q :=
  Finset.sum_nonneg fun r _ => mul_nonneg (by unfold dif; split_ifs <;> norm_num) (by unfold dif; split_ifs <;> norm_num)

lemma cnt_le (hK : 2 ≤ K) (p q : Pt K b) : cnt p q ≤ Lr K b := by
  rw [← sum_dif hK p]
  refine Finset.sum_le_sum fun r _ => ?_
  unfold dif; split_ifs <;> norm_num

theorem gs_join3 (ι ι' ι'' : Type*) [Fintype ι] [Fintype ι'] [Fintype ι''] :
    ((gs ι).prod ((gs ι').prod (gs ι''))).map
      (fun q => (Sum.elim q.1 (Sum.elim q.2.1 q.2.2) : ι ⊕ (ι' ⊕ ι'') → ℝ)) = gs (ι ⊕ (ι' ⊕ ι'')) := by
  have h2 := Measure.map_prod_map (gs ι) ((gs ι').prod (gs ι'')) measurable_id (measurable_join (ι := ι') (ι' := ι''))
  rw [Measure.map_id, gs_join] at h2
  rw [← gs_join (ι := ι) (ι' := ι' ⊕ ι''), h2, Measure.map_map measurable_join (measurable_id.prodMap measurable_join)]
  rfl

theorem integral_given_X (w : Pt K b → Fin d → ℝ) {Ψ : (Pt K b → ℝ) × ((Pt K b → ℝ) × (Pt K b → ℝ)) → ℝ} (hΨ : Measurable Ψ) :
    ∫ z, Ψ ((fun p => dot (w p) (z.1 p)), z.2) ∂(gaussCoord (Pt K b) (Fin d)).prod ((gs (Pt K b)).prod (gs (Pt K b)))
      = ∫ y : Pt K b ⊕ (Pt K b ⊕ Pt K b) → ℝ, Ψ ((fun p => √(dot (w p) (w p)) * y (Sum.inl p)),
          ((fun p => y (Sum.inr (Sum.inl p))), fun p => y (Sum.inr (Sum.inr p)))) ∂gs (Pt K b ⊕ (Pt K b ⊕ Pt K b)) := by
  have m1 : Measurable fun (X : Pt K b → Fin d → ℝ) (p : Pt K b) => dot (w p) (X p) :=
    Measurable.of_eval fun p => (measurable_dot _).comp (measurable_pi_apply p)
  have m2 : Measurable fun (N : Pt K b → ℝ) (p : Pt K b) => √(dot (w p) (w p)) * N p := by fun_prop
  have h1 := Measure.map_prod_map (gaussCoord (Pt K b) (Fin d)) ((gs (Pt K b)).prod (gs (Pt K b))) m1 measurable_id
  have h2 := Measure.map_prod_map (gs (Pt K b)) ((gs (Pt K b)).prod (gs (Pt K b))) m2 measurable_id
  rw [map_rowdot, h2] at h1
  have mj : Measurable fun q : (Pt K b → ℝ) × ((Pt K b → ℝ) × (Pt K b → ℝ)) =>
      (Sum.elim q.1 (Sum.elim q.2.1 q.2.2) : Pt K b ⊕ (Pt K b ⊕ Pt K b) → ℝ) :=
    measurable_join.comp (measurable_fst.prodMk (measurable_join.comp measurable_snd))
  have m3 : Measurable fun y : Pt K b ⊕ (Pt K b ⊕ Pt K b) → ℝ => (((fun p => √(dot (w p) (w p)) * y (Sum.inl p)),
      ((fun p => y (Sum.inr (Sum.inl p))), fun p => y (Sum.inr (Sum.inr p)))) :
        (Pt K b → ℝ) × ((Pt K b → ℝ) × (Pt K b → ℝ))) := by fun_prop
  have e3 := integral_map (μ := (gs (Pt K b)).prod ((gs (Pt K b)).prod (gs (Pt K b)))) mj.aemeasurable
    (f := fun y => Ψ ((fun p => √(dot (w p) (w p)) * y (Sum.inl p)),
      ((fun p => y (Sum.inr (Sum.inl p))), fun p => y (Sum.inr (Sum.inr p))))) (hΨ.comp m3).aestronglyMeasurable
  rw [gs_join3] at e3
  have e1 := integral_map (μ := (gaussCoord (Pt K b) (Fin d)).prod ((gs (Pt K b)).prod (gs (Pt K b))))
    (m1.prodMap measurable_id).aemeasurable (f := Ψ) hΨ.aestronglyMeasurable
  have e2 := integral_map (μ := (gs (Pt K b)).prod ((gs (Pt K b)).prod (gs (Pt K b))))
    (m2.prodMap measurable_id).aemeasurable (f := Ψ) hΨ.aestronglyMeasurable
  rw [h1] at e2
  exact (e1.symm.trans e2).trans e3.symm

lemma uG_false (pm : Pm) (X X' : Pt K b → Fin d → ℝ) (n : (Pt K b → ℝ) × (Pt K b → ℝ)) (p : Pt K b) :
    uG pm false ((X, X'), n) p = pm.a * dot (wv (pm.l * (Lr K b)⁻¹) X p.1) (X' p) + pm.s * n.1 p
      + tk p.1 (etaF pm false n) := rfl

lemma dot_cU_zero (β g : ℝ) (p : Pt K b) (y : Pt K b ⊕ (Pt K b ⊕ Pt K b) → ℝ) :
    dot (cU (fun _ => 0) cT0 0 β g p) y
      = tk p.1 (fun a => β * y (Sum.inr (Sum.inl a)) + g * y (Sum.inr (Sum.inr a))) := by
  have e : y = Sum.elim (fun r => y (Sum.inl r)) (Sum.elim (fun r => y (Sum.inr (Sum.inl r))) fun r => y (Sum.inr (Sum.inr r))) := by
    funext i; rcases i with i | i | i <;> rfl
  conv_lhs => rw [e]
  rw [dot_cU_apply]; ring

lemma dot_cU_full (α : Pt K b → ℝ) (s β g : ℝ) (p : Pt K b) (y : Pt K b ⊕ (Pt K b ⊕ Pt K b) → ℝ) :
    dot (cU α cT0 s β g p) y = α p * y (Sum.inl p) + s * y (Sum.inr (Sum.inl p))
      + tk p.1 (fun a => β * y (Sum.inr (Sum.inl a)) + g * y (Sum.inr (Sum.inr a))) := by
  have e : y = Sum.elim (fun r => y (Sum.inl r)) (Sum.elim (fun r => y (Sum.inr (Sum.inl r))) fun r => y (Sum.inr (Sum.inr r))) := by
    funext i; rcases i with i | i | i <;> rfl
  conv_lhs => rw [e]
  rw [dot_cU_apply, dot_cT0_apply]

lemma Fp_false (om : ℝ) (pm : Pm) (X : Pt K b → Fin d → ℝ) (z : (Pt K b → Fin d → ℝ) × ((Pt K b → ℝ) × (Pt K b → ℝ)))
    (p : Pt K b) : Fp om pm false p ((X, z.1), z.2)
      = sl om (pm.a * dot (wv (pm.l * (Lr K b)⁻¹) X p.1) (z.1 p) + pm.s * z.2.1 p
          + tk p.1 (fun a => pm.be false * z.2.1 a + pm.ga false * z.2.2 a))
        - sl om (tk p.1 (fun a => pm.be false * z.2.1 a + pm.ga false * z.2.2 a))
          * Real.exp (-(om ^ 2 * (pm.a ^ 2 * dot (wv (pm.l * (Lr K b)⁻¹) X p.1) (wv (pm.l * (Lr K b)⁻¹) X p.1) + pm.s ^ 2) / 2)) :=
  rfl

theorem inner_le (hK : 2 ≤ K) (hb : 1 ≤ b) {om : ℝ} (hom : 0 < om) (pm : Pm) {p q : Pt K b} (hpq : p.1 ≠ q.1)
    (h1 : om ^ 2 * (|pm.s * pm.be false| + (pm.be false ^ 2 + pm.ga false ^ 2)) ≤ Lr K b) (X : Pt K b → Fin d → ℝ) :
    |∫ z, Fp om pm false p ((X, z.1), z.2) * Fp om pm false q ((X, z.1), z.2)
        ∂(gaussCoord (Pt K b) (Fin d)).prod ((gs (Pt K b)).prod (gs (Pt K b)))|
      ≤ 4 * om ^ 2 * (pm.s * pm.be false) ^ 2 * (Lr K b)⁻¹ ^ 2 := by
  have hL := Lr_pos hK hb
  obtain ⟨β, hβ⟩ : ∃ β, β = pm.be false := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = pm.ga false := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Pt K b → Fin d → ℝ, w = fun p => wv (pm.l * (Lr K b)⁻¹) X p.1 := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : Pt K b → ℝ, α = fun p => pm.a * √(dot (w p) (w p)) := ⟨_, rfl⟩
  have hα2 : ∀ p, α p * α p = pm.a ^ 2 * dot (w p) (w p) := fun p => by
    rw [hα]; simp only
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (dot_self_nonneg _)]; ring
  let E : Pt K b → ℝ := fun p => Real.exp (-(om ^ 2 * (pm.a ^ 2 * dot (w p) (w p) + pm.s ^ 2) / 2))
  let Ψ : (Pt K b → ℝ) × ((Pt K b → ℝ) × (Pt K b → ℝ)) → ℝ := fun r =>
    (sl om (pm.a * r.1 p + pm.s * r.2.1 p + tk p.1 (fun a => β * r.2.1 a + g * r.2.2 a))
        - sl om (tk p.1 (fun a => β * r.2.1 a + g * r.2.2 a)) * E p)
      * (sl om (pm.a * r.1 q + pm.s * r.2.1 q + tk q.1 (fun a => β * r.2.1 a + g * r.2.2 a))
        - sl om (tk q.1 (fun a => β * r.2.1 a + g * r.2.2 a)) * E q)
  have mΨ : Measurable Ψ := by simp only [Ψ]; unfold tk; fun_prop
  have e1 : ∀ z : (Pt K b → Fin d → ℝ) × ((Pt K b → ℝ) × (Pt K b → ℝ)),
      Fp om pm false p ((X, z.1), z.2) * Fp om pm false q ((X, z.1), z.2) = Ψ ((fun p => dot (w p) (z.1 p)), z.2) := by
    intro z
    rw [Fp_false, Fp_false]
    simp only [Ψ, E]
    rw [hw, hβ, hg]
  simp only [e1]
  rw [integral_given_X w mΨ]
  let c : Pt K b → Pt K b ⊕ (Pt K b ⊕ Pt K b) → ℝ := fun p => cU α cT0 pm.s β g p
  let k : Pt K b → Pt K b ⊕ (Pt K b ⊕ Pt K b) → ℝ := fun p => cU (fun _ => 0) cT0 0 β g p
  have e2 : ∀ y : Pt K b ⊕ (Pt K b ⊕ Pt K b) → ℝ, Ψ ((fun p => √(dot (w p) (w p)) * y (Sum.inl p)),
      ((fun p => y (Sum.inr (Sum.inl p))), fun p => y (Sum.inr (Sum.inr p))))
      = (om ^ 2)⁻¹ * ((Real.sin (om * dot (c p) y) - Real.sin (om * dot (k p) y) * E p)
          * (Real.sin (om * dot (c q) y) - Real.sin (om * dot (k q) y) * E q)) := by
    intro y
    have a1 : ∀ p, dot (k p) y = tk p.1 (fun a => β * y (Sum.inr (Sum.inl a)) + g * y (Sum.inr (Sum.inr a))) :=
      fun p => dot_cU_zero β g p y
    have a2 : ∀ p, dot (c p) y = α p * y (Sum.inl p) + pm.s * y (Sum.inr (Sum.inl p))
        + tk p.1 (fun a => β * y (Sum.inr (Sum.inl a)) + g * y (Sum.inr (Sum.inr a))) :=
      fun p => dot_cU_full α pm.s β g p y
    rw [a1, a1, a2, a2]
    simp only [Ψ]
    rw [hα]
    unfold sl
    field_simp
  simp only [e2]
  rw [integral_const_mul]
  obtain ⟨π, hπ⟩ : ∃ π, π = pm.s * β * (Lr K b)⁻¹ := ⟨_, rfl⟩
  have hne : p ≠ q := fun e => hpq (congrArg Prod.fst e)
  have d1 : dif p q = 1 := by unfold dif; simp [hpq]
  have d2 : ide p q = 0 := by unfold ide; simp [hne]
  have d3 : ∀ p : Pt K b, dif p p = 0 := fun p => by unfold dif; simp
  have d4 : ∀ p : Pt K b, ide p p = 1 := fun p => by unfold ide; simp
  have kk : ∀ p q, dot (k p) (k q) = (β ^ 2 + g ^ 2) * ((Lr K b)⁻¹ ^ 2 * cnt p q) := fun p q => by
    simp only [k]; rw [dot_cU_two]; ring
  have cc : ∀ p, dot (c p) (c p) = (pm.a ^ 2 * dot (w p) (w p) + pm.s ^ 2) + dot (k p) (k p) := fun p => by
    rw [kk]; simp only [c]; rw [dot_cU_two, dot_cT0, hα2, d3, d4]; ring
  have ck : dot (c p) (k q) = π + dot (k p) (k q) := by
    rw [kk]; simp only [c, k]; rw [dot_cU_two, d1, d2, hπ]; ring
  have kc : dot (k p) (c q) = π + dot (k p) (k q) := by
    rw [kk]; simp only [c, k]; rw [dot_cU_two, d1, d2, hπ]; ring
  have cq : dot (c p) (c q) = 2 * π + dot (k p) (k q) := by
    rw [kk]; simp only [c]; rw [dot_cU_two, dot_cT0, d1, d2, hπ]; ring
  have key := integral_four om (c p) (c q) (k p) (k q) _ _ π (cc p) (cc q) ck kc cq
  simp only [E]
  rw [key, kk]
  have hsβ : pm.s * pm.be false = pm.s * β := by rw [hβ]
  rw [hsβ, ← hβ, ← hg] at h1
  have hc0 := cnt_nonneg p q
  have hc1 := cnt_le hK p q
  have hA : 0 ≤ β ^ 2 + g ^ 2 := by positivity
  have b1 : |π| = |pm.s * β| * (Lr K b)⁻¹ := by rw [hπ, abs_mul, abs_of_pos (inv_pos.2 hL)]
  have b2 : |(β ^ 2 + g ^ 2) * ((Lr K b)⁻¹ ^ 2 * cnt p q)| ≤ (β ^ 2 + g ^ 2) * (Lr K b)⁻¹ := by
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hA
    calc (Lr K b)⁻¹ ^ 2 * cnt p q ≤ (Lr K b)⁻¹ ^ 2 * Lr K b := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (Lr K b)⁻¹ := by field_simp
  have b3 : om ^ 2 * (|pm.s * β| + (β ^ 2 + g ^ 2)) * (Lr K b)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hL]; exact h1
  have b4 : |om ^ 2 * (π + (β ^ 2 + g ^ 2) * ((Lr K b)⁻¹ ^ 2 * cnt p q))| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg om)]
    have := (abs_add_le π ((β ^ 2 + g ^ 2) * ((Lr K b)⁻¹ ^ 2 * cnt p q))).trans (add_le_add b1.le b2)
    refine (mul_le_mul_of_nonneg_left this (sq_nonneg om)).trans (le_trans (le_of_eq ?_) b3); ring
  have b5 : |om ^ 2 * π| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg om), b1]
    refine le_trans ?_ b3
    have : 0 ≤ om ^ 2 * (β ^ 2 + g ^ 2) * (Lr K b)⁻¹ := by positivity
    nlinarith
  have hx : 0 ≤ om ^ 2 * (dot (c p) (c p) + dot (c q) (c q)) / 2 := by
    have := dot_self_nonneg (c p); have := dot_self_nonneg (c q); positivity
  have fin := four_le hx b4 b5
  rw [abs_mul, abs_of_pos (by positivity : 0 < (om ^ 2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left fin (by positivity)).trans (le_of_eq ?_)
  rw [hπ, hsβ]; field_simp

lemma integral_fgM_split {G : Fg K b d → ℝ} (hG : BM G) :
    ∫ q, G q ∂fgM K b d = ∫ X, ∫ z, G ((X, z.1), z.2) ∂(gaussCoord (Pt K b) (Fin d)).prod ((gs (Pt K b)).prod (gs (Pt K b)))
      ∂gaussCoord (Pt K b) (Fin d) := by
  have h := (measurePreserving_prodAssoc (gaussCoord (Pt K b) (Fin d)) (gaussCoord (Pt K b) (Fin d))
    ((gs (Pt K b)).prod (gs (Pt K b)))).symm
  have h1 := h.integral_comp' (g := G)
  have hB : BM fun x : (Pt K b → Fin d → ℝ) × ((Pt K b → Fin d → ℝ) × ((Pt K b → ℝ) × (Pt K b → ℝ))) =>
      G (MeasurableEquiv.prodAssoc.symm x) := hG.comp (MeasurableEquiv.measurable _)
  rw [integral_prod _ hB.integrable] at h1
  exact h1.symm

theorem integral_J_easy (hK : 2 ≤ K) (hb : 1 ≤ b) {om : ℝ} (hom : 0 < om) (tau : ℝ) (t : ℕ) (pm : Pm) {p q : Pt K b}
    (hpq : p.1 ≠ q.1) (h1 : om ^ 2 * (|pm.s * pm.be false| + (pm.be false ^ 2 + pm.ga false ^ 2)) ≤ Lr K b) :
    |∫ x, ((oneSpec om tau d K b).toCV (t + 1)).J (popn pm false d) x p ∅
        * ((oneSpec om tau d K b).toCV (t + 1)).J (popn pm false d) x q ∅ ∂sampleLaw K b (popn pm false d)|
      ≤ 4 * om ^ 2 * (pm.s * pm.be false) ^ 2 * (Lr K b)⁻¹ ^ 2 := by
  have hJ := fun (f : Fl K b d) p => J_smp hom tau t pm false f p
  generalize (oneSpec om tau d K b).toCV (t + 1) = A at hJ ⊢
  have hne : p ≠ q := fun e => hpq (congrArg Prod.fst e)
  have mF := (A.measurable_J (popn pm false d) p ∅).mul (A.measurable_J (popn pm false d) q ∅)
  have bF := fun p => bm_Fp (d := d) (K := K) (b := b) hom pm false p
  have bG : BM fun r : Fg K b d × (Pt K b → Bool) =>
      (Fp om pm false p r.1 + tau * Witness.sgn (r.2 p)) * (Fp om pm false q r.1 + tau * Witness.sgn (r.2 q)) :=
    (((bF p).comp measurable_fst).add (((bm_sgn p).comp measurable_snd).const_mul tau)).mul
      (((bF q).comp measurable_fst).add (((bm_sgn q).comp measurable_snd).const_mul tau))
  have e1 := integral_smp (d := d) pm false mF bG.1 fun f => by
    show A.J _ _ p ∅ * A.J _ _ q ∅ = _
    rw [hJ, hJ]
  have e2 : ∀ y y' : ℝ, ∫ v, (y + tau * Witness.sgn (v p)) * (y' + tau * Witness.sgn (v q)) ∂coins K b = y * y' := by
    intro y y'
    have e : ∀ v : Pt K b → Bool, (y + tau * Witness.sgn (v p)) * (y' + tau * Witness.sgn (v q))
        = y * y' + (tau * y' * Witness.sgn (v p) + (tau * y * Witness.sgn (v q) + tau ^ 2 * (Witness.sgn (v p) * Witness.sgn (v q)))) :=
      fun v => by ring
    have i1 : Integrable (fun v : Pt K b → Bool => tau * y' * Witness.sgn (v p)) (coins K b) := (bm_sgn p).integrable.const_mul _
    have i2 : Integrable (fun v : Pt K b → Bool => tau * y * Witness.sgn (v q)) (coins K b) := (bm_sgn q).integrable.const_mul _
    have i3 : Integrable (fun v : Pt K b → Bool => tau ^ 2 * (Witness.sgn (v p) * Witness.sgn (v q))) (coins K b) :=
      ((bm_sgn p).mul (bm_sgn q)).integrable.const_mul _
    have i4 : Integrable (fun v : Pt K b → Bool => tau * y * Witness.sgn (v q) + tau ^ 2 * (Witness.sgn (v p) * Witness.sgn (v q)))
        (coins K b) := i2.add i3
    have i5 : Integrable (fun v : Pt K b → Bool => tau * y' * Witness.sgn (v p)
        + (tau * y * Witness.sgn (v q) + tau ^ 2 * (Witness.sgn (v p) * Witness.sgn (v q)))) (coins K b) := i1.add i4
    simp only [e]
    rw [integral_add (integrable_const _) i5, integral_add i1 i4, integral_add i2 i3, integral_const, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_sgn, integral_sgn, integral_sgn_mul, ite_eq_right hne]
    simp
  have e3 : ∫ x, A.J (popn pm false d) x p ∅ * A.J (popn pm false d) x q ∅ ∂sampleLaw K b (popn pm false d)
      = ∫ r, Fp om pm false p r * Fp om pm false q r ∂fgM K b d := by
    refine e1.trans ?_
    rw [integral_prod _ bG.integrable]
    simp only [e2]
  rw [e3, integral_fgM_split ((bF p).mul (bF q)), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 4 * om ^ 2 * (pm.s * pm.be false) ^ 2 * (Lr K b)⁻¹ ^ 2)
    (ae_of_all _ fun X => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs]; exact inner_le hK hb hom pm hpq h1 X
  · rw [probReal_univ, mul_one]

lemma abs_phi_le {om : ℝ} (hom : 0 < om) (tau : ℝ) (t : ℕ) (x : Pt K b → Zs d) (k : Fin K) (B : Finset (Pt K b)) (ζ : Zs d) :
    |((oneSpec om tau d K b).toCV (t + 1)).φ x k B ζ| ≤ 1 / om + |tau| := by
  have h1 : ((oneSpec om tau d K b).toCV (t + 1)).φ x k B ζ = (oneSpec om tau d K b).phi (t + 1) x k B ζ := rfl
  rw [h1, spec_phi]
  refine (abs_add_le _ _).trans (add_le_add (abs_sl_le hom _) ?_)
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sgn_le _)

theorem Cn_easy_le (hK : 2 ≤ K) (hb : 1 ≤ b) {om : ℝ} (hom : 0 < om) (tau : ℝ) (t : ℕ) (pm : Pm)
    (h1 : om ^ 2 * (|pm.s * pm.be false| + (pm.be false ^ 2 + pm.ga false ^ 2)) ≤ Lr K b) :
    |((oneSpec om tau d K b).toCV (t + 1)).Cn (popn pm false d)| ≤ 4 * om ^ 2 * (pm.s * pm.be false) ^ 2 / Lr K b := by
  have hM := abs_phi_le (d := d) (K := K) (b := b) hom tau t
  have hJ := fun p q (hpq : p.1 ≠ q.1) => integral_J_easy (d := d) (K := K) (b := b) hK hb hom tau t pm (p := p) (q := q) hpq h1
  generalize (oneSpec om tau d K b).toCV (t + 1) = A at hM hJ ⊢
  have hn := nr_pos hK hb
  have hL := Lr_pos hK hb
  obtain ⟨V, hV⟩ : ∃ V, V = 4 * om ^ 2 * (pm.s * pm.be false) ^ 2 * (Lr K b)⁻¹ ^ 2 := ⟨_, rfl⟩
  rw [← hV] at hJ
  have h2 : ∀ p : Pt K b, |∑ q : Pt K b, (if p.1 = q.1 then 0 else
      ∫ x, A.dJ (popn pm false d) x p q ∅ * A.dJ (popn pm false d) x q p ∅ ∂sampleLaw K b (popn pm false d))| ≤ Lr K b * V := by
    intro p
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_dif hK p, Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases hpq : p.1 = q.1
    · simp [dif, hpq]
    · rw [ite_eq_right hpq, ← A.integral_J_mul_diff (popn pm false d) hM hpq]
      have : dif q p = 1 := by unfold dif; simp [Ne.symm hpq]
      rw [this, one_mul]; exact hJ p q hpq
  rw [A.Cn_eq (popn pm false d) hM, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => h2 p).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hV]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  field_simp

end
end NetPrice
