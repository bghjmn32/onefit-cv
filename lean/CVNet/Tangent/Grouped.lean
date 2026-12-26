import CVNet.Tangent.OneStep
import CVNet.Group
/-! # Linearity of the tangent trajectory in the forcing -/

open MeasureTheory Finset

namespace CVNet
universe u

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}
namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- The curvature as a continuous linear operator. -/
noncomputable def tangL (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (t : ℕ) : Θ →L[ℝ] Θ :=
  (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ trainPts k G, S.wt k t s • ((ContinuousLinearMap.adjoint (S.read (x s))).comp
    ((fderiv ℝ (S.grad (x s)) (S.read (x s) (S.par x k ∅ t))).comp (S.read (x s))))

theorem tangL_apply (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (t : ℕ) (ϑ : Θ) :
    S.tangL x k G t ϑ = S.curv x k G t ϑ := by
  unfold tangL curv
  rw [smul_apply]
  congr 1
  exact map_sum (ContinuousLinearMap.apply ℝ Θ ϑ) _ _

theorem tang_tanF_succ (t : ℕ) : ∃ (𝓐 : Θ × Θ →L[ℝ] Θ × Θ) (𝓑 : Θ →L[ℝ] Θ × Θ),
    ∀ (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (f : ℕ → Θ),
      S.tanF w x k G f (t + 1) = 𝓐 (S.tanF w x k G f t)
        + 𝓑 (w • S.tangL x k G t (S.tanF w x k G f t).1 + f t) := by
  refine ⟨((S.keep t • ContinuousLinearMap.fst ℝ Θ Θ)
      - (S.lr t * S.mom t) • ContinuousLinearMap.snd ℝ Θ Θ).prod (S.mom t • ContinuousLinearMap.snd ℝ Θ Θ),
    ((-(S.lr t + S.ext t)) • ContinuousLinearMap.id ℝ Θ).prod (ContinuousLinearMap.id ℝ Θ),
    fun w x k G f => ?_⟩
  rw [tanF, tangL_apply]
  obtain ⟨g, hg⟩ : ∃ g, g = w • S.curv x k G t (S.tanF w x k G f t).1 + f t := ⟨_, rfl⟩
  simp only [← hg]
  refine Prod.ext ?_ ?_
  · change S.keep t • (S.tanF w x k G f t).1
        - S.lr t • (S.mom t • (S.tanF w x k G f t).2 + g) - S.ext t • g =
      (S.keep t • (S.tanF w x k G f t).1 - (S.lr t * S.mom t) • (S.tanF w x k G f t).2)
        + (-(S.lr t + S.ext t)) • g
    module
  · rfl

theorem tang_sum_tanF {ι : Type*} (A : Finset ι) (c : ι → ℝ) (w : ℝ) (x : Pt K b → Z) (k : Fin K)
    (G : Finset (Pt K b)) (f : ι → ℕ → Θ) (t : ℕ) :
    ∑ j ∈ A, c j • S.tanF w x k G (f j) t = S.tanF w x k G (fun t => ∑ j ∈ A, c j • f j t) t := by
  induction t with
  | zero =>
    have h : ∀ f : ℕ → Θ, S.tanF w x k G f 0 = 0 := fun f => rfl
    simp only [h, smul_zero, sum_const_zero]
  | succ t ih =>
    obtain ⟨𝓐, 𝓑, hrec⟩ := S.tang_tanF_succ t
    simp only [hrec, ← ih]
    rw [Prod.fst_sum]
    simp only [Prod.smul_fst, map_sum, map_add, map_smul, smul_add, sum_add_distrib, smul_sum, smul_comm w]

end GDSpec
end

variable {κ : Const}

theorem tang_sum_tan (I : Inst.{u} κ) (w : ℝ) (x : I.Ω) (k : Fin κ.K) (G : Finset (Pt κ.K I.b))
    (c : Pt κ.K I.b → ℝ) (t : ℕ) :
    ∑ j, c j • I.S.tan w x k G j t = I.S.tanF w x k G (fun t => ∑ j, c j • I.S.force x k t j) t :=
  I.S.tang_sum_tanF univ c w x k G (fun j t => I.S.force x k t j) t

theorem Inst.tang_grp_step (I : Inst.{u} κ) (k : Fin κ.K) (t : ℕ) (ht : t < κ.T) (G : Finset (Pt κ.K I.b)) {w : ℝ}
    (hw : |w| ≤ 3) (x : I.Ω) {ρ Q Tg : ℝ} (hL : (I.step x k t).Loc ∅ (I.X x) ρ Q) (c : Pt κ.K I.b → ℝ)
    (h : ‖∑ j, c j • I.S.tan w x k G j t‖ ≤ Tg * √(∑ j, c j ^ 2)) :
    ‖∑ j, c j • I.S.tan w x k G j (t + 1)‖ ≤
      (2 * κ.A ^ 2 * Tg + (I.L)⁻¹ * (2 * κ.A * (I.X x * Q * (3 * (I.X x * Tg) + 1)))) * √(∑ j, c j ^ 2) := by
  obtain ⟨𝓐, 𝓑, hA, hB, -, hrec⟩ := I.tang_lin k t ht
  have hA1 := κ.one_le_A
  have hX := I.X_nonneg x
  have hQ := hL.Q_nonneg
  have hL0 : 0 ≤ (I.L)⁻¹ := (inv_pos.2 I.L_pos).le
  rw [tang_sum_tan] at h ⊢
  rw [hrec, I.tang_curv_eq]
  obtain ⟨V, hV⟩ : ∃ V, V = I.S.tanF w x k G (fun t => ∑ j, c j • I.S.force x k t j) t := ⟨_, rfl⟩
  rw [← hV] at h ⊢
  have hf : ∑ j, c j • I.S.force x k t j = (I.L)⁻¹ • ∑ j, c j • (I.step x k t).tangF j := by
    rw [smul_sum]
    exact sum_congr rfl fun j _ => by rw [I.tang_force_eq, smul_comm]
  have e : w • (I.L)⁻¹ • (I.step x k t).tangC G V.1 + ∑ j, c j • I.S.force x k t j =
      (I.L)⁻¹ • (w • (I.step x k t).tangC G V.1 + ∑ j, c j • (I.step x k t).tangF j) := by
    rw [hf, smul_add, smul_comm w]
  simp only [e]
  rw [map_smul]
  refine (norm_lin_le 𝓐 𝓑 hA hB hL0 V _).trans ?_
  have h1 : ‖w • (I.step x k t).tangC G V.1‖ ≤ 3 * (I.X x * Q * (I.X x * (Tg * √(∑ j, c j ^ 2)))) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul hw ((StepD.tang_C_le hL G V.1).trans ?_) (norm_nonneg _) (by norm_num)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((norm_fst_le V).trans h) hX) (mul_nonneg hX hQ)
  have h2 := StepD.tang_f_grp hL c
  have h3 := (norm_add_le (w • (I.step x k t).tangC G V.1) (∑ j, c j • (I.step x k t).tangF j)).trans
    (add_le_add h1 h2)
  calc _ ≤ 2 * κ.A ^ 2 * (Tg * √(∑ j, c j ^ 2)) + (I.L)⁻¹ * (2 * κ.A *
        (3 * (I.X x * Q * (I.X x * (Tg * √(∑ j, c j ^ 2)))) + I.X x * Q * √(∑ j, c j ^ 2))) := by gcongr
    _ = _ := by ring

theorem tang_grp_dom (t : ℕ) (ht : t ≤ κ.T) :
    ∃ Tg : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) × {w : ℝ // |w| ≤ 3} → I.Ω → ℝ, Dom Tg (-1 / 2) ∧
      ∀ (I : Inst.{u} κ) (q : Fin κ.K × Finset (Pt κ.K I.b) × {w : ℝ // |w| ≤ 3}) (x : I.Ω),
        0 ≤ Tg I q x ∧ ∀ c : Pt κ.K I.b → ℝ,
          ‖∑ j, c j • I.S.tan q.2.2 x q.1 q.2.1 j t‖ ≤ Tg I q x * √(∑ j, c j ^ 2) := by
  induction t with
  | zero =>
    refine ⟨fun _ _ _ => 0, (Dom.npow (-1 / 2)).mono fun I i x => by simp, fun I q x => ⟨le_rfl, fun c => ?_⟩⟩
    have h : ∀ j, I.S.tan q.2.2 x q.1 q.2.1 j 0 = 0 := fun j => rfl
    simp [h]
  | succ t ih =>
    obtain ⟨Tg, hT, hTg⟩ := ih (by omega)
    obtain ⟨ρ, Q, dQ, hLoc⟩ := loc_dom.{u} (κ := κ) t (by omega)
    have dQ' := dQ.reindex
      (ι' := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × {w : ℝ // |w| ≤ 3}) fun I q => (q.1, ∅)
    have hA := κ.one_le_A
    have hH : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × {w : ℝ // |w| ≤ 3})
        (fun I q x => 3 * (I.X x * Tg I q x) + 1) (-1 / 2 + 1 / 2) :=
      (((X_dom'.mul hT).grp_const_mul 3).cast (by norm_num)).add ((Dom.const 1).cast (by norm_num))
    have p0 : ∀ (I : Inst.{u} κ) (q : Fin κ.K × Finset (Pt κ.K I.b) × {w : ℝ // |w| ≤ 3}) (x : I.Ω),
        0 ≤ I.X x * Q I (q.1, ∅) x * (3 * (I.X x * Tg I q x) + 1) := fun I q x => by
      have h1 := I.X_nonneg x
      have h2 := (hLoc I q.1 ∅ x).1
      have h3 := (hTg I q x).1
      positivity
    have pY : ∀ (I : Inst.{u} κ) (q : Fin κ.K × Finset (Pt κ.K I.b) × {w : ℝ // |w| ≤ 3}) (x : I.Ω),
        0 ≤ 2 * κ.A ^ 2 * Tg I q x + (I.L)⁻¹ * (2 * κ.A * (I.X x * Q I (q.1, ∅) x * (3 * (I.X x * Tg I q x) + 1))) :=
      fun I q x => by
        have h1 := p0 I q x
        have h3 := (hTg I q x).1
        have h4 : 0 ≤ (I.L)⁻¹ := (inv_pos.2 I.L_pos).le
        positivity
    refine ⟨fun I q x => 2 * κ.A ^ 2 * Tg I q x
      + (I.L)⁻¹ * (2 * κ.A * (I.X x * Q I (q.1, ∅) x * (3 * (I.X x * Tg I q x) + 1))), ?_, fun I q x => ⟨pY I q x, fun c => ?_⟩⟩
    · exact step_dom (V := Tg) (Q := fun I q x => Q I (q.1, ∅) x)
        (G := fun I q x => I.X x * Q I (q.1, ∅) x * (3 * (I.X x * Tg I q x) + 1))
        (H := fun I q x => 3 * (I.X x * Tg I q x) + 1) hT dQ' hH pY p0 (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    · exact I.tang_grp_step q.1 t (by omega) q.2.1 q.2.2.2 x (hLoc I q.1 ∅ x).2 c ((hTg I q x).2 c)

end CVNet
