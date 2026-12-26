import CVNet.Reading.Baseline
import CVNet.Reading.WeightedAverage
import CVNet.Tangent.Adjoint
/-! # Foldwise reading: identities and stability of the tangent trajectory -/

open MeasureTheory Finset

namespace CVNet
universe u v

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}
namespace GDSpec
variable (S : GDSpec Z Θ E K b)

theorem tanF_change (S' : GDSpec Z Θ E K b) (h1 : S'.keep = S.keep) (h2 : S'.mom = S.mom) (h3 : S'.lr = S.lr)
    (h4 : S'.ext = S.ext) (x : Pt K b → Z) (k : Fin K) (G G' : Finset (Pt K b)) (f : ℕ → Θ) (t : ℕ) :
    S'.tanF 1 x k G' f t = S.tanF 1 x k G (fun u => f u
      + (S'.curv x k G' u (S'.tanF 1 x k G' f u).1 - S.curv x k G u (S'.tanF 1 x k G' f u).1)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [tanF, tanF, ← ih, h1, h2, h3, h4]
    obtain ⟨V, hV⟩ : ∃ V, V = S'.tanF 1 x k G' f t := ⟨_, rfl⟩
    simp only [← hV]
    have e : (1 : ℝ) • S'.curv x k G' t V.1 + f t
        = (1 : ℝ) • S.curv x k G t V.1 + (f t + (S'.curv x k G' t V.1 - S.curv x k G t V.1)) := by
      rw [one_smul, one_smul]; abel
    rw [e]

theorem tanF_sub (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (f g : ℕ → Θ) (t : ℕ) :
    S.tanF w x k G f t - S.tanF w x k G g t = S.tanF w x k G (fun u => f u - g u) t := by
  induction t with
  | zero => exact sub_self _
  | succ t ih =>
    obtain ⟨𝓐, 𝓑, hrec⟩ := S.tang_tanF_succ t
    simp only [hrec, ← ih]
    simp only [Prod.fst_sub, map_add, map_sub, map_smul, smul_sub]
    abel

end GDSpec
end

variable {κ : Const}

theorem Inst.tanF_step_le (I : Inst.{u} κ) (k : Fin κ.K) (t : ℕ) (ht : t < κ.T) (x : I.Ω) {ρ Q : ℝ}
    (hL : (I.step x k t).Loc ∅ (I.X x) ρ Q) (G : Finset (Pt κ.K I.b)) (f : ℕ → I.Θ) :
    ‖I.S.tanF 1 x k G f (t + 1)‖ ≤
      (2 * κ.A ^ 2 + 2 * κ.A * ((I.L)⁻¹ * (I.X x * (Q * I.X x)))) * ‖I.S.tanF 1 x k G f t‖ + 2 * κ.A * ‖f t‖ := by
  obtain ⟨𝓐, 𝓑, hA, hB, -, hrec⟩ := I.tang_lin k t ht
  have hA1 := κ.one_le_A
  have hX := I.X_nonneg x
  have hQ := hL.Q_nonneg
  have hL0 : 0 ≤ (I.L)⁻¹ := (inv_pos.2 I.L_pos).le
  rw [hrec, one_smul, I.tang_curv_eq]
  obtain ⟨V, hV⟩ : ∃ V, V = I.S.tanF 1 x k G f t := ⟨_, rfl⟩
  rw [← hV]
  have h1 : ‖(I.L)⁻¹ • (I.step x k t).tangC G V.1‖ ≤ (I.L)⁻¹ * (I.X x * (Q * I.X x)) * ‖V‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hL0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((StepD.tang_C_le hL G V.1).trans ?_) hL0
    calc I.X x * Q * (I.X x * ‖V.1‖) ≤ I.X x * Q * (I.X x * ‖V‖) := by
          have := norm_fst_le V
          gcongr
      _ = _ := by ring
  calc ‖𝓐 V + 𝓑 ((I.L)⁻¹ • (I.step x k t).tangC G V.1 + f t)‖
      ≤ ‖𝓐 V‖ + ‖𝓑 ((I.L)⁻¹ • (I.step x k t).tangC G V.1 + f t)‖ := norm_add_le _ _
    _ ≤ 2 * κ.A ^ 2 * ‖V‖ + 2 * κ.A * ((I.L)⁻¹ * (I.X x * (Q * I.X x)) * ‖V‖ + ‖f t‖) := by
        refine add_le_add ((𝓐.le_opNorm V).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
          ((𝓑.le_opNorm _).trans (mul_le_mul hB ((norm_add_le _ _).trans (add_le_add h1 le_rfl)) (norm_nonneg _)
            (by linarith)))
    _ = _ := by ring

theorem tanF_stable (t : ℕ) (ht : t ≤ κ.T) :
    ∃ P : (I : Inst.{u} κ) → Fin κ.K → I.Ω → ℝ, Dom P 0 ∧ ∀ (I : Inst.{u} κ) (k : Fin κ.K) (x : I.Ω),
      0 ≤ P I k x ∧ ∀ (G : Finset (Pt κ.K I.b)) (f : ℕ → I.Θ),
        ‖I.S.tanF 1 x k G f t‖ ≤ P I k x * ∑ u ∈ range t, ‖f u‖ := by
  have hA := κ.one_le_A
  induction t with
  | zero =>
    refine ⟨fun _ _ _ => 0, Dom.const 0, fun I k x => ⟨le_rfl, fun G f => ?_⟩⟩
    have h : I.S.tanF 1 x k G f 0 = 0 := rfl
    rw [h, norm_zero, zero_mul]
  | succ t ih =>
    obtain ⟨P, dP, hP⟩ := ih (by omega)
    obtain ⟨ρ, Q, dQ, hLoc⟩ := loc_dom.{u} (κ := κ) t (by omega)
    have dQ' := dQ.reindex (ι' := fun _ : Inst.{u} κ => Fin κ.K) fun I k => (k, ∅)
    have dX := X_dom'.{u} (κ := κ) (ι := fun _ => Fin κ.K)
    have d1 : Dom (ι := fun _ : Inst.{u} κ => Fin κ.K)
        (fun I k x => 2 * κ.A * ((I.L)⁻¹ * (I.X x * (Q I (k, ∅) x * I.X x)))) 0 :=
      ((Dom.grp_Linv.mul (dX.mul (dQ'.mul dX))).grp_const_mul (2 * κ.A)).cast (by norm_num)
    have d2 : Dom (ι := fun _ : Inst.{u} κ => Fin κ.K)
        (fun I k x => (2 * κ.A ^ 2 + 2 * κ.A * ((I.L)⁻¹ * (I.X x * (Q I (k, ∅) x * I.X x)))) * P I k x + 2 * κ.A) 0 :=
      ((((Dom.const (2 * κ.A ^ 2)).add d1).mul dP).cast (by norm_num)).add (Dom.const (2 * κ.A))
    have p1 : ∀ (I : Inst.{u} κ) (k : Fin κ.K) (x : I.Ω),
        0 ≤ 2 * κ.A * ((I.L)⁻¹ * (I.X x * (Q I (k, ∅) x * I.X x))) := fun I k x => by
      have h1 := I.X_nonneg x
      have h2 := (hLoc I k ∅ x).1
      have h4 : 0 ≤ (I.L)⁻¹ := (inv_pos.2 I.L_pos).le
      positivity
    refine ⟨_, d2, fun I k x => ⟨?_, fun G f => ?_⟩⟩
    · have := p1 I k x
      have := (hP I k x).1
      positivity
    · have h1 := I.tanF_step_le k t (by omega) x (hLoc I k ∅ x).2 G f
      have h2 := (hP I k x).2 G f
      have h3 := p1 I k x
      have h4 := (hP I k x).1
      have h5 : 0 ≤ ∑ u ∈ range t, ‖f u‖ := sum_nonneg fun _ _ => norm_nonneg _
      have h6 := norm_nonneg (f t)
      rw [sum_range_succ]
      refine h1.trans ?_
      set a := 2 * κ.A ^ 2 + 2 * κ.A * ((I.L)⁻¹ * (I.X x * (Q I (k, ∅) x * I.X x))) with ha
      have ha0 : 0 ≤ a := by positivity
      have h7 : a * ‖I.S.tanF 1 x k G f t‖ ≤ a * (P I k x * ∑ u ∈ range t, ‖f u‖) := mul_le_mul_of_nonneg_left h2 ha0
      have h8 : 0 ≤ a * P I k x * ‖f t‖ := by positivity
      have h9 : 0 ≤ 2 * κ.A * ∑ u ∈ range t, ‖f u‖ := by positivity
      nlinarith

theorem adj_stable : ∃ P : (I : Inst.{u} κ) → Fin κ.K → I.Ω → ℝ, Dom P 0 ∧ ∀ (I : Inst.{u} κ) (k : Fin κ.K) (x : I.Ω),
    0 ≤ P I k x ∧ (∀ (G : Finset (Pt κ.K I.b)) (f : ℕ → I.Θ),
        ‖I.S.tanF 1 x k G f κ.T‖ ≤ P I k x * ∑ u ∈ range κ.T, ‖f u‖) ∧
      ∀ (G : Finset (Pt κ.K I.b)) (ν : I.Θ) (u : ℕ), u < κ.T → ‖I.S.adj 1 x k G κ.T ν u‖ ≤ P I k x * ‖ν‖ := by
  obtain ⟨P, dP, hP⟩ := tanF_stable.{u} (κ := κ) κ.T le_rfl
  refine ⟨P, dP, fun I k x => ⟨(hP I k x).1, (hP I k x).2, fun G ν u hu => ?_⟩⟩
  obtain ⟨a, ha⟩ : ∃ a, a = I.S.adj 1 x k G κ.T ν u := ⟨_, rfl⟩
  have h1 := I.S.inner_tanF 1 x k G (fun t => if t = u then a else 0) ν κ.T
  have h2 : ∑ t ∈ range κ.T, inner ℝ (I.S.adj 1 x k G κ.T ν t) (if t = u then a else 0) = ‖a‖ ^ 2 := by
    rw [sum_eq_single_of_mem u (mem_range.2 hu) fun t _ ht => by rw [ite_eq_right ht, inner_zero_right],
      ite_eq_left rfl, ← ha, real_inner_self_eq_norm_sq]
  have h3 := (hP I k x).2 G fun t => if t = u then a else 0
  have h4 : ∑ t ∈ range κ.T, ‖if t = u then a else 0‖ = ‖a‖ := by
    rw [sum_eq_single_of_mem u (mem_range.2 hu) fun t _ ht => by rw [ite_eq_right ht, norm_zero], ite_eq_left rfl]
  rw [h4] at h3
  rw [h2] at h1
  have h5 := (real_inner_le_norm ν (I.S.tanF 1 x k G (fun t => if t = u then a else 0) κ.T).1).trans
    (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans h3) (norm_nonneg ν))
  rw [h1] at h5
  rw [← ha]
  rcases (norm_nonneg a).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg (hP I k x).1 (norm_nonneg _)
  · refine le_of_mul_le_mul_right ?_ h0
    calc ‖a‖ * ‖a‖ = ‖a‖ ^ 2 := (sq _).symm
      _ ≤ ‖ν‖ * (P I k x * ‖a‖) := h5
      _ = P I k x * ‖ν‖ * ‖a‖ := by ring

theorem Dom.sum_range {ι : Inst.{u} κ → Type v} {a : ℝ} (t : ℕ) {f : ℕ → (I : Inst.{u} κ) → ι I → I.Ω → ℝ}
    (h : ∀ u < t, Dom (f u) a) : Dom (fun I i x => ∑ u ∈ range t, |f u I i x|) a := by
  induction t with
  | zero => exact (Dom.npow a).mono fun I i x => by simp
  | succ t ih =>
    simp only [sum_range_succ]
    exact (ih fun u hu => h u (by omega)).add ((h t (by omega)).mono fun I i x => by rw [abs_abs])

/-- Hessian of one step: weighted derivative of sample `s` at step `u`, taken at the readout of
the full run. -/
noncomputable def Inst.hes (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (u : ℕ) (s : Pt κ.K I.b) : I.E →L[ℝ] I.E :=
  fderiv ℝ ((I.step x k u).F s) ((I.step x k u).p ∅ s)

theorem Inst.curv_sub (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (G G' : Finset (Pt κ.K I.b)) (u : ℕ) (ϑ : I.Θ) :
    I.S.curv x k G u ϑ - I.S.curv x k G' u ϑ = (I.L)⁻¹ • ∑ s, (ContinuousLinearMap.adjoint (I.S.read (x s)))
      (((if s.1 ≠ k ∧ s ∉ G then (1 : ℝ) else 0) - if s.1 ≠ k ∧ s ∉ G' then 1 else 0)
        • I.hes x k u s (I.S.read (x s) ϑ)) := by
  rw [I.tang_curv_eq, I.tang_curv_eq, ← smul_sub]
  unfold StepD.tangC
  rw [← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  have hS : s ∈ (I.step x k u).S ↔ s.1 ≠ k := by simp [Inst.step]
  simp only [hS]
  rw [← map_sub]
  change (ContinuousLinearMap.adjoint (I.S.read (x s))) _ = _
  congr 1
  unfold Inst.hes
  split_ifs <;> simp [Inst.step]

theorem Inst.curv_insert (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) {G : Finset (Pt κ.K I.b)} {s : Pt κ.K I.b}
    (hs : s.1 ≠ k) (hG : s ∉ G) (u : ℕ) (ϑ : I.Θ) :
    I.S.curv x k (insert s G) u ϑ - I.S.curv x k G u ϑ
      = -((I.L)⁻¹ • (ContinuousLinearMap.adjoint (I.S.read (x s))) (I.hes x k u s (I.S.read (x s) ϑ))) := by
  rw [I.curv_sub, sum_eq_single_of_mem s (mem_univ s), ← smul_neg]
  · congr 1
    simp [hs, hG]
  · intro r _ hr
    have : (if r.1 ≠ k ∧ r ∉ insert s G then (1 : ℝ) else 0) = if r.1 ≠ k ∧ r ∉ G then 1 else 0 := by
      simp [mem_insert, hr]
    rw [this, sub_self, zero_smul, map_zero]

end CVNet
