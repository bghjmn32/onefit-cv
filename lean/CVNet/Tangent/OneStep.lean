import CVNet.Tangent.Measurable
/-! # One step of the tangent trajectory and of the linearisation error -/

open MeasureTheory Finset

namespace CVNet
universe u

namespace StepD
variable {α Θ E : Type*} [Fintype α] [DecidableEq α]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (D : StepD α Θ E) {X ρ Q : ℝ}

/-- Curvature after removing `G` (without the factor `L⁻¹`), evaluated at the readouts of the
full run. -/
noncomputable def tangC (G : Finset α) (ϑ : Θ) : Θ :=
  ∑ s, (ContinuousLinearMap.adjoint (D.R s))
    (if s ∈ D.S ∧ s ∉ G then fderiv ℝ (D.F s) (D.p ∅ s) (D.R s ϑ) else 0)

/-- The gradient term of a single point (without the factor `L⁻¹`). -/
noncomputable def tangF (j : α) : Θ := (ContinuousLinearMap.adjoint (D.R j)) (D.F j (D.p ∅ j))

omit [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ E] [DecidableEq α] in
theorem tang_loc_norms [DecidableEq α] {D : StepD α Θ E} (hL : D.Loc ∅ X ρ Q) (s : α) :
    ‖D.F s (D.p ∅ s)‖ ≤ Q ∧ ‖fderiv ℝ (D.F s) (D.p ∅ s)‖ ≤ Q :=
  let h := taylor_norms (D.F s) (hL.smooth s) (hL.der s) (hL.rad₀ s)
  ⟨h.1, h.2.1⟩

theorem tang_C_le {D : StepD α Θ E} (hL : D.Loc ∅ X ρ Q) (G : Finset α) (ϑ : Θ) :
    ‖D.tangC G ϑ‖ ≤ X * Q * (X * ‖ϑ‖) := by
  have hQ := hL.Q_nonneg
  refine (hL.grp_adjLe _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hL.X_nonneg
  refine (l2N_mono (v := fun s => Q * ‖D.R s ϑ‖) (fun s => norm_nonneg _) fun s => ?_).trans ?_
  · split_ifs
    · exact ((fderiv ℝ (D.F s) (D.p ∅ s)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (tang_loc_norms hL s).2 (norm_nonneg _))
    · rw [norm_zero]; positivity
  · rw [l2N_mul_left hQ]
    exact mul_le_mul_of_nonneg_left (hL.grp_op' ϑ) hQ

theorem tang_f_grp {D : StepD α Θ E} (hL : D.Loc ∅ X ρ Q) (c : α → ℝ) :
    ‖∑ j, c j • D.tangF j‖ ≤ X * Q * √(∑ j, c j ^ 2) := by
  have hQ := hL.Q_nonneg
  have e : ∑ j, c j • D.tangF j =
      ∑ j, (ContinuousLinearMap.adjoint (D.R j)) (c j • D.F j (D.p ∅ j)) :=
    sum_congr rfl fun j _ => by unfold tangF; rw [map_smul]
  rw [e]
  refine (hL.grp_adjLe _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hL.X_nonneg
  refine (l2N_mono (v := fun s => Q * |c s|) (fun s => norm_nonneg _) fun s => ?_).trans ?_
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (tang_loc_norms hL s).1 (abs_nonneg _)
  · rw [l2N_mul_left hQ, l2N_abs]; exact le_rfl

theorem tang_N_ind (G : Finset α) {a : ℝ} (ha : 0 ≤ a) :
    l2N (fun s : α => if s ∈ G then a else 0) = √(G.card : ℝ) * a := by
  unfold l2N
  have : ∑ s : α, (if s ∈ G then a else 0) ^ 2 = (G.card : ℝ) * a ^ 2 := by
    simp [ite_pow, Finset.sum_ite_mem]
  rw [this, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ha]

theorem tang_err {D : StepD α Θ E} (hL : D.Loc ∅ X ρ Q) {j : α} {G : Finset α} (hjS : j ∈ D.S) (hjG : j ∈ G)
    {μ : ℝ} (hμ : ∀ s, j ≠ s → ‖D.R s (del j D.θ ∅)‖ ≤ μ) (hμ0 : 0 ≤ μ) (w : ℝ) (e : Θ) :
    ‖w • D.tangC G (e + del j D.θ ∅) + D.tangF j - del j D.g ∅‖ ≤
      X * Q * (|w| * (X * ‖e‖) + |w - 1| * (X * ‖del j D.θ ∅‖) + √(Fintype.card α) * μ ^ 2
        + √(G.card : ℝ) * μ) := by
  have hQ := hL.Q_nonneg
  obtain ⟨d, hd⟩ : ∃ d, d = del j D.θ ∅ := ⟨_, rfl⟩
  rw [← hd] at hμ ⊢
  obtain ⟨q, hq⟩ : ∃ q : α → E, q = fun s =>
      w • (if s ∈ D.S ∧ s ∉ G then fderiv ℝ (D.F s) (D.p ∅ s) (D.R s (e + d)) else 0)
        + (if s = j then D.F j (D.p ∅ j) else 0) - del j (fun B => D.h B s) ∅ := ⟨_, rfl⟩
  have key : w • D.tangC G (e + d) + D.tangF j - del j D.g ∅ =
      ∑ s, (ContinuousLinearMap.adjoint (D.R s)) (q s) := by
    have e1 : D.tangF j = ∑ s, (ContinuousLinearMap.adjoint (D.R s))
        (if s = j then D.F j (D.p ∅ j) else 0) := by
      rw [Finset.sum_eq_single j (fun s _ hs => by rw [ite_eq_right hs, map_zero])
        (fun h => absurd (mem_univ j) h), ite_eq_left rfl]
      rfl
    rw [e1, D.grp_del_g j ∅]
    unfold tangC
    rw [smul_sum, ← sum_add_distrib, ← sum_sub_distrib, hq]
    refine sum_congr rfl fun s _ => ?_
    simp only [map_sub, map_add, map_smul]
  have pt : ∀ s, ‖q s‖ ≤ |w| * (Q * ‖D.R s e‖) + |w - 1| * (Q * ‖D.R s d‖) + Q * μ ^ 2
      + (if s ∈ G then Q * μ else 0) := by
    intro s
    have n1 : 0 ≤ |w| * (Q * ‖D.R s e‖) := by positivity
    have n2 : 0 ≤ |w - 1| * (Q * ‖D.R s d‖) := by positivity
    have n3 : 0 ≤ Q * μ ^ 2 := by positivity
    have n4 : 0 ≤ Q * μ := by positivity
    have n5 : 0 ≤ (if s ∈ G then Q * μ else 0) := by split_ifs <;> [exact n4; exact le_rfl]
    rw [hq]
    simp only [D.grp_dh_eq ∅ j s]
    by_cases hsj : s = j
    · subst hsj
      simp only [hjG, not_true, and_false, ite_false, ite_true, smul_zero, zero_add]
      have : D.grpG ∅ s (D.p ∅ s) = D.F s (D.p ∅ s) := by
        unfold grpG; rw [ite_eq_left ⟨hjS, notMem_empty s⟩]
      rw [this, sub_self, norm_zero]
      linarith
    have hjs : ¬ j = s := fun h => hsj h.symm
    simp only [hsj, hjs, ite_false, add_zero]
    obtain ⟨t1, t2⟩ := hL.grp_d1_le j s
    rw [← hd] at t1 t2
    have hm := hμ s hjs
    by_cases hS : s ∈ D.S
    · have eG : D.grpG ∅ s = D.F s := by unfold grpG; rw [ite_eq_left ⟨hS, notMem_empty s⟩]
      rw [eG] at t2
      by_cases hG : s ∈ G
      · simp only [hS, hG, not_true, and_false, ite_false, ite_true, smul_zero, zero_sub, norm_neg]
        have := t1.trans (mul_le_mul_of_nonneg_left hm hQ)
        linarith
      · simp only [hS, hG, not_false_eq_true, and_true, ite_true, ite_false, add_zero]
        obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = fderiv ℝ (D.F s) (D.p ∅ s) := ⟨_, rfl⟩
        have hΦQ : ‖Φ‖ ≤ Q := hΦ ▸ (tang_loc_norms hL s).2
        rw [← hΦ] at t2 ⊢
        have split : w • Φ (D.R s (e + d)) - D.grpD1 ∅ j s =
            (w • Φ (D.R s e) + (w - 1) • Φ (D.R s d)) - (D.grpD1 ∅ j s - Φ (D.R s d)) := by
          rw [map_add, map_add, smul_add, sub_smul, one_smul]; abel
        rw [split]
        have b1 : ‖w • Φ (D.R s e)‖ ≤ |w| * (Q * ‖D.R s e‖) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (Φ.le_of_opNorm_le hΦQ _) (abs_nonneg _)
        have b2 : ‖(w - 1) • Φ (D.R s d)‖ ≤ |w - 1| * (Q * ‖D.R s d‖) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (Φ.le_of_opNorm_le hΦQ _) (abs_nonneg _)
        have b3 : Q * ‖D.R s d‖ ^ 2 ≤ Q * μ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm 2) hQ
        have b4 := norm_sub_le (w • Φ (D.R s e) + (w - 1) • Φ (D.R s d)) (D.grpD1 ∅ j s - Φ (D.R s d))
        have b5 := norm_add_le (w • Φ (D.R s e)) ((w - 1) • Φ (D.R s d))
        linarith
    · have eG : D.grpD1 ∅ j s = 0 := by
        unfold grpD1 grpG
        have : ¬ (s ∈ D.S ∧ s ∉ (∅ : Finset α)) := fun h => hS h.1
        simp only [this, ite_false, sub_self]
      simp only [hS, false_and, ite_false, smul_zero, eG, sub_zero, norm_zero]
      linarith
  rw [key]
  refine (hL.grp_adjLe q).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hL.X_nonneg
  refine (l2N_mono (fun s => norm_nonneg _) pt).trans ((l2N_add_le _ _).trans ?_)
  have c1 : l2N (fun s => |w| * (Q * ‖D.R s e‖)) ≤ |w| * (Q * (X * ‖e‖)) := by
    rw [l2N_mul_left (abs_nonneg w), l2N_mul_left hQ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL.grp_op' e) hQ) (abs_nonneg w)
  have c2 : l2N (fun s => |w - 1| * (Q * ‖D.R s d‖)) ≤ |w - 1| * (Q * (X * ‖d‖)) := by
    rw [l2N_mul_left (abs_nonneg _), l2N_mul_left hQ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL.grp_op' d) hQ) (abs_nonneg _)
  have c3 : l2N (fun _ : α => Q * μ ^ 2) = √(Fintype.card α) * (Q * μ ^ 2) := l2N_const (by positivity)
  have c4 : l2N (fun s : α => if s ∈ G then Q * μ else 0) = √(G.card : ℝ) * (Q * μ) :=
    tang_N_ind G (by positivity)
  have c5 := l2N_add_le (fun s => |w| * (Q * ‖D.R s e‖) + |w - 1| * (Q * ‖D.R s d‖)) (fun _ => Q * μ ^ 2)
  have c6 := l2N_add_le (fun s => |w| * (Q * ‖D.R s e‖)) (fun s => |w - 1| * (Q * ‖D.R s d‖))
  calc _ ≤ (|w| * (Q * (X * ‖e‖)) + |w - 1| * (Q * (X * ‖d‖)) + √(Fintype.card α) * (Q * μ ^ 2))
        + √(G.card : ℝ) * (Q * μ) := by linarith
    _ = _ := by ring

end StepD

variable {κ : Const}

theorem Inst.tang_curv_eq (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (G : Finset (Pt κ.K I.b)) {t : ℕ} (ϑ : I.Θ) :
    I.S.curv x k G t ϑ = (I.L)⁻¹ • (I.step x k t).tangC G ϑ := by
  unfold GDSpec.curv GDSpec.trainPts StepD.tangC Inst.L
  congr 1
  rw [sum_filter]
  refine sum_congr rfl fun s _ => ?_
  have hF : fderiv ℝ ((I.step x k t).F s) ((I.step x k t).p ∅ s) =
      I.S.wt k t s • fderiv ℝ (I.S.grad (x s)) (I.S.read (x s) (I.S.par x k ∅ t)) :=
    fderiv_const_smul (I.tang_grad_diff (x s) _) _
  have hS : s ∈ (I.step x k t).S ↔ s.1 ≠ k := by simp [Inst.step]
  simp only [hS]
  split_ifs
  · rw [hF, ← map_smul]; rfl
  · rw [map_zero]

theorem Inst.tang_force_eq (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (t : ℕ) (j : Pt κ.K I.b) :
    I.S.force x k t j = (I.L)⁻¹ • (I.step x k t).tangF j := by
  unfold GDSpec.force StepD.tangF Inst.L
  congr 1
  exact (map_smul _ _ _).symm

theorem Inst.tang_lin (I : Inst.{u} κ) (k : Fin κ.K) (t : ℕ) (ht : t < κ.T) :
    ∃ (𝓐 : I.Θ × I.Θ →L[ℝ] I.Θ × I.Θ) (𝓑 : I.Θ →L[ℝ] I.Θ × I.Θ), ‖𝓐‖ ≤ 2 * κ.A ^ 2 ∧ ‖𝓑‖ ≤ 2 * κ.A ∧
      (∀ (x : I.Ω) (B : Finset (Pt κ.K I.b)),
        I.run x k (t + 1) B = 𝓐 (I.run x k t B) + (I.L)⁻¹ • 𝓑 ((I.step x k t).g B)) ∧
      ∀ (w : ℝ) (x : I.Ω) (G : Finset (Pt κ.K I.b)) (f : ℕ → I.Θ),
        I.S.tanF w x k G f (t + 1) = 𝓐 (I.S.tanF w x k G f t)
          + 𝓑 (w • I.S.curv x k G t (I.S.tanF w x k G f t).1 + f t) := by
  have hA := κ.one_le_A
  have hA0 : 0 ≤ κ.A := by linarith
  have hk := I.hyp.keep_le t ht
  have hm := I.hyp.mom_le t ht
  have hl := I.hyp.lr_le t ht
  have he := I.hyp.ext_le t ht
  refine ⟨((I.S.keep t • ContinuousLinearMap.fst ℝ I.Θ I.Θ)
      - (I.S.lr t * I.S.mom t) • ContinuousLinearMap.snd ℝ I.Θ I.Θ).prod
        (I.S.mom t • ContinuousLinearMap.snd ℝ I.Θ I.Θ),
    ((-(I.S.lr t + I.S.ext t)) • ContinuousLinearMap.id ℝ I.Θ).prod (ContinuousLinearMap.id ℝ I.Θ),
    ?_, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
    have h2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
    have hv := norm_nonneg v
    have hAA : κ.A ≤ κ.A ^ 2 := by nlinarith
    change max ‖I.S.keep t • v.1 - (I.S.lr t * I.S.mom t) • v.2‖ ‖I.S.mom t • v.2‖ ≤ _
    refine max_le ?_ ?_
    · have a1 : ‖I.S.keep t • v.1‖ ≤ κ.A * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hk h1 (norm_nonneg _) hA0
      have a2 : ‖(I.S.lr t * I.S.mom t) • v.2‖ ≤ κ.A ^ 2 * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (mul_le_mul hl hm (abs_nonneg _) hA0) h2 (norm_nonneg _) (by positivity)
      have a3 := norm_sub_le (I.S.keep t • v.1) ((I.S.lr t * I.S.mom t) • v.2)
      have a4 : κ.A * ‖v‖ ≤ κ.A ^ 2 * ‖v‖ := mul_le_mul_of_nonneg_right hAA hv
      linarith
    · have a1 : ‖I.S.mom t • v.2‖ ≤ κ.A * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hm h2 (norm_nonneg _) hA0
      have a4 : κ.A * ‖v‖ ≤ κ.A ^ 2 * ‖v‖ := mul_le_mul_of_nonneg_right hAA hv
      have a5 : 0 ≤ κ.A ^ 2 * ‖v‖ := by positivity
      linarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv := norm_nonneg v
    change max ‖(-(I.S.lr t + I.S.ext t)) • v‖ ‖v‖ ≤ _
    refine max_le ?_ ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_neg]
      refine mul_le_mul_of_nonneg_right ?_ hv
      exact (abs_add_le _ _).trans (by linarith)
    · nlinarith
  · intro x B
    have hg : I.S.gsum x k B t (I.S.run x k B t).1 = (I.L)⁻¹ • (I.step x k t).g B := by
      unfold GDSpec.gsum GDSpec.trainPts StepD.g Inst.L
      congr 1
      rw [sum_filter]
      refine sum_congr rfl fun s _ => ?_
      unfold StepD.h StepD.p Inst.step Inst.θ Inst.run
      simp only [mem_filter, mem_univ, true_and]
      split_ifs
      · rw [map_smul]
      · rw [map_zero]
    unfold Inst.run
    rw [GDSpec.run]
    simp only [hg]
    obtain ⟨u, hu⟩ : ∃ u, u = (I.step x k t).g B := ⟨_, rfl⟩
    rw [← hu]
    refine Prod.ext ?_ ?_
    · change I.S.keep t • (I.S.run x k B t).1
          - I.S.lr t • (I.S.mom t • (I.S.run x k B t).2 + (I.L)⁻¹ • u) - I.S.ext t • (I.L)⁻¹ • u =
        (I.S.keep t • (I.S.run x k B t).1 - (I.S.lr t * I.S.mom t) • (I.S.run x k B t).2)
          + (I.L)⁻¹ • (-(I.S.lr t + I.S.ext t)) • u
      module
    · rfl
  · intro w x G f
    rw [GDSpec.tanF]
    obtain ⟨g, hg⟩ : ∃ g, g = w • I.S.curv x k G t (I.S.tanF w x k G f t).1 + f t := ⟨_, rfl⟩
    simp only [← hg]
    refine Prod.ext ?_ ?_
    · change I.S.keep t • (I.S.tanF w x k G f t).1
          - I.S.lr t • (I.S.mom t • (I.S.tanF w x k G f t).2 + g) - I.S.ext t • g =
        (I.S.keep t • (I.S.tanF w x k G f t).1 - (I.S.lr t * I.S.mom t) • (I.S.tanF w x k G f t).2)
          + (-(I.S.lr t + I.S.ext t)) • g
      module
    · rfl

end CVNet
