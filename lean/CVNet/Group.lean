import CVNet.Traj
import CVNet.Group.Orders
/-! # Grouped bounds along the training trajectory -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u v
variable {κ : Const}

section Lin
variable {α V W G : Type*} [DecidableEq α] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem grp_del_lin (𝓐 : V →L[ℝ] W) (𝓑 : G →L[ℝ] W) (l : ℝ) {Y : Finset α → V} {g : Finset α → G}
    {Y' : Finset α → W} (h : ∀ B, Y' B = 𝓐 (Y B) + l • 𝓑 (g B)) (r : α) (B : Finset α) :
    del r Y' B = 𝓐 (del r Y B) + l • 𝓑 (del r g B) := by
  unfold del
  rw [h, h, map_sub, map_sub, smul_sub]; abel

theorem grp_comb_le (𝓐 : V →L[ℝ] W) (𝓑 : G →L[ℝ] W) {l a b : ℝ} (hl : 0 ≤ l) (ha : ‖𝓐‖ ≤ a)
    (hb : ‖𝓑‖ ≤ b) (A : Finset α) (c : α → ℝ) (u : α → V) (v : α → G) (y : α → W)
    (h : ∀ r ∈ A, y r = 𝓐 (u r) + l • 𝓑 (v r)) :
    ‖∑ r ∈ A, c r • y r‖ ≤ a * ‖∑ r ∈ A, c r • u r‖ + b * (l * ‖∑ r ∈ A, c r • v r‖) := by
  have e : ∑ r ∈ A, c r • y r = 𝓐 (∑ r ∈ A, c r • u r) + l • 𝓑 (∑ r ∈ A, c r • v r) := by
    rw [map_sum, map_sum, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    rw [h r hr, smul_add, map_smul, map_smul, smul_comm l (c r)]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (𝓐.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl]
    calc _ ≤ l * (b * ‖∑ r ∈ A, c r • v r‖) := mul_le_mul_of_nonneg_left
          ((𝓑.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) hl
      _ = _ := by ring
end Lin

theorem grp_card1 (I : Inst.{u} κ) : (Nat.card (Pt κ.K I.b) : ℝ) = I.n := by
  rw [Nat.card_eq_fintype_card, I.grp_card_pt]

theorem grp_card2 (I : Inst.{u} κ) :
    (Nat.card {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} : ℝ) ≤ I.n ^ 2 := by
  have h : Nat.card {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} ≤
      Nat.card (Pt κ.K I.b × Pt κ.K I.b) := Finite.card_subtype_le _
  have h' : (Nat.card {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} : ℝ) ≤
      (Nat.card (Pt κ.K I.b × Pt κ.K I.b) : ℝ) := Nat.cast_le.2 h
  rwa [Nat.card_prod, Nat.cast_mul, grp_card1, ← sq] at h'

section Max
variable (t : ℕ) (ht : t ≤ κ.T)
include ht

theorem grp_mu0 : ∃ μ₀ : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ, Dom μ₀ 0 ∧
    (∀ I q x, 0 ≤ μ₀ I q x) ∧
      ∀ I q s x, ‖I.S.read (x s) (del s (I.θ x q.1 t) q.2)‖ ≤ μ₀ I q x := by
  have h := (p1_diag_dom.{u} (κ := κ) t ht).reindex
    (ι' := fun I : Inst.{u} κ => (Fin κ.K × Finset (Pt κ.K I.b)) × Pt κ.K I.b)
    (fun I q => (q.1.1, q.1.2, q.2))
  obtain ⟨μ, d, n, b⟩ := Dom.exists_max (F := fun I : Inst.{u} κ => Pt κ.K I.b) 1 1
    (fun I => by rw [grp_card1, pow_one, one_mul])
    (X := fun I (q : Fin κ.K × Finset (Pt κ.K I.b)) s x =>
      ‖I.S.read (x s) (del s (I.θ x q.1 t) q.2)‖) h
  exact ⟨μ, d, n, fun I q s x => (le_abs_self _).trans (b I q s x)⟩

theorem grp_mu1 : ∃ μ₁ : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ,
    Dom μ₁ (-1 / 2) ∧ (∀ I q x, 0 ≤ μ₁ I q x) ∧
      ∀ I q r s x, r ≠ s → ‖I.S.read (x s) (del r (I.θ x q.1 t) q.2)‖ ≤ μ₁ I q x := by
  have h := (p1_dom.{u} (κ := κ) t ht).reindex
    (ι' := fun I : Inst.{u} κ => (Fin κ.K × Finset (Pt κ.K I.b)) ×
      {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2}) (fun I q => (q.1.1, q.1.2, q.2))
  obtain ⟨μ, d, n, b⟩ := Dom.exists_max
    (F := fun I : Inst.{u} κ => {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2}) 2 1
    (fun I => by rw [one_mul]; exact grp_card2 I)
    (X := fun I (q : Fin κ.K × Finset (Pt κ.K I.b)) r x =>
      ‖I.S.read (x r.1.2) (del r.1.1 (I.θ x q.1 t) q.2)‖) h
  exact ⟨μ, d, n, fun I q r s x hrs => (le_abs_self _).trans (b I q ⟨(r, s), hrs⟩ x)⟩

theorem grp_mu2 : ∃ μ₂ : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ,
    Dom μ₂ (-1 / 2) ∧ (∀ I q x, 0 ≤ μ₂ I q x) ∧
      ∀ I q r j s x, r ≠ j → ‖I.S.read (x s) (del r (del j (I.θ x q.1 t)) q.2)‖ ≤ μ₂ I q x := by
  have h := (p2_dom.{u} (κ := κ) t ht).reindex
    (ι' := fun I : Inst.{u} κ => (Fin κ.K × Finset (Pt κ.K I.b)) ×
      ({q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} × Pt κ.K I.b))
    (fun I q => (q.1.1, q.1.2, q.2.1, q.2.2))
  obtain ⟨μ, d, n, b⟩ := Dom.exists_max
    (F := fun I : Inst.{u} κ => {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} × Pt κ.K I.b) 3 1
    (fun I => by
      rw [one_mul, Nat.card_prod, Nat.cast_mul, grp_card1, pow_succ]
      exact mul_le_mul_of_nonneg_right (grp_card2 I) I.grp_n_pos.le)
    (X := fun I (q : Fin κ.K × Finset (Pt κ.K I.b)) r x =>
      ‖I.S.read (x r.2) (del r.1.1.1 (del r.1.1.2 (I.θ x q.1 t)) q.2)‖) h
  exact ⟨μ, d, n, fun I q r j s x hrj => (le_abs_self _).trans (b I q (⟨(r, j), hrj⟩, s) x)⟩

theorem grp_nu2 : ∃ ν₂ : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ,
    Dom ν₂ (-1) ∧ (∀ I q x, 0 ≤ ν₂ I q x) ∧
      ∀ I q r j x, r ≠ j → ‖del r (del j (I.θ x q.1 t)) q.2‖ ≤ ν₂ I q x := by
  have h := (run2_dom.{u} (κ := κ) t ht).reindex
    (ι' := fun I : Inst.{u} κ => (Fin κ.K × Finset (Pt κ.K I.b)) ×
      {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2}) (fun I q => (q.1.1, q.1.2, q.2))
  obtain ⟨μ, d, n, b⟩ := Dom.exists_max
    (F := fun I : Inst.{u} κ => {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2}) 2 1
    (fun I => by rw [one_mul]; exact grp_card2 I)
    (X := fun I (q : Fin κ.K × Finset (Pt κ.K I.b)) r x =>
      ‖del r.1.1 (del r.1.2 (I.run x q.1 t)) q.2‖) h
  refine ⟨μ, d, n, fun I q r j x hrj => ?_⟩
  exact (norm_fst_le (del r (del j (I.run x q.1 t)) q.2)).trans
    ((le_abs_self _).trans (b I q ⟨(r, j), hrj⟩ x))

end Max

theorem grp_grpK_dom {ι : Inst.{u} κ → Type v} {X Q μ₀ μ₁ μ₂ ν₂ D₁ M₂ : (I : Inst.{u} κ) → ι I → I.Ω → ℝ}
    (hX : Dom X (1 / 2)) (hQ : Dom Q 0) (h0 : Dom μ₀ 0) (h1 : Dom μ₁ (-1 / 2))
    (h2 : Dom μ₂ (-1 / 2)) (hn : Dom ν₂ (-1)) (hD : Dom D₁ (-1 / 2)) (hM : Dom M₂ (-1 / 2)) :
    Dom (fun I i x => StepD.grpK I.n (X I i x) (Q I i x) (μ₀ I i x) (μ₁ I i x) (μ₂ I i x)
      (ν₂ I i x) (D₁ I i x) (M₂ I i x)) (1 / 2) := by
  have n1 := Dom.grp_n_dom (κ := κ) (ι := ι)
  have sn := Dom.grp_sqrtn_dom (κ := κ) (ι := ι)
  have a1 : Dom (fun I i x => √I.n * μ₁ I i x) 0 := (sn.mul h1).mono_exp (by norm_num)
  have a2 : Dom (fun I i x => √I.n * μ₂ I i x) 0 := (sn.mul h2).mono_exp (by norm_num)
  have a3 : Dom (fun I i x => I.n * μ₁ I i x ^ 2) 0 := (n1.mul (h1.pow 2)).mono_exp (by norm_num)
  have a4 : Dom (fun I i x => X I i x * D₁ I i x) 0 := (hX.mul hD).mono_exp (by norm_num)
  have a5 : Dom (fun I i x => √I.n * μ₁ I i x * (X I i x * D₁ I i x)) 0 :=
    (a1.mul a4).mono_exp (by norm_num)
  have a6 : Dom (fun I i x => √I.n * μ₁ I i x * μ₀ I i x) 0 := (a1.mul h0).mono_exp (by norm_num)
  have a7 : Dom (fun I i x => √I.n * μ₁ I i x ^ 2) 0 := (sn.mul (h1.pow 2)).mono_exp (by norm_num)
  have b1 : Dom (fun I i x => 2 * μ₁ I i x + μ₂ I i x) (-1 / 2) := (h1.grp_const_mul 2).add h2
  have b2 : Dom (fun I i x => I.n * X I i x * ν₂ I i x) (1 / 2) :=
    ((n1.mul hX).mul hn).mono_exp (by norm_num)
  have b3 : Dom (fun I i x => I.n * √I.n * μ₁ I i x ^ 2) (1 / 2) :=
    ((n1.mul sn).mul (h1.pow 2)).mono_exp (by norm_num)
  have a8 : Dom (fun I i x => (2 * μ₁ I i x + μ₂ I i x) *
      (I.n * X I i x * ν₂ I i x + I.n * √I.n * μ₁ I i x ^ 2)) 0 :=
    (b1.mul (b2.add b3)).mono_exp (by norm_num)
  have a9 : Dom (fun I i x => X I i x * M₂ I i x) 0 := (hX.mul hM).mono_exp (by norm_num)
  have s := (((((((((((Dom.const (ι := ι) 1).add h0).add a1).add a2).add a3).add a4).add a5).add
    a6).add a7).add a8).add a9)
  exact ((hX.mul hQ).mul s).mono_exp (by norm_num)

theorem grp1_dom (t : ℕ) (ht : t ≤ κ.T) :
    ∃ Dg : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ, Dom Dg (-1 / 2) ∧
      ∀ (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω),
        0 ≤ Dg I (k, B) x ∧ ∀ c : Pt κ.K I.b → ℝ,
          ‖∑ r, c r • del r (I.run x k t) B‖ ≤ Dg I (k, B) x * √(∑ r, c r ^ 2) := by
  induction t with
  | zero =>
    refine ⟨fun _ _ _ => 0, (Dom.npow (-1 / 2)).mono fun I i x => by simp,
      fun I k B x => ⟨le_rfl, fun c => ?_⟩⟩
    have h : ∀ r, del r (I.run x k 0) B = 0 := fun r => sub_self _
    simp [h]
  | succ t ih =>
    obtain ⟨Dg, hD, hDg⟩ := ih (by omega)
    obtain ⟨μ₀, d0, n0, b0⟩ := grp_mu0.{u} (κ := κ) t (by omega)
    obtain ⟨μ₁, d1, n1, b1⟩ := grp_mu1.{u} (κ := κ) t (by omega)
    obtain ⟨ρ, Q, dQ, hLoc⟩ := loc_dom.{u} (κ := κ) t (by omega)
    have dX : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
        (fun I _ x => I.X x) (1 / 2) := X_dom.reindex (fun _ _ => ())
    refine ⟨fun I q x => 2 * κ.A ^ 2 * Dg I q x + 2 * κ.A * ((I.L)⁻¹ *
      (I.X x * Q I q x * (1 + μ₀ I q x + I.n * μ₁ I q x ^ 2 + I.X x * Dg I q x))), ?_, ?_⟩
    · have a3 : Dom (fun I q x => I.n * μ₁ I q x ^ 2) 0 :=
        (Dom.grp_n_dom.mul (d1.pow 2)).mono_exp (by norm_num)
      have a4 : Dom (fun I q x => I.X x * Dg I q x) 0 := (dX.mul hD).mono_exp (by norm_num)
      have s := (((Dom.const 1).add d0).add a3).add a4
      have m : Dom (fun I q x => (I.L)⁻¹ *
          (I.X x * Q I q x * (1 + μ₀ I q x + I.n * μ₁ I q x ^ 2 + I.X x * Dg I q x))) (-1 / 2) :=
        (Dom.grp_Linv.mul ((dX.mul dQ).mul s)).mono_exp (by norm_num)
      exact (hD.grp_const_mul _).add (m.grp_const_mul _)
    · intro I k B x
      obtain ⟨hDg0, hDg1⟩ := hDg I k B x
      have p0 := n0 I (k, B) x
      have p1 := n1 I (k, B) x
      have q0 := fun s => b0 I (k, B) s x
      have q1 := fun r s => b1 I (k, B) r s x
      obtain ⟨hQ1, loc⟩ := hLoc I k B x
      have hA := κ.one_le_A
      have hX0 := I.X_nonneg x
      have hL0 : 0 ≤ (I.L)⁻¹ := (inv_pos.2 I.grp_L_pos).le
      have hn := I.grp_n_pos
      refine ⟨by positivity, fun c => ?_⟩
      have hθ : ∀ c : Pt κ.K I.b → ℝ, ‖∑ r, c r • del r (I.step x k t).θ B‖ ≤
          Dg I (k, B) x * √(∑ r, c r ^ 2) := fun c => by
        refine le_trans (le_of_eq ?_) ((norm_fst_le _).trans (hDg1 c))
        rw [Prod.fst_sum]; rfl
      have hg := (I.step x k t).step_grp1 loc q0 q1 hθ c
      rw [I.grp_card_pt] at hg
      obtain ⟨𝓐, 𝓑, h𝓐, h𝓑, hrun⟩ := I.run_succ k t (by omega)
      refine (grp_comb_le 𝓐 𝓑 hL0 h𝓐 h𝓑 univ c _ _ _
        (fun r _ => grp_del_lin 𝓐 𝓑 _ (hrun x) r B)).trans ?_
      calc _ ≤ 2 * κ.A ^ 2 * (Dg I (k, B) x * √(∑ r, c r ^ 2)) + 2 * κ.A * ((I.L)⁻¹ *
            (I.X x * Q I (k, B) x * (1 + μ₀ I (k, B) x + I.n * μ₁ I (k, B) x ^ 2
              + I.X x * Dg I (k, B) x) * √(∑ r, c r ^ 2))) := by
            have := hDg1 c
            gcongr
        _ = _ := by ring

theorem grp2_dom (t : ℕ) (ht : t ≤ κ.T) :
    ∃ Mg : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ, Dom Mg (-1 / 2) ∧
      ∀ (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω),
        0 ≤ Mg I (k, B) x ∧ ∀ c : Pt κ.K I.b → ℝ,
          √(∑ j, ‖∑ r ∈ univ.erase j, c r • del r (del j (I.run x k t)) B‖ ^ 2)
            ≤ Mg I (k, B) x * √(∑ r, c r ^ 2) := by
  induction t with
  | zero =>
    refine ⟨fun _ _ _ => 0, (Dom.npow (-1 / 2)).mono fun I i x => by simp,
      fun I k B x => ⟨le_rfl, fun c => ?_⟩⟩
    have h : ∀ r j, del r (del j (I.run x k 0)) B = 0 := fun r j => by
      have : ∀ B, del j (I.run x k 0) B = 0 := fun B => sub_self _
      unfold del at this ⊢
      rw [this, this, sub_zero]
    simp [h]
  | succ t ih =>
    obtain ⟨Mg, hM, hMg⟩ := ih (by omega)
    obtain ⟨Dg, hD, hDg⟩ := grp1_dom.{u} (κ := κ) t (by omega)
    obtain ⟨μ₀, d0, n0, b0⟩ := grp_mu0.{u} (κ := κ) t (by omega)
    obtain ⟨μ₁, d1, n1, b1⟩ := grp_mu1.{u} (κ := κ) t (by omega)
    obtain ⟨μ₂, d2, n2, b2⟩ := grp_mu2.{u} (κ := κ) t (by omega)
    obtain ⟨ν₂, d3, n3, b3⟩ := grp_nu2.{u} (κ := κ) t (by omega)
    obtain ⟨ρ, Q, dQ, hLoc⟩ := loc_dom.{u} (κ := κ) t (by omega)
    have dX : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
        (fun I _ x => I.X x) (1 / 2) := X_dom.reindex (fun _ _ => ())
    refine ⟨fun I q x => 2 * κ.A ^ 2 * Mg I q x + 2 * κ.A * ((I.L)⁻¹ *
      (10 * StepD.grpK I.n (I.X x) (Q I q x) (μ₀ I q x) (μ₁ I q x) (μ₂ I q x) (ν₂ I q x)
        (Dg I q x) (Mg I q x))), ?_, ?_⟩
    · have s := (grp_grpK_dom dX dQ d0 d1 d2 d3 hD hM).grp_const_mul 10
      exact (hM.grp_const_mul _).add (((Dom.grp_Linv.mul s).mono_exp (by norm_num)).grp_const_mul _)
    · intro I k B x
      obtain ⟨hMg0, hMg1⟩ := hMg I k B x
      obtain ⟨hDg0, hDg1⟩ := hDg I k B x
      have p0 := n0 I (k, B) x
      have p1 := n1 I (k, B) x
      have p2 := n2 I (k, B) x
      have p3 := n3 I (k, B) x
      have q0 := fun s => b0 I (k, B) s x
      have q1 := fun r s => b1 I (k, B) r s x
      have q2 := fun r j s => b2 I (k, B) r j s x
      have q3 := fun r j => b3 I (k, B) r j x
      obtain ⟨hQ1, loc⟩ := hLoc I k B x
      have hA := κ.one_le_A
      have hX0 := I.X_nonneg x
      have hL0 : 0 ≤ (I.L)⁻¹ := (inv_pos.2 I.grp_L_pos).le
      have hn := I.grp_n_pos
      have hK : 0 ≤ StepD.grpK I.n (I.X x) (Q I (k, B) x) (μ₀ I (k, B) x) (μ₁ I (k, B) x)
          (μ₂ I (k, B) x) (ν₂ I (k, B) x) (Dg I (k, B) x) (Mg I (k, B) x) := by
        unfold StepD.grpK; positivity
      refine ⟨by positivity, fun c => ?_⟩
      have hθ : ∀ c : Pt κ.K I.b → ℝ, ‖∑ r, c r • del r (I.step x k t).θ B‖ ≤
          Dg I (k, B) x * √(∑ r, c r ^ 2) := fun c => by
        refine le_trans (le_of_eq ?_) ((norm_fst_le _).trans (hDg1 c))
        rw [Prod.fst_sum]; rfl
      have hθ2 : ∀ c : Pt κ.K I.b → ℝ,
          √(∑ j, ‖∑ r ∈ univ.erase j, c r • del r (del j (I.step x k t).θ) B‖ ^ 2) ≤
            Mg I (k, B) x * √(∑ r, c r ^ 2) := fun c => by
        refine le_trans (l2N_mono (fun j => norm_nonneg _) fun j => ?_) (hMg1 c)
        refine le_trans (le_of_eq ?_) (norm_fst_le _)
        rw [Prod.fst_sum]; rfl
      have hg := (I.step x k t).step_grp2 loc q0 q1 q2 q3 p0 p1 p2 p3 hDg0 hMg0 hθ hθ2 c
      rw [I.grp_card_pt] at hg
      obtain ⟨𝓐, 𝓑, h𝓐, h𝓑, hrun⟩ := I.run_succ k t (by omega)
      have pt : ∀ j, ‖∑ r ∈ univ.erase j, c r • del r (del j (I.run x k (t + 1))) B‖ ≤
          2 * κ.A ^ 2 * ‖∑ r ∈ univ.erase j, c r • del r (del j (I.run x k t)) B‖ +
            2 * κ.A * ((I.L)⁻¹ * ‖∑ r ∈ univ.erase j, c r • del r (del j (I.step x k t).g) B‖) :=
        fun j => grp_comb_le 𝓐 𝓑 hL0 h𝓐 h𝓑 _ c _ _ _
          (fun r _ => grp_del_lin 𝓐 𝓑 _ (grp_del_lin 𝓐 𝓑 _ (hrun x) j) r B)
      refine (l2N_mono (fun j => norm_nonneg _) pt).trans ((l2N_add_le _ _).trans ?_)
      rw [l2N_mul_left (by positivity), l2N_mul_left (by positivity), l2N_mul_left hL0]
      calc _ ≤ 2 * κ.A ^ 2 * (Mg I (k, B) x * √(∑ r, c r ^ 2)) + 2 * κ.A * ((I.L)⁻¹ *
            (10 * StepD.grpK I.n (I.X x) (Q I (k, B) x) (μ₀ I (k, B) x) (μ₁ I (k, B) x)
              (μ₂ I (k, B) x) (ν₂ I (k, B) x) (Dg I (k, B) x) (Mg I (k, B) x)
                * √(∑ r, c r ^ 2))) := by
            have := hMg1 c
            unfold l2N
            gcongr
        _ = _ := by ring

end CVNet
