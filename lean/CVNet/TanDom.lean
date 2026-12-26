import CVNet.TraceDef
import CVNet.Tangent.Measurable
import CVNet.Tangent.Grouped
import CVNet.Tangent.LinearizationError
/-! # Bounds for the tangent trajectory -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

/-- Index of a tangent trajectory: fold `k`, a source `j` outside the fold, the set `G ∋ j`
removed from the curvature (at most `K h` points), and the compensation factor `w`. -/
structure TanIx (I : Inst.{u} κ) where
  k : Fin κ.K
  j : Pt κ.K I.b
  G : Finset (Pt κ.K I.b)
  h : ℕ
  w : ℝ
  hj : j.1 ≠ k
  jG : j ∈ G
  one_le : 1 ≤ h
  h_le : h ≤ I.b
  card_le : G.card ≤ κ.K * h
  hw : |w - 1| ≤ 2 * h / I.b

theorem measurable_tan (I : Inst.{u} κ) (w : ℝ) (k : Fin κ.K) (G : Finset (Pt κ.K I.b)) (j : Pt κ.K I.b) (t : ℕ) :
    Measurable fun x : I.Ω => I.S.tan w x k G j t :=
  tang_measurable_tan I w k G j t

theorem tan_update (I : Inst.{u} κ) (w : ℝ) (x : I.Ω) (k : Fin κ.K) (G : Finset (Pt κ.K I.b)) (j : Pt κ.K I.b)
    (t : ℕ) (hj : j.1 ≠ k) (s : Pt κ.K I.b) (hs : s.1 = k) (z : I.Z) :
    I.S.tan w (Function.update x s z) k G j t = I.S.tan w x k G j t :=
  tang_tan_update I w x k G j t hj s hs z

theorem sum_tan (I : Inst.{u} κ) (w : ℝ) (x : I.Ω) (k : Fin κ.K) (G : Finset (Pt κ.K I.b))
    (c : Pt κ.K I.b → ℝ) (t : ℕ) :
    ∑ j, c j • I.S.tan w x k G j t = I.S.tanF w x k G (fun t => ∑ j, c j • I.S.force x k t j) t :=
  tang_sum_tan I w x k G c t

theorem tan_err_dom (t : ℕ) (ht : t ≤ κ.T) : Dom (ι := fun I : Inst.{u} κ => TanIx I)
    (fun I q x => ‖I.S.tan q.w x q.k q.G q.j t - del q.j (I.run x q.k t) ∅‖ / √((q.h : ℝ) / I.b)) (-1 / 2) := by
  induction t with
  | zero =>
    refine (Dom.npow (-1 / 2)).of_le (fun _ _ _ => by positivity) fun I q x => ?_
    have h1 : I.S.tan q.w x q.k q.G q.j 0 = 0 := rfl
    have h2 : del q.j (I.run x q.k 0) ∅ = 0 := sub_self ((I.S.init q.k, 0) : I.Θ × I.Θ)
    rw [h1, h2, sub_self, norm_zero, zero_div]
    exact Real.rpow_nonneg I.n_pos.le _
  | succ t ih =>
    have hV := ih (by omega)
    obtain ⟨μ, dμ, μ0, hμ⟩ := grp_mu1.{u} (κ := κ) t (by omega)
    obtain ⟨ρ, Q, dQ, hLoc⟩ := loc_dom.{u} (κ := κ) t (by omega)
    have dQ' := dQ.reindex (ι' := fun I : Inst.{u} κ => TanIx I) fun I q => (q.k, ∅)
    have dμ' := dμ.reindex (ι' := fun I : Inst.{u} κ => TanIx I) fun I q => (q.k, ∅)
    have dD := (run1_dom.{u} (κ := κ) t (by omega)).reindex (ι' := fun I : Inst.{u} κ => TanIx I)
      fun I q => (q.k, ∅, q.j)
    have hH : Dom (ι := fun I : Inst.{u} κ => TanIx I)
        (fun I q x => 3 * (I.X x * (‖I.S.tan q.w x q.k q.G q.j t - del q.j (I.run x q.k t) ∅‖ / √((q.h : ℝ) / I.b)))
          + 2 * (I.X x * ‖del q.j (I.run x q.k t) ∅‖) + I.n * μ I (q.k, ∅) x ^ 2 + √I.n * μ I (q.k, ∅) x)
        (-1 / 2 + 1 / 2) := by
      have e1 := ((X_dom'.mul hV).grp_const_mul 3).cast (show (1 / 2 : ℝ) + -1 / 2 = -1 / 2 + 1 / 2 by norm_num)
      have e2 := ((X_dom'.mul dD).grp_const_mul 2).cast (show (1 / 2 : ℝ) + -1 / 2 = -1 / 2 + 1 / 2 by norm_num)
      have e3 := (Dom.grp_n_dom.mul (dμ'.pow 2)).cast
        (show (1 : ℝ) + ((2 : ℕ) : ℝ) * (-1 / 2) = -1 / 2 + 1 / 2 by norm_num)
      have e4 := (Dom.grp_sqrtn_dom.mul dμ').cast (show (1 / 2 : ℝ) + -1 / 2 = -1 / 2 + 1 / 2 by norm_num)
      exact ((e1.add e2).add e3).add e4
    refine step_dom (ι := fun I : Inst.{u} κ => TanIx I) (Q := fun I q x => Q I (q.k, ∅) x)
      (V := fun I q x => ‖I.S.tan q.w x q.k q.G q.j t - del q.j (I.run x q.k t) ∅‖ / √((q.h : ℝ) / I.b))
      (G := fun I q x => I.X x * Q I (q.k, ∅) x *
        (3 * (I.X x * (‖I.S.tan q.w x q.k q.G q.j t - del q.j (I.run x q.k t) ∅‖ / √((q.h : ℝ) / I.b)))
          + 2 * (I.X x * ‖del q.j (I.run x q.k t) ∅‖) + I.n * μ I (q.k, ∅) x ^ 2 + √I.n * μ I (q.k, ∅) x))
      hV dQ' hH (fun _ _ _ => by positivity) (fun I q x => ?_) (fun _ _ _ => le_rfl) (fun I q x => ?_)
    · have h1 := I.X_nonneg x
      have h2 := (hLoc I q.k ∅ x).1
      have h3 := μ0 I (q.k, ∅) x
      have h4 := I.n_pos
      positivity
    · exact I.tang_err_step' q.k t (by omega) q.hj q.jG q.one_le q.h_le q.card_le q.hw x (hLoc I q.k ∅ x).2
        (fun s hs => hμ I (q.k, ∅) q.j s x hs) (μ0 I (q.k, ∅) x)

theorem tan_dom (t : ℕ) (ht : t ≤ κ.T) : Dom (ι := fun I : Inst.{u} κ => TanIx I)
    (fun I q x => ‖I.S.tan q.w x q.k q.G q.j t‖) (-1 / 2) := by
  have dD := (run1_dom.{u} (κ := κ) t ht).reindex (ι' := fun I : Inst.{u} κ => TanIx I) fun I q => (q.k, ∅, q.j)
  refine ((tan_err_dom t ht).add dD).of_le (fun _ _ _ => norm_nonneg _) fun I q x => ?_
  obtain ⟨hr0, hr1, -⟩ := I.tang_ratio q.one_le q.h_le q.hw q.card_le
  have h1 : ‖I.S.tan q.w x q.k q.G q.j t - del q.j (I.run x q.k t) ∅‖ ≤
      ‖I.S.tan q.w x q.k q.G q.j t - del q.j (I.run x q.k t) ∅‖ / √((q.h : ℝ) / I.b) :=
    le_div_self (norm_nonneg _) hr0 hr1
  calc ‖I.S.tan q.w x q.k q.G q.j t‖ = ‖(I.S.tan q.w x q.k q.G q.j t - del q.j (I.run x q.k t) ∅)
        + del q.j (I.run x q.k t) ∅‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 le_rfl)

theorem tan_grp_dom (t : ℕ) (ht : t ≤ κ.T) :
    ∃ Tg : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) × {w : ℝ // |w| ≤ 3} → I.Ω → ℝ, Dom Tg (-1 / 2) ∧
      ∀ (I : Inst.{u} κ) (q : Fin κ.K × Finset (Pt κ.K I.b) × {w : ℝ // |w| ≤ 3}) (x : I.Ω),
        0 ≤ Tg I q x ∧ ∀ c : Pt κ.K I.b → ℝ, (∀ j, j.1 = q.1 → c j = 0) →
          ‖∑ j, c j • I.S.tan q.2.2 x q.1 q.2.1 j t‖ ≤ Tg I q x * √(∑ j, c j ^ 2) := by
  obtain ⟨Tg, hT, h⟩ := tang_grp_dom.{u} (κ := κ) t ht
  exact ⟨Tg, hT, fun I q x => ⟨(h I q x).1, fun c _ => (h I q x).2 c⟩⟩

end CVNet
