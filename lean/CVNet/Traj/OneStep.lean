import CVNet.Step
import CVNet.Traj.CardBounds
import CVNet.Traj.DeletionLinear
/-! # Local constants and one step of the trajectory differences -/

open MeasureTheory Finset

namespace CVNet
universe u v
variable {κ : Const}

/-- Base sets used by the local radius. -/
def insPair {α : Type*} [DecidableEq α] (o : Option (α × α)) (B : Finset α) : Finset α :=
  o.elim B fun q => insert q.1 (insert q.2 B)

namespace Inst
variable (I : Inst.{u} κ)

theorem card_eq : (Fintype.card (Pt κ.K I.b) : ℝ) = I.n := by simp [Inst.n]

theorem L_pos : 0 < I.L := by
  have hK : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  have hb : (2 : ℝ) ≤ I.b := by exact_mod_cast I.two_le_b
  unfold L
  exact mul_pos (by linarith) (by linarith)

theorem Linv_le : (I.L)⁻¹ ≤ 2 * I.n ^ (-1 : ℝ) := by
  have hK : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  have hb : (2 : ℝ) ≤ I.b := by exact_mod_cast I.two_le_b
  have h1 : I.n ≤ 2 * I.L := by unfold n L; nlinarith
  rw [Real.rpow_neg_one, inv_eq_one_div, div_le_iff₀ I.L_pos]
  have h2 : 0 < I.n⁻¹ := inv_pos.2 I.n_pos
  calc (1 : ℝ) = I.n⁻¹ * I.n := (inv_mul_cancel₀ I.n_pos.ne').symm
    _ ≤ I.n⁻¹ * (2 * I.L) := mul_le_mul_of_nonneg_left h1 h2.le
    _ = 2 * I.n⁻¹ * I.L := by ring

end Inst

theorem loc_of_p (t : ℕ) (ht : t < κ.T)
    (hp : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
      (fun I q x => ‖I.S.read (x q.2.2) (I.θ x q.1 t q.2.1)‖) 0) :
    ∃ ρ Q : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ, Dom Q 0 ∧
      ∀ (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω),
        1 ≤ Q I (k, B) x ∧ (I.step x k t).Loc B (I.X x) (ρ I (k, B) x) (Q I (k, B) x) := by
  obtain ⟨ρ, hρ, hρ0, hle⟩ := Dom.exists_max
    (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
    (F := fun I : Inst.{u} κ => Pt κ.K I.b × Option (Pt κ.K I.b × Pt κ.K I.b)) 3 2
    (fun I => card_pair_opt I.one_le_n)
    (X := fun I q f x => ‖I.S.read (x f.1) (I.θ x q.1 t (insPair f.2 q.2))‖)
    (hp.reindex (ι' := fun I : Inst.{u} κ => (Fin κ.K × Finset (Pt κ.K I.b)) ×
        (Pt κ.K I.b × Option (Pt κ.K I.b × Pt κ.K I.b)))
      fun I q => (q.1.1, insPair q.2.2 q.1.2, q.2.1))
  have hA := κ.one_le_A
  have hC := κ.one_le_C
  refine ⟨ρ, fun I q x => κ.A * κ.C * (1 + 3 * ρ I q x) ^ κ.c, ?_, fun I k B x => ?_⟩
  · have h1 : Dom (fun I q x => 1 + 3 * ρ I q x) 0 :=
      (Dom.const 1).add (((Dom.const 3).mul hρ).cast (by norm_num))
    exact ((Dom.const (κ.A * κ.C)).mul (h1.pow κ.c)).cast (by norm_num)
  have hr0 := hρ0 I (k, B) x
  have hpow : 1 ≤ (1 + 3 * ρ I (k, B) x) ^ κ.c := one_le_pow₀ (by linarith)
  have hAC : 1 ≤ κ.A * κ.C := one_le_mul_of_one_le_of_one_le hA hC
  have hQ1 : 1 ≤ κ.A * κ.C * (1 + 3 * ρ I (k, B) x) ^ κ.c :=
    one_le_mul_of_one_le_of_one_le hAC hpow
  refine ⟨hQ1, ?_⟩
  refine ⟨I.X_nonneg x, zero_le_one.trans hQ1, fun ϑ => I.sum_read_le x ϑ, fun s => ?_,
    fun s r j => ?_, fun s => ?_, fun s e he i hi => ?_⟩
  · exact (le_abs_self _).trans (hle I (k, B) (s, none) x)
  · exact (le_abs_self _).trans (hle I (k, B) (s, some (r, j)) x)
  · exact (I.hyp.grad_smooth (x s)).const_smul (I.S.wt k t s)
  · have h1 : iteratedFDeriv ℝ i (fun e => I.S.wt k t s • I.S.grad (x s) e) e
        = I.S.wt k t s • iteratedFDeriv ℝ i (I.S.grad (x s)) e :=
      iteratedFDeriv_const_smul_apply' (((I.hyp.grad_smooth (x s)).of_le
        (by exact_mod_cast hi)).contDiffAt)
    change ‖iteratedFDeriv ℝ i (fun e => I.S.wt k t s • I.S.grad (x s) e) e‖ ≤ _
    rw [h1, norm_smul]
    have h2 : ‖I.S.wt k t s‖ ≤ κ.A := I.hyp.wt_le k t ht s
    have h3 := I.hyp.grad_le (x s) e i hi
    have h4 : κ.C * (1 + ‖e‖) ^ κ.c ≤ κ.C * (1 + 3 * ρ I (k, B) x) ^ κ.c := by gcongr
    calc ‖I.S.wt k t s‖ * ‖iteratedFDeriv ℝ i (I.S.grad (x s)) e‖
        ≤ κ.A * (κ.C * (1 + 3 * ρ I (k, B) x) ^ κ.c) :=
          mul_le_mul h2 (h3.trans h4) (norm_nonneg _) (zero_le_one.trans hA)
      _ = _ := by ring

theorem step_dom {ι : Inst.{u} κ → Type v} {V G Q H Y : (I : Inst.{u} κ) → ι I → I.Ω → ℝ} {a : ℝ}
    (hV : Dom V a) (hQ : Dom Q 0) (hH : Dom H (a + 1 / 2)) (h0 : ∀ I i x, 0 ≤ Y I i x)
    (hG0 : ∀ I i x, 0 ≤ G I i x) (hG : ∀ I i x, G I i x ≤ I.X x * Q I i x * H I i x)
    (hle : ∀ I i x, Y I i x ≤ 2 * κ.A ^ 2 * V I i x + (I.L)⁻¹ * (2 * κ.A * G I i x)) : Dom Y a := by
  have hA : 0 ≤ κ.A := zero_le_one.trans κ.one_le_A
  have h1 : Dom (fun I i x => 2 * κ.A ^ 2 * V I i x) a :=
    ((Dom.const (2 * κ.A ^ 2)).mul hV).cast (by ring)
  have h2 : Dom (fun I i x => 4 * κ.A * (I.n ^ (-1 : ℝ) * (I.X x * (Q I i x * H I i x)))) a :=
    ((Dom.const (4 * κ.A)).mul ((Dom.npow (-1)).mul (X_dom'.mul (hQ.mul hH)))).cast (by ring)
  refine (h1.add h2).of_le h0 fun I i x => (hle I i x).trans (add_le_add le_rfl ?_)
  have hL := I.Linv_le
  have hL0 : 0 ≤ (I.L)⁻¹ := (inv_pos.2 I.L_pos).le
  have hn : 0 ≤ I.n ^ (-1 : ℝ) := Real.rpow_nonneg I.n_pos.le _
  calc (I.L)⁻¹ * (2 * κ.A * G I i x) ≤ (2 * I.n ^ (-1 : ℝ)) * (2 * κ.A * G I i x) :=
        mul_le_mul_of_nonneg_right hL (mul_nonneg (by positivity) (hG0 I i x))
    _ ≤ (2 * I.n ^ (-1 : ℝ)) * (2 * κ.A * (I.X x * Q I i x * H I i x)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (hG I i x) (by positivity)
    _ = _ := by ring

end CVNet
