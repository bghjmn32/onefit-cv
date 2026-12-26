import CVNet.Reading.TangentElsewhere
/-! # Foldwise reading: the table averaged over the design of sources -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

section W
variable {b : ℕ}

/-- Weights of the draw inside one fold: `w_B(j) = (b/h) · 1{j ∈ B} / C(b,h)`, which sum to 1
over the subsets `B` with `h` points. -/
noncomputable def wB (h : ℕ) (j : Fin b) (B : Finset (Fin b)) : ℝ :=
  (b : ℝ) / h / (((univ : Finset (Fin b)).powersetCard h).card : ℝ) * if j ∈ B then 1 else 0

theorem wB_nonneg (h : ℕ) (j : Fin b) (B : Finset (Fin b)) : 0 ≤ wB h j B := by unfold wB; positivity

theorem wB_zero (h : ℕ) {j : Fin b} {B : Finset (Fin b)} (hj : j ∉ B) : wB h j B = 0 := by
  unfold wB; rw [ite_eq_right hj, mul_zero]

theorem sum_wB_mul (h : ℕ) (j : Fin b) (g : Finset (Fin b) → ℝ) :
    ∑ B ∈ (univ : Finset (Fin b)).powersetCard h, wB h j B * g B
      = (b : ℝ) / h * dsg_foldMean h fun B => if j ∈ B then g B else 0 := by
  unfold dsg_foldMean dsg_avg wB
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun B _ => ?_
  split_ifs <;> ring

theorem sum_wB {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (j : Fin b) :
    ∑ B ∈ (univ : Finset (Fin b)).powersetCard h, wB h j B = 1 := by
  have h1 := sum_wB_mul h j fun _ => 1
  simp only [mul_one] at h1
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [h1, dsg_fold_incl hh hb j]
  field_simp

theorem sum_wB_two {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (hb2 : 2 ≤ b) {j j' : Fin b} (hj : j ≠ j') :
    ∑ B ∈ (univ : Finset (Fin b)).powersetCard h, wB h j B * (if j' ∈ B then 1 else 0) ≤ (h : ℝ) / b := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hb0 : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  have hhb : (h : ℝ) ≤ b := by exact_mod_cast hb
  have e : (fun B : Finset (Fin b) => if j ∈ B then (if j' ∈ B then (1 : ℝ) else 0) else 0)
      = fun B => if j ∈ B ∧ j' ∈ B then 1 else 0 := by
    funext B; by_cases h1 : j ∈ B <;> by_cases h2 : j' ∈ B <;> simp [h1, h2]
  rw [sum_wB_mul, e, dsg_fold_incl2 hh hb hj]
  have h3 : (b : ℝ) / h * (h * ((h : ℝ) - 1) / (b * ((b : ℝ) - 1))) = ((h : ℝ) - 1) / ((b : ℝ) - 1) := by
    have : (b : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [h3, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end W

/-- The removed set that belongs to the source set `B` of the source fold `l`. -/
noncomputable def GB {K b : ℕ} (l : Fin K) (B : Finset (Fin b)) : Finset (Pt K b) := remSet false (fun _ => B) l

theorem mem_GB {K b : ℕ} {l : Fin K} {B : Finset (Fin b)} {s : Pt K b} : s ∈ GB l B ↔ s.1 = l ∧ s.2 ∈ B := by
  unfold GB remSet srcPts
  simp only [mem_filter, mem_univ, true_and, Bool.false_eq_true, false_or]
  exact and_comm

theorem GB_single {K b : ℕ} (q : Pt K b) : GB q.1 {q.2} = {q} := by
  ext s
  rw [mem_GB, mem_singleton, mem_singleton]
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩

/-- The difference table with source set `B` (constant design). -/
noncomputable def tabB (I : Inst.{u} κ) (x : I.Ω) (B : Finset (Fin I.b)) (p q : Pt κ.K I.b) : ℝ :=
  I.S.dfold κ.T x (fun _ => B) p q

theorem tabB_eq (I : Inst.{u} κ) (x : I.Ω) (B : Finset (Fin I.b)) {p q : Pt κ.K I.b} (h : p.1 ≠ q.1) :
    tabB I x B p q = fderiv ℝ (I.S.score (x p)) (I.S.read (x p) (I.S.par x p.1 ∅ κ.T))
      (I.S.read (x p) (I.S.tan 1 x p.1 (GB q.1 B) q κ.T).1) := by
  unfold tabB GDSpec.dfold GDSpec.dtil
  rw [ite_eq_right h]
  rfl

/-- For a single `B`: the additional forcing when the removed set changes from `{q}` to `{l} ×
B`. -/
noncomputable def dcB (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (q : Pt κ.K I.b) (B : Finset (Fin I.b)) (u : ℕ) : I.Θ :=
  I.S.curv x k (GB q.1 B) u (I.S.tan 1 x k (GB q.1 B) q u).1 - I.S.curv x k {q} u (I.S.tan 1 x k (GB q.1 B) q u).1

theorem tan_GB_sub (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (q : Pt κ.K I.b) (B : Finset (Fin I.b)) (t : ℕ) :
    I.S.tan 1 x k (GB q.1 B) q t - I.S.tan 1 x k {q} q t = I.S.tanF 1 x k {q} (dcB I x k q B) t := by
  have h1 : I.S.tan 1 x k (GB q.1 B) q t
      = I.S.tanF 1 x k {q} (fun u => I.S.force x k u q + dcB I x k q B u) t :=
    I.S.tanF_change I.S rfl rfl rfl rfl x k {q} (GB q.1 B) (fun u => I.S.force x k u q) t
  have h2 : I.S.tan 1 x k {q} q t = I.S.tanF 1 x k {q} (fun u => I.S.force x k u q) t := rfl
  rw [h1, h2, I.S.tanF_sub]
  simp only [add_sub_cancel_left]

/-- Weighted average of the tangent differences. -/
noncomputable def Vb (I : Inst.{u} κ) (h : ℕ) (x : I.Ω) (k : Fin κ.K) (q : Pt κ.K I.b) : I.Θ × I.Θ :=
  ∑ B ∈ (univ : Finset (Fin I.b)).powersetCard h, wB h q.2 B •
    (I.S.tan 1 x k (GB q.1 B) q κ.T - I.S.tan 1 x k {q} q κ.T)

theorem Vb_eq (I : Inst.{u} κ) (h : ℕ) (x : I.Ω) (k : Fin κ.K) (q : Pt κ.K I.b) :
    Vb I h x k q = I.S.tanF 1 x k {q} (fun u => ∑ B ∈ (univ : Finset (Fin I.b)).powersetCard h,
      wB h q.2 B • dcB I x k q B u) κ.T := by
  unfold Vb
  simp only [tan_GB_sub]
  exact I.S.tang_sum_tanF _ (fun B => wB h q.2 B) 1 x k {q} (fun B => dcB I x k q B) κ.T

theorem avg_dcB_le (I : Inst.{u} κ) (h : ℕ) (x : I.Ω) (k : Fin κ.K) {q : Pt κ.K I.b} (hq : q.1 ≠ k) (u : ℕ)
    {ρ Q η : ℝ} (hL : (I.step x k u).Loc ∅ (I.X x) ρ Q) (hη0 : 0 ≤ η)
    (hη : ∀ s, ∑ B ∈ (univ : Finset (Fin I.b)).powersetCard h, wB h q.2 B * ((if s.1 = q.1 ∧ s ≠ q ∧ s.2 ∈ B then 1 else 0)
      * ‖I.S.read (x s) (I.S.tan 1 x k (GB q.1 B) q u).1‖) ≤ η) :
    ‖∑ B ∈ (univ : Finset (Fin I.b)).powersetCard h, wB h q.2 B • dcB I x k q B u‖
      ≤ (I.L)⁻¹ * (I.X x * (√I.n * (Q * η))) := by
  have hQ := hL.Q_nonneg
  have hX := I.X_nonneg x
  have hL0 : 0 ≤ (I.L)⁻¹ := (inv_pos.2 I.L_pos).le
  obtain ⟨c, hc⟩ : ∃ c : Finset (Fin I.b) → Pt κ.K I.b → ℝ, ∀ B s, c B s =
      (if s.1 ≠ k ∧ s ∉ GB q.1 B then (1 : ℝ) else 0) - if s.1 ≠ k ∧ s ∉ ({q} : Finset (Pt κ.K I.b)) then 1 else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hcle : ∀ B, q.2 ∈ B → ∀ s, |c B s| ≤ if s.1 = q.1 ∧ s ≠ q ∧ s.2 ∈ B then 1 else 0 := by
    intro B hB s
    rw [hc]
    simp only [mem_GB, mem_singleton]
    by_cases h1 : s = q
    · subst h1; simp [hB]
    · by_cases h2 : s.1 = q.1 ∧ s.2 ∈ B
      · have : s.1 ≠ k := by rw [h2.1]; exact hq
        simp [h1, h2.1, h2.2, hq]
      · have h3 : ¬(s.1 = q.1 ∧ s ≠ q ∧ s.2 ∈ B) := fun h => h2 ⟨h.1, h.2.2⟩
        rw [ite_eq_right h3]
        simp only [h1, h2, not_false_eq_true, and_true]
        rw [sub_self, abs_zero]
  have e1 : ∑ B ∈ (univ : Finset (Fin I.b)).powersetCard h, wB h q.2 B • dcB I x k q B u
      = (I.L)⁻¹ • ∑ s, (ContinuousLinearMap.adjoint (I.S.read (x s)))
        (∑ B ∈ (univ : Finset (Fin I.b)).powersetCard h, (wB h q.2 B * c B s) •
          I.hes x k u s (I.S.read (x s) (I.S.tan 1 x k (GB q.1 B) q u).1)) := by
    unfold dcB
    simp only [I.curv_sub, ← hc]
    simp only [smul_comm _ (I.L)⁻¹]
    rw [← smul_sum]
    congr 1
    simp only [smul_sum, map_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun B _ => ?_
    rw [← map_smul, smul_smul]
  rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hL0]
  refine mul_le_mul_of_nonneg_left ((hL.grp_adjLe _).trans (mul_le_mul_of_nonneg_left ?_ hX)) hL0
  refine (l2N_mono (v := fun _ => Q * η) (fun s => norm_nonneg _) fun s => ?_).trans
    (by rw [l2N_const (by positivity), I.grp_card_pt])
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hη s) hQ))
  rw [mul_sum]
  refine sum_le_sum fun B _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (wB_nonneg h q.2 B)]
  by_cases hB : q.2 ∈ B
  · have h1 : ‖I.hes x k u s (I.S.read (x s) (I.S.tan 1 x k (GB q.1 B) q u).1)‖
        ≤ Q * ‖I.S.read (x s) (I.S.tan 1 x k (GB q.1 B) q u).1‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (StepD.tang_loc_norms hL s).2 (norm_nonneg _))
    have h2 := hcle B hB s
    have h3 := wB_nonneg h q.2 B
    have h4 : (0 : ℝ) ≤ if s.1 = q.1 ∧ s ≠ q ∧ s.2 ∈ B then 1 else 0 := by split_ifs <;> norm_num
    calc wB h q.2 B * |c B s| * ‖I.hes x k u s (I.S.read (x s) (I.S.tan 1 x k (GB q.1 B) q u).1)‖
        ≤ wB h q.2 B * (if s.1 = q.1 ∧ s ≠ q ∧ s.2 ∈ B then 1 else 0)
          * (Q * ‖I.S.read (x s) (I.S.tan 1 x k (GB q.1 B) q u).1‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 h3) h1 (norm_nonneg _) (mul_nonneg h3 h4)
      _ = _ := by ring
  · rw [wB_zero h hB]; simp

end Reading
end CVNet
