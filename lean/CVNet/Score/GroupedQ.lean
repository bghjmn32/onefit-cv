import CVNet.Score.GroupedCore
import CVNet.Score.Variance
/-! # The quadratic-form condition of the stability interface -/

open MeasureTheory Finset
open CVNet.ScoreAux

namespace CVNet
universe u v w
variable {κ : Const}

theorem Qmax_ex : ∃ Q : (I : Inst.{u} κ) → Unit → I.Ω → ℝ, Dom Q 0 ∧ (∀ I i x, 0 ≤ Q I i x) ∧
    ∀ (I : Inst.{u} κ) (x : I.Ω) (p : Pt κ.K I.b), I.Qs x p.1 ∅ (x p) ≤ Q I () x := by
  have h := (Qs_dom' (κ := κ)).reindex (ι' := fun I : Inst.{u} κ => Unit × Pt κ.K I.b)
    (fun I q => (q.2.1, ∅, q.2.2))
  obtain ⟨Y, hY, hY0, hle⟩ := Dom.exists_max (ι := fun _ : Inst.{u} κ => Unit)
    (F := fun I : Inst.{u} κ => Pt κ.K I.b) 1 1
    (fun I => by rw [natcard_pt, pow_one, one_mul])
    (X := fun (I : Inst.{u} κ) (_ : Unit) (p : Pt κ.K I.b) (x : I.Ω) => I.Qs x p.1 ∅ (x (p.1, p.2))) h
  exact ⟨Y, hY, hY0, fun I x p => (le_abs_self _).trans (hle I () p x)⟩

theorem q1_same (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z)
    (r : Pt κ.K I.b) (hr : r.1 = k) : I.q1 x k B ζ r = 0 := by
  have : del r (I.θ x k κ.T) B = 0 := by
    unfold del Inst.θ; rw [I.run_insert_same x k κ.T B r hr, sub_self]
  unfold Inst.q1; rw [this, map_zero]

theorem mu1_ex : ∃ μ : (I : Inst.{u} κ) → Unit → I.Ω → ℝ, Dom μ (-1 / 2) ∧ (∀ I i x, 0 ≤ μ I i x) ∧
    ∀ (I : Inst.{u} κ) (x : I.Ω) (p r : Pt κ.K I.b), ‖I.q1 x p.1 ∅ (x p) r‖ ≤ μ I () x := by
  have h := (p1_dom (κ := κ) κ.T le_rfl).reindex
    (ι' := fun I : Inst.{u} κ => Unit × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
    (fun I q => (q.2.1.2.1, ∅, q.2))
  obtain ⟨Y, hY, hY0, hle⟩ := Dom.exists_max (ι := fun _ : Inst.{u} κ => Unit)
    (F := fun I : Inst.{u} κ => {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2}) 2 1 card_pair
    (X := fun (I : Inst.{u} κ) (_ : Unit) (q : {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2}) (x : I.Ω) =>
      ‖I.S.read (x q.1.2) (del q.1.1 (I.θ x q.1.2.1 κ.T) ∅)‖) h
  refine ⟨Y, hY, hY0, fun I x p r => ?_⟩
  by_cases hr : r = p
  · rw [q1_same I x p.1 ∅ (x p) r (by rw [hr]), norm_zero]; exact hY0 I () x
  · have := hle I () ⟨(r, p), hr⟩ x
    rw [abs_of_nonneg (norm_nonneg _)] at this
    exact this

theorem card_tri (I : Inst.{u} κ) :
    (Nat.card (Fin κ.K × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} × Fin I.b) : ℝ) ≤ 1 * I.n ^ 3 := by
  have h := card_pair I
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin κ.K),
    Nat.card_eq_fintype_card (α := Fin I.b), Fintype.card_fin, Fintype.card_fin]
  push_cast
  have hK : (0 : ℝ) ≤ κ.K := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ I.b := Nat.cast_nonneg _
  calc (κ.K : ℝ) * ((Nat.card {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} : ℝ) * I.b)
      ≤ (κ.K : ℝ) * ((1 * I.n ^ 2) * I.b) := by gcongr
    _ = 1 * I.n ^ 2 * (κ.K * I.b) := by ring
    _ = 1 * I.n ^ 3 := by rw [show (κ.K : ℝ) * I.b = I.n from rfl]; ring

theorem mu2_ex : ∃ μ : (I : Inst.{u} κ) → Unit → I.Ω → ℝ, Dom μ (-1) ∧ (∀ I i x, 0 ≤ μ I i x) ∧
    ∀ (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (i : Fin I.b) (r j : Pt κ.K I.b), r ≠ j →
      ‖I.q2 x k ∅ (x (k, i)) r j‖ ≤ μ I () x := by
  have h := (p2_test_dom (κ := κ) κ.T le_rfl).reindex
    (ι' := fun I : Inst.{u} κ =>
      Unit × (Fin κ.K × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} × Fin I.b))
    (fun I q => (q.2.1, ∅, q.2.2.1, q.2.2.2))
  obtain ⟨Y, hY, hY0, hle⟩ := Dom.exists_max (ι := fun _ : Inst.{u} κ => Unit)
    (F := fun I : Inst.{u} κ => Fin κ.K × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} × Fin I.b)
    3 1 card_tri
    (X := fun (I : Inst.{u} κ) (_ : Unit)
      (q : Fin κ.K × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} × Fin I.b) (x : I.Ω) =>
      ‖I.S.read (x (q.1, q.2.2)) (del q.2.1.1.1 (del q.2.1.1.2 (I.θ x q.1 κ.T)) ∅)‖) h
  refine ⟨Y, hY, hY0, fun I x k i r j hrj => ?_⟩
  have := hle I () (k, ⟨(r, j), hrj⟩, i) x
  rw [abs_of_nonneg (norm_nonneg _)] at this
  exact this

theorem risk1_max_ex : ∃ R : (I : Inst.{u} κ) → Unit → I.Ω → ℝ, Dom R (-1 / 2) ∧
    (∀ I i x, 0 ≤ R I i x) ∧ ∀ (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (r : Pt κ.K I.b),
      |del r (I.cv.risk I.P x k) ∅| ≤ R I () x := by
  obtain ⟨Kr, hKr, hr⟩ := risk_grp1_dom' (κ := κ)
  have h := hKr.reindex (ι' := fun I : Inst.{u} κ => Unit × Fin κ.K) (fun I q => (q.2, ∅))
  obtain ⟨Y, hY, hY0, hle⟩ := Dom.exists_max (ι := fun _ : Inst.{u} κ => Unit)
    (F := fun _ : Inst.{u} κ => Fin κ.K) 0 κ.K
    (fun I => by rw [Nat.card_eq_fintype_card, Fintype.card_fin, pow_zero, mul_one])
    (X := fun (I : Inst.{u} κ) (_ : Unit) (k : Fin κ.K) (x : I.Ω) => Kr I (k, ∅) x) h
  refine ⟨Y, hY, hY0, fun I x k r => ?_⟩
  have h1 := (hr I k ∅ x).2 (Pi.single r 1)
  have e1 : ∑ r', (Pi.single r (1 : ℝ) : Pt κ.K I.b → ℝ) r' * del r' (I.cv.risk I.P x k) ∅
      = del r (I.cv.risk I.P x k) ∅ := by
    rw [Finset.sum_eq_single r (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
      (fun h => absurd (mem_univ r) h), Pi.single_eq_same, one_mul]
  have e2 : ∑ r', ((Pi.single r (1 : ℝ) : Pt κ.K I.b → ℝ) r') ^ 2 = 1 := by
    rw [Finset.sum_eq_single r (fun b _ hb => by rw [Pi.single_eq_of_ne hb]; norm_num)
      (fun h => absurd (mem_univ r) h), Pi.single_eq_same, one_pow]
  rw [e1, e2, Real.sqrt_one, mul_one] at h1
  exact h1.trans ((le_abs_self _).trans (hle I () k x))

theorem dJ_max_ex : ∃ R : (I : Inst.{u} κ) → Unit → I.Ω → ℝ, Dom R (-1 / 2) ∧
    (∀ I i x, 0 ≤ R I i x) ∧ ∀ (I : Inst.{u} κ) (x : I.Ω) (p r : Pt κ.K I.b),
      |I.cv.dJ I.P x p r ∅| ≤ R I () x := by
  obtain ⟨Q, hQ, hQ0, hQle⟩ := Qmax_ex (κ := κ)
  obtain ⟨μ, hμ, hμ0, hμle⟩ := mu1_ex (κ := κ)
  obtain ⟨R, hR, hR0, hRle⟩ := risk1_max_ex (κ := κ)
  refine ⟨fun I i x => Q I i x * μ I i x + R I i x,
    ((hQ.mul hμ).cexp (show (0 : ℝ) + -1 / 2 = -1 / 2 by norm_num)).add hR,
    fun I i x => add_nonneg (mul_nonneg (hQ0 I i x) (hμ0 I i x)) (hR0 I i x), fun I x p r => ?_⟩
  rw [I.dJ_eq]
  refine (abs_sub _ _).trans (add_le_add ?_ (hRle I x p.1 r))
  exact (I.ls_one' x p.1 ∅ (x p) r).trans
    (mul_le_mul (hQle I x p) (hμle I x p r) (norm_nonneg _) (hQ0 I () x))

theorem dual_identity {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] (p : α → Prop)
    [DecidablePred p] (dd : β → α → α → ℝ) (a : α → β → ℝ) (c : α → ℝ) :
    ∑ r, c r * ∑ i, ∑ j ∈ univ.filter (fun j => p j ∧ j ≠ r), dd i r j * a j i
      = ∑ q : β × α, (if p q.2 then a q.2 q.1 else 0) * ∑ r ∈ univ.erase q.2, c r * dd q.1 r q.2 := by
  rw [Fintype.sum_prod_type]
  have hL : ∀ r, c r * ∑ i, ∑ j ∈ univ.filter (fun j => p j ∧ j ≠ r), dd i r j * a j i
      = ∑ i, ∑ j, if p j ∧ j ≠ r then c r * (dd i r j * a j i) else 0 := fun r => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  have hR : ∀ (i : β) (j : α), (if p j then a j i else 0) * ∑ r ∈ univ.erase j, c r * dd i r j
      = ∑ r, if p j ∧ j ≠ r then c r * (dd i r j * a j i) else 0 := fun i j => by
    rw [← Finset.filter_ne' univ j, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hp : p j <;> by_cases hr : r = j
    · simp [hp, hr]
    · simp only [hp, ite_true, hr, not_false_eq_true, ne_eq, true_and, Ne.symm hr]; ring
    · simp [hp, hr]
    · simp [hp]
  simp only [hL, hR]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The sum in `grpQ` for a fixed `r`, zero when `r` lies in fold `k`. -/
noncomputable def Inst.gQ (I : Inst.{u} κ) (k : Fin κ.K) (r : Pt κ.K I.b) (x : I.Ω) : ℝ :=
  if r.1 ≠ k then ∑ i : Fin I.b, ∑ j ∈ univ.filter (fun j : Pt κ.K I.b => j.1 ≠ k ∧ j ≠ r),
    I.cv.ddJ I.P x (k, i) r j ∅ * I.cv.dJ I.P x j (k, i) ∅ else 0

theorem Inst.am_gQ (I : Inst.{u} κ) (k : Fin κ.K) (r : Pt κ.K I.b) : AM I.law (I.gQ k r) := by
  unfold Inst.gQ
  by_cases hr : r.1 ≠ k
  · simp only [hr, ite_true, ne_eq, not_false_eq_true]
    exact AM.sum (F := fun (i : Fin I.b) (x : I.Ω) =>
        ∑ j ∈ univ.filter (fun j : Pt κ.K I.b => j.1 ≠ k ∧ j ≠ r),
          I.cv.ddJ I.P x (k, i) r j ∅ * I.cv.dJ I.P x j (k, i) ∅) univ fun i _ =>
      AM.sum (F := fun (j : Pt κ.K I.b) (x : I.Ω) =>
        I.cv.ddJ I.P x (k, i) r j ∅ * I.cv.dJ I.P x j (k, i) ∅) _ fun j _ =>
        (I.am_ddJ (k, i) r j ∅).mul (I.am_dJ j (k, i) ∅)
  · simp only [hr, ite_false]
    exact AM.const 0

theorem Inst.gQ_le (I : Inst.{u} κ) (k : Fin κ.K) (x : I.Ω) {a N : ℝ} (ha0 : 0 ≤ a) (hN0 : 0 ≤ N)
    (ha : ∀ p r : Pt κ.K I.b, |I.cv.dJ I.P x p r ∅| ≤ a)
    (hN : ∀ c : Pt κ.K I.b → ℝ, √(∑ q : Fin I.b × Pt κ.K I.b,
        (∑ r ∈ univ.erase q.2, c r * I.cv.ddJ I.P x (k, q.1) r q.2 ∅) ^ 2) ≤ N * √(∑ r, c r ^ 2)) :
    √(∑ r, I.gQ k r x ^ 2) ≤ I.n * a * N := by
  have hn0 : 0 ≤ I.n := zero_le_one.trans (one_le_n I)
  refine sqrt_sum_sq_le_of_dual univ _ (by positivity) ?_
  have e1 : ∑ r, I.gQ k r x * I.gQ k r x
      = ∑ r, I.gQ k r x * ∑ i : Fin I.b, ∑ j ∈ univ.filter (fun j : Pt κ.K I.b => j.1 ≠ k ∧ j ≠ r),
          I.cv.ddJ I.P x (k, i) r j ∅ * I.cv.dJ I.P x j (k, i) ∅ := by
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r.1 ≠ k
    · congr 1
      unfold Inst.gQ; rw [ite_eq_left hr]
    · have h0 : I.gQ k r x = 0 := by unfold Inst.gQ; rw [ite_eq_right hr]
      rw [h0, zero_mul, zero_mul]
  have e2 := dual_identity (β := Fin I.b) (fun j : Pt κ.K I.b => j.1 ≠ k)
    (fun i r j => I.cv.ddJ I.P x (k, i) r j ∅) (fun j i => I.cv.dJ I.P x j (k, i) ∅)
    (fun r => I.gQ k r x)
  rw [abs_of_nonneg (Finset.sum_nonneg fun r _ => mul_self_nonneg _), e1, e2]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have h1 : √(∑ q : Fin I.b × Pt κ.K I.b,
      (if q.2.1 ≠ k then I.cv.dJ I.P x q.2 (k, q.1) ∅ else 0) ^ 2) ≤ I.n * a := by
    have h := sqrt_sum_sq_le_card (univ : Finset (Fin I.b × Pt κ.K I.b))
      (fun q => if q.2.1 ≠ k then I.cv.dJ I.P x q.2 (k, q.1) ∅ else 0) ha0 I.card_fold_pt
      (fun q _ => by
        by_cases hq : q.2.1 ≠ k
        · simp only [hq, ite_true, ne_eq, not_false_eq_true]; exact ha _ _
        · simp only [hq, ite_false, abs_zero]; exact ha0)
    rwa [Real.sqrt_mul_self hn0] at h
  calc _ ≤ (I.n * a) * (N * √(∑ r, I.gQ k r x ^ 2)) :=
        mul_le_mul h1 (hN fun r => I.gQ k r x) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

theorem gQ_dom : Dom (ι := fun _ : Inst.{u} κ => Fin κ.K)
    (fun I k x => √(∑ r : Pt κ.K I.b, I.gQ k r x ^ 2)) (1 / 2) := by
  obtain ⟨Q, hQ, hQ0, hQle⟩ := Qmax_ex (κ := κ)
  obtain ⟨μ₁, hμ₁, hμ₁0, hμ₁le⟩ := mu1_ex (κ := κ)
  obtain ⟨μ₂, hμ₂, hμ₂0, hμ₂le⟩ := mu2_ex (κ := κ)
  obtain ⟨R, hR, hR0, hRle⟩ := dJ_max_ex (κ := κ)
  obtain ⟨Dg, hD, hDg⟩ := grp1θ_ex (κ := κ)
  obtain ⟨Mg, hM, hMg⟩ := grp2θ_ex (κ := κ)
  obtain ⟨Kr, hKr, hKrle⟩ := risk_grp2_dom' (κ := κ)
  have hQ' := hQ.reindex (ι' := fun _ : Inst.{u} κ => Fin κ.K) (fun _ _ => ())
  have hμ₁' := hμ₁.reindex (ι' := fun _ : Inst.{u} κ => Fin κ.K) (fun _ _ => ())
  have hμ₂' := hμ₂.reindex (ι' := fun _ : Inst.{u} κ => Fin κ.K) (fun _ _ => ())
  have hR' := hR.reindex (ι' := fun _ : Inst.{u} κ => Fin κ.K) (fun _ _ => ())
  have hX' := (X_dom (κ := κ)).reindex (ι' := fun _ : Inst.{u} κ => Fin κ.K) (fun _ _ => ())
  have hD' := hD.reindex (ι' := fun _ : Inst.{u} κ => Fin κ.K) (fun _ k => (k, ∅))
  have hM' := hM.reindex (ι' := fun _ : Inst.{u} κ => Fin κ.K) (fun _ k => (k, ∅))
  have hKr' := hKr.reindex (ι' := fun _ : Inst.{u} κ => Fin κ.K) (fun _ k => (k, ∅))
  have hn : Dom (ι := fun _ : Inst.{u} κ => Fin κ.K) (fun I _ _ => I.n) 1 := by
    refine Dom.mono (ι := fun _ : Inst.{u} κ => Fin κ.K) (Dom.npow 1) fun I k x => ?_
    rw [Real.rpow_one]
  have hs : Dom (ι := fun _ : Inst.{u} κ => Fin κ.K) (fun I _ _ => √I.n) (1 / 2) := sqrtn_dom
  have t1 := (hQ'.mul (hX'.mul hM')).cexp (show (0 : ℝ) + (1 / 2 + -1 / 2) = 0 by norm_num)
  have t2 := ((hQ'.mul hμ₁').mul (hX'.mul (hs.mul hD'))).cexp
    (show (0 : ℝ) + -1 / 2 + (1 / 2 + (1 / 2 + -1 / 2)) = 0 by norm_num)
  have r1 := (((Dom.const 2).mul hμ₁').cexp (show (0 : ℝ) + -1 / 2 = -1 / 2 by norm_num)).add
    (hμ₂'.mono_exp (show (-1 : ℝ) ≤ -1 / 2 by norm_num))
  have r2 := hμ₂'.add ((hμ₁'.pow 2).cexp (show ((2 : ℕ) : ℝ) * (-1 / 2) = -1 by norm_num))
  have t3 := (hn.mul (hQ'.mul (hs.mul (r1.mul r2)))).cexp
    (show (1 : ℝ) + (0 + (1 / 2 + (-1 / 2 + -1))) = 0 by norm_num)
  have t4 := (hs.mul hKr').cexp (show (1 / 2 : ℝ) + -1 / 2 = 0 by norm_num)
  have hall := ((hn.mul hR').mul (((t1.add t2).add t3).add t4)).cexp
    (show (1 : ℝ) + -1 / 2 + 0 = 1 / 2 by norm_num)
  refine Dom.mono (ι := fun _ : Inst.{u} κ => Fin κ.K) hall fun I k x => ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine le_trans ?_ (le_abs_self _)
  have hX0 := I.X_nonneg x
  have hn0 : 0 ≤ I.n := zero_le_one.trans (one_le_n I)
  have q0 := hQ0 I () x
  have m1 := hμ₁0 I () x
  have m2 := hμ₂0 I () x
  have d0 := (hDg I k ∅ x).1
  have M0 := (hMg I k ∅ x).1
  have k0 := (hKrle I k ∅ x).1
  refine I.gQ_le k x (hR0 I () x) (by positivity) (hRle I x) fun c => ?_
  exact I.grpC_det x k q0 m1 m2 d0 (fun i => hQle I x (k, i)) (fun i r => hμ₁le I x (k, i) r)
    (fun i r j hrj => hμ₂le I x k i r j hrj) c (erase_grp d0 (hDg I k ∅ x).2 c)
    ((hMg I k ∅ x).2 c) ((hKrle I k ∅ x).2 c)

theorem cond_grpQ' (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ (I : Inst.{u} κ) (k : Fin κ.K),
    ∑ r ∈ univ.filter (fun r : Pt κ.K I.b => r.1 ≠ k),
      ∫ x, (∑ i : Fin I.b, ∑ j ∈ univ.filter (fun j : Pt κ.K I.b => j.1 ≠ k ∧ j ≠ r),
        I.cv.ddJ I.P x (k, i) r j ∅ * I.cv.dJ I.P x j (k, i) ∅) ^ 2 ∂I.law ≤ C * I.n ^ ε * I.n := by
  obtain ⟨C, hC, hle⟩ := moment_sum (ι := fun _ : Inst.{u} κ => Fin κ.K)
    (F := fun I : Inst.{u} κ => Pt κ.K I.b)
    (fun I k r x => I.gQ k r x) (fun I k r => I.am_gQ k r) gQ_dom hε
  refine ⟨C, fun I k => ?_⟩
  have h1 := hle I k
  have e2 : C * I.n ^ (ε + 2 * (1 / 2)) = C * I.n ^ ε * I.n := by
    have : ε + 2 * (1 / 2) = ε + ((1 : ℤ) : ℝ) := by push_cast; ring
    rw [this, npow_split, zpow_one, mul_assoc]
  rw [e2] at h1
  refine le_trans (le_of_eq ?_) (le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun r : Pt κ.K I.b => r.1 ≠ k) univ)
    fun r _ _ => integral_nonneg fun x => sq_nonneg _) h1)
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := (Finset.mem_filter.1 hr).2
  unfold Inst.gQ
  simp only [hr', ite_true, ne_eq, not_false_eq_true]

end CVNet
