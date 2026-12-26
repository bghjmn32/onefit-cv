import CVNet.Reading.RowBound
/-! # Foldwise reading: adding one source -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

theorem GB_insert {K b : ℕ} (l : Fin K) (s : Fin b) (C : Finset (Fin b)) :
    (GB l (insert s C) : Finset (Pt K b)) = insert (l, s) (GB l C) := by
  ext p
  simp only [mem_GB, mem_insert, Prod.ext_iff]
  tauto

/-- Readout direction after leave-one-out centring. -/
noncomputable def cdir (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (i : Fin I.b) : I.Θ :=
  I.S.readDir κ.T x (k, i) - ((I.b : ℝ) - 1)⁻¹ • ∑ u ∈ univ.filter (fun u : Fin I.b => u ≠ i), I.S.readDir κ.T x (k, u)

theorem readDir_le (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (i : Fin I.b) :
    ‖I.S.readDir κ.T x (k, i)‖ ≤ I.X x * I.Qs x k ∅ (x (k, i)) := by
  unfold GDSpec.readDir
  refine (I.adj_read_le x (k, i) _).trans (mul_le_mul_of_nonneg_left ?_ (I.X_nonneg x))
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, norm_one, mul_one]
  exact (I.score_norms x k ∅ (x (k, i))).1

theorem cdir_le (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) {Q : ℝ} (hQ : ∀ i, I.Qs x k ∅ (x (k, i)) ≤ Q) (i : Fin I.b) :
    ‖cdir I x k i‖ ≤ 2 * (I.X x * Q) := by
  have hb2 : (2 : ℝ) ≤ I.b := by exact_mod_cast I.two_le_b
  have hB0 : 0 < (I.b : ℝ) - 1 := by linarith
  have h1 : ∀ i, ‖I.S.readDir κ.T x (k, i)‖ ≤ I.X x * Q := fun i =>
    (readDir_le I x k i).trans (mul_le_mul_of_nonneg_left (hQ i) (I.X_nonneg x))
  unfold cdir
  refine (norm_sub_le _ _).trans ?_
  have h2 : ‖((I.b : ℝ) - 1)⁻¹ • ∑ u ∈ univ.filter (fun u : Fin I.b => u ≠ i), I.S.readDir κ.T x (k, u)‖ ≤ I.X x * Q := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hB0.le), inv_mul_le_iff₀ hB0]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun u _ => h1 u).trans (le_of_eq ?_))
    rw [sum_const, nsmul_eq_mul, CVArray.card_ne i]
  linarith [h1 i]

theorem tabB_eq_inner (I : Inst.{u} κ) (x : I.Ω) (B : Finset (Fin I.b)) {p q : Pt κ.K I.b} (h : p.1 ≠ q.1) :
    tabB I x B p q = inner ℝ (I.S.readDir κ.T x p) (I.S.tan 1 x p.1 (GB q.1 B) q κ.T).1 :=
  I.S.tang_dtil_eq_inner κ.T 1 false x (fun _ => B) h

theorem center_tabB (I : Inst.{u} κ) (x : I.Ω) (B : Finset (Fin I.b)) {k l : Fin κ.K} (hkl : k ≠ l) (i j : Fin I.b) :
    center (tabB I x B) (k, i) (l, j) = inner ℝ (cdir I x k i) (I.S.tan 1 x k (GB l B) (l, j) κ.T).1 := by
  unfold center cdir
  rw [inner_sub_left, real_inner_smul_left, sum_inner, tabB_eq_inner I x B (p := (k, i)) (q := (l, j)) hkl,
    div_eq_inv_mul]
  congr 2
  exact sum_congr rfl fun u _ => tabB_eq_inner I x B (p := (k, u)) (q := (l, j)) hkl

theorem tan_insert_sub (I : Inst.{u} κ) (x : I.Ω) {k l : Fin κ.K} (hkl : k ≠ l) {s : Fin I.b} {C : Finset (Fin I.b)}
    (hs : s ∉ C) (j : Fin I.b) (t : ℕ) :
    I.S.tan 1 x k (GB l (insert s C)) (l, j) t - I.S.tan 1 x k (GB l C) (l, j) t
      = I.S.tanF 1 x k (GB l C) (fun u => -((I.L)⁻¹ • (ContinuousLinearMap.adjoint (I.S.read (x (l, s))))
        (I.hes x k u (l, s) (I.S.read (x (l, s)) (I.S.tan 1 x k (GB l (insert s C)) (l, j) u).1)))) t := by
  have h0 : ((l, s) : Pt κ.K I.b) ∉ GB l C := fun h => hs (mem_GB.1 h).2
  have h1 : I.S.tan 1 x k (GB l (insert s C)) (l, j) t
      = I.S.tanF 1 x k (GB l C) (fun u => I.S.force x k u (l, j)
        + (I.S.curv x k (GB l (insert s C)) u (I.S.tan 1 x k (GB l (insert s C)) (l, j) u).1
          - I.S.curv x k (GB l C) u (I.S.tan 1 x k (GB l (insert s C)) (l, j) u).1)) t :=
    I.S.tanF_change I.S rfl rfl rfl rfl x k (GB l C) (GB l (insert s C)) (fun u => I.S.force x k u (l, j)) t
  have h2 : I.S.tan 1 x k (GB l C) (l, j) t = I.S.tanF 1 x k (GB l C) (fun u => I.S.force x k u (l, j)) t := rfl
  have h3 : ∀ u ϑ, I.S.curv x k (GB l (insert s C)) u ϑ - I.S.curv x k (GB l C) u ϑ
      = -((I.L)⁻¹ • (ContinuousLinearMap.adjoint (I.S.read (x (l, s)))) (I.hes x k u (l, s) (I.S.read (x (l, s)) ϑ))) := by
    intro u ϑ
    rw [GB_insert]
    exact I.curv_insert x k (s := (l, s)) (Ne.symm hkl) h0 u ϑ
  simp only [h3] at h1
  rw [h1, h2, I.S.tanF_sub]
  simp only [add_sub_cancel_left]

/-- Readout of the backward multiplier at the sample `(l, s)`. -/
noncomputable def aw (I : Inst.{u} κ) (x : I.Ω) (k l : Fin κ.K) (C : Finset (Fin I.b)) (u : ℕ) (i s : Fin I.b) : I.E :=
  I.S.read (x (l, s)) (I.S.adj 1 x k (GB l C) κ.T (cdir I x k i) u)

/-- Readout at the sample `(l, s)` of the tangent of the source `(l, j)` (removed set containing
`s`). -/
noncomputable def vv (I : Inst.{u} κ) (x : I.Ω) (k l : Fin κ.K) (C : Finset (Fin I.b)) (u : ℕ) (s j : Fin I.b) : I.E :=
  I.S.read (x (l, s)) (I.S.tan 1 x k (GB l (insert s C)) (l, j) u).1

theorem center_insert_sub (I : Inst.{u} κ) (x : I.Ω) {k l : Fin κ.K} (hkl : k ≠ l) {s : Fin I.b} {C : Finset (Fin I.b)}
    (hs : s ∉ C) (i j : Fin I.b) :
    center (tabB I x (insert s C)) (k, i) (l, j) - center (tabB I x C) (k, i) (l, j)
      = -∑ u ∈ range κ.T, (I.L)⁻¹ * inner ℝ (aw I x k l C u i s) (I.hes x k u (l, s) (vv I x k l C u s j)) := by
  rw [center_tabB I x _ hkl, center_tabB I x _ hkl, ← inner_sub_right, ← Prod.fst_sub, tan_insert_sub I x hkl hs j,
    I.S.inner_tanF, ← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [inner_neg_right, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem Yp_insert_sub (I : Inst.{u} κ) (x : I.Ω) {k l : Fin κ.K} (hkl : k ≠ l) (A : Finset (Fin I.b)) {s : Fin I.b}
    {C : Finset (Fin I.b)} (hs : s ∉ C) :
    Yp I x k l A (insert s C) - Yp I x k l A C
      = ∑ i ∈ A, center (tabB I x (insert s C)) (k, i) (l, s) * center (tabB I x A) (l, s) (k, i)
        - ∑ u ∈ range κ.T, (I.L)⁻¹ * ∑ i ∈ A, inner ℝ (aw I x k l C u i s)
          (I.hes x k u (l, s) (∑ j ∈ C, center (tabB I x A) (l, j) (k, i) • vv I x k l C u s j)) := by
  have e1 : ∀ i, ∑ j ∈ insert s C, center (tabB I x (insert s C)) (k, i) (l, j) * center (tabB I x A) (l, j) (k, i)
      = center (tabB I x (insert s C)) (k, i) (l, s) * center (tabB I x A) (l, s) (k, i)
        + ∑ j ∈ C, center (tabB I x (insert s C)) (k, i) (l, j) * center (tabB I x A) (l, j) (k, i) := fun i =>
    sum_insert hs
  unfold Yp
  simp only [e1, sum_add_distrib]
  rw [add_sub_assoc, ← sum_sub_distrib, sub_eq_add_neg (∑ i ∈ A, _)]
  congr 1
  have e2 : ∀ i, (∑ j ∈ C, center (tabB I x (insert s C)) (k, i) (l, j) * center (tabB I x A) (l, j) (k, i))
      - ∑ j ∈ C, center (tabB I x C) (k, i) (l, j) * center (tabB I x A) (l, j) (k, i)
      = -∑ u ∈ range κ.T, (I.L)⁻¹ * inner ℝ (aw I x k l C u i s)
          (I.hes x k u (l, s) (∑ j ∈ C, center (tabB I x A) (l, j) (k, i) • vv I x k l C u s j)) := by
    intro i
    rw [← sum_sub_distrib]
    simp only [← sub_mul, center_insert_sub I x hkl hs]
    simp only [neg_mul, sum_neg_distrib, sum_mul]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [map_sum, inner_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, real_inner_smul_right]; ring
  simp only [e2, sum_neg_distrib]
  rw [sum_comm]
  simp only [mul_sum]

theorem inc_le (I : Inst.{u} κ) (x : I.Ω) {k l : Fin κ.K} (hkl : k ≠ l) {A C : Finset (Fin I.b)} {h : ℕ}
    (cA : A.card = h) (cC : C.card + 1 = h) (h2 : 2 * h ≤ I.b) {α β R δ : ℝ} (hα : 0 ≤ α) (_hδ : 0 ≤ δ)
    {Qu ν : ℕ → ℝ} (_hQ0 : ∀ u, 0 ≤ Qu u) (_hν0 : ∀ u, 0 ≤ ν u)
    (h1a : ∀ s, s ∉ C → ∀ i, |center (tabB I x (insert s C)) (k, i) (l, s)| ≤ α)
    (h1b : ∀ i ∈ A, ∀ j, |center (tabB I x A) (l, j) (k, i)| ≤ β)
    (hR : ∀ v : Fin I.b → I.E, ∑ i ∈ A, ‖∑ j ∈ C, center (tabB I x A) (l, j) (k, i) • v j‖ ^ 2 ≤ R ^ 2 * ∑ j ∈ C, ‖v j‖ ^ 2)
    (hν : ∀ u < κ.T, ∀ s, s ∉ C → ∀ j ∈ C, ‖vv I x k l C u s j‖ ≤ ν u)
    (hQ : ∀ u < κ.T, ∀ s, ‖I.hes x k u (l, s)‖ ≤ Qu u)
    (hadj : ∀ u < κ.T, ∀ i, ‖I.S.adj 1 x k (GB l C) κ.T (cdir I x k i) u‖ ≤ δ) :
    dsg_avg (univ \ C) (fun s => (Yp I x k l A (insert s C) - Yp I x k l A C) ^ 2)
      ≤ (h : ℝ) ^ 2 * (2 * (α * β) ^ 2 + 4 * κ.T / I.b * ((I.L)⁻¹ ^ 2 * ((I.X x * δ) ^ 2 * (R ^ 2
        * ∑ u ∈ range κ.T, (Qu u * ν u) ^ 2)))) := by
  have hX := I.X_nonneg x
  have hh1 : 1 ≤ h := by omega
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have hL0 : 0 ≤ (I.L)⁻¹ := (inv_pos.2 I.L_pos).le
  have hcC : (C.card : ℝ) ≤ h := by exact_mod_cast (by omega : C.card ≤ h)
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin I.b), S = univ \ C := ⟨_, rfl⟩
  have hSc : (I.b : ℝ) / 2 ≤ S.card := by
    have h3 : S.card = I.b - C.card := by rw [hS, card_sdiff_of_subset (subset_univ C)]; simp
    have h4 : I.b ≤ 2 * S.card := by omega
    have h5 : (I.b : ℝ) ≤ 2 * S.card := by exact_mod_cast h4
    linarith
  have hSpos : (0 : ℝ) < S.card := by linarith
  have hmem : ∀ s ∈ S, s ∉ C := fun s hs => by rw [hS] at hs; exact (mem_sdiff.1 hs).2
  have hne : S.Nonempty := card_pos.1 (by exact_mod_cast hSpos)
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Fin I.b → ℝ, ∀ u s, w u s = ∑ i ∈ A, ‖aw I x k l C u i s‖ ^ 2 := ⟨_, fun _ _ => rfl⟩
  have hw0 : ∀ u s, 0 ≤ w u s := fun u s => by rw [hw]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hpt : ∀ s ∈ S, (Yp I x k l A (insert s C) - Yp I x k l A C) ^ 2
      ≤ 2 * (h * (α * β)) ^ 2 + 2 * (κ.T * ∑ u ∈ range κ.T, (I.L)⁻¹ ^ 2 * ((Qu u * ν u) ^ 2 * (R ^ 2 * (h * w u s)))) := by
    intro s hs
    have hsC := hmem s hs
    rw [Yp_insert_sub I x hkl A hsC]
    obtain ⟨a, ha⟩ : ∃ a, a = ∑ i ∈ A, center (tabB I x (insert s C)) (k, i) (l, s) * center (tabB I x A) (l, s) (k, i) :=
      ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ u, c u = (I.L)⁻¹ * ∑ i ∈ A, inner ℝ (aw I x k l C u i s)
          (I.hes x k u (l, s) (∑ j ∈ C, center (tabB I x A) (l, j) (k, i) • vv I x k l C u s j)) := ⟨_, fun _ => rfl⟩
    rw [← ha]
    simp only [← hc]
    have b1 : a ^ 2 ≤ (h * (α * β)) ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [ha]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => α * β) fun i hi => ?_).trans (le_of_eq ?_))
      · rw [abs_mul]
        exact mul_le_mul (h1a s hsC i) (h1b i hi s) (abs_nonneg _) hα
      · rw [sum_const, nsmul_eq_mul, cA]
    have b2 : ∀ u ∈ range κ.T, c u ^ 2 ≤ (I.L)⁻¹ ^ 2 * ((Qu u * ν u) ^ 2 * (R ^ 2 * (h * w u s))) := by
      intro u hu
      have hu' := mem_range.1 hu
      rw [hc, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      obtain ⟨z, hz⟩ : ∃ z : Fin I.b → I.E, ∀ i, z i = ∑ j ∈ C, center (tabB I x A) (l, j) (k, i) • vv I x k l C u s j :=
        ⟨_, fun _ => rfl⟩
      simp only [← hz]
      have z1 : ∑ i ∈ A, ‖z i‖ ^ 2 ≤ R ^ 2 * (h * ν u ^ 2) := by
        simp only [hz]
        refine (hR fun j => vv I x k l C u s j).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        refine (sum_le_sum (g := fun _ => ν u ^ 2) fun j hj => pow_le_pow_left₀ (norm_nonneg _) (hν u hu' s hsC j hj) 2).trans ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcC (sq_nonneg _)
      have z2 : |∑ i ∈ A, inner ℝ (aw I x k l C u i s) (I.hes x k u (l, s) (z i))|
          ≤ Qu u * ∑ i ∈ A, ‖aw I x k l C u i s‖ * ‖z i‖ := by
        rw [mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        refine (abs_real_inner_le_norm _ _).trans ?_
        have z3 : ‖I.hes x k u (l, s) (z i)‖ ≤ Qu u * ‖z i‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hQ u hu' s) (norm_nonneg _))
        calc _ ≤ ‖aw I x k l C u i s‖ * (Qu u * ‖z i‖) := mul_le_mul_of_nonneg_left z3 (norm_nonneg _)
          _ = _ := by ring
      have z4 := sum_mul_sq_le_sq_mul_sq A (fun i => ‖aw I x k l C u i s‖) fun i => ‖z i‖
      rw [← hw] at z4
      calc (∑ i ∈ A, inner ℝ (aw I x k l C u i s) (I.hes x k u (l, s) (z i))) ^ 2
          ≤ (Qu u * ∑ i ∈ A, ‖aw I x k l C u i s‖ * ‖z i‖) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) z2 2
        _ = Qu u ^ 2 * (∑ i ∈ A, ‖aw I x k l C u i s‖ * ‖z i‖) ^ 2 := mul_pow _ _ _
        _ ≤ Qu u ^ 2 * (w u s * (R ^ 2 * (h * ν u ^ 2))) :=
            mul_le_mul_of_nonneg_left (z4.trans (mul_le_mul_of_nonneg_left z1 (hw0 u s))) (sq_nonneg _)
        _ = _ := by ring
    have b3 : (∑ u ∈ range κ.T, c u) ^ 2
        ≤ κ.T * ∑ u ∈ range κ.T, (I.L)⁻¹ ^ 2 * ((Qu u * ν u) ^ 2 * (R ^ 2 * (h * w u s))) := by
      have := sq_sum_le_card_mul_sum_sq (s := range κ.T) (f := c)
      rw [card_range] at this
      exact this.trans (mul_le_mul_of_nonneg_left (sum_le_sum b2) (Nat.cast_nonneg _))
    nlinarith [sq_nonneg (a + ∑ u ∈ range κ.T, c u)]
  have hws : ∀ u ∈ range κ.T, ∑ s ∈ S, w u s ≤ h * (I.X x * δ) ^ 2 := by
    intro u hu
    have hu' := mem_range.1 hu
    simp only [hw]
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => (I.X x * δ) ^ 2) fun i _ => ?_).trans (le_of_eq (by rw [sum_const, nsmul_eq_mul, cA]))
    obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = I.S.adj 1 x k (GB l C) κ.T (cdir I x k i) u := ⟨_, rfl⟩
    have h3 : ∑ s ∈ S, ‖aw I x k l C u i s‖ ^ 2 ≤ ∑ p, ‖I.S.read (x p) ζ‖ ^ 2 := by
      calc ∑ s ∈ S, ‖aw I x k l C u i s‖ ^ 2 ≤ ∑ s : Fin I.b, ‖I.S.read (x (l, s)) ζ‖ ^ 2 := by
            unfold aw; rw [← hζ]; exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ ≤ _ := by
            rw [Fintype.sum_prod_type (f := fun p : Pt κ.K I.b => ‖I.S.read (x p) ζ‖ ^ 2)]
            exact single_le_sum (f := fun l => ∑ j : Fin I.b, ‖I.S.read (x (l, j)) ζ‖ ^ 2)
              (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ l)
    refine h3.trans ?_
    have h4 : √(∑ p, ‖I.S.read (x p) ζ‖ ^ 2) ≤ I.X x * δ :=
      (I.sum_read_le x ζ).trans (mul_le_mul_of_nonneg_left (by rw [hζ]; exact hadj u hu' i) hX)
    calc _ = √(∑ p, ‖I.S.read (x p) ζ‖ ^ 2) ^ 2 := (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
  rw [← hS]
  refine (dsg_avg_mono hpt).trans ?_
  rw [dsg_avg_add, dsg_avg_const hne, dsg_avg_const_mul, dsg_avg_const_mul]
  have hG : dsg_avg S (fun s => ∑ u ∈ range κ.T, (I.L)⁻¹ ^ 2 * ((Qu u * ν u) ^ 2 * (R ^ 2 * (h * w u s))))
      ≤ 2 / I.b * ((I.L)⁻¹ ^ 2 * (h ^ 2 * ((I.X x * δ) ^ 2 * (R ^ 2 * ∑ u ∈ range κ.T, (Qu u * ν u) ^ 2)))) := by
    unfold dsg_avg
    have h3 : ∑ s ∈ S, ∑ u ∈ range κ.T, (I.L)⁻¹ ^ 2 * ((Qu u * ν u) ^ 2 * (R ^ 2 * (h * w u s)))
        ≤ (I.L)⁻¹ ^ 2 * (h ^ 2 * ((I.X x * δ) ^ 2 * (R ^ 2 * ∑ u ∈ range κ.T, (Qu u * ν u) ^ 2))) := by
      rw [sum_comm]
      simp only [mul_sum]
      refine sum_le_sum fun u hu => ?_
      have e : ∀ s, (I.L)⁻¹ ^ 2 * ((Qu u * ν u) ^ 2 * (R ^ 2 * (h * w u s)))
          = ((I.L)⁻¹ ^ 2 * ((Qu u * ν u) ^ 2 * (R ^ 2 * h))) * w u s := fun s => by ring
      simp only [e]
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (hws u hu) (by positivity)).trans (le_of_eq (by ring))
    have h4 : 0 ≤ (I.L)⁻¹ ^ 2 * (h ^ 2 * ((I.X x * δ) ^ 2 * (R ^ 2 * ∑ u ∈ range κ.T, (Qu u * ν u) ^ 2))) := by
      have : 0 ≤ ∑ u ∈ range κ.T, (Qu u * ν u) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      positivity
    rw [div_le_iff₀ hSpos]
    refine h3.trans ?_
    have h5 : 1 ≤ 2 / (I.b : ℝ) * S.card := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb0]; linarith
    calc _ = 1 * _ := (one_mul _).symm
      _ ≤ 2 / (I.b : ℝ) * S.card * _ := mul_le_mul_of_nonneg_right h5 h4
      _ = _ := by ring
  have hT0 : (0 : ℝ) ≤ κ.T := Nat.cast_nonneg _
  have hG' := mul_le_mul_of_nonneg_left hG hT0
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hG' (by norm_num : (0 : ℝ) ≤ 2))).trans (le_of_eq ?_)
  ring

end Reading
end CVNet
