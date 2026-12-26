import CVNet.Reading.CenteredTable
/-! # Foldwise reading: the error from the signs -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

section Pure
variable {K b : ℕ}

theorem pairSignMean_eq (f : PairSigns K b → ℝ) : pairSignMean f = avg univ f := by
  unfold pairSignMean avg
  congr 1
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul]
  push_cast
  congr 1
  ring

theorem pairSignMean_one (k : Fin K) (F : (Pt K b → Bool) → ℝ) :
    pairSignMean (fun e => F (e k)) = signMean F := by
  classical
  unfold pairSignMean signMean
  have h1 : ∑ e : PairSigns K b, F (e k)
      = (Fintype.card ({j : Fin K // j ≠ k} → Pt K b → Bool) : ℝ) * ∑ f : Pt K b → Bool, F f := by
    rw [Fintype.sum_equiv (Equiv.funSplitAt k (Pt K b → Bool)) (fun e : PairSigns K b => F (e k))
      (fun p => F p.1) fun e => rfl, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [mul_sum]
  have h2 : (Fintype.card ({j : Fin K // j ≠ k} → Pt K b → Bool) : ℝ) * (2 : ℝ) ^ (K * b) = (2 : ℝ) ^ (K * (K * b)) := by
    have h3 : Fintype.card {j : Fin K // j ≠ k} = K - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, h3,
      ← pow_mul]
    push_cast
    rw [← pow_add]
    congr 1
    have hK : 1 ≤ K := by have := k.2; omega
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have h4 : (0 : ℝ) < (2 : ℝ) ^ (K * b) := by positivity
  have h5 : (0 : ℝ) < (2 : ℝ) ^ (K * (K * b)) := by positivity
  rw [h1, div_eq_div_iff h5.ne' h4.ne', ← h2]
  ring

theorem pairSignMean_mono {f g : PairSigns K b → ℝ} (h : ∀ e, f e ≤ g e) : pairSignMean f ≤ pairSignMean g := by
  rw [pairSignMean_eq, pairSignMean_eq]; exact avg_mono fun e _ => h e

theorem pairSignMean_nonneg {f : PairSigns K b → ℝ} (h : ∀ e, 0 ≤ f e) : 0 ≤ pairSignMean f :=
  div_nonneg (sum_nonneg fun e _ => h e) (by positivity)

theorem pairSignMean_const (c : ℝ) : pairSignMean (fun _ : PairSigns K b => c) = c := by
  rw [pairSignMean_eq]; exact avg_const ⟨fun _ _ => true, mem_univ _⟩ c

theorem pairSignMean_add (f g : PairSigns K b → ℝ) :
    pairSignMean (fun e => f e + g e) = pairSignMean f + pairSignMean g := by
  simp only [pairSignMean_eq]; exact avg_add _ f g

theorem pairSignMean_const_mul (c : ℝ) (f : PairSigns K b → ℝ) :
    pairSignMean (fun e => c * f e) = c * pairSignMean f := by
  simp only [pairSignMean_eq]; exact avg_const_mul _ c f

theorem pairSignMean_sum {ι : Type*} (s : Finset ι) (f : ι → PairSigns K b → ℝ) :
    pairSignMean (fun e => ∑ i ∈ s, f i e) = ∑ i ∈ s, pairSignMean (f i) := by
  unfold pairSignMean; rw [sum_comm, sum_div]

theorem signMean_abs_le {f : (Pt K b → Bool) → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : signMean (fun e => f e ^ 2) ≤ c ^ 2) :
    signMean (fun e => |f e|) ≤ c := by
  have h1 : signMean (fun e => |f e|) ≤ √(signMean fun e => f e ^ 2) := by
    have := dsg_avg_abs_le_sqrt (univ : Finset (Pt K b → Bool)) f
    rw [signMean_eq, signMean_eq]; exact this
  refine h1.trans ?_
  calc √(signMean fun e => f e ^ 2) ≤ √(c ^ 2) := Real.sqrt_le_sqrt h
    _ = c := Real.sqrt_sq hc

/-- The point `(l, j)` of fold `l` as a function of `j`. -/
def foldEmb (l : Fin K) : Fin b ↪ Pt K b := ⟨fun j => (l, j), fun _ _ h => congrArg Prod.snd h⟩

theorem pair_expand (l : Fin K) (S T : Finset (Fin b)) (M N : Fin b → Fin b → ℝ) (e : Pt K b → Bool) :
    (∑ i ∈ S, (∑ j ∈ T, sg (e (l, j)) * M i j) * (∑ j ∈ T, sg (e (l, j)) * N j i))
        - ∑ i ∈ S, ∑ j ∈ T, M i j * N j i
      = ∑ p ∈ (T.map (foldEmb l)).offDiag, (sg (e p.1) * sg (e p.2)) * ∑ i ∈ S, M i p.1.2 * N p.2.2 i := by
  classical
  set A : Finset (Pt K b) := T.map (foldEmb l) with hA
  have hM : ∀ (f : Pt K b → ℝ), ∑ p ∈ A, f p = ∑ j ∈ T, f (l, j) := fun f => by
    rw [hA, sum_map]; rfl
  have h1 : ∑ i ∈ S, (∑ j ∈ T, sg (e (l, j)) * M i j) * (∑ j ∈ T, sg (e (l, j)) * N j i)
      = ∑ p ∈ A ×ˢ A, (sg (e p.1) * sg (e p.2)) * ∑ i ∈ S, M i p.1.2 * N p.2.2 i := by
    calc ∑ i ∈ S, (∑ j ∈ T, sg (e (l, j)) * M i j) * (∑ j ∈ T, sg (e (l, j)) * N j i)
        = ∑ i ∈ S, (∑ p ∈ A, sg (e p) * M i p.2) * (∑ p ∈ A, sg (e p) * N p.2 i) := by
          simp only [hM]
      _ = ∑ i ∈ S, ∑ p ∈ A ×ˢ A, (sg (e p.1) * sg (e p.2)) * (M i p.1.2 * N p.2.2 i) := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_mul_sum, sum_product]
          exact sum_congr rfl fun j _ => sum_congr rfl fun j' _ => by ring
      _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun p _ => by rw [mul_sum]
  have h2 : ∑ p ∈ A.diag, (sg (e p.1) * sg (e p.2)) * ∑ i ∈ S, M i p.1.2 * N p.2.2 i
      = ∑ i ∈ S, ∑ j ∈ T, M i j * N j i := by
    rw [sum_diag, hM, sum_comm]
    exact sum_congr rfl fun j _ => by rw [dsg_sg_mul_self, one_mul]
  rw [h1, ← diag_union_offDiag, sum_union (disjoint_diag_offDiag A), h2]
  ring

theorem pair_sign_sq (l : Fin K) (S T : Finset (Fin b)) (M N : Fin b → Fin b → ℝ) :
    signMean (fun e : Pt K b → Bool =>
        ((∑ i ∈ S, (∑ j ∈ T, sg (e (l, j)) * M i j) * (∑ j ∈ T, sg (e (l, j)) * N j i))
          - ∑ i ∈ S, ∑ j ∈ T, M i j * N j i) ^ 2)
      ≤ (∑ i ∈ S, ∑ i' ∈ S, (∑ j ∈ T, M i j * M i' j) ^ 2) + ∑ j ∈ T, ∑ j' ∈ T, (∑ i ∈ S, N j i * N j' i) ^ 2 := by
  classical
  rw [dsg_signMean_congr fun e => by rw [pair_expand l S T M N e]]
  refine (dsg_sign_quad_le (T.map (foldEmb l)) fun p p' => ∑ i ∈ S, M i p.2 * N p'.2 i).trans ?_
  have h1 : ∑ p ∈ (T.map (foldEmb l)).offDiag, (∑ i ∈ S, M i p.1.2 * N p.2.2 i) ^ 2
      ≤ ∑ j ∈ T, ∑ j' ∈ T, (∑ i ∈ S, N j i * M i j') ^ 2 := by
    calc ∑ p ∈ (T.map (foldEmb l)).offDiag, (∑ i ∈ S, M i p.1.2 * N p.2.2 i) ^ 2
        ≤ ∑ p ∈ (T.map (foldEmb l)) ×ˢ (T.map (foldEmb l)), (∑ i ∈ S, M i p.1.2 * N p.2.2 i) ^ 2 := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => sq_nonneg _
          intro p hp
          have hp' := mem_offDiag.1 hp
          exact mem_product.2 ⟨hp'.1, hp'.2.1⟩
      _ = ∑ j ∈ T, ∑ j' ∈ T, (∑ i ∈ S, N j i * M i j') ^ 2 := by
          rw [sum_product, sum_map]
          simp only [sum_map]
          rw [sum_comm]
          refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
          congr 1
          exact sum_congr rfl fun i _ => mul_comm _ _
  refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
  rw [dsg_frob_prod T T S N M, ← dsg_gram_swap T S N, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i' _ => ?_
  nlinarith [sq_nonneg ((∑ j ∈ T, N j i * N j i') - ∑ j' ∈ T, M i j' * M i' j')]

end Pure

/-- Mean of `ChatFoldW` over the signs. -/
noncomputable def chatW (I : Inst.{u} κ) (q : FIx I) (c : Fin κ.K → Fin κ.K → ℝ) (x : I.Ω) : ℝ :=
  (I.b : ℝ) ^ 2 / ((q.h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) * ∑ k : Fin κ.K, ∑ l : Fin κ.K, c k l *
    ∑ i ∈ q.a k, ∑ j ∈ q.a l, I.S.dcen κ.T x q.a (k, i) (l, j) * I.S.dcen κ.T x q.a (l, j) (k, i)

theorem chatW_ordered (I : Inst.{u} κ) (q : FIx I) (x : I.Ω) :
    chatW I q (fun k l => if k = l then 0 else 1) x = I.S.ChatFold κ.T q.h x q.a := by
  unfold chatW GDSpec.ChatFold
  simp only [ite_mul, zero_mul, one_mul]

theorem chatW_unordered (I : Inst.{u} κ) (q : FIx I) (x : I.Ω) :
    chatW I q (fun k l => if k < l then 2 else 0) x = I.S.ChatFold κ.T q.h x q.a := by
  rw [← chatW_ordered]
  unfold chatW
  congr 1
  set F : Fin κ.K → Fin κ.K → ℝ := fun k l =>
    ∑ i ∈ q.a k, ∑ j ∈ q.a l, I.S.dcen κ.T x q.a (k, i) (l, j) * I.S.dcen κ.T x q.a (l, j) (k, i) with hF
  have hs : ∀ k l, F k l = F l k := fun k l => by
    simp only [hF]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_comm _ _
  have e1 : ∑ k, ∑ l, (if k = l then (0 : ℝ) else 1) * F k l
      = (∑ k, ∑ l, (if k < l then F k l else 0)) + ∑ k, ∑ l, (if l < k then F k l else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rcases lt_trichotomy k l with h | h | h
    · simp [h, h.ne, h.not_gt]
    · subst h; simp
    · simp [h, h.ne', h.not_gt]
  have e2 : ∑ k, ∑ l, (if l < k then F k l else 0) = ∑ k, ∑ l, (if k < l then F k l else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hs l k]
  rw [e1, e2, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  change (if k < l then (2 : ℝ) else 0) * F k l = (if k < l then F k l else 0) + if k < l then F k l else 0
  split_ifs <;> ring

theorem sign_pt : ∃ W : (I : Inst.{u} κ) → FIx I → I.Ω → ℝ, Dom W 0 ∧ (∀ I q x, 0 ≤ W I q x) ∧
    ∀ (I : Inst.{u} κ) (q : FIx I) (c : Fin κ.K → Fin κ.K → ℝ) (x : I.Ω), (∀ k l, |c k l| ≤ 2) →
      pairSignMean (fun e => |I.S.ChatFoldW c κ.T q.h x q.a e - chatW I q c x|) ≤ 1 / √(q.h : ℝ) * W I q x := by
  classical
  obtain ⟨Y, hY, hY0, hYle⟩ := cen_gram_dom (κ := κ)
  have h1 := ((Dom.grp_n_dom (κ := κ) (ι := fun I => FIx I)).mul hY).cexp (show (1 : ℝ) + -1 = 0 by norm_num)
  refine ⟨fun I q x => 4 * (κ.K : ℝ) ^ 2 * (I.n * Y I q x), h1.grp_const_mul _,
    fun I q x => by have := hY0 I q x; have := I.n_pos; positivity, fun I q c x hc => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hh0 : (0 : ℝ) < q.h := by exact_mod_cast q.one_le
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have hK : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  have hbn : (I.b : ℝ) ≤ I.n := b_le_n I
  have hy : 0 ≤ Y I q x := hY0 I q x
  set y := Y I q x
  set s : ℝ := √(q.h : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hh0
  have hs2 : s ^ 2 = q.h := Real.sq_sqrt hh0.le
  set P : ℝ := (I.b : ℝ) ^ 2 / ((q.h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) with hP
  have hP0 : 0 ≤ P := by positivity
  set X : Fin κ.K → Fin κ.K → (Pt κ.K I.b → Bool) → ℝ := fun k l e =>
    (∑ i ∈ q.a k, (∑ j ∈ q.a l, sg (e (l, j)) * I.S.dcen κ.T x q.a (k, i) (l, j))
        * (∑ j ∈ q.a l, sg (e (l, j)) * I.S.dcen κ.T x q.a (l, j) (k, i)))
      - ∑ i ∈ q.a k, ∑ j ∈ q.a l, I.S.dcen κ.T x q.a (k, i) (l, j) * I.S.dcen κ.T x q.a (l, j) (k, i) with hX
  have hpair : ∀ k l, signMean (fun e => |X k l e|) ≤ 2 * q.h * s * y := by
    intro k l
    refine signMean_abs_le (by positivity) ?_
    have h2 := pair_sign_sq l (q.a k) (q.a l) (fun i j => I.S.dcen κ.T x q.a (k, i) (l, j))
      (fun j i => I.S.dcen κ.T x q.a (l, j) (k, i))
    refine h2.trans ((add_le_add (hYle I q k l x) (hYle I q l k x)).trans ?_)
    have e : (2 * q.h * s * y) ^ 2 = 4 * ((q.h : ℝ) ^ 3 * y ^ 2) := by
      calc (2 * q.h * s * y) ^ 2 = 4 * (q.h : ℝ) ^ 2 * s ^ 2 * y ^ 2 := by ring
        _ = _ := by rw [hs2]; ring
    rw [e]
    have : 0 ≤ (q.h : ℝ) ^ 3 * y ^ 2 := by positivity
    linarith
  have hpt : ∀ e : PairSigns κ.K I.b, |I.S.ChatFoldW c κ.T q.h x q.a e - chatW I q c x|
      ≤ P * ∑ k, ∑ l, 2 * |X k l (e k)| := by
    intro e
    have e1 : I.S.ChatFoldW c κ.T q.h x q.a e - chatW I q c x = P * ∑ k, ∑ l, c k l * X k l (e k) := by
      unfold GDSpec.ChatFoldW chatW
      rw [← hP, ← mul_sub, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [← mul_sub]
    rw [e1, abs_mul, abs_of_nonneg hP0]
    refine mul_le_mul_of_nonneg_left ?_ hP0
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hc k l) (abs_nonneg _)
  calc pairSignMean (fun e => |I.S.ChatFoldW c κ.T q.h x q.a e - chatW I q c x|)
      ≤ pairSignMean (fun e => P * ∑ k, ∑ l, 2 * |X k l (e k)|) := pairSignMean_mono hpt
    _ = P * ∑ k, ∑ l, 2 * signMean (fun e => |X k l e|) := by
        rw [pairSignMean_const_mul, pairSignMean_sum]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [pairSignMean_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [pairSignMean_const_mul, pairSignMean_one k fun e => |X k l e|]
    _ ≤ P * ∑ _k : Fin κ.K, ∑ _l : Fin κ.K, 2 * (2 * q.h * s * y) := by
        refine mul_le_mul_of_nonneg_left ?_ hP0
        exact sum_le_sum fun k _ => sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hpair k l) (by norm_num)
    _ = 1 / s * (4 * (κ.K : ℝ) ^ 2 * (I.b / κ.K * y)) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hP, ← hs2]
        field_simp
        ring
    _ ≤ 1 / s * (4 * (κ.K : ℝ) ^ 2 * (I.n * y)) := by
        have h3 : (I.b : ℝ) / κ.K ≤ I.n := by
          refine (div_le_self hb0.le ?_).trans hbn
          exact_mod_cast one_le_two.trans κ.two_le_K
        have h4 : (I.b : ℝ) / κ.K * y ≤ I.n * y := mul_le_mul_of_nonneg_right h3 hy
        have h5 : 0 ≤ 1 / s := by positivity
        have h6 : 0 ≤ 4 * (κ.K : ℝ) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 h6) h5

theorem am_chatW {I : Inst.{u} κ} (q : FIx I) (c : Fin κ.K → Fin κ.K → ℝ) : AM I.law fun x : I.Ω => chatW I q c x := by
  unfold chatW
  exact AM.const_mul (AM.sum _ fun k _ => AM.sum _ fun l _ => AM.const_mul (AM.sum _ fun i hi => AM.sum _ fun j hj =>
    (am_dcen q (k, i) (j := (l, j)) hj).mul (am_dcen q (l, j) (j := (k, i)) hi)) _) _

theorem am_ChatFold {I : Inst.{u} κ} (q : FIx I) : AM I.law fun x : I.Ω => I.S.ChatFold κ.T q.h x q.a := by
  have h := am_chatW q (fun k l => if k = l then 0 else 1)
  simpa only [chatW_ordered] using h

theorem am_ChatFoldW {I : Inst.{u} κ} (q : FIx I) (c : Fin κ.K → Fin κ.K → ℝ) (e : PairSigns κ.K I.b) :
    AM I.law fun x : I.Ω => I.S.ChatFoldW c κ.T q.h x q.a e := by
  unfold GDSpec.ChatFoldW
  exact AM.const_mul (AM.sum _ fun k _ => AM.sum _ fun l _ => AM.const_mul (AM.sum _ fun i hi =>
    (AM.sum _ fun j hj => (am_dcen q (k, i) (j := (l, j)) hj).const_mul _).mul
      (AM.sum _ fun j _ => (am_dcen q (l, j) (j := (k, i)) hi).const_mul _)) _) _

theorem sign_fold_L1 (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I : Inst.{u} κ) (q : FIx I) (c : Fin κ.K → Fin κ.K → ℝ), (∀ k l, |c k l| ≤ 2) →
      pairSignMean (fun e => ∫ x, |I.S.ChatFoldW c κ.T q.h x q.a e - chatW I q c x| ∂I.law)
        ≤ C * I.n ^ ε * (1 / √(q.h : ℝ)) := by
  classical
  obtain ⟨W, hW, hW0, hWle⟩ := sign_pt (κ := κ)
  have hF : Dom (ι := fun I : Inst.{u} κ => FIx I × {c : Fin κ.K → Fin κ.K → ℝ // ∀ k l, |c k l| ≤ 2})
      (fun I q x => √(q.1.h : ℝ) * pairSignMean (fun e =>
        |I.S.ChatFoldW q.2.1 κ.T q.1.h x q.1.a e - chatW I q.1 q.2.1 x|)) 0 := by
    refine (hW.reindex (fun I (q : FIx I × {c : Fin κ.K → Fin κ.K → ℝ // ∀ k l, |c k l| ≤ 2}) => q.1)).mono
      fun I q x => ?_
    have hs0 : 0 < √(q.1.h : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast q.1.one_le)
    have h1 := hWle I q.1 q.2.1 x q.2.2
    rw [abs_of_nonneg (hW0 I q.1 x),
      abs_of_nonneg (mul_nonneg hs0.le (pairSignMean_nonneg fun e => abs_nonneg _))]
    calc _ ≤ √(q.1.h : ℝ) * (1 / √(q.1.h : ℝ) * W I q.1 x) := mul_le_mul_of_nonneg_left h1 hs0.le
      _ = W I q.1 x := by field_simp
  obtain ⟨C, hC0, hC⟩ := hF.moment 1 hε
  refine ⟨C, hC0, fun I q c hc => ?_⟩
  have hs0 : 0 < √(q.h : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast q.one_le)
  have h1 := hC I (q, ⟨c, hc⟩)
  have h2 : ∀ x : I.Ω, |√(q.h : ℝ) * pairSignMean (fun e => |I.S.ChatFoldW c κ.T q.h x q.a e - chatW I q c x|)| ^ 1
      = √(q.h : ℝ) * pairSignMean (fun e => |I.S.ChatFoldW c κ.T q.h x q.a e - chatW I q c x|) := fun x => by
    rw [pow_one, abs_of_nonneg (mul_nonneg hs0.le (pairSignMean_nonneg fun e => abs_nonneg _))]
  simp only [h2] at h1
  rw [integral_const_mul] at h1
  have h3 : pairSignMean (fun e => ∫ x, |I.S.ChatFoldW c κ.T q.h x q.a e - chatW I q c x| ∂I.law)
      = ∫ x, pairSignMean (fun e => |I.S.ChatFoldW c κ.T q.h x q.a e - chatW I q c x|) ∂I.law := by
    simp only [pairSignMean_eq]
    exact avg_integral _ _ fun e _ => (am_sub (am_ChatFoldW q c e) (am_chatW q c)).abs.integrable
  rw [h3, mul_one_div, le_div_iff₀ hs0, mul_comm]
  refine h1.trans (le_of_eq ?_)
  norm_num

end Reading
end CVNet
