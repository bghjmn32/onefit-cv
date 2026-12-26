import CVNet.TwoFolds.Exchange
/-! # Setting initial values and weights of all other folds to zero -/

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

/-- Keeps only the training of the folds `k` and `l`; initial values and sample weights of the
other folds are set to 0. -/
noncomputable def only (k l : Fin K) : GDSpec Z Θ E K b :=
  { S with
    init := fun m => if m = k ∨ m = l then S.init m else 0
    wt := fun m t s => if m = k ∨ m = l then S.wt m t s else 0 }

theorem only_init {k l m : Fin K} (hm : m = k ∨ m = l) : (S.only k l).init m = S.init m := ite_eq_left hm

theorem only_wt {k l m : Fin K} (hm : m = k ∨ m = l) : (S.only k l).wt m = S.wt m := by
  funext t s; exact ite_eq_left hm

theorem only_wt_zero {k l m : Fin K} (hm : ¬(m = k ∨ m = l)) (t : ℕ) (s : Pt K b) : (S.only k l).wt m t s = 0 := ite_eq_right hm

theorem only_gsum {k l m : Fin K} (hm : m = k ∨ m = l) (x : Pt K b → Z) (B : Finset (Pt K b)) (t : ℕ) (θ : Θ) :
    (S.only k l).gsum x m B t θ = S.gsum x m B t θ := by
  unfold gsum
  rw [S.only_wt hm]
  rfl

theorem only_run {k l m : Fin K} (hm : m = k ∨ m = l) (x : Pt K b → Z) (B : Finset (Pt K b)) (t : ℕ) :
    (S.only k l).run x m B t = S.run x m B t := by
  induction t with
  | zero => show ((S.only k l).init m, (0 : Θ)) = (S.init m, 0); rw [S.only_init hm]
  | succ t ih => simp only [run, ih, S.only_gsum hm]; rfl

theorem only_par {k l m : Fin K} (hm : m = k ∨ m = l) (x : Pt K b → Z) (B : Finset (Pt K b)) (t : ℕ) :
    (S.only k l).par x m B t = S.par x m B t := by unfold par; rw [S.only_run hm]

theorem only_curv {k l m : Fin K} (hm : m = k ∨ m = l) (x : Pt K b → Z) (G : Finset (Pt K b)) (t : ℕ) (ϑ : Θ) :
    (S.only k l).curv x m G t ϑ = S.curv x m G t ϑ := by
  unfold curv
  rw [S.only_wt hm, S.only_par hm]
  rfl

theorem only_force {k l m : Fin K} (hm : m = k ∨ m = l) (x : Pt K b → Z) (t : ℕ) (j : Pt K b) :
    (S.only k l).force x m t j = S.force x m t j := by
  unfold force
  rw [S.only_wt hm, S.only_par hm]
  rfl

theorem only_tan {k l m : Fin K} (hm : m = k ∨ m = l) (w : ℝ) (x : Pt K b → Z) (G : Finset (Pt K b)) (j : Pt K b) (t : ℕ) :
    (S.only k l).tan w x m G j t = S.tan w x m G j t := by
  unfold tan
  rw [show (fun t => (S.only k l).force x m t j) = fun t => S.force x m t j from funext fun t => S.only_force hm x t j]
  induction t with
  | zero => rfl
  | succ t ih => simp only [tanF, ih, S.only_curv hm]; rfl

theorem only_dfold {k l : Fin K} (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) {i : Pt K b}
    (hi : i.1 = k ∨ i.1 = l) (j : Pt K b) : (S.only k l).dfold T x a i j = S.dfold T x a i j := by
  unfold dfold dtil
  rw [S.only_tan hi, S.only_par hi]
  rfl

theorem only_dcen {k l : Fin K} (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) {i : Pt K b}
    (hi : i.1 = k ∨ i.1 = l) (j : Pt K b) : (S.only k l).dcen T x a i j = S.dcen T x a i j := by
  unfold dcen center
  rw [S.only_dfold T x a hi]
  congr 2
  exact sum_congr rfl fun u _ => S.only_dfold T x a (i := (i.1, u)) hi j

theorem only_phi {k l m : Fin K} (hm : m = k ∨ m = l) (T : ℕ) (x : Pt K b → Z) (B : Finset (Pt K b)) (ζ : Z) :
    (S.only k l).phi T x m B ζ = S.phi T x m B ζ := by
  unfold phi
  rw [S.only_par hm]
  rfl

theorem only_run_zero {k l m : Fin K} (hm : ¬(m = k ∨ m = l)) (x : Pt K b → Z) (B : Finset (Pt K b)) (t : ℕ) :
    (S.only k l).run x m B t = 0 := by
  induction t with
  | zero => show ((S.only k l).init m, (0 : Θ)) = 0; rw [show (S.only k l).init m = 0 from ite_eq_right hm]; rfl
  | succ t ih =>
    have h1 : ∀ θ, (S.only k l).gsum x m B t θ = 0 := fun θ => by
      unfold gsum
      simp only [S.only_wt_zero hm, zero_smul, sum_const_zero, smul_zero]
    simp only [run, ih, h1, Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero, sub_zero]
    rfl

theorem only_phi_zero {k l m : Fin K} (hm : ¬(m = k ∨ m = l)) (T : ℕ) (x : Pt K b → Z) (B : Finset (Pt K b)) (ζ : Z) :
    (S.only k l).phi T x m B ζ = S.score ζ 0 := by
  unfold phi par
  rw [S.only_run_zero hm, Prod.fst_zero, map_zero]
  rfl

theorem only_tan_zero {k l m : Fin K} (hm : ¬(m = k ∨ m = l)) (w : ℝ) (x : Pt K b → Z) (G : Finset (Pt K b)) (j : Pt K b) (t : ℕ) :
    (S.only k l).tan w x m G j t = 0 := by
  unfold tan
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 : ∀ ϑ, (S.only k l).curv x m G t ϑ = 0 := fun ϑ => by
      unfold curv
      simp only [S.only_wt_zero hm, zero_smul, sum_const_zero, smul_zero]
    have h2 : (S.only k l).force x m t j = 0 := by
      unfold force
      rw [S.only_wt_zero hm, zero_smul, smul_zero]
    simp only [tanF, ih, h1, h2, Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero, sub_zero]
    rfl

theorem only_dfold_zero {k l : Fin K} (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) {i : Pt K b}
    (hi : ¬(i.1 = k ∨ i.1 = l)) (j : Pt K b) : (S.only k l).dfold T x a i j = 0 := by
  unfold dfold dtil
  rw [S.only_tan_zero hi, Prod.fst_zero, map_zero, map_zero, ite_self]

theorem only_dcen_zero {k l : Fin K} (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) {i : Pt K b}
    (hi : ¬(i.1 = k ∨ i.1 = l)) (j : Pt K b) : (S.only k l).dcen T x a i j = 0 := by
  unfold dcen center
  rw [S.only_dfold_zero T x a hi]
  have h1 : ∀ u : Fin b, (S.only k l).dfold T x a (i.1, u) j = 0 := fun u => S.only_dfold_zero T x a (i := (i.1, u)) hi j
  simp only [h1, sum_const_zero, zero_div, sub_zero]

theorem only_mul_zero {k l m m' : Fin K} (hmm : m ≠ m') (h1 : ¬(m = k ∧ m' = l)) (h2 : ¬(m = l ∧ m' = k)) :
    ¬(m = k ∨ m = l) ∨ ¬(m' = k ∨ m' = l) := by
  by_contra h
  obtain ⟨ha, hb⟩ := not_or.mp h
  rw [not_not] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hmm rfl
  · exact h1 ⟨rfl, rfl⟩
  · exact h2 ⟨rfl, rfl⟩
  · exact hmm rfl

theorem sum_offdiag_only {k l : Fin K} (hkl : k ≠ l) (F : Fin K → Fin K → ℝ)
    (h0 : ∀ m m', m ≠ m' → ¬(m = k ∧ m' = l) → ¬(m = l ∧ m' = k) → F m m' = 0) :
    (∑ m : Fin K, ∑ m' : Fin K, if m = m' then 0 else F m m') = F k l + F l k := by
  have e : ∀ m m' : Fin K, (if m = m' then 0 else F m m')
      = (if m = k then (if m' = l then F k l else 0) else 0) + (if m = l then (if m' = k then F l k else 0) else 0) := by
    intro m m'
    by_cases hmm : m = m'
    · subst hmm
      by_cases h1 : m = k
      · subst h1; simp [hkl]
      · by_cases h2 : m = l
        · subst h2; simp [Ne.symm hkl]
        · simp [h1, h2]
    · by_cases h1 : m = k ∧ m' = l
      · obtain ⟨rfl, rfl⟩ := h1; simp [hkl]
      · by_cases h2 : m = l ∧ m' = k
        · obtain ⟨rfl, rfl⟩ := h2; simp [Ne.symm hkl]
        · rw [ite_eq_right hmm, h0 m m' hmm h1 h2]
          by_cases h3 : m = k
          · subst h3
            have h4 : m' ≠ l := fun h => h1 ⟨rfl, h⟩
            simp [h4, hkl]
          · by_cases h5 : m = l
            · subst h5
              have h6 : m' ≠ k := fun h => h2 ⟨rfl, h⟩
              simp [h6, h3]
            · simp [h3, h5]
  simp only [e, sum_add_distrib]
  congr 1
  · rw [sum_eq_single k]
    · simp
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (mem_univ _) h
  · rw [sum_eq_single l]
    · simp
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (mem_univ _) h

theorem pair_sum {k l : Fin K} (hkl : k ≠ l) (a : Fin K → Finset (Fin b)) (D D' : Pt K b → Pt K b → ℝ)
    (h1 : ∀ i j : Pt K b, (i.1 = k ∨ i.1 = l) → D' i j = D i j) (h0 : ∀ i j : Pt K b, ¬(i.1 = k ∨ i.1 = l) → D' i j = 0) :
    (∑ m : Fin K, ∑ m' : Fin K, if m = m' then 0 else ∑ i ∈ a m, ∑ j ∈ a m', D' (m, i) (m', j) * D' (m', j) (m, i))
      = 2 * ∑ i ∈ a k, ∑ j ∈ a l, D (k, i) (l, j) * D (l, j) (k, i) := by
  have e := sum_offdiag_only hkl (fun m m' => ∑ i ∈ a m, ∑ j ∈ a m', D' (m, i) (m', j) * D' (m', j) (m, i)) (by
    intro m m' hmm h2 h3
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    rcases only_mul_zero hmm h2 h3 with h4 | h4
    · rw [h0 (m, i) (m', j) h4, zero_mul]
    · rw [h0 (m', j) (m, i) h4, mul_zero])
  rw [e]
  have e1 : (∑ i ∈ a k, ∑ j ∈ a l, D' (k, i) (l, j) * D' (l, j) (k, i)) = ∑ i ∈ a k, ∑ j ∈ a l, D (k, i) (l, j) * D (l, j) (k, i) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [h1 (k, i) (l, j) (Or.inl rfl), h1 (l, j) (k, i) (Or.inr rfl)]
  have e2 : (∑ i ∈ a l, ∑ j ∈ a k, D' (l, i) (k, j) * D' (k, j) (l, i)) = ∑ i ∈ a k, ∑ j ∈ a l, D (k, i) (l, j) * D (l, j) (k, i) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [h1 (k, i) (l, j) (Or.inl rfl), h1 (l, j) (k, i) (Or.inr rfl), mul_comm]
  rw [e1, e2]
  ring

theorem pair_sum_rad (k l : Fin K) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) (D D' : Pt K b → Pt K b → ℝ)
    (h1 : ∀ i j : Pt K b, (i.1 = k ∨ i.1 = l) → D' i j = D i j) :
    (∑ m : Fin K, ∑ m' : Fin K, 2 * Reading.unitW k l m m' * ∑ i ∈ a m,
        (∑ j ∈ a m', sg (ξ (m', j)) * D' (m, i) (m', j)) * (∑ j ∈ a m', sg (ξ (m', j)) * D' (m', j) (m, i)))
      = 2 * ∑ i ∈ a k, (∑ j ∈ a l, sg (ξ (l, j)) * D (k, i) (l, j)) * (∑ j ∈ a l, sg (ξ (l, j)) * D (l, j) (k, i)) := by
  have h2 : ∀ (i j : Fin b), D' (k, i) (l, j) = D (k, i) (l, j) := fun i j => h1 (k, i) (l, j) (Or.inl rfl)
  have h3 : ∀ (i j : Fin b), D' (l, j) (k, i) = D (l, j) (k, i) := fun i j => h1 (l, j) (k, i) (Or.inr rfl)
  unfold Reading.unitW
  rw [sum_eq_single k, sum_eq_single l]
  · simp only [ite_true, h2, h3, mul_one]
  · intro m' _ hm'; simp [hm']
  · intro h; exact absurd (mem_univ _) h
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (mem_univ _) h

theorem only_ChatFold {k l : Fin K} (hkl : k ≠ l) (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) :
    (S.only k l).ChatFold T h x a = 2 * ((b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b))) *
      ∑ i ∈ a k, ∑ j ∈ a l, S.dcen T x a (k, i) (l, j) * S.dcen T x a (l, j) (k, i) := by
  have e := pair_sum hkl a (S.dcen T x a) ((S.only k l).dcen T x a) (fun i j hi => S.only_dcen T x a hi j)
    fun i j hi => S.only_dcen_zero T x a hi j
  unfold ChatFold
  rw [e]
  ring

theorem only_ChatFoldW (k l : Fin K) (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) :
    (S.only k l).ChatFoldW (fun m m' => 2 * Reading.unitW k l m m') T h x a (fun _ => ξ)
      = 2 * ((b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b))) *
        ∑ i ∈ a k, (∑ j ∈ a l, sg (ξ (l, j)) * S.dcen T x a (k, i) (l, j))
          * (∑ j ∈ a l, sg (ξ (l, j)) * S.dcen T x a (l, j) (k, i)) := by
  have e := pair_sum_rad k l a ξ (S.dcen T x a) ((S.only k l).dcen T x a) (fun i j hi => S.only_dcen T x a hi j)
  unfold ChatFoldW
  rw [e]
  ring

end GDSpec
end

variable {κ : Const}

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

theorem GDHyp.only {S : GDSpec Z Θ E K b} {P : Measure Z} {T : ℕ} {A C₀ C M : ℝ} {c : ℕ} {Cp : ℕ → ℝ}
    (H : GDHyp S P T A C₀ C M c Cp) (k l : Fin K) : GDHyp (S.only k l) P T A C₀ C M c Cp where
  init_le m := by
    show ‖if m = k ∨ m = l then S.init m else 0‖ ≤ C₀
    split_ifs
    · exact H.init_le m
    · rw [norm_zero]; exact (norm_nonneg _).trans (H.init_le m)
  keep_le := H.keep_le
  mom_le := H.mom_le
  lr_le := H.lr_le
  ext_le := H.ext_le
  wt_le m t ht s := by
    show |if m = k ∨ m = l then S.wt m t s else 0| ≤ A
    split_ifs
    · exact H.wt_le m t ht s
    · rw [abs_zero]; exact (abs_nonneg _).trans (H.wt_le m t ht s)
  grad_smooth := H.grad_smooth
  grad_le := H.grad_le
  score_smooth := H.score_smooth
  score_le := H.score_le
  score_bdd := H.score_bdd
  dir_int := H.dir_int
  dir_mom := H.dir_mom
  op_int := H.op_int
  op_mom := H.op_mom

end

namespace Inst
variable (I : Inst.{u} κ)

/-- The instance in which only the folds `k` and `l` are trained; sample, law, fold size and
constants are unchanged. -/
noncomputable def only (k l : Fin κ.K) : Inst.{u} κ :=
  { I with S := I.S.only k l, hyp := I.hyp.only k l }

theorem only_loss {k l : Fin κ.K} {p : Pt κ.K I.b} (hp : p.1 = k ∨ p.1 = l) (x : I.Ω) (B : Finset (Pt κ.K I.b)) :
    (I.only k l).cv.loss x p B = I.cv.loss x p B := I.S.only_phi hp κ.T x B (x p)

theorem only_risk {k l m : Fin κ.K} (hm : m = k ∨ m = l) (x : I.Ω) (B : Finset (Pt κ.K I.b)) :
    (I.only k l).cv.risk I.P x m B = I.cv.risk I.P x m B := by
  unfold CVArray.risk
  exact integral_congr_ae (Filter.Eventually.of_forall fun ζ => I.S.only_phi hm κ.T x B ζ)

theorem only_dJ {k l : Fin κ.K} {p : Pt κ.K I.b} (hp : p.1 = k ∨ p.1 = l) (x : I.Ω) (q : Pt κ.K I.b) :
    (I.only k l).cv.dJ I.P x p q ∅ = I.cv.dJ I.P x p q ∅ := by
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (I.only_loss hp x ∅) (I.only_risk hp x ∅))
    (congrArg₂ (· - ·) (I.only_loss hp x (insert q ∅)) (I.only_risk hp x (insert q ∅)))

theorem only_dJ_zero {k l : Fin κ.K} {p : Pt κ.K I.b} (hp : ¬(p.1 = k ∨ p.1 = l)) (x : I.Ω) (q : Pt κ.K I.b) :
    (I.only k l).cv.dJ I.P x p q ∅ = 0 := by
  have h1 : ∀ B, (I.only k l).cv.loss x p B = I.S.score (x p) 0 := fun B => I.S.only_phi_zero hp κ.T x B (x p)
  have h2 : ∀ B, (I.only k l).cv.risk I.P x p.1 B = ∫ ζ, I.S.score ζ 0 ∂I.P := fun B => by
    unfold CVArray.risk
    exact integral_congr_ae (Filter.Eventually.of_forall fun ζ => I.S.only_phi_zero hp κ.T x B ζ)
  exact (congrArg₂ (· - ·) (congrArg₂ (· - ·) (h1 ∅) (h2 ∅)) (congrArg₂ (· - ·) (h1 (insert q ∅)) (h2 (insert q ∅)))).trans
    (sub_self _)

theorem only_Cn {k l : Fin κ.K} (hkl : k ≠ l) : (I.only k l).cv.Cn (I.only k l).P = I.cv.Cpair I.P k l := by
  have h0 := CVArray.Cn_eq_sum_pair (I.only k l).cv (I.only k l).P (cond_bdd κ (I.only k l))
  rw [h0, GDSpec.sum_offdiag_only hkl]
  · have h1 : (I.only k l).cv.Cpair (I.only k l).P k l = I.cv.Cpair I.P k l := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      refine congrArg (fun u : ℝ => 2 / ((κ.K : ℝ) * I.b) * u) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
      exact congrArg₂ (· * ·) (I.only_dJ (p := (k, i)) (Or.inl rfl) x (l, j)) (I.only_dJ (p := (l, j)) (Or.inr rfl) x (k, i))
    have h2 : (I.only k l).cv.Cpair (I.only k l).P l k = I.cv.Cpair I.P k l := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      refine congrArg (fun u : ℝ => 2 / ((κ.K : ℝ) * I.b) * u) ?_
      refine Eq.trans ?_ sum_comm
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      exact (congrArg₂ (· * ·) (I.only_dJ (p := (l, i)) (Or.inr rfl) x (k, j)) (I.only_dJ (p := (k, j)) (Or.inl rfl) x (l, i))).trans
        (mul_comm _ _)
    rw [h1, h2]
    ring
  · intro m m' hmm h1 h2
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) (Filter.Eventually.of_forall fun x => ?_)).trans (integral_zero _ _)
    refine (congrArg (fun u : ℝ => 2 / ((κ.K : ℝ) * I.b) * u) (sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_)).trans (mul_zero _)
    rcases GDSpec.only_mul_zero hmm h1 h2 with h3 | h3
    · exact (congrArg (· * _) (I.only_dJ_zero (p := (m, i)) h3 x (m', j))).trans (zero_mul _)
    · exact (congrArg (_ * ·) (I.only_dJ_zero (p := (m', j)) h3 x (m, i))).trans (mul_zero _)

end Inst
end CVNet
