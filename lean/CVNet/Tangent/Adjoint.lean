import CVNet.TanDom
/-! # One backward pass for a group of readout directions -/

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

/-- Transpose of the curvature map `curv`. -/
noncomputable def curvT (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (t : ℕ) (a : Θ) : Θ :=
  (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ trainPts k G, S.wt k t s • (ContinuousLinearMap.adjoint (S.read (x s)))
    ((ContinuousLinearMap.adjoint (fderiv ℝ (S.grad (x s)) (S.read (x s) (S.par x k ∅ t)))) (S.read (x s) a))

/-- Multiplier of the gradient of step `t` given by the adjoint state `p = (parameter part,
momentum part)`. -/
noncomputable def adjOut (t : ℕ) (p : Θ × Θ) : Θ := p.2 - (S.lr t + S.ext t) • p.1

/-- One backward step: pulls the adjoint state from time `t + 1` back to time `t`. -/
noncomputable def adjStep (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (t : ℕ) (p : Θ × Θ) : Θ × Θ :=
  (S.keep t • p.1 + w • S.curvT x k G t (S.adjOut t p), S.mom t • (p.2 - S.lr t • p.1))

/-- Backward pass: the adjoint state after `r` steps back from the end time `T`, started at the
readout direction `ν`. -/
noncomputable def adjR (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (T : ℕ) (ν : Θ) : ℕ → Θ × Θ
  | 0 => (ν, 0)
  | r + 1 => S.adjStep w x k G (T - (r + 1)) (adjR w x k G T ν r)

/-- Multiplier of the forcing at step `t`; it depends only on the readout direction `ν` and on
`G`, not on the source. -/
noncomputable def adj (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (T : ℕ) (ν : Θ) (t : ℕ) : Θ :=
  S.adjOut t (S.adjR w x k G T ν (T - (t + 1)))

theorem tang_inner_curvT (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (t : ℕ) (a ϑ : Θ) :
    inner ℝ (S.curvT x k G t a) ϑ = inner ℝ a (S.curv x k G t ϑ) := by
  unfold curvT curv
  rw [real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

theorem tang_adj_dual_step (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (f : ℕ → Θ) (t : ℕ) (p : Θ × Θ) :
    inner ℝ p.1 (S.tanF w x k G f (t + 1)).1 + inner ℝ p.2 (S.tanF w x k G f (t + 1)).2 =
      inner ℝ (S.adjStep w x k G t p).1 (S.tanF w x k G f t).1
        + inner ℝ (S.adjStep w x k G t p).2 (S.tanF w x k G f t).2 + inner ℝ (S.adjOut t p) (f t) := by
  rw [tanF]
  obtain ⟨V, hV⟩ : ∃ V, V = S.tanF w x k G f t := ⟨_, rfl⟩
  simp only [← hV, adjStep]
  rw [inner_add_left, real_inner_smul_left _ _ w, tang_inner_curvT]
  simp only [adjOut, inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem inner_tanF (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (f : ℕ → Θ) (ν : Θ) (T : ℕ) :
    inner ℝ ν (S.tanF w x k G f T).1 = ∑ t ∈ range T, inner ℝ (S.adj w x k G T ν t) (f t) := by
  have key : ∀ r, r ≤ T → inner ℝ ν (S.tanF w x k G f T).1 =
      inner ℝ (S.adjR w x k G T ν r).1 (S.tanF w x k G f (T - r)).1
        + inner ℝ (S.adjR w x k G T ν r).2 (S.tanF w x k G f (T - r)).2
        + ∑ u ∈ range r, inner ℝ (S.adjOut (T - (u + 1)) (S.adjR w x k G T ν u)) (f (T - (u + 1))) := by
    intro r
    induction r with
    | zero => intro _; simp [adjR]
    | succ r ih =>
      intro hr
      rw [ih (by omega), show T - r = T - (r + 1) + 1 by omega, S.tang_adj_dual_step, sum_range_succ]
      simp only [adjR]
      ring
  have h0 : S.tanF w x k G f 0 = 0 := rfl
  rw [key T le_rfl, Nat.sub_self, h0, Prod.fst_zero, Prod.snd_zero, inner_zero_right, inner_zero_right, zero_add,
    zero_add, ← sum_range_reflect]
  refine sum_congr rfl fun u hu => ?_
  have hu' := mem_range.1 hu
  unfold adj
  rw [show T - 1 - u = T - (u + 1) by omega, show T - (T - (u + 1) + 1) = u by omega]

theorem inner_tan (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) (ν : Θ) (T : ℕ) :
    inner ℝ ν (S.tan w x k G j T).1 = ∑ t ∈ range T, inner ℝ (S.adj w x k G T ν t) (S.force x k t j) :=
  S.inner_tanF w x k G (fun t => S.force x k t j) ν T

/-- Readout direction of the test point `i`: gradient in the parameters of the evaluation loss at
`i`, taken at the model of fold `i.1`. -/
noncomputable def readDir (T : ℕ) (x : Pt K b → Z) (i : Pt K b) : Θ :=
  (ContinuousLinearMap.adjoint (S.read (x i)))
    ((ContinuousLinearMap.adjoint (fderiv ℝ (S.score (x i)) (S.read (x i) (S.par x i.1 ∅ T)))) (1 : ℝ))

theorem tang_inner_readDir (T : ℕ) (x : Pt K b → Z) (i : Pt K b) (ϑ : Θ) :
    inner ℝ (S.readDir T x i) ϑ =
      fderiv ℝ (S.score (x i)) (S.read (x i) (S.par x i.1 ∅ T)) (S.read (x i) ϑ) := by
  unfold readDir
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  simp

theorem tang_dtil_eq_inner (T : ℕ) (w : ℝ) (all : Bool) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) {i j : Pt K b}
    (hij : i.1 ≠ j.1) :
    S.dtil T w all x a i j = inner ℝ (S.readDir T x i) (S.tan w x i.1 (remSet all a j.1) j T).1 := by
  rw [tang_inner_readDir]; unfold dtil; rw [ite_eq_right hij]

/-- The readout direction formed by the sources of fold `k`, each multiplied by its sign. -/
noncomputable def signDir (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : Pt K b → Bool) (k : Fin K) : Θ :=
  ∑ i ∈ srcPts a with i.1 = k, sg (e i) • S.readDir T x i

/-- End point of one forward pass in the model `k` with the forcing formed by the sources of fold
`l`, each multiplied by its sign. -/
noncomputable def signFwd (T : ℕ) (w : ℝ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : Pt K b → Bool)
    (k l : Fin K) (G : Finset (Pt K b)) : Θ :=
  (S.tanF w x k G (fun t => ∑ j ∈ srcPts a with j.1 = l, sg (e j) • S.force x k t j) T).1

/-- End point of one forward pass in the model `k` with the forcing formed by all sources outside
the fold, each multiplied by its sign. -/
noncomputable def signFwdAll (T : ℕ) (w : ℝ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : Pt K b → Bool)
    (k : Fin K) : Θ :=
  (S.tanF w x k (srcPts a) (fun t => ∑ j ∈ srcPts a with j.1 ≠ k, sg (e j) • S.force x k t j) T).1

theorem tang_sum_dtil_col (T : ℕ) (w : ℝ) (all : Bool) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : Pt K b → Bool)
    (i : Pt K b) :
    ∑ j ∈ srcPts a, sg (e j) * S.dtil T w all x a j i =
      ∑ k with k ≠ i.1, ∑ t ∈ range T,
        inner ℝ (S.adj w x k (remSet all a i.1) T (S.signDir T x a e k) t) (S.force x k t i) := by
  rw [← sum_fiberwise (srcPts a) (fun j => j.1), sum_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k = i.1
  · rw [ite_eq_right (not_not.2 hk)]
    refine sum_eq_zero fun j hj => ?_
    have : j.1 = i.1 := (mem_filter.1 hj).2.trans hk
    unfold dtil
    rw [ite_eq_left this, mul_zero]
  · rw [ite_eq_left hk, ← S.inner_tan w x k (remSet all a i.1) i, signDir, sum_inner]
    refine sum_congr rfl fun j hj => ?_
    obtain rfl := (mem_filter.1 hj).2
    rw [S.tang_dtil_eq_inner T w all x a hk, real_inner_smul_left]

theorem tang_sum_dtil_row (T : ℕ) (w : ℝ) (all : Bool) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : Pt K b → Bool)
    (i : Pt K b) :
    ∑ j ∈ srcPts a, sg (e j) * S.dtil T w all x a i j =
      ∑ l with l ≠ i.1, inner ℝ (S.readDir T x i) (S.signFwd T w x a e i.1 l (remSet all a l)) := by
  rw [← sum_fiberwise (srcPts a) (fun j => j.1), sum_filter]
  refine sum_congr rfl fun l _ => ?_
  by_cases hl : l = i.1
  · rw [ite_eq_right (not_not.2 hl)]
    refine sum_eq_zero fun j hj => ?_
    have : i.1 = j.1 := ((mem_filter.1 hj).2.trans hl).symm
    unfold dtil
    rw [ite_eq_left this, mul_zero]
  · rw [ite_eq_left hl]
    unfold signFwd
    rw [← S.tang_sum_tanF, Prod.fst_sum, inner_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain rfl := (mem_filter.1 hj).2
    rw [S.tang_dtil_eq_inner T w all x a (Ne.symm hl), Prod.smul_fst, real_inner_smul_right]
    rfl

theorem tang_remSet_true (a : Fin K → Finset (Fin b)) (l : Fin K) : remSet true a l = srcPts a := by
  simp [remSet]

theorem tang_sum_dtil_row_all (T : ℕ) (w : ℝ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : Pt K b → Bool)
    (i : Pt K b) :
    ∑ j ∈ srcPts a, sg (e j) * S.dtil T w true x a i j =
      inner ℝ (S.readDir T x i) (S.signFwdAll T w x a e i.1) := by
  unfold signFwdAll
  rw [← S.tang_sum_tanF, Prod.fst_sum, inner_sum, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j.1 = i.1
  · rw [ite_eq_right (not_not.2 h)]
    unfold dtil
    rw [ite_eq_left h.symm, mul_zero]
  · rw [ite_eq_left h, S.tang_dtil_eq_inner T w true x a (Ne.symm h), tang_remSet_true, Prod.smul_fst, real_inner_smul_right]
    rfl

theorem chatSign_two_pass (T h : ℕ) (w : ℝ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : Pt K b → Bool) :
    S.ChatSign T h w true x a e =
      ((b : ℝ) / h) ^ 2 * (∑ i ∈ srcPts a, inner ℝ (S.readDir T x i) (S.signFwdAll T w x a e i.1)
        * ∑ k with k ≠ i.1, ∑ t ∈ range T,
            inner ℝ (S.adj w x k (srcPts a) T (S.signDir T x a e k) t) (S.force x k t i)) / ((K : ℝ) * b) := by
  unfold ChatSign
  simp only [tang_sum_dtil_row_all, tang_sum_dtil_col, tang_remSet_true]

theorem chatSign_pair_pass (T h : ℕ) (w : ℝ) (all : Bool) (x : Pt K b → Z) (a : Fin K → Finset (Fin b))
    (e : Pt K b → Bool) :
    S.ChatSign T h w all x a e =
      ((b : ℝ) / h) ^ 2 * (∑ i ∈ srcPts a,
        (∑ l with l ≠ i.1, inner ℝ (S.readDir T x i) (S.signFwd T w x a e i.1 l (remSet all a l)))
        * ∑ k with k ≠ i.1, ∑ t ∈ range T,
            inner ℝ (S.adj w x k (remSet all a i.1) T (S.signDir T x a e k) t) (S.force x k t i)) / ((K : ℝ) * b) := by
  unfold ChatSign
  simp only [tang_sum_dtil_row, tang_sum_dtil_col]

theorem hasFDerivAt_gsum (hd : ∀ z, Differentiable ℝ (S.grad z)) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b))
    (t : ℕ) : HasFDerivAt (S.gsum x k G t) (S.tangL x k G t) (S.par x k ∅ t) := by
  unfold gsum tangL
  refine HasFDerivAt.const_smul (HasFDerivAt.fun_sum fun s _ => HasFDerivAt.const_smul ?_ _) _
  exact (ContinuousLinearMap.adjoint (S.read (x s))).hasFDerivAt.comp _
    ((hd (x s) _).hasFDerivAt.comp _ (S.read (x s)).hasFDerivAt)

omit [MeasurableSpace E] [BorelSpace E] in
theorem tang_fderiv_gradient_adjoint {f : E → ℝ} (hf : ContDiff ℝ 2 f) (p : E) :
    ContinuousLinearMap.adjoint (fderiv ℝ (gradient f) p) = fderiv ℝ (gradient f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) p
  have hg : ∀ u v : E, inner ℝ (fderiv ℝ (gradient f) p u) v = fderiv ℝ (fderiv ℝ f) p u v := by
    intro u v
    let Ψ : (E →L[ℝ] ℝ) →L[ℝ] E :=
      { toFun := (InnerProductSpace.toDual ℝ E).symm
        map_add' := map_add _
        map_smul' := fun c v => by simp
        cont := (InnerProductSpace.toDual ℝ E).symm.continuous }
    have h1 : HasFDerivAt (gradient f) (Ψ.comp (fderiv ℝ (fderiv ℝ f) p)) p :=
      Ψ.hasFDerivAt.comp p hd.hasFDerivAt
    rw [h1.fderiv]
    exact InnerProductSpace.toDual_symm_apply
  have hs : IsSymmSndFDerivAt ℝ f p := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, hg, hg]
  exact hs.eq v u

theorem curvT_eq_curv (loss : Z → E → ℝ) (h2 : ∀ z, ContDiff ℝ 2 (loss z)) (hg : ∀ z, S.grad z = gradient (loss z))
    (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (t : ℕ) (a : Θ) : S.curvT x k G t a = S.curv x k G t a := by
  unfold curvT curv
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [hg (x s), tang_fderiv_gradient_adjoint (h2 (x s))]

end GDSpec
end

end CVNet
