import CVNet.Multistep.Unroll
/-! # Two training runs side by side -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section Sum2
variable {V₁ V₂ W₁ W₂ : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [FiniteDimensional ℝ W₂]

namespace Two

theorem ext' {a c : WithLp 2 (V₁ × V₂)} (h : a.fst = c.fst) (h' : a.snd = c.snd) : a = c :=
  WithLp.ofLp_injective 2 (Prod.ext h h')

/-- Applies one linear map on each side. -/
noncomputable def map (L₁ : V₁ →L[ℝ] W₁) (L₂ : V₂ →L[ℝ] W₂) : WithLp 2 (V₁ × V₂) →L[ℝ] WithLp 2 (W₁ × W₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 (L₁ a.fst, L₂ a.snd)
      map_add' := fun _ _ => ext' (map_add L₁ _ _) (map_add L₂ _ _)
      map_smul' := fun _ _ => ext' (map_smul L₁ _ _) (map_smul L₂ _ _) }
@[simp] theorem map_fst (L₁ : V₁ →L[ℝ] W₁) (L₂ : V₂ →L[ℝ] W₂) (a : WithLp 2 (V₁ × V₂)) : (map L₁ L₂ a).fst = L₁ a.fst := rfl
@[simp] theorem map_snd (L₁ : V₁ →L[ℝ] W₁) (L₂ : V₂ →L[ℝ] W₂) (a : WithLp 2 (V₁ × V₂)) : (map L₁ L₂ a).snd = L₂ a.snd := rfl

theorem adjoint_map (L₁ : V₁ →L[ℝ] W₁) (L₂ : V₂ →L[ℝ] W₂) :
    ContinuousLinearMap.adjoint (map L₁ L₂) = map (ContinuousLinearMap.adjoint L₁) (ContinuousLinearMap.adjoint L₂) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  simp only [WithLp.prod_inner_apply]
  show inner ℝ ((ContinuousLinearMap.adjoint L₁) x.fst) y.fst + inner ℝ ((ContinuousLinearMap.adjoint L₂) x.snd) y.snd
    = inner ℝ x.fst (L₁ y.fst) + inner ℝ x.snd (L₂ y.snd)
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

/-- Embeds into the left side. -/
noncomputable def inl (V₁ V₂ : Type*) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂] : V₁ →L[ℝ] WithLp 2 (V₁ × V₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (v, 0)
      map_add' := fun _ _ => ext' rfl (add_zero (0 : V₂)).symm
      map_smul' := fun c _ => ext' rfl (smul_zero c).symm }
/-- Embeds into the right side. -/
noncomputable def inr (V₁ V₂ : Type*) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂] : V₂ →L[ℝ] WithLp 2 (V₁ × V₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (0, v)
      map_add' := fun _ _ => ext' (add_zero (0 : V₁)).symm rfl
      map_smul' := fun c _ => ext' (smul_zero c).symm rfl }
/-- Projects to the left side. -/
noncomputable def fstL (V₁ V₂ : Type*) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂] : WithLp 2 (V₁ × V₂) →L[ℝ] V₁ :=
  LinearMap.toContinuousLinearMap { toFun := fun a => a.fst, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
/-- Projects to the right side. -/
noncomputable def sndL (V₁ V₂ : Type*) [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂] : WithLp 2 (V₁ × V₂) →L[ℝ] V₂ :=
  LinearMap.toContinuousLinearMap { toFun := fun a => a.snd, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

@[simp] theorem inl_fst (v : V₁) : (inl V₁ V₂ v).fst = v := rfl
@[simp] theorem inl_snd (v : V₁) : (inl V₁ V₂ v).snd = 0 := rfl
@[simp] theorem inr_fst (v : V₂) : (inr V₁ V₂ v).fst = 0 := rfl
@[simp] theorem inr_snd (v : V₂) : (inr V₁ V₂ v).snd = v := rfl
@[simp] theorem fstL_apply (a : WithLp 2 (V₁ × V₂)) : fstL V₁ V₂ a = a.fst := rfl
@[simp] theorem sndL_apply (a : WithLp 2 (V₁ × V₂)) : sndL V₁ V₂ a = a.snd := rfl

theorem norm_sq (a : WithLp 2 (V₁ × V₂)) : ‖a‖ ^ 2 = ‖a.fst‖ ^ 2 + ‖a.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 a
theorem norm_fst_le (a : WithLp 2 (V₁ × V₂)) : ‖a.fst‖ ≤ ‖a‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  rw [norm_sq]; nlinarith [sq_nonneg ‖a.snd‖]
theorem norm_snd_le (a : WithLp 2 (V₁ × V₂)) : ‖a.snd‖ ≤ ‖a‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  rw [norm_sq]; nlinarith [sq_nonneg ‖a.fst‖]
theorem norm_le_add (a : WithLp 2 (V₁ × V₂)) : ‖a‖ ≤ ‖a.fst‖ + ‖a.snd‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [norm_sq]; nlinarith [mul_nonneg (norm_nonneg a.fst) (norm_nonneg a.snd)]

theorem opNorm_inl_le : ‖inl V₁ V₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => (norm_le_add _).trans (by simp)
theorem opNorm_inr_le : ‖inr V₁ V₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => (norm_le_add _).trans (by simp)
theorem opNorm_fstL_le : ‖fstL V₁ V₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by rw [one_mul]; exact norm_fst_le a
theorem opNorm_sndL_le : ‖sndL V₁ V₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by rw [one_mul]; exact norm_snd_le a

end Two
end Sum2

section
variable {Z Θ₁ E₁ Θ₂ E₂ : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ₁] [InnerProductSpace ℝ Θ₁] [FiniteDimensional ℝ Θ₁] [MeasurableSpace Θ₁] [BorelSpace Θ₁]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup Θ₂] [InnerProductSpace ℝ Θ₂] [FiniteDimensional ℝ Θ₂] [MeasurableSpace Θ₂] [BorelSpace Θ₂]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  {K b : ℕ}

/-- Two training rules side by side on the same data and folds: the first `T₁` steps run the
first rule, the following ones the second. `H` is the joint score of the two readouts. -/
noncomputable def pairM (S₁ : GDSpec Z Θ₁ E₁ K b) (S₂ : GDSpec Z Θ₂ E₂ K b) (T₁ : ℕ) (H : Z → WithLp 2 (E₁ × E₂) → ℝ)
    (hH : Measurable (Function.uncurry H)) : MSpec Z (WithLp 2 (Θ₁ × Θ₂)) (WithLp 2 (E₁ × E₂)) K b where
  read z := Two.map (S₁.read z) (S₂.read z)
  grad t z e := if t < T₁ then Two.inl E₁ E₂ (S₁.grad z (Two.fstL E₁ E₂ e)) else Two.inr E₁ E₂ (S₂.grad z (Two.sndL E₁ E₂ e))
  score := H
  base k j := WithLp.toLp 2 (S₁.alph (min j T₁) • S₁.init k, S₂.alph (j - T₁) • S₂.init k)
  coef j r := if r < T₁ then S₁.chi (min j T₁) r else S₂.chi (j - T₁) (r - T₁)
  wt k t s := if t < T₁ then S₁.wt k t s else S₂.wt k (t - T₁) s
  meas_read ϑ := (WithLp.measurable_toLp 2 _).comp ((S₁.meas_read ϑ.fst).prodMk (S₂.meas_read ϑ.snd))
  meas_grad t := by
    have h1 : Measurable fun q : Z × WithLp 2 (E₁ × E₂) => Two.inl E₁ E₂ (S₁.grad q.1 (Two.fstL E₁ E₂ q.2)) :=
      (Two.inl E₁ E₂).continuous.measurable.comp
        (S₁.meas_grad.comp (measurable_fst.prodMk ((Two.fstL E₁ E₂).continuous.measurable.comp measurable_snd)))
    have h2 : Measurable fun q : Z × WithLp 2 (E₁ × E₂) => Two.inr E₁ E₂ (S₂.grad q.1 (Two.sndL E₁ E₂ q.2)) :=
      (Two.inr E₁ E₂).continuous.measurable.comp
        (S₂.meas_grad.comp (measurable_fst.prodMk ((Two.sndL E₁ E₂).continuous.measurable.comp measurable_snd)))
    by_cases ht : t < T₁
    · have h3 : (Function.uncurry fun (z : Z) (e : WithLp 2 (E₁ × E₂)) =>
          if t < T₁ then Two.inl E₁ E₂ (S₁.grad z (Two.fstL E₁ E₂ e)) else Two.inr E₁ E₂ (S₂.grad z (Two.sndL E₁ E₂ e)))
          = fun q => Two.inl E₁ E₂ (S₁.grad q.1 (Two.fstL E₁ E₂ q.2)) := by
        funext q; simp only [Function.uncurry, ht, ite_true]
      rw [h3]; exact h1
    · have h3 : (Function.uncurry fun (z : Z) (e : WithLp 2 (E₁ × E₂)) =>
          if t < T₁ then Two.inl E₁ E₂ (S₁.grad z (Two.fstL E₁ E₂ e)) else Two.inr E₁ E₂ (S₂.grad z (Two.sndL E₁ E₂ e)))
          = fun q => Two.inr E₁ E₂ (S₂.grad q.1 (Two.sndL E₁ E₂ q.2)) := by
        funext q; simp only [Function.uncurry, ht, ite_false]
      rw [h3]; exact h2
  meas_score := hH

variable (S₁ : GDSpec Z Θ₁ E₁ K b) (S₂ : GDSpec Z Θ₂ E₂ K b) (T₁ : ℕ) (H : Z → WithLp 2 (E₁ × E₂) → ℝ)
  (hH : Measurable (Function.uncurry H)) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b))

theorem pairM_gsum_lt {t : ℕ} (ht : t < T₁) (θ : WithLp 2 (Θ₁ × Θ₂)) :
    (pairM S₁ S₂ T₁ H hH).gsum x k B t θ = Two.inl Θ₁ Θ₂ (S₁.gsum x k B t θ.fst) := by
  have h1 : ∀ s : Pt K b, (pairM S₁ S₂ T₁ H hH).wt k t s • (ContinuousLinearMap.adjoint ((pairM S₁ S₂ T₁ H hH).read (x s)))
        ((pairM S₁ S₂ T₁ H hH).grad t (x s) ((pairM S₁ S₂ T₁ H hH).read (x s) θ))
      = Two.inl Θ₁ Θ₂ (S₁.wt k t s • (ContinuousLinearMap.adjoint (S₁.read (x s))) (S₁.grad (x s) (S₁.read (x s) θ.fst))) := by
    intro s
    simp only [pairM, ht, ite_true]
    rw [Two.adjoint_map]
    refine Two.ext' rfl ?_
    show S₁.wt k t s • (ContinuousLinearMap.adjoint (S₂.read (x s))) 0 = 0
    rw [map_zero, smul_zero]
  unfold MSpec.gsum GDSpec.gsum
  simp only [h1, map_smul, map_sum]

theorem pairM_gsum_ge (i : ℕ) (θ : WithLp 2 (Θ₁ × Θ₂)) :
    (pairM S₁ S₂ T₁ H hH).gsum x k B (T₁ + i) θ = Two.inr Θ₁ Θ₂ (S₂.gsum x k B i θ.snd) := by
  have ht : ¬ T₁ + i < T₁ := by omega
  have h1 : ∀ s : Pt K b, (pairM S₁ S₂ T₁ H hH).wt k (T₁ + i) s • (ContinuousLinearMap.adjoint ((pairM S₁ S₂ T₁ H hH).read (x s)))
        ((pairM S₁ S₂ T₁ H hH).grad (T₁ + i) (x s) ((pairM S₁ S₂ T₁ H hH).read (x s) θ))
      = Two.inr Θ₁ Θ₂ (S₂.wt k i s • (ContinuousLinearMap.adjoint (S₂.read (x s))) (S₂.grad (x s) (S₂.read (x s) θ.snd))) := by
    intro s
    simp only [pairM, ht, ite_false, Nat.add_sub_cancel_left]
    rw [Two.adjoint_map]
    refine Two.ext' ?_ rfl
    show S₂.wt k i s • (ContinuousLinearMap.adjoint (S₁.read (x s))) 0 = 0
    rw [map_zero, smul_zero]
  unfold MSpec.gsum GDSpec.gsum
  simp only [h1, map_smul, map_sum]

theorem Two.fst_add' (a c : WithLp 2 (Θ₁ × Θ₂)) : (a + c).fst = a.fst + c.fst := rfl
theorem Two.snd_add' (a c : WithLp 2 (Θ₁ × Θ₂)) : (a + c).snd = a.snd + c.snd := rfl
theorem Two.fst_sum {ι : Type*} (s : Finset ι) (f : ι → WithLp 2 (Θ₁ × Θ₂)) : (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  map_sum (Two.fstL Θ₁ Θ₂) f s
theorem Two.snd_sum {ι : Type*} (s : Finset ι) (f : ι → WithLp 2 (Θ₁ × Θ₂)) : (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd :=
  map_sum (Two.sndL Θ₁ Θ₂) f s

theorem pairM_pt_fst {t : ℕ} (ht : t ≤ T₁) : ((pairM S₁ S₂ T₁ H hH).pt x k B t).fst = S₁.par x k B t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [MSpec.pt_eq, S₁.par_unroll]
    rw [Two.fst_add', Two.fst_sum]
    have h1 : ((pairM S₁ S₂ T₁ H hH).base k t).fst = S₁.alph t • S₁.init k := by
      show S₁.alph (min t T₁) • S₁.init k = _
      rw [min_eq_left ht]
    rw [h1]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    have hr1 : r < t := mem_range.mp hr
    have hr2 : r < T₁ := lt_of_lt_of_le hr1 ht
    rw [pairM_gsum_lt S₁ S₂ T₁ H hH x k B hr2]
    show (pairM S₁ S₂ T₁ H hH).coef t r • S₁.gsum x k B r ((pairM S₁ S₂ T₁ H hH).pt x k B r).fst = _
    rw [ih r hr1 hr2.le]
    simp only [pairM, hr2, ite_true, min_eq_left ht]

theorem pairM_pt_snd (m : ℕ) : ((pairM S₁ S₂ T₁ H hH).pt x k B (T₁ + m)).snd = S₂.par x k B m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [MSpec.pt_eq, S₂.par_unroll]
    rw [Two.snd_add', Two.snd_sum, sum_range_add]
    have h1 : ((pairM S₁ S₂ T₁ H hH).base k (T₁ + m)).snd = S₂.alph m • S₂.init k := by
      show S₂.alph (T₁ + m - T₁) • S₂.init k = _
      rw [Nat.add_sub_cancel_left]
    have h2 : ∑ r ∈ range T₁, ((pairM S₁ S₂ T₁ H hH).coef (T₁ + m) r • (pairM S₁ S₂ T₁ H hH).gsum x k B r
        ((pairM S₁ S₂ T₁ H hH).pt x k B r)).snd = 0 := by
      refine sum_eq_zero fun r hr => ?_
      rw [pairM_gsum_lt S₁ S₂ T₁ H hH x k B (mem_range.mp hr)]
      exact smul_zero _
    rw [h1, h2, zero_add]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    rw [pairM_gsum_ge]
    show (pairM S₁ S₂ T₁ H hH).coef (T₁ + m) (T₁ + r) • S₂.gsum x k B r ((pairM S₁ S₂ T₁ H hH).pt x k B (T₁ + r)).snd = _
    rw [ih r (mem_range.mp hr)]
    have h3 : ¬ T₁ + r < T₁ := by omega
    simp only [pairM, h3, ite_false, Nat.add_sub_cancel_left]

theorem pairM_pt_fst_after (m : ℕ) : ((pairM S₁ S₂ T₁ H hH).pt x k B (T₁ + m)).fst = S₁.par x k B T₁ := by
  rw [MSpec.pt_eq, S₁.par_unroll]
  rw [Two.fst_add', Two.fst_sum, sum_range_add]
  have hmin : min (T₁ + m) T₁ = T₁ := min_eq_right (Nat.le_add_right _ _)
  have h1 : ((pairM S₁ S₂ T₁ H hH).base k (T₁ + m)).fst = S₁.alph T₁ • S₁.init k := by
    show S₁.alph (min (T₁ + m) T₁) • S₁.init k = _
    rw [hmin]
  have h2 : ∑ r ∈ range m, ((pairM S₁ S₂ T₁ H hH).coef (T₁ + m) (T₁ + r) • (pairM S₁ S₂ T₁ H hH).gsum x k B (T₁ + r)
      ((pairM S₁ S₂ T₁ H hH).pt x k B (T₁ + r))).fst = 0 := by
    refine sum_eq_zero fun r _ => ?_
    rw [pairM_gsum_ge]
    exact smul_zero _
  rw [h1, h2, add_zero]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  have hr2 : r < T₁ := mem_range.mp hr
  rw [pairM_gsum_lt S₁ S₂ T₁ H hH x k B hr2]
  show (pairM S₁ S₂ T₁ H hH).coef (T₁ + m) r • S₁.gsum x k B r ((pairM S₁ S₂ T₁ H hH).pt x k B r).fst = _
  rw [pairM_pt_fst S₁ S₂ T₁ H hH x k B hr2.le]
  simp only [pairM, hr2, ite_true, hmin]

theorem pairM_phi (T₂ : ℕ) (ζ : Z) : (pairM S₁ S₂ T₁ H hH).phi (T₁ + T₂) x k B ζ
    = H ζ (WithLp.toLp 2 (S₁.read ζ (S₁.par x k B T₁), S₂.read ζ (S₂.par x k B T₂))) := by
  show H ζ (Two.map (S₁.read ζ) (S₂.read ζ) ((pairM S₁ S₂ T₁ H hH).pt x k B (T₁ + T₂))) = _
  congr 1
  refine Two.ext' ?_ ?_
  · show S₁.read ζ ((pairM S₁ S₂ T₁ H hH).pt x k B (T₁ + T₂)).fst = S₁.read ζ (S₁.par x k B T₁)
    rw [pairM_pt_fst_after]
  · show S₂.read ζ ((pairM S₁ S₂ T₁ H hH).pt x k B (T₁ + T₂)).snd = S₂.read ζ (S₂.par x k B T₂)
    rw [pairM_pt_snd]

end
end CVNet
