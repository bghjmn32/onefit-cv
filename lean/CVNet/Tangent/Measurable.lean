import CVNet.TraceDef
/-! # The tangent trajectory is measurable and does not read the test fold -/

open MeasureTheory Finset Filter Topology

namespace CVNet

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

theorem tang_measurable_fderiv_uncurry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (f : Z → E → F) (hf : Measurable (Function.uncurry f)) (hd : ∀ z, Differentiable ℝ (f z)) :
    Measurable fun q : Z × E × E => fderiv ℝ (f q.1) q.2.1 q.2.2 := by
  have hlim : ∀ q : Z × E × E, Tendsto (fun n : ℕ => (n : ℝ) • (f q.1 (q.2.1 + (n : ℝ)⁻¹ • q.2.2) - f q.1 q.2.1))
      atTop (𝓝 (fderiv ℝ (f q.1) q.2.1 q.2.2)) := fun q =>
    ((hd q.1 q.2.1).hasFDerivAt.lim_real q.2.2).comp tendsto_natCast_atTop_atTop
  refine measurable_of_tendsto_metrizable (fun n => ?_) (tendsto_pi_nhds.2 hlim)
  have a1 : Measurable fun q : Z × E × E => (q.1, q.2.1 + (n : ℝ)⁻¹ • q.2.2) :=
    measurable_fst.prodMk (measurable_snd.fst.add (measurable_snd.snd.const_smul _))
  have a2 : Measurable fun q : Z × E × E => (q.1, q.2.1) := measurable_fst.prodMk measurable_snd.fst
  exact ((hf.comp a1).sub (hf.comp a2)).const_smul _

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

theorem tang_measurable_curv (hd : ∀ z, Differentiable ℝ (S.grad z)) (k : Fin K) (G : Finset (Pt K b)) (t : ℕ)
    {ϑ : (Pt K b → Z) → Θ} (hϑ : Measurable ϑ) :
    Measurable fun x : Pt K b → Z => S.curv x k G t (ϑ x) := by
  have hp : Measurable fun x : Pt K b → Z => S.par x k ∅ t := (S.measurable_run k ∅ t).fst
  have h1 : ∀ s : Pt K b, Measurable fun x : Pt K b → Z =>
      (ContinuousLinearMap.adjoint (S.read (x s)))
        (fderiv ℝ (S.grad (x s)) (S.read (x s) (S.par x k ∅ t)) (S.read (x s) (ϑ x))) := by
    intro s
    have r1 : Measurable fun x : Pt K b → Z => S.read (x s) (S.par x k ∅ t) :=
      S.measurable_read_uncurry.comp ((measurable_pi_apply s).prodMk hp)
    have r2 : Measurable fun x : Pt K b → Z => S.read (x s) (ϑ x) :=
      S.measurable_read_uncurry.comp ((measurable_pi_apply s).prodMk hϑ)
    have r3 := (tang_measurable_fderiv_uncurry S.grad S.meas_grad hd).comp
      ((measurable_pi_apply s).prodMk (r1.prodMk r2))
    exact S.measurable_term s _ r3
  exact measurable_wsum (trainPts k G) ((((K : ℝ) - 1) * b)⁻¹) (S.wt k t) _ h1

theorem tang_measurable_force (k : Fin K) (t : ℕ) (j : Pt K b) :
    Measurable fun x : Pt K b → Z => S.force x k t j := by
  have hp : Measurable fun x : Pt K b → Z => S.par x k ∅ t := (S.measurable_run k ∅ t).fst
  exact ((S.measurable_term j _ (S.measurable_readG j _ hp)).const_smul _).const_smul _

theorem tang_measurable_tanF (hd : ∀ z, Differentiable ℝ (S.grad z)) (w : ℝ) (k : Fin K) (G : Finset (Pt K b))
    (f : (Pt K b → Z) → ℕ → Θ) (hf : ∀ t, Measurable fun x => f x t) (t : ℕ) :
    Measurable fun x : Pt K b → Z => S.tanF w x k G (f x) t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hg : Measurable fun x : Pt K b → Z => w • S.curv x k G t (S.tanF w x k G (f x) t).1 + f x t :=
      ((S.tang_measurable_curv hd k G t ih.fst).const_smul w).add (hf t)
    have hm : Measurable fun x : Pt K b → Z => S.mom t • (S.tanF w x k G (f x) t).2
        + (w • S.curv x k G t (S.tanF w x k G (f x) t).1 + f x t) := (ih.snd.const_smul (S.mom t)).add hg
    exact (((ih.fst.const_smul (S.keep t)).sub (hm.const_smul (S.lr t))).sub (hg.const_smul (S.ext t))).prodMk hm

theorem tang_tanF_congr (w : ℝ) {x x' : Pt K b → Z} (k : Fin K) (G : Finset (Pt K b)) {f f' : ℕ → Θ}
    (hx : ∀ p : Pt K b, p.1 ≠ k → x p = x' p) (hf : ∀ t, f t = f' t) (t : ℕ) :
    S.tanF w x k G f t = S.tanF w x' k G f' t := by
  have hp : ∀ t, S.par x k ∅ t = S.par x' k ∅ t := fun t =>
    congrArg Prod.fst (S.run_congr (fun p _ => Iff.rfl) (fun p hp _ => hx p hp) t)
  have hc : ∀ t ϑ, S.curv x k G t ϑ = S.curv x' k G t ϑ := by
    intro t ϑ
    unfold curv
    congr 1
    refine Finset.sum_congr rfl fun p hpG => ?_
    simp only [trainPts, Finset.mem_filter, Finset.mem_univ, true_and] at hpG
    rw [hx p hpG.1, hp t]
  induction t with
  | zero => rfl
  | succ t ih => simp only [tanF, ih, hc, hf]

theorem tang_force_congr {x x' : Pt K b → Z} (k : Fin K) (hx : ∀ p : Pt K b, p.1 ≠ k → x p = x' p)
    (t : ℕ) (j : Pt K b) (hj : j.1 ≠ k) : S.force x k t j = S.force x' k t j := by
  have hp : S.par x k ∅ t = S.par x' k ∅ t :=
    congrArg Prod.fst (S.run_congr (fun p _ => Iff.rfl) (fun p hp _ => hx p hp) t)
  unfold force
  rw [hx j hj, hp]

end GDSpec
end

universe u
variable {κ : Const}

theorem Inst.tang_grad_diff (I : Inst.{u} κ) (z : I.Z) : Differentiable ℝ (I.S.grad z) :=
  (I.hyp.grad_smooth z).differentiable (by norm_num)

theorem tang_measurable_tan (I : Inst.{u} κ) (w : ℝ) (k : Fin κ.K) (G : Finset (Pt κ.K I.b)) (j : Pt κ.K I.b)
    (t : ℕ) : Measurable fun x : I.Ω => I.S.tan w x k G j t :=
  I.S.tang_measurable_tanF I.tang_grad_diff w k G (fun x t => I.S.force x k t j)
    (fun t => I.S.tang_measurable_force k t j) t

theorem tang_tan_update (I : Inst.{u} κ) (w : ℝ) (x : I.Ω) (k : Fin κ.K) (G : Finset (Pt κ.K I.b)) (j : Pt κ.K I.b)
    (t : ℕ) (hj : j.1 ≠ k) (s : Pt κ.K I.b) (hs : s.1 = k) (z : I.Z) :
    I.S.tan w (Function.update x s z) k G j t = I.S.tan w x k G j t := by
  have hx : ∀ p : Pt κ.K I.b, p.1 ≠ k → Function.update x s z p = x p := fun p hp => by
    refine Function.update_of_ne ?_ _ _
    rintro rfl
    exact hp hs
  exact I.S.tang_tanF_congr w k G hx (fun t => I.S.tang_force_congr k hx t j hj) t

end CVNet
