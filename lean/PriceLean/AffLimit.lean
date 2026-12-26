import PriceLean.SqClass
/-! # Smooth perturbations of the affine ridge model share one pair of populations -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

section Near
variable {K b m : ℕ}

/-- Almost affine: at `ε = 0` these are the loss table and fold risks of the affine loss with
ridge penalty. -/
structure NearAff (π : RPar) (T : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Pt K b → ℝ)
    (R : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Fin K → ℝ) : Prop where
  tab : ∀ p, Tame fun ε ω => T ε ω p
  risk : ∀ k, Tame fun ε ω => R ε ω k
  tab0 : ∀ ω p, T 0 ω p = lossTable (ridge _) (fun q => rpoint π m (ω q)) p
  risk0 : ∀ ω k, R 0 ω k = foldRisk (ridge _) (rpop π m) (fun q => rpoint π m (ω q)) k

/-- Average of the fold risks. -/
noncomputable def tarOf (R : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Fin K → ℝ) (ε : ℝ)
    (ω : Pt K b → Option (Option (Fin m)) → ℝ) : ℝ := (∑ k, R ε ω k) / K

/-- Overall translation of `u`. -/
noncomputable def lcS (π : RPar) (R : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Fin K → ℝ) (ε : ℝ)
    (ω : Pt K b → Option (Option (Fin m)) → ℝ) : ℝ := (tarOf R 0 ω - tarOf R ε ω) / π.κ

/-- Translates only `u`. -/
noncomputable def lcSh (π : RPar) (R : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Fin K → ℝ) (ε : ℝ)
    (ω : Pt K b → Option (Option (Fin m)) → ℝ) : Pt K b → Option (Option (Fin m)) → ℝ :=
  fun q c => match c with
    | none => ω q none + lcS π R ε ω
    | some c' => ω q (some c')

/-- Small change of the coordinates such that `affine model ∘ lcT ε` is the model with parameter
`ε`. -/
noncomputable def lcT (π : RPar) (T : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Pt K b → ℝ)
    (R : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Fin K → ℝ) (ε : ℝ)
    (ω : Pt K b → Option (Option (Fin m)) → ℝ) : Pt K b → Option (Option (Fin m)) → ℝ :=
  fun q c => match c with
    | none => ω q none + lcS π R ε ω
    | some none => ω q (some none) + (T ε ω q - T 0 (lcSh π R ε ω) q) / π.r0
    | some (some j) => ω q (some (some j))

variable {π : RPar} {T : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Pt K b → ℝ}
  {R : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Fin K → ℝ}

lemma NearAff.tar (h : NearAff π T R) : Tame fun ε ω => tarOf R ε ω :=
  (Tame.sum Finset.univ fun k => h.risk k).div_const (K : ℝ)

lemma NearAff.tar0 (h : NearAff π T R) (ω : Pt K b → Option (Option (Fin m)) → ℝ) :
    tarOf R 0 ω = Rbar (ridge _) (rpop π m) (fun q => rpoint π m (ω q)) := by
  unfold tarOf Rbar
  simp only [h.risk0]

lemma NearAff.smooth_c (h : NearAff π T R) :
    ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => lcS π R q.1 q.2 :=
  (h.tar.at_zero.smooth.sub h.tar.smooth).div_const _

lemma NearAff.smooth_sh (h : NearAff π T R) :
    ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => lcSh π R q.1 q.2 := by
  refine contDiff_pi.2 fun p => contDiff_pi.2 fun c => ?_
  cases c with
  | none => exact (Tame.coord p none).smooth.add h.smooth_c
  | some c' => exact (Tame.coord p (some c')).smooth

lemma NearAff.smooth_T (h : NearAff π T R) :
    ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => lcT π T R q.1 q.2 := by
  refine contDiff_pi.2 fun p => contDiff_pi.2 fun c => ?_
  cases c with
  | none => exact (Tame.coord p none).smooth.add h.smooth_c
  | some c' =>
    cases c' with
    | none =>
      have h1 : ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => T 0 (lcSh π R q.1 q.2) p :=
        ContDiff.comp (g := fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => T q.1 q.2 p)
          (f := fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => ((0 : ℝ), lcSh π R q.1 q.2))
          (h.tab p).smooth (contDiff_const.prodMk h.smooth_sh)
      show ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) =>
        q.2 p (some none) + (T q.1 q.2 p - T 0 (lcSh π R q.1 q.2) p) / π.r0
      exact (Tame.coord p (some none)).smooth.add (((h.tab p).smooth.sub h1).div_const _)
    | some j =>
      show ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => q.2 p (some (some j))
      exact (Tame.coord p (some (some j))).smooth

lemma lcSh_zero (ω : Pt K b → Option (Option (Fin m)) → ℝ) : lcSh π R 0 ω = ω := by
  funext q c
  cases c with
  | none => simp [lcSh, lcS]
  | some c' => rfl

lemma lcT_zero (ω : Pt K b → Option (Option (Fin m)) → ℝ) : lcT π T R 0 ω = ω := by
  funext q c
  cases c with
  | none => simp [lcT, lcS]
  | some c' => cases c' with
    | none => simp [lcT, lcSh_zero]
    | some j => rfl

lemma NearAff.tab_xi (h : NearAff π T R) (hK : 2 ≤ K) (hb : 1 ≤ b) (hτ : π.τ ≠ 0) (hlam : 0 ≤ π.lam)
    {ω ω' : Pt K b → Option (Option (Fin m)) → ℝ} (h1 : ∀ q, ω q none = ω' q none)
    (h2 : ∀ q j, ω q (some (some j)) = ω' q (some (some j))) (p : Pt K b) :
    T 0 ω p = T 0 ω' p + π.r0 * (ω p (some none) - ω' p (some none)) := by
  rw [h.tab0, h.tab0, rtable hK hb π hτ hlam m, rtable hK hb π hτ hlam m]
  have e1 : (fun q => ω q none) = fun q => ω' q none := funext h1
  have e2 : ∀ j, (fun q => ω q (some (some j))) = fun q => ω' q (some (some j)) := fun j => funext fun q => h2 q j
  simp only [e1, e2]
  ring

lemma NearAff.tab_T (h : NearAff π T R) (hK : 2 ≤ K) (hb : 1 ≤ b) (hτ : π.τ ≠ 0) (hlam : 0 ≤ π.lam) (hr : π.r0 ≠ 0)
    (ε : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (p : Pt K b) : T 0 (lcT π T R ε ω) p = T ε ω p := by
  rw [h.tab_xi hK hb hτ hlam (ω := lcT π T R ε ω) (ω' := lcSh π R ε ω) (fun _ => rfl) (fun _ _ => rfl) p]
  simp only [lcT]
  have : lcSh π R ε ω p (some none) = ω p (some none) := rfl
  rw [this]
  field_simp
  ring

lemma NearAff.tar_T (h : NearAff π T R) (hK : 2 ≤ K) (hb : 1 ≤ b) (hτ : π.τ ≠ 0) (hκ : π.κ ≠ 0) (ε : ℝ)
    (ω : Pt K b → Option (Option (Fin m)) → ℝ) : tarOf R 0 (lcT π T R ε ω) = tarOf R ε ω := by
  have hn : (K : ℝ) * b ≠ 0 := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  have h0 : ∀ ω : Pt K b → Option (Option (Fin m)) → ℝ, tarOf R 0 ω = rtarget K b π fun q => ω q none := fun ω => by
    rw [h.tar0, rRbar hK hb π hτ m]
  have h1 : rtarget K b π (fun q => lcT π T R ε ω q none) = rtarget K b π (fun q => ω q none) - π.κ * lcS π R ε ω := by
    unfold rtarget
    simp only [lcT]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [h0, h1, ← h0, lcS]
  field_simp
  ring

/-- Joint law of (table, target) after subtracting the common constant. -/
noncomputable def lawOf (T : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Pt K b → ℝ)
    (R : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Fin K → ℝ) (ε : ℝ) : Measure ((Pt K b → ℝ) × ℝ) :=
  (gaussCoord (Pt K b) (Option (Option (Fin m)))).map fun ω => (T ε ω, tarOf R ε ω)

lemma NearAff.measurable_pair (h : NearAff π T R) (ε : ℝ) : Measurable fun ω : Pt K b → Option (Option (Fin m)) → ℝ =>
    ((T ε ω, tarOf R ε ω) : (Pt K b → ℝ) × ℝ) :=
  (Measurable.of_eval fun p => ((h.tab p).continuous ε).measurable).prodMk (h.tar.continuous ε).measurable

lemma NearAff.law0 (h : NearAff π T R) (hb : 1 ≤ b) : lawOf T R 0 = jointLaw K b (ridge _) (rpop π m) := by
  have mT := measurable_ridge_table (K := K) (b := b) (ι := Option (Fin m))
  have mR : Measurable (Rbar (K := K) (b := b) (ridge (Option (Fin m))) (rpop π m)) := measurable_Rbar_gen hb mT
  have m2 : Measurable fun (ω : Pt K b → Option (Option (Fin m)) → ℝ) p => rpoint π m (ω p) :=
    Measurable.of_eval fun p => (measurable_rpoint π m).comp (measurable_pi_apply p)
  unfold jointLaw
  rw [sampleLaw_rpop, Measure.map_map (mT.prodMk mR) m2]
  unfold lawOf
  congr 1
  funext ω
  exact Prod.ext (funext fun p => h.tab0 ω p) (h.tar0 ω)

attribute [local irreducible] tarOf lcT in
theorem NearAff.law_near (h : NearAff π T R) (hK : 2 ≤ K) (hb : 1 ≤ b) (hτ : π.τ ≠ 0) (hlam : 0 ≤ π.lam) (hr : π.r0 ≠ 0)
    (hκ : π.κ ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), TVLe (lawOf T R ε) (jointLaw K b (ridge _) (rpop π m)) η := by
  have hp := perturb_gauss (ι := Pt K b) (κ := Option (Option (Fin m))) (T := lcT π T R) h.smooth_T lcT_zero hη
  refine hp.mono fun ε h1 => ?_
  have h' := h1.map (h.measurable_pair 0)
  have cT : Continuous (lcT π T R ε) :=
    h.smooth_T.continuous.comp (by fun_prop : Continuous fun ω : Pt K b → Option (Option (Fin m)) → ℝ => (ε, ω))
  rw [Measure.map_map (h.measurable_pair 0) cT.measurable] at h'
  have e : (fun ω : Pt K b → Option (Option (Fin m)) → ℝ => ((T 0 ω, tarOf R 0 ω) : (Pt K b → ℝ) × ℝ))
      ∘ lcT π T R ε = fun ω => (T ε ω, tarOf R ε ω) := by
    funext ω
    have k1 : T 0 (lcT π T R ε ω) = T ε ω := funext fun p => h.tab_T hK hb hτ hlam hr ε ω p
    have k2 : tarOf R 0 (lcT π T R ε ω) = tarOf R ε ω := h.tar_T hK hb hτ hκ ε ω
    show (T 0 (lcT π T R ε ω), tarOf R 0 (lcT π T R ε ω)) = _
    rw [k1, k2]
  rw [e] at h'
  rw [← h.law0 hb]
  unfold lawOf
  exact h'

end Near

section Rep
variable {K b m : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- In the coordinates `Φ`, the loss table and the fold risks of the rule `ℓ` on the population
`P` are the common constant `c` plus `t` and `r`. -/
structure Repr (ℓ : Rule Z) (P : Measure Z) (Φ : (Pt K b → Option (Option (Fin m)) → ℝ) → Pt K b → Z) (c : ℝ)
    (t : (Pt K b → Option (Option (Fin m)) → ℝ) → Pt K b → ℝ) (r : (Pt K b → Option (Option (Fin m)) → ℝ) → Fin K → ℝ) :
    Prop where
  prob : IsProbabilityMeasure P
  meas : Measurable (lossTable (K := K) (b := b) ℓ)
  measΦ : Measurable Φ
  law : sampleLaw K b P = (gaussCoord (Pt K b) (Option (Option (Fin m)))).map Φ
  table : ∀ ω p, lossTable ℓ (Φ ω) p = c + t ω p
  fold : ∀ ω k, foldRisk ℓ P (Φ ω) k = c + r ω k

variable {ℓ : Rule Z} {P : Measure Z} {Φ : (Pt K b → Option (Option (Fin m)) → ℝ) → Pt K b → Z} {c : ℝ}
  {t : (Pt K b → Option (Option (Fin m)) → ℝ) → Pt K b → ℝ} {r : (Pt K b → Option (Option (Fin m)) → ℝ) → Fin K → ℝ}

lemma Repr.joint (h : Repr ℓ P Φ c t r) (hK : 1 ≤ K) (hb : 1 ≤ b)
    (mt : Measurable fun ω => ((t ω, (∑ k, r ω k) / K) : (Pt K b → ℝ) × ℝ)) :
    jointLaw K b ℓ P = ((gaussCoord (Pt K b) (Option (Option (Fin m)))).map fun ω => (t ω, (∑ k, r ω k) / K)).map
      (shiftBoth c) := by
  have := h.prob
  have mR : Measurable (Rbar (K := K) (b := b) ℓ P) := measurable_Rbar_gen hb h.meas
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  unfold jointLaw
  rw [h.law, Measure.map_map (h.meas.prodMk mR) h.measΦ, Measure.map_map (measurable_shiftBoth _) mt]
  congr 1
  funext ω
  refine Prod.ext (funext fun p => ?_) ?_
  · exact h.table ω p
  · show Rbar ℓ P (Φ ω) = c + (∑ k, r ω k) / K
    unfold Rbar
    simp only [h.fold]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div,
      mul_div_cancel_left₀ _ hK']

lemma Repr.EJJ (h : Repr ℓ P Φ c t r) (hb : 1 ≤ b) (p q : Pt K b) :
    ∫ x, resid ℓ P x p * resid ℓ P x q ∂sampleLaw K b P
      = ∫ ω, (t ω p - r ω p.1) * (t ω q - r ω q.1) ∂gaussCoord (Pt K b) (Option (Option (Fin m))) := by
  have := h.prob
  have mJ : ∀ p, Measurable fun x : Pt K b → Z => resid ℓ P x p := fun p =>
    ((measurable_pi_apply p).comp h.meas).sub (measurable_foldRisk_gen hb h.meas p.1)
  have mm : Measurable fun x : Pt K b → Z => resid ℓ P x p * resid ℓ P x q := (mJ p).mul (mJ q)
  rw [h.law, integral_map h.measΦ.aemeasurable mm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have e : ∀ p, resid ℓ P (Φ ω) p = t ω p - r ω p.1 := fun p => by
    unfold resid
    rw [h.table, h.fold]; ring
  simp only [e]

lemma Repr.Dn_eq (h : Repr ℓ P Φ c t r) (hb : 1 ≤ b) : Dn K b ℓ P
    = (∑ p : Pt K b, ∫ ω, (t ω p - r ω p.1) * (t ω p - r ω p.1) ∂gaussCoord (Pt K b) (Option (Option (Fin m))))
      / ((K : ℝ) * b) := by
  unfold Dn
  simp only [pow_two, h.EJJ hb]

lemma Repr.Cn_eq (h : Repr ℓ P Φ c t r) (hb : 1 ≤ b) : Cn K b ℓ P
    = (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else
        ∫ ω, (t ω p - r ω p.1) * (t ω q - r ω q.1) ∂gaussCoord (Pt K b) (Option (Option (Fin m)))) / ((K : ℝ) * b) := by
  unfold Cn
  simp only [h.EJJ hb]

lemma Repr.memLp (h : Repr ℓ P Φ c t r) (p : Pt K b)
    (ht : MemLp (fun ω => t ω p) 2 (gaussCoord (Pt K b) (Option (Option (Fin m))))) :
    MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P) := by
  have mT : Measurable fun x : Pt K b → Z => lossTable ℓ x p := (measurable_pi_apply p).comp h.meas
  rw [h.law, memLp_map_measure_iff mT.aestronglyMeasurable h.measΦ.aemeasurable]
  have e : (fun x => lossTable ℓ x p) ∘ Φ = fun ω => c + t ω p := by funext ω; exact h.table ω p
  rw [e]
  exact (memLp_const c).add ht

lemma repr_ridge (π : RPar) (m : ℕ) : Repr (K := K) (b := b) (m := m) (ridge (Option (Fin m))) (rpop π m)
    (fun ω p => rpoint π m (ω p)) 0 (fun ω p => lossTable (ridge _) (fun q => rpoint π m (ω q)) p)
    (fun ω k => foldRisk (ridge _) (rpop π m) (fun q => rpoint π m (ω q)) k) where
  prob := inferInstance
  meas := measurable_ridge_table
  measΦ := Measurable.of_eval fun p => (measurable_rpoint π m).comp (measurable_pi_apply p)
  law := sampleLaw_rpop π m
  table ω p := by rw [zero_add]
  fold ω k := by rw [zero_add]

end Rep

end PriceOfTable
