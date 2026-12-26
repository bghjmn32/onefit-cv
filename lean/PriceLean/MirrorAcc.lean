import PriceLean.MirrorCoord
import PriceLean.TwoClassPair
/-! # The hard instances are classified almost perfectly -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

section Margin
variable {ι : Type*} [Fintype ι]

/-- Margin of the held-out point `p`: the label times the prediction of the model of its own
fold. -/
noncomputable def margin (fit : Multiset (ℝ × (ι → ℝ)) → ι → ℝ) (x : Pt K b → ℝ × (ι → ℝ)) (p : Pt K b) : ℝ :=
  (x p).1 * ∑ j, (x p).2 j * fit (trainSet x p.1) j

/-- Classifying by the sign of the prediction, every held-out point is classified correctly by
the model of its own fold with probability at least `1-η`. -/
def Accurate (K b : ℕ) (fit : Multiset (ℝ × (ι → ℝ)) → ι → ℝ) (η : ℝ) (P : Measure (ℝ × (ι → ℝ))) : Prop :=
  ∀ p : Pt K b, 1 - η ≤ (sampleLaw K b P).real {x | 0 < margin fit x p}

lemma Accurate.mono {fit : Multiset (ℝ × (ι → ℝ)) → ι → ℝ} {η η' : ℝ} {P : Measure (ℝ × (ι → ℝ))} (H : Accurate K b fit η P)
    (h : η ≤ η') : Accurate K b fit η' P := fun p => by linarith [H p]

lemma measurable_margin (s : ℕ) (h : ℝ) (t : ℕ) (p : Pt K b) :
    Measurable fun x : Pt K b → ℝ × (ι → ℝ) => margin (fun S => mdFit s h S t) x p := by
  unfold margin mdFit
  have my : Measurable fun x : Pt K b → ℝ × (ι → ℝ) => (x p).1 := by fun_prop
  have mx : ∀ j : ι, Measurable fun x : Pt K b → ℝ × (ι → ℝ) => (x p).2 j := fun j => by fun_prop
  exact my.mul (Finset.measurable_fun_sum _ fun i _ => (mx i).mul ((measurable_mdDual s h p.1 t i).pow_const s))

lemma margin_sc {l ε h : ℝ} {s t : ℕ} (hl : 0 < l) (hε : ε ≠ 0) (ht : 1 ≤ t) (hl2 : (h * t * √l) ^ s * √l = 1)
    (S : Multiset (ℝ × (ι → ℝ))) (z : ℝ × (ι → ℝ)) :
    (sc l ε z).1 * ∑ j, (sc l ε z).2 j * mdFit s h (S.map (sc l ε)) t j
      = (1 + ε ^ 2 * z.1) * (z.1 - resV (fun j => mdU s t ε S t j ^ s) z) := by
  have q : √l ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have e : mdFit s h (S.map (sc l ε)) t = (√l)⁻¹ • fun j => mdU s t ε S t j ^ s := by
    funext j
    unfold mdFit
    rw [mdDual_scaled hl hε ht hl2]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow (h * t * √l)]
    rw [eq_inv_of_mul_eq_one_left hl2]
  have e2 : ∑ j, (sc l ε z).2 j * ((√l)⁻¹ • fun j => mdU s t ε S t j ^ s) j = ε * ∑ j, z.2 j * mdU s t ε S t j ^ s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sc, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [e, e2]
  simp only [sc, resV]
  field_simp
  ring

lemma gdGrad_flip (lam : ℝ) (M : Multiset (Bool × (ℝ × (ι → ℝ)))) (w : ι → ℝ) :
    gdGrad lam (M.map fun q => csg q.1 • q.2) w = gdGrad lam (M.map Prod.snd) w := by
  funext i
  simp only [gdGrad, Multiset.card_map]
  rw [sum_flip (f := fun z : ℝ × (ι → ℝ) => (∑ j, z.2 j * w j - z.1) * z.2 i) (fun z => by
    have : ∑ j, (-z).2 j * w j = -∑ j, z.2 j * w j := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
    rw [this, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]
    ring)]

lemma mdDual_flip (s : ℕ) (h : ℝ) (M : Multiset (Bool × (ℝ × (ι → ℝ)))) (t : ℕ) :
    mdDual s h (M.map fun q => csg q.1 • q.2) t = mdDual s h (M.map Prod.snd) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    simp only [mdDual, ih, gdGrad_flip]

theorem signInv_md (s : ℕ) (h : ℝ) (t : ℕ) : SignInv (mdRule ι s h t) where
  train M z := by unfold mdRule mdFit; rw [mdDual_flip]
  test S z := sqLoss_neg _ z

lemma margin_flip (s : ℕ) (h : ℝ) (t : ℕ) (u : Pt K b → Bool) (x : Pt K b → ℝ × (ι → ℝ)) (p : Pt K b) :
    margin (fun S => mdFit s h S t) (flipS u x) p = margin (fun S => mdFit s h S t) x p := by
  have e1 : trainSet (flipS u x) p.1 = ((outFold K b p.1).val.map fun p => (u p, x p)).map fun q => csg q.1 • q.2 := by
    rw [trainSet, Multiset.map_map]; rfl
  have e2 : trainSet x p.1 = ((outFold K b p.1).val.map fun p => (u p, x p)).map Prod.snd := by
    rw [trainSet, Multiset.map_map]; rfl
  have e : mdFit s h (trainSet (flipS u x) p.1) t = mdFit s h (trainSet x p.1) t := by
    unfold mdFit; rw [e1, e2, mdDual_flip]
  unfold margin
  beta_reduce
  rw [e]
  have f : flipS u x p = csg (u p) • x p := rfl
  rw [f]
  cases u p
  · have : ∑ j, (csg false • x p).2 j * mdFit s h (trainSet x p.1) t j = -∑ j, (x p).2 j * mdFit s h (trainSet x p.1) t j := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp [csg]
    rw [this]; simp [csg]
  · simp [csg]

theorem Accurate.twoClass {s : ℕ} {h : ℝ} {t : ℕ} {η : ℝ} {P : Measure (ℝ × (ι → ℝ))} [IsProbabilityMeasure P]
    (H : Accurate K b (fun S => mdFit s h S t) η P) :
    Accurate K b (fun S => mdFit s h S t) η (PriceOfTable.twoClass P) := fun p => by
  have m1 := measurable_margin (ι := ι) s h t p
  have e := twoClass_map (P := P) m1 m1 fun u x => margin_flip s h t u x p
  have mS : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
  have a := map_measureReal_apply (μ := sampleLaw K b (PriceOfTable.twoClass P)) m1 mS
  have c := map_measureReal_apply (μ := sampleLaw K b P) m1 mS
  rw [e, c] at a
  exact (H p).trans_eq a

end Margin

variable {m s : ℕ} (t : ℕ) {π : RPar}

lemma tame_mR (k : Fin K) (p : Pt K b) :
    Tame fun ρ (ω : Pt K b → Option (Option (Fin m)) → ℝ) => mR s π K b ρ (mN s t π ρ ω k t) (ω p) := by
  have y : Tame fun ρ (ω : Pt K b → Option (Option (Fin m)) → ℝ) => 1 + ρ ^ 2 * mN s t π ρ ω k t none :=
    (Tame.const 1).add (Tame.eps.sq.mul (tame_mN s t π k t none))
  exact ((tame_mO K b s π p).sub (((((Tame.coord p none).const_mul (π.κ / s)).mul (y.pow s))).add
    ((tame_mN s t π k t none).mul (Tame.sum _ fun i => y.pow i)))).sub
    (Tame.sum Finset.univ fun j => (tame_mH K b s π p j).mul ((tame_mN s t π k t (some j)).pow s))

theorem mirror_accurate (hK : 2 ≤ K) (hb : 1 ≤ b) (hs : s ≠ 0) (hκ : π.κ ≠ 0) (hlam : 0 ≤ π.lam) (ht : 1 ≤ t) {l h : ℝ}
    (hl : 0 < l) (hl2 : (h * t * √l) ^ s * √l = 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Accurate K b (fun S => mdFit s h S t) η (spop l (ρ ^ 3) (mpar K b s m π ρ) m) := by
  refine Filter.eventually_all.2 fun p => ?_
  have t0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  obtain ⟨W, hW⟩ : ∃ W : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → ℝ, ∀ ρ ω, W ρ ω
      = (1 + ρ ^ 6 * mO s π (ω p)) * (1 + ρ ^ 2 * (mO s π (ω p) - mR s π K b ρ (mN s t π ρ ω p.1 t) (ω p))) - 1 :=
    ⟨_, fun _ _ => rfl⟩
  have tW : Tame W := Tame.congr ((((Tame.const 1).add ((Tame.eps.pow 6).mul (tame_mO K b s π p))).mul
    ((Tame.const 1).add ((Tame.eps.pow 2).mul ((tame_mO K b s π p).sub (tame_mR (s := s) (π := π) t p.1 p))))).sub (Tame.const 1))
    fun ρ ω => hW ρ ω
  have lim := (tW.mul tW).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have z0 : ∀ ω, W 0 ω * W 0 ω = 0 := fun ω => by rw [hW]; ring
  simp only [z0, integral_zero] at lim
  have mM : MeasurableSet {x : Pt K b → ℝ × (Option (Fin m) → ℝ) | 0 < margin (fun S => mdFit s h S t) x p} :=
    measurableSet_lt measurable_const (measurable_margin s h t p)
  filter_upwards [lim.eventually (gt_mem_nhds hη), Ioo_mem_nhdsGT one_pos] with ρ h1 h2
  have hρ : ρ ≠ 0 := h2.1.ne'
  have r2 : 0 < (ρ ^ 2)⁻¹ := by have := h2.1; positivity
  have f : ∀ ω : Pt K b → Option (Option (Fin m)) → ℝ,
      margin (fun S => mdFit s h S t) (sqPt (mpar K b s m π ρ) m l (ρ ^ 3) ω) p = (ρ ^ 2)⁻¹ * (1 + W ρ ω) := fun ω => by
    obtain ⟨u0, u1⟩ := mdU_eq t hK hb hs hκ hlam hρ ω p.1 t
    rw [div_self t0] at u0
    unfold margin sqPt
    beta_reduce
    rw [trainSet_comp (sc l (ρ ^ 3)) (fun q => rpoint (mpar K b s m π ρ) m (ω q)) p.1, margin_sc hl (pow_ne_zero 3 hρ) ht hl2,
      m_res hs hκ hlam hρ (mN s t π ρ ω p.1 t) (V := fun j =>
        mdU s t (ρ ^ 3) (trainSet (fun q => rpoint (mpar K b s m π ρ) m (ω q)) p.1) t j ^ s) (by simp only [u0])
        (fun j => by simp only [u1]) (ω p), mpoint_y hs hκ hρ, hW]
    field_simp
    ring
  rw [sampleLaw_spop, map_measureReal_apply (measurable_sqPt _ m l _) mM]
  have mA := (measurable_sqPt (K := K) (b := b) (mpar K b s m π ρ) m l (ρ ^ 3)) mM
  have sub : (sqPt (mpar K b s m π ρ) m l (ρ ^ 3) ⁻¹' {x : Pt K b → ℝ × (Option (Fin m) → ℝ) |
      0 < margin (fun S => mdFit s h S t) x p})ᶜ ⊆ {ω | 1 ≤ W ρ ω * W ρ ω} := fun ω hω => by
    have h3 : ¬ 0 < margin (fun S => mdFit s h S t) (sqPt (mpar K b s m π ρ) m l (ρ ^ 3) ω) p := hω
    rw [f] at h3
    have h4 : 1 + W ρ ω ≤ 0 := by
      by_contra hc
      exact h3 (mul_pos r2 (not_le.1 hc))
    show 1 ≤ W ρ ω * W ρ ω
    nlinarith
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := gaussCoord (Pt K b) (Option (Option (Fin m)))) (f := fun ω => W ρ ω * W ρ ω)
    (ae_of_all _ fun ω => mul_self_nonneg _)
    ((tW.mul tW).integrable (by rw [abs_of_pos h2.1]; exact h2.2.le)) 1
  rw [one_mul] at mk
  have c := probReal_compl_eq_one_sub (μ := gaussCoord (Pt K b) (Option (Option (Fin m)))) mA
  have := measureReal_mono (μ := gaussCoord (Pt K b) (Option (Option (Fin m)))) sub
  linarith

end PriceOfTable
