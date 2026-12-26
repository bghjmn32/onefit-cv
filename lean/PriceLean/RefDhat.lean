import PriceLean.RidgeRef
import PriceLean.Pivot
import PriceLean.Perturb
/-! # The exact law of `D̂` on the reference table -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

lemma ref_wdev (hK : 2 ≤ K) (hb : 1 ≤ b) (π : RPar) {D : ℝ} (hD : 0 < D)
    (h : π.r0 ^ 2 + π.a ^ 2 + π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ) = D) :
    (refTable K b π).map wdev = (stdTable K b).map fun g => wdev fun p => √D * g p := by
  classical
  let u : Pt K b → Unit → Pt K b → ℝ := fun p => √D • unitVec () p
  obtain ⟨F, hF⟩ : ∃ F : Fin K → Fin K → ℝ, ∀ k l, F k l
      = (if k = l then 0 else (-2 * π.a * π.κ + π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ)) / (((K - 1) * b : ℕ) : ℝ))
        + (π.κ / (((K - 1) * b : ℕ) : ℝ)) ^ 2 * ((outFold K b k ∩ outFold K b l).card : ℝ) := ⟨_, fun _ _ => rfl⟩
  have h1 : ∀ p q, ip (tv K b π p) (tv K b π q) = D * (if p = q then 1 else 0) + F p.1 q.1 := fun p q => by
    rw [ip_tv hK hb, hF, h]
    by_cases hpq : p = q
    · subst hpq; simp only [ite_true]; ring
    · simp only [hpq, ite_false]; ring
  have h2 : ∀ p q, ip (u p) (u q) = D * (if p = q then 1 else 0)
      + (0 : Fin K → Fin K → ℝ) p.1 q.1 := fun p q => by
    simp only [u, ip_smul_left, ip_smul_right, ip_unitVec_left, unitVec, ← mul_assoc,
      Real.mul_self_sqrt hD.le]
    simp
  have E := map_lin_eq_of_ip_eq (wV (tv K b π)) (wV u) fun p q => by
    rw [ip_wV (F := F) hb h1, ip_wV (F := 0) hb h2]
  have mA : Measurable fun (γ : Pt K b → Option (Option (Pt K b)) → ℝ) (p : Pt K b) => π.θ + lin (tv K b π p) γ :=
    Measurable.of_eval fun p => measurable_const.add (measurable_lin _)
  have e1 : (refTable K b π).map wdev
      = (gaussCoord (Pt K b) (Option (Option (Pt K b)))).map (fun γ p => lin (wV (tv K b π) p) γ) := by
    unfold refTable
    rw [Measure.map_map measurable_wdev mA]
    congr 1; funext γ; exact wdev_lin hb π.θ _ γ
  have mG : Measurable fun g : Pt K b → ℝ => wdev fun p => √D * g p :=
    measurable_wdev.comp (by fun_prop)
  have law : (gaussCoord Unit (Pt K b)).map (fun γ => γ ()) = stdTable K b :=
    (measurePreserving_eval (fun _ : Unit => Measure.pi fun _ : Pt K b => gaussianReal 0 1) ()).map_eq
  rw [e1, E, ← law, Measure.map_map mG (measurable_pi_apply ())]
  congr 1; funext γ
  have := wdev_lin hb 0 u γ
  simp only [zero_add] at this
  rw [← this]
  show wdev (fun p => lin (u p) γ) = wdev fun p => √D * γ () p
  congr 1; funext p
  simp only [u, lin_smul, lin_unitVec]

theorem ref_Dhat_law (hK : 2 ≤ K) (hb : 1 ≤ b) (π : RPar) {D : ℝ} (hD : 0 < D)
    (h : π.r0 ^ 2 + π.a ^ 2 + π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ) = D) :
    (refTable K b π).map Dhat = (stdTable K b).map fun g => D * Dhat g := by
  have e1 : (Dhat : (Pt K b → ℝ) → ℝ) = ofW ∘ wdev := funext Dhat_eq_ofW
  have mG : Measurable fun g : Pt K b → ℝ => wdev fun p => √D * g p :=
    measurable_wdev.comp (by fun_prop)
  conv_lhs => rw [e1]
  rw [← Measure.map_map measurable_ofW measurable_wdev, ref_wdev hK hb π hD h,
    Measure.map_map measurable_ofW mG]
  congr 1; funext g
  show ofW (wdev fun p => √D * g p) = D * Dhat g
  rw [← Dhat_eq_ofW, Dhat_scale, Real.sq_sqrt hD.le]

lemma ref_Dhat_tail (hK : 2 ≤ K) {Q : Measure (Pt K b → ℝ)} {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (h : Q.map Dhat = (stdTable K b).map fun g => (1 - δ) * Dhat g) (s : ℝ) :
    Q.real {T | s < |Dhat T - 1|} ≤ K * chiTail b (s - δ) := by
  have mS : MeasurableSet {x : ℝ | s < |x - 1|} := measurableSet_lt measurable_const (by fun_prop)
  have mD := measurable_Dhat (K := K) (b := b)
  have e : Q.real {T | s < |Dhat T - 1|} = (stdTable K b).real {g | s < |(1 - δ) * Dhat g - 1|} := by
    have h1 := map_measureReal_apply (μ := Q) mD mS
    have h2 := map_measureReal_apply (μ := stdTable K b) (mD.const_mul (1 - δ)) mS
    rw [h, h2] at h1
    exact h1.symm
  rw [e]
  refine (measureReal_mono fun g hg => ?_).trans (std_Dhat_tail (by omega) (s - δ))
  have hg' : s < |(1 - δ) * Dhat g - 1| := hg
  show s - δ < |Dhat g - 1|
  have e2 : (1 - δ) * Dhat g - 1 = (1 - δ) * (Dhat g - 1) + -δ := by ring
  have h3 : |(1 - δ) * Dhat g - 1| ≤ (1 - δ) * |Dhat g - 1| + δ := by
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - δ), abs_neg, abs_of_nonneg hδ]
  nlinarith [abs_nonneg (Dhat g - 1)]

lemma gauss_var_near {v : ℝ} (hv : 0 < v) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ w in 𝓝 v, ∀ n : ℝ, 0 < n →
      TVLe (gaussianReal 0 (Real.toNNReal (w / n))) (gaussianReal 0 (Real.toNNReal (v / n))) η := by
  have d : gaussianReal 0 1 = (volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hp := perturb (E := ℝ) volume continuous_pdf (fun x => gaussianPDFReal_nonneg 0 1 x) (gaussianReal 0 1) d
    (T := fun ε x => (1 + ε) * x) (by fun_prop) (fun x => by simp) hη
  have c : Tendsto (fun w : ℝ => √(w / v) - 1) (𝓝 v) (𝓝 0) := by
    have : Continuous fun w : ℝ => √(w / v) - 1 := by fun_prop
    have h := this.tendsto v
    rwa [div_self hv.ne', Real.sqrt_one, sub_self] at h
  filter_upwards [c.eventually hp, lt_mem_nhds hv] with w hw hw0 n hn
  have h := hw.map (f := fun x => √(v / n) * x) (by fun_prop)
  have g : ∀ s t : ℝ, 0 < t → s ^ 2 = t → (gaussianReal 0 1).map (fun x => s * x) = gaussianReal 0 (Real.toNNReal t) := by
    intro s t ht hs
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [hs, ht.le]
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
  have e : (fun x : ℝ => √(v / n) * x) ∘ (fun x => (1 + (√(w / v) - 1)) * x) = fun x => √(v / n) * √(w / v) * x := by
    funext x; simp only [Function.comp]; ring
  rw [e, g _ (w / n) (by positivity) (by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp),
    g _ (v / n) (by positivity) (Real.sq_sqrt (by positivity))] at h
  exact h

end PriceOfTable
