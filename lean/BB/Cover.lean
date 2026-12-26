import BB.Members
/-! # Coverage of `R̂ ± w` for typical members -/
open MeasureTheory ProbabilityTheory Set Matrix Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BB

/-- The interval centred at `R̂` with half-width `w`; `R̂` is computed from the observation. -/
def rhatI {X Y O 𝒰 : Type*} (K b : ℕ) (ev : O → Y → ℝ) (w : ℝ) :
    Set ((ObsSpace K b X Y O × 𝒰) × ℝ) := {q | |q.2 - Rhat (tblOf ev q.1.1)| ≤ w}

section Gen
variable {X Y O 𝒰 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace O]
  [MeasurableSpace 𝒰] {K b : ℕ}

lemma measurableSet_rhatI [Countable X] [MeasurableSingletonClass X] {ev : O → Y → ℝ}
    (hev : Measurable (Function.uncurry ev)) (w : ℝ) :
    MeasurableSet (rhatI (X := X) (𝒰 := 𝒰) K b ev w) := by
  have h : Measurable fun q : (ObsSpace K b X Y O × 𝒰) × ℝ => |q.2 - Rhat (tblOf ev q.1.1)| :=
    (measurable_snd.sub (measurable_Rhat.comp ((measurable_tblOf hev).comp
      (measurable_fst.comp measurable_fst)))).abs
  exact measurableSet_le h measurable_const

omit [MeasurableSpace O] in
lemma bbWidth_rhatI (A : BBRule X Y O) (ev : O → Y → ℝ) (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] (w : ℝ) :
    bbWidth A P ν (rhatI K b ev w) = ENNReal.ofReal (2 * w) := by
  have h : ∀ q : (Pt K b → X × Y) × 𝒰,
      volume {r : ℝ | ((obs A q.1, q.2), r) ∈ rhatI K b ev w} = ENNReal.ofReal (2 * w) := fun q => by
    have e : {r : ℝ | ((obs A q.1, q.2), r) ∈ rhatI K b ev w}
        = Icc (Rhat (tblOf ev (obs A q.1)) - w) (Rhat (tblOf ev (obs A q.1)) + w) := by
      ext r
      simp only [rhatI, mem_ofPred_eq, mem_Icc, abs_le]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [e, Real.volume_Icc]; congr 1; ring
  unfold bbWidth
  simp only [h, lintegral_const, measure_univ, mul_one]
end Gen

section Pad
variable {N K b : ℕ} [NeZero N] {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableSub₂ G] {enc : ℝ → G} {dec : G → ℝ} {𝒰 : Type*} [MeasurableSpace 𝒰]

lemma cover_rhatI (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r) (θ : ℝ)
    (Λ : Finset (Fin N) → Fin N → ℝ) (Y : Book N G) (ν : Measure 𝒰) [IsProbabilityMeasure ν] (w : ℝ) :
    bbCover (padRule enc θ Λ Y) (evLoss dec) (padPop Y) ν (rhatI K b (evLoss dec) w)
      = (idxLaw K b N) {i | |tgt θ Λ i - Rhat (tab θ Λ i)| ≤ w} := by
  classical
  rw [bbCover_pad hdec hed θ Λ Y ν (measurableSet_rhatI (measurable_evLoss hdec) w)]
  let S : Set (Pt K b → Fin N) := {i | |tgt θ Λ i - Rhat (tab θ Λ i)| ≤ w}
  let one : (Pt K b → Fin N) → ℝ≥0∞ := fun _ => 1
  have h : ∀ i : Pt K b → Fin N, ν {u | ((obs (padRule enc θ Λ Y) (dat i Y), u), tgt θ Λ i)
      ∈ rhatI K b (evLoss dec) w} = S.indicator one i := fun i => by
    have e : {u : 𝒰 | ((obs (padRule enc θ Λ Y) (dat i Y), u), tgt θ Λ i) ∈ rhatI K b (evLoss dec) w}
        = {_u | |tgt θ Λ i - Rhat (tab θ Λ i)| ≤ w} := by
      ext u
      simp only [rhatI, mem_ofPred_eq, tblOf_obs, lossTable_pad hed]
    rw [e]
    by_cases hi : |tgt θ Λ i - Rhat (tab θ Λ i)| ≤ w
    · rw [Set.indicator_of_mem (show i ∈ S from hi)]; simp [hi, one]
    · rw [Set.indicator_of_notMem (show i ∉ S from hi)]; simp [hi]
  simp only [h]
  exact lintegral_indicator_one .of_discrete
end Pad

section Conc
variable {N K b : ℕ}

lemma tgt_sub_Rhat [NeZero N] {π : HPar} (hK : 2 ≤ K) (hb : 1 ≤ b) (θ : ℝ) {i : Pt K b → Fin N}
    (hi : Function.Injective i) (γ : Crd N → ℝ) :
    tgt θ (lam K θ π γ) i - Rhat (tab θ (lam K θ π γ) i) = idV π i ⬝ᵥ γ + dltV π i ⬝ᵥ γ := by
  have hK1 : 1 ≤ K := by omega
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hcard : ((Finset.univ : Finset (Pt K b)).card : ℝ) = K * b := by simp
  rw [tgt_lam hK1, tab_lam hi, tgtV_eq hK1 hb i]
  unfold Rhat
  simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
  field_simp
  ring

/-- Indicator that the ideal error is at most `s` (0 in case of a collision). -/
noncomputable def psiI (π : HPar) (s : ℝ) (i : Pt K b → Fin N) (γ : Crd N → ℝ) : ℝ :=
  open Classical in if Function.Injective i ∧ |idV π i ⬝ᵥ γ| ≤ s then 1 else 0

/-- Indicator that the small term exceeds `u` (0 in case of a collision). -/
noncomputable def phiI (π : HPar) (u : ℝ) (i : Pt K b → Fin N) (γ : Crd N → ℝ) : ℝ :=
  open Classical in if Function.Injective i ∧ u < |dltV π i ⬝ᵥ γ| then 1 else 0

lemma measurable_psiI (π : HPar) (s : ℝ) (i : Pt K b → Fin N) : Measurable (psiI π s i) := by
  classical
  unfold psiI
  by_cases hi : Function.Injective i
  · simp only [hi, true_and]
    exact Measurable.ite (measurableSet_le (measurable_dot _).abs measurable_const) measurable_const
      measurable_const
  · simp only [hi, false_and, ite_false]; exact measurable_const

lemma measurable_phiI (π : HPar) (u : ℝ) (i : Pt K b → Fin N) : Measurable (phiI π u i) := by
  classical
  unfold phiI
  by_cases hi : Function.Injective i
  · simp only [hi, true_and]
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_dot _).abs) measurable_const
      measurable_const
  · simp only [hi, false_and, ite_false]; exact measurable_const

lemma psiI_mem (π : HPar) (s : ℝ) (i : Pt K b → Fin N) (γ : Crd N → ℝ) :
    0 ≤ psiI π s i γ ∧ psiI π s i γ ≤ 1 := by unfold psiI; split_ifs <;> norm_num
lemma phiI_mem (π : HPar) (s : ℝ) (i : Pt K b → Fin N) (γ : Crd N → ℝ) :
    0 ≤ phiI π s i γ ∧ phiI π s i γ ≤ 1 := by unfold phiI; split_ifs <;> norm_num

/-- Variance of the ideal error, `(1+a₁²μ)/n`. -/
noncomputable def idv (π : HPar) (K b : ℕ) : ℝ≥0 := Real.toNNReal ((1 + π.a1 ^ 2 * mu K b) / ((K : ℝ) * b))

/-- Probability that the ideal error is at most `s`. -/
noncomputable def qq (π : HPar) (K b : ℕ) (s : ℝ) : ℝ := (gaussianReal 0 (idv π K b)).real (Icc (-s) s)

lemma qq_mem (π : HPar) (K b : ℕ) (s : ℝ) : 0 ≤ qq π K b s ∧ qq π K b s ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

variable [NeZero N]

omit [NeZero N] in
lemma psi_cross {π : HPar} (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1) (hK : 2 ≤ K) (hb : 1 ≤ b) (s : ℝ)
    {i j : Pt K b → Fin N} (hi : Function.Injective i) (hj : Function.Injective j)
    (hd : ∀ p q, i p ≠ j q) :
    ∫ γ, (psiI π s i γ - qq π K b s) * (psiI π s j γ - qq π K b s) ∂stdG (Crd N) = 0 := by
  classical
  have h0 : idV π i ⬝ᵥ idV π j = 0 := by
    unfold idV
    rw [smul_dotProduct, dotProduct_smul, sum_dotProduct]
    simp only [dotProduct_sum, jV_cross π hd]; simp
  let f : ℝ → ℝ := fun x => (if |x| ≤ s then 1 else 0) - qq π K b s
  have mf : Measurable f :=
    (Measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_const
      measurable_const).sub_const _
  have e : ∀ γ, (psiI π s i γ - qq π K b s) * (psiI π s j γ - qq π K b s)
      = (fun q : (Unit → ℝ) × ℝ => f (q.1 ()) * f q.2) ((fun _ => idV π i ⬝ᵥ γ), idV π j ⬝ᵥ γ) := fun γ => by
    simp only [psiI, hi, hj, true_and, f]
  have m1 : Measurable fun γ : Crd N → ℝ => ((fun _ : Unit => idV π i ⬝ᵥ γ), idV π j ⬝ᵥ γ) :=
    (Measurable.of_eval fun _ => measurable_dot _).prodMk (measurable_dot _)
  have mF : Measurable fun q : (Unit → ℝ) × ℝ => f (q.1 ()) * f q.2 :=
    (mf.comp ((measurable_pi_apply ()).comp measurable_fst)).mul (mf.comp measurable_snd)
  have hz : ∫ x, f x ∂gaussianReal 0 (Real.toNNReal (idV π j ⬝ᵥ idV π j)) = 0 := by
    rw [idV_idV hj hK hb, hu]
    change ∫ x, f x ∂gaussianReal 0 (idv π K b) = 0
    have hS : {x : ℝ | |x| ≤ s} = Icc (-s) s := by ext x; simp only [mem_ofPred_eq, mem_Icc, abs_le]
    have hind : (fun x : ℝ => if |x| ≤ s then (1 : ℝ) else 0) = (Icc (-s) s).indicator fun _ => (1 : ℝ) := by
      rw [← hS]; funext x
      by_cases hx : |x| ≤ s
      · rw [Set.indicator_of_mem (show x ∈ {x : ℝ | |x| ≤ s} from hx), ite_eq_left hx]
      · rw [Set.indicator_of_notMem (show x ∉ {x : ℝ | |x| ≤ s} from hx), ite_eq_right hx]
    have hint : Integrable (fun x : ℝ => if |x| ≤ s then (1 : ℝ) else 0) (gaussianReal 0 (idv π K b)) := by
      rw [hind]; exact (integrable_const _).indicator measurableSet_Icc
    have h1 : ∫ x, (if |x| ≤ s then (1 : ℝ) else 0) ∂gaussianReal 0 (idv π K b) = qq π K b s := by
      rw [hind, integral_indicator_const _ measurableSet_Icc]; simp [qq]
    show ∫ x, ((if |x| ≤ s then (1 : ℝ) else 0) - qq π K b s) ∂_ = 0
    rw [integral_sub hint (integrable_const _), h1]; simp
  simp only [e]
  rw [← integral_map (φ := fun γ : Crd N → ℝ => ((fun _ : Unit => idV π i ⬝ᵥ γ), idV π j ⬝ᵥ γ))
    m1.aemeasurable mF.aestronglyMeasurable,
    map_dot_prod (fun _ : Unit => idV π i) (idV π j) (fun _ => h0)]
  rw [integral_prod_mul (f := fun t : Unit → ℝ => f (t ())) (g := f), hz, mul_zero]

lemma psi_var {π : HPar} (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1) (hK : 2 ≤ K) (hb : 1 ≤ b) (s : ℝ) :
    ∫ γ, (∑ i, wI K b N i * psiI π s i γ - qq π K b s) ^ 2 ∂stdG (Crd N)
      ≤ 2 * dltN K b N + ((K : ℝ) * b) ^ 2 / N := by
  have hw := wI_nonneg (K := K) (b := b) (N := N)
  have hs := wI_sum (K := K) (b := b) (N := N)
  refine le_trans ?_ (bad_sum (K := K) (b := b) (N := N))
  set w := wI K b N with hwd
  set q := qq π K b s with hq
  have hb1 : ∀ (i j : Pt K b → Fin N) (γ : Crd N → ℝ), |(psiI π s i γ - q) * (psiI π s j γ - q)| ≤ 1 := fun i j γ => by
    have h1 := psiI_mem π s i γ
    have h2 := psiI_mem π s j γ
    have h3 := qq_mem π K b s
    have a1 : |psiI π s i γ - q| ≤ 1 := abs_le.2 ⟨by linarith [h1.1, h3.2], by linarith [h1.2, h3.1]⟩
    have a2 : |psiI π s j γ - q| ≤ 1 := abs_le.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
    rw [abs_mul]
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul a1 a2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hint0 : ∀ i j : Pt K b → Fin N, Integrable (fun γ => (psiI π s i γ - q) * (psiI π s j γ - q))
      (stdG (Crd N)) := fun i j => by
    have hm : Measurable fun γ => (psiI π s i γ - q) * (psiI π s j γ - q) :=
      ((measurable_psiI π s i).sub_const _).mul ((measurable_psiI π s j).sub_const _)
    exact Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun γ => by rw [Real.norm_eq_abs]; exact hb1 i j γ)
  have hint : ∀ i j : Pt K b → Fin N, Integrable (fun γ => w i * w j * ((psiI π s i γ - q) * (psiI π s j γ - q)))
      (stdG (Crd N)) := fun i j => (hint0 i j).const_mul _
  have e : ∀ γ, (∑ i, w i * psiI π s i γ - q) ^ 2
      = ∑ i, ∑ j, w i * w j * ((psiI π s i γ - q) * (psiI π s j γ - q)) := fun γ => by
    have h1 : ∑ i, w i * psiI π s i γ - q = ∑ i, w i * (psiI π s i γ - q) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hs, one_mul]
    rw [h1, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw i) (hw j))
  by_cases hg : Function.Injective i ∧ Function.Injective j ∧ ∀ r s, i r ≠ j s
  · rw [psi_cross hu hK hb s hg.1 hg.2.1 hg.2.2]; exact badI_nonneg i j
  · refine le_trans ?_ (one_le_badI hg)
    calc _ ≤ ∫ _γ, (1 : ℝ) ∂stdG (Crd N) := by
          exact integral_mono (hint0 i j) (integrable_const _)
            fun γ => (le_abs_self _).trans (hb1 i j γ)
      _ = 1 := by simp

lemma phi_mean {π : HPar} (hK : 2 ≤ K) (hb : 1 ≤ b) {u : ℝ} (hu0 : 0 < u) :
    ∫ γ, ∑ i, wI K b N i * phiI π u i γ ∂stdG (Crd N) ≤ totA π / N / u ^ 2 := by
  classical
  have hw := wI_nonneg (K := K) (b := b) (N := N)
  have hs := wI_sum (K := K) (b := b) (N := N)
  have hint : ∀ i : Pt K b → Fin N, Integrable (phiI π u i) (stdG (Crd N)) := fun i =>
    Integrable.of_bound (measurable_phiI π u i).aestronglyMeasurable 1
      (ae_of_all _ fun γ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (phiI_mem π u i γ).1]; exact (phiI_mem π u i γ).2)
  have hT : 0 ≤ totA π / N / u ^ 2 := by have := totA_nonneg π; positivity
  have each : ∀ i : Pt K b → Fin N, ∫ γ, phiI π u i γ ∂stdG (Crd N) ≤ totA π / N / u ^ 2 := by
    intro i
    by_cases hi : Function.Injective i
    · have h1 : ∀ γ, phiI π u i γ ≤ (dltV π i ⬝ᵥ γ) ^ 2 / u ^ 2 := fun γ => by
        unfold phiI
        by_cases h : u < |dltV π i ⬝ᵥ γ|
        · rw [ite_eq_left ⟨hi, h⟩, le_div_iff₀ (by positivity), one_mul, ← sq_abs (dltV π i ⬝ᵥ γ)]
          exact pow_le_pow_left₀ hu0.le h.le 2
        · rw [ite_eq_right fun hc => h hc.2]; positivity
      calc _ ≤ ∫ γ, (dltV π i ⬝ᵥ γ) ^ 2 / u ^ 2 ∂stdG (Crd N) :=
            integral_mono (hint i) ((memLp_dot _).integrable_sq.div_const _) h1
        _ = (dltV π i ⬝ᵥ dltV π i) / u ^ 2 := by rw [integral_div, integral_dot_sq]
        _ ≤ _ := by
            have := dltV_sq (π := π) hi hK hb
            unfold totA; gcongr
    · have h1 : ∀ γ, phiI π u i γ = 0 := fun γ => by
        unfold phiI; rw [ite_eq_right fun hc => hi hc.1]
      simp only [h1, integral_zero]; exact hT
  rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
  calc _ ≤ ∑ i, wI K b N i * (totA π / N / u ^ 2) := Finset.sum_le_sum fun i _ => by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (each i) (hw i)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

lemma cover_ge {π : HPar} (hK : 2 ≤ K) (hb : 1 ≤ b) (θ : ℝ) {s u : ℝ} (γ : Crd N → ℝ) :
    ∑ i, wI K b N i * psiI π s i γ - ∑ i, wI K b N i * phiI π u i γ
      ≤ (idxLaw K b N).real {i | |tgt θ (lam K θ π γ) i - Rhat (tab θ (lam K θ π γ) i)| ≤ s + u} := by
  classical
  rw [← wI_ind, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (wI_nonneg i)
  have h1 := psiI_mem π s i γ
  have h2 := phiI_mem π u i γ
  by_cases h : |tgt θ (lam K θ π γ) i - Rhat (tab θ (lam K θ π γ) i)| ≤ s + u
  · rw [ite_eq_left (show i ∈ {i | |tgt θ (lam K θ π γ) i - Rhat (tab θ (lam K θ π γ) i)| ≤ s + u} from h)]
    linarith [h1.2, h2.1]
  · rw [ite_eq_right (show i ∉ {i | |tgt θ (lam K θ π γ) i - Rhat (tab θ (lam K θ π γ) i)| ≤ s + u} from h)]
    by_cases hi : Function.Injective i
    · rw [tgt_sub_Rhat hK hb θ hi] at h
      by_cases h3 : |idV π i ⬝ᵥ γ| ≤ s
      · have h4 : u < |dltV π i ⬝ᵥ γ| := by
          by_contra hc
          exact h ((abs_add_le _ _).trans (add_le_add h3 (not_lt.1 hc)))
        have h5 : phiI π u i γ = 1 := by unfold phiI; rw [ite_eq_left ⟨hi, h4⟩]
        rw [h5]; linarith [h1.2]
      · have h5 : psiI π s i γ = 0 := by unfold psiI; rw [ite_eq_right fun hc => h3 hc.2]
        rw [h5]; linarith [h2.1]
    · have h5 : psiI π s i γ = 0 := by unfold psiI; rw [ite_eq_right fun hc => hi hc.1]
      rw [h5]; linarith [h2.1]

theorem cover_prob {π : HPar} (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1) (hK : 2 ≤ K) (hb : 1 ≤ b) (θ : ℝ)
    {s u p₀ : ℝ} (hu0 : 0 < u) (hp : p₀ < qq π K b s) :
    (stdG (Crd N)) {γ | (idxLaw K b N).real
        {i | |tgt θ (lam K θ π γ) i - Rhat (tab θ (lam K θ π γ) i)| ≤ s + u} < p₀}
      ≤ ENNReal.ofReal ((2 * dltN K b N + ((K : ℝ) * b) ^ 2 / N) / ((qq π K b s - p₀) / 2) ^ 2
          + totA π / N / u ^ 2 / ((qq π K b s - p₀) / 2)) := by
  have hw := wI_nonneg (K := K) (b := b) (N := N)
  have hs := wI_sum (K := K) (b := b) (N := N)
  set t := (qq π K b s - p₀) / 2 with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  let Y : (Crd N → ℝ) → ℝ := fun γ => (∑ i, wI K b N i * psiI π s i γ - qq π K b s) ^ 2
  let Z : (Crd N → ℝ) → ℝ := fun γ => ∑ i, wI K b N i * phiI π u i γ
  have mY : Measurable Y := ((Finset.measurable_fun_sum _ fun i _ =>
    (measurable_psiI π s i).const_mul _).sub_const _).pow_const 2
  have mZ : Measurable Z := Finset.measurable_fun_sum _ fun i _ => (measurable_phiI π u i).const_mul _
  have bS : ∀ {f : (Pt K b → Fin N) → ℝ}, (∀ i, 0 ≤ f i ∧ f i ≤ 1) →
      0 ≤ ∑ i, wI K b N i * f i ∧ ∑ i, wI K b N i * f i ≤ 1 := fun {f} hf => by
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hf i).1, ?_⟩
    rw [← hs]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (hf i).2
  have iY : Integrable Y (stdG (Crd N)) := by
    refine Integrable.of_bound mY.aestronglyMeasurable 1 (ae_of_all _ fun γ => ?_)
    have h1 := bS fun i => psiI_mem π s i γ
    have h2 := qq_mem π K b s
    have h3 : |∑ i, wI K b N i * psiI π s i γ - qq π K b s| ≤ 1 :=
      abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    show ‖(∑ i, wI K b N i * psiI π s i γ - qq π K b s) ^ 2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h3
  have iZ : Integrable Z (stdG (Crd N)) := by
    refine Integrable.of_bound mZ.aestronglyMeasurable 1 (ae_of_all _ fun γ => ?_)
    have h1 := bS fun i => phiI_mem π u i γ
    show ‖∑ i, wI K b N i * phiI π u i γ‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg h1.1]; exact h1.2
  have ht2 : 0 < t ^ 2 := by positivity
  have pY : (stdG (Crd N)).real {γ | t ^ 2 ≤ Y γ} ≤ (2 * dltN K b N + ((K : ℝ) * b) ^ 2 / N) / t ^ 2 := by
    rw [le_div_iff₀ ht2, mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun γ => sq_nonneg _) iY _).trans
      (psi_var hu hK hb s)
  have pZ : (stdG (Crd N)).real {γ | t ≤ Z γ} ≤ totA π / N / u ^ 2 / t := by
    rw [le_div_iff₀ ht0, mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun γ => (bS fun i => phiI_mem π u i γ).1) iZ _).trans (phi_mean hK hb hu0)
  have sub : {γ | (idxLaw K b N).real
        {i | |tgt θ (lam K θ π γ) i - Rhat (tab θ (lam K θ π γ) i)| ≤ s + u} < p₀}
      ⊆ {γ | t ^ 2 ≤ Y γ} ∪ {γ | t ≤ Z γ} := by
    intro γ hγ
    simp only [mem_ofPred_eq] at hγ
    simp only [mem_union, mem_ofPred_eq]
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have h3 := cover_ge (N := N) (π := π) hK hb θ (s := s) (u := u) γ
    have h4 := (abs_lt.1 (abs_lt_of_sq_lt_sq h1 ht0.le)).1
    have h5 : ∑ i, wI K b N i * phiI π u i γ < t := h2
    have h6 : 2 * t = qq π K b s - p₀ := by rw [ht]; ring
    linarith
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add (by have : 0 ≤ dltN K b N := by unfold dltN; positivity
                             positivity) (by have := totA_nonneg π; positivity),
    ← ofReal_measureReal, ← ofReal_measureReal]
  exact add_le_add (ENNReal.ofReal_le_ofReal pY) (ENNReal.ofReal_le_ofReal pZ)

end Conc

theorem cover_eventually {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (θ : ℝ) {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableSub₂ G] (m : Measure G) [IsProbabilityMeasure m] {enc : ℝ → G}
    {dec : G → ℝ} (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r) {π : HPar}
    (hu : π.a0 ^ 2 + π.a1 ^ 2 = 1) {α w ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hw : √((1 + π.a1 ^ 2 * mu K b) / ((K : ℝ) * b)) * zq (α / 2) < w)
    {𝒰 : Type*} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [NeZero N], (prior N m) {ω | ENNReal.ofReal (1 - α)
      ≤ bbCover (memR K enc θ π ω) (evLoss dec) (memP ω) ν (rhatI K b (evLoss dec) w)}ᶜ
      ≤ ENNReal.ofReal ε := by
  have hμ := mu_pos hK hb
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hv0 : 0 < (1 + π.a1 ^ 2 * mu K b) / ((K : ℝ) * b) := by positivity
  set σ := √((1 + π.a1 ^ 2 * mu K b) / ((K : ℝ) * b)) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hv0
  have hv : idv π K b ≠ 0 := by unfold idv; simpa using hv0
  have hσv : √(idv π K b : ℝ) = σ := by unfold idv; rw [Real.coe_toNNReal _ hv0.le]
  have c1 : ∀ᶠ q in 𝓝[<] (α / 2), σ * zq q < w := by
    have h1 : ContinuousAt (fun q => σ * zq q) (α / 2) :=
      continuousAt_const.mul (zq_continuousAt (by linarith) (by linarith))
    exact nhdsWithin_le_nhds (h1.eventually (gt_mem_nhds hw))
  have c2 : ∀ᶠ q in 𝓝[<] (α / 2), q ∈ Ioo 0 (α / 2) := Ioo_mem_nhdsLT (by linarith)
  obtain ⟨q, hq1, hq2⟩ := (c1.and c2).exists
  have hqq : qq π K b (σ * zq q) = 1 - 2 * q := by
    have h := gauss_central_mass hv hq2.1 (by linarith [hq2.2])
    rw [hσv] at h
    unfold qq
    rw [measureReal_def, h, ENNReal.toReal_ofReal (by linarith [hq2.2])]
  have hp : 1 - α < qq π K b (σ * zq q) := by rw [hqq]; linarith [hq2.2]
  set s := σ * zq q with hs
  set u := w - s with hud
  have hu0 : 0 < u := by rw [hud]; linarith
  have hsu : s + u = w := by rw [hud]; ring
  set t := (qq π K b s - (1 - α)) / 2 with ht
  have lim : Tendsto (fun N : ℕ => (2 * dltN K b N + ((K : ℝ) * b) ^ 2 / N) / t ^ 2
      + totA π / N / u ^ 2 / t) atTop (𝓝 0) := by
    have t1 : Tendsto (fun N : ℕ => totA π / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have t4 : Tendsto (fun N : ℕ => dltN K b N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have t5 : Tendsto (fun N : ℕ => ((K : ℝ) * b) ^ 2 / N) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have := ((((t4.const_mul 2).add t5).div_const (t ^ 2)).add ((t1.div_const (u ^ 2)).div_const t))
    simpa using this
  obtain ⟨N₀, h⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds hε))
  refine ⟨N₀, fun N hN _ => ?_⟩
  have key := cover_prob (N := N) hu hK hb θ hu0 hp
  rw [hsu] at key
  let B : Set (Crd N → ℝ) := {γ | (idxLaw K b N).real
      {i | |tgt θ (lam K θ π γ) i - Rhat (tab θ (lam K θ π γ) i)| ≤ w} < 1 - α}
  have sub : {ω : Hid N G | ENNReal.ofReal (1 - α)
      ≤ bbCover (memR K enc θ π ω) (evLoss dec) (memP ω) ν (rhatI K b (evLoss dec) w)}ᶜ
      ⊆ (Prod.fst : Hid N G → _) ⁻¹' B := by
    intro ω hω
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω
    have e := cover_rhatI (K := K) (b := b) hdec hed θ (lam K θ π ω.1) ω.2 ν w
    unfold memR memP at hω
    rw [e, ← ofReal_measureReal] at hω
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg measureReal_nonneg).1 hω
  refine (measure_mono sub).trans ?_
  have h1 : (prior N m) ((Prod.fst : Hid N G → _) ⁻¹' B) ≤ (stdG (Crd N)) B := by
    have h2 : (prior N m).map Prod.fst = stdG (Crd N) := by
      unfold prior; rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [← h2]
    exact Measure.le_map_apply measurable_fst.aemeasurable _
  exact h1.trans (key.trans (ENNReal.ofReal_le_ofReal (h N hN).le))

end PriceOfTable.BB
