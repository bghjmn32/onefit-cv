import Ladder.CalmLaw
import PolyPrice.PathLower
/-! # The calm population

Same training procedure as in the lower bound. A calm observation has no features and no groups; its first label noise carries the
non-label part `Yf` of a table of label noise. A model trained on such data learns nothing but the mean label, so the models of two folds
differ only through the means of their labels, while the loss table keeps the law `tabS` that cannot be told from the hard one.

* `mdl_calm`: the fold models satisfy the moment conditions of the abstract layer with constants free of the sample size;
* `stat_calm`: the true variance and the within-fold variance are both `1 + τ²` up to `C/H`;
* `loss_calm`: the loss table is the squashed `tabS`;
* `push_hyp`: the class conditions survive when every observation is mapped to one with a smaller reading. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

namespace Ladder.Calm
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train

/-! ## Unit weights -/
section
variable {m r d K b : ℕ}

/-- Every slot reads coordinate `j₀`. -/
noncomputable def W₀ (m r : ℕ) (j₀ : Fin d) : Fs m r d := fun _ j => if j = j₀ then 1 else 0
/-- One slot `i₀` reads coordinate `j₀` of the independent copy. -/
noncomputable def V₀ (i₀ : Sl m r) (j₀ : Fin d) : Fs m r d :=
  fun i j => if i = i₀ then (if j = j₀ then rr r * √(((r : ℝ) + 1) * m) else 0) else 0

lemma dot_W₀ (j₀ : Fin d) (i : Sl m r) (u : Fin d → ℝ) : dot (W₀ m r j₀ i) u = u j₀ := by
  unfold NetPrice.dot W₀; simp

lemma dot_V₀ (i₀ : Sl m r) (j₀ : Fin d) (i : Sl m r) (u : Fin d → ℝ) :
    dot (V₀ i₀ j₀ i) u = if i = i₀ then rr r * √(((r : ℝ) + 1) * m) * u j₀ else 0 := by
  unfold NetPrice.dot V₀
  by_cases h : i = i₀ <;> simp [h]

lemma pl_W₀ (j₀ : Fin d) (h : Fin m) : pl (W₀ m r j₀) h = 1 := by
  unfold pl
  simp only [dot_W₀]
  simp [W₀]

lemma dot_VV (i₀ : Sl m r) (j₀ : Fin d) (i : Sl m r) :
    dot (V₀ i₀ j₀ i) (V₀ i₀ j₀ i) = if i = i₀ then (r : ℝ) * m else 0 := by
  rw [dot_V₀]
  by_cases h : i = i₀
  · have e : V₀ i₀ j₀ i j₀ = rr r * √(((r : ℝ) + 1) * m) := by unfold V₀; simp [h]
    rw [ite_eq_left h, ite_eq_left h, e]
    have h1 := rr_sq r
    have h2 : √(((r : ℝ) + 1) * m) ^ 2 = ((r : ℝ) + 1) * m := Real.sq_sqrt (by positivity)
    have h3 : (r : ℝ) + 1 ≠ 0 := by positivity
    calc rr r * √(((r : ℝ) + 1) * m) * (rr r * √(((r : ℝ) + 1) * m)) = rr r ^ 2 * √(((r : ℝ) + 1) * m) ^ 2 := by ring
      _ = (r : ℝ) * m := by rw [h1, h2]; field_simp
  · rw [ite_eq_right h, ite_eq_right h]

/-- The score with unit weights: chaos of single coordinates, one leaf noise, one label noise. -/
lemma Yf_unit (hm : 1 ≤ m) (tau : ℝ) (i₀ : Sl m r) (j₀ : Fin d) (z : Zp m r d) : Yf tau (W₀ m r j₀) (V₀ i₀ j₀) z
    = (√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, z.2.1 h * ∏ s, z.1.1 (h, s) j₀ + rr r * z.1.2.2 i₀ j₀ + tau * z.2.2.1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : √(((r : ℝ) + 1) * m) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have e : ∑ h : Fin m, ∑ s : Fin r, dot (V₀ i₀ j₀ (h, s)) (z.1.2.2 (h, s)) = rr r * √(((r : ℝ) + 1) * m) * z.1.2.2 i₀ j₀ := by
    rw [← Fintype.sum_prod_type (f := fun i : Sl m r => dot (V₀ i₀ j₀ i) (z.1.2.2 i))]
    simp only [dot_V₀]
    rw [Finset.sum_ite_eq' univ i₀, ite_eq_left (Finset.mem_univ _)]
  unfold Yf
  rw [Finset.sum_add_distrib, e]
  simp only [dot_W₀]
  rw [mul_add]
  congr 2
  field_simp

/-! ## The calm point -/

/-- **The calm point**: features and groups erased; the first label noise carries the score with unit weights; the label is kept. -/
noncomputable def calmPt (tau : ℝ) (i₀ : Sl m r) (j₀ : Fin d) (z : Zp m r d) : Zp m r d :=
  ((0, (0, 0)), (0, (tau⁻¹ * Yf tau (W₀ m r j₀) (V₀ i₀ j₀) z, z.2.2.2)))

lemma measurable_Yf₀ (tau : ℝ) (W V : Fs m r d) : Measurable (Yf tau W V) := by
  have e : Yf tau W V = Yc tau W V ∘ prj := rfl
  rw [e]; exact (measurable_Yc tau W V).comp measurable_prj

lemma measurable_calmPt (tau : ℝ) (i₀ : Sl m r) (j₀ : Fin d) : Measurable (calmPt tau i₀ j₀) :=
  measurable_const.prodMk (measurable_const.prodMk (((measurable_Yf₀ tau _ _).const_mul _).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_snd))))

/-- **Whatever has been learned, the score at a calm point is the same.** -/
lemma Yf_calm {tau : ℝ} (ht : tau ≠ 0) (i₀ : Sl m r) (j₀ : Fin d) (W V : Fs m r d) (z : Zp m r d) :
    Yf tau W V (calmPt tau i₀ j₀ z) = Yf tau (W₀ m r j₀) (V₀ i₀ j₀) z := by
  have h : Yf tau W V (calmPt tau i₀ j₀ z) = tau * (tau⁻¹ * Yf tau (W₀ m r j₀) (V₀ i₀ j₀) z) := by
    conv_lhs => unfold Yf
    simp [calmPt, NetPrice.dot]
  rw [h, mul_inv_cancel_left₀ ht]

/-- **The calm population.** -/
noncomputable def popS (tau kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) : Measure (Zp m r d) := (popP false kap m r d).map (calmPt tau i₀ j₀)

instance (tau kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) : IsProbabilityMeasure (popS tau kap i₀ j₀) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_calmPt tau i₀ j₀).aemeasurable).2 inferInstance

lemma mp_calm (tau kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) :
    MeasurePreserving (calmPt tau i₀ j₀) (popP false kap m r d) (popS tau kap i₀ j₀) := ⟨measurable_calmPt tau i₀ j₀, rfl⟩

lemma mp_calmS (tau kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) :
    MeasurePreserving (fun (x : Pt K b → Zp m r d) p => calmPt tau i₀ j₀ (x p)) (sampleLaw K b (popP false kap m r d))
      (sampleLaw K b (popS tau kap i₀ j₀)) := mp_lift (mp_calm tau kap i₀ j₀)

/-- Moments under an image law. -/
lemma mo_push {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {g : α → β}
    (hg : MeasurePreserving g μ ν) {f : β → ℝ} (hf : Measurable f) (h : Mo μ fun a => f (g a)) : Mo ν f := fun p => by
  rw [← hg.map_eq, memLp_map_measure_iff hf.aestronglyMeasurable hg.measurable.aemeasurable]
  exact h p

/-- Constant for the fourth moments; free of the sample size. -/
noncomputable def C4S (m r : ℕ) (lam : ℝ) : ℝ :=
  3 * m4 * ((m : ℝ) * r * ((r : ℝ) * m) ^ 2 + m * m4 ^ r * m + 1) + m4 * lam ^ 4

lemma C4S_nonneg (m r : ℕ) (lam : ℝ) : 0 ≤ C4S m r lam := by
  have := one_le_m4
  unfold C4S; positivity

lemma two_calm (hm : 1 ≤ m) (kap tau : ℝ) (i₀ : Sl m r) (j₀ : Fin d) :
    ∫ z, Yf tau (W₀ m r j₀) (V₀ i₀ j₀) z ^ 2 ∂popP false kap m r d = 1 + tau ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [int_Yf_two, an_sq]
  simp only [pl_W₀, dot_VV]
  rw [Finset.sum_ite_eq' univ i₀, ite_eq_left (Finset.mem_univ _)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp
  ring

lemma four_calm (hm : 1 ≤ m) (kap : ℝ) {tau : ℝ} (ht : tau ^ 2 ≤ 1) (lam : ℝ) (i₀ : Sl m r) (j₀ : Fin d) :
    ∫ z, Yf tau (W₀ m r j₀) (V₀ i₀ j₀) z ^ 4 ∂popP false kap m r d ≤ C4S m r lam := by
  have hm4 := one_le_m4
  refine (int_Yf_four_le hm ht _ _).trans ?_
  simp only [pl_W₀, dot_VV]
  have e : ∑ i : Sl m r, (if i = i₀ then (r : ℝ) * m else 0) ^ 2 = ((r : ℝ) * m) ^ 2 := by
    rw [Finset.sum_eq_single i₀ (fun i _ h => by rw [ite_eq_right h]; ring) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  rw [e]
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  unfold C4S
  have : 0 ≤ m4 * lam ^ 4 := by positivity
  linarith

/-- **The fold models on calm data** satisfy the moment conditions of the abstract layer, with constants free of the sample size. -/
theorem mdl_calm (hK : 2 ≤ K) (hb : 1 ≤ b) (hm : 1 ≤ m) {tau : ℝ} (ht0 : tau ≠ 0) (ht : tau ^ 2 ≤ 1) {kap : ℝ} (hk : kap ^ 2 ≤ 1)
    (lam : ℝ) (i₀ : Sl m r) (j₀ : Fin d) :
    Mdl (popS tau kap i₀ j₀) (Yx (K := K) (b := b) tau) (tx lam) (C4S m r lam) (2 * lam ^ 2) (1 + tau ^ 2) := by
  have hm4 := one_le_m4
  have mpS := mp_calmS (K := K) (b := b) tau kap i₀ j₀
  have mpZ := mp_calm tau kap i₀ j₀
  have mpJ := mpS.prod mpZ
  have mY := measurable_Yx (K := K) (b := b) (m := m) (r := r) (d := d) tau
  have mt := measurable_tx (K := K) (b := b) (m := m) (r := r) (d := d) lam
  have o0 : Mo (popP false kap m r d) (Yf tau (W₀ m r j₀) (V₀ i₀ j₀)) := mo_Yf_z tau _ _
  have hY : ∀ (k : Fin K) (x : Pt K b → Zp m r d) (z : Zp m r d), Yx tau k x (calmPt tau i₀ j₀ z) = Yf tau (W₀ m r j₀) (V₀ i₀ j₀) z :=
    fun k x z => Yf_calm ht0 i₀ j₀ _ _ z
  have mYx : ∀ (k : Fin K) (x : Pt K b → Zp m r d), Measurable (Yx tau k x) := fun k x => measurable_Yf₀ tau _ _
  have pw : ∀ (k : Fin K) (n : ℕ), ∫ q, Yx tau k q.1 q.2 ^ n ∂(sampleLaw K b (popS tau kap i₀ j₀)).prod (popS tau kap i₀ j₀)
      = ∫ z, Yf tau (W₀ m r j₀) (V₀ i₀ j₀) z ^ n ∂popP false kap m r d := by
    intro k n
    have h1 := mp_int mpJ (F := fun q => Yx tau k q.1 q.2 ^ n) ((mY k).pow_const n).aestronglyMeasurable
    have h2 := mp_int (measurePreserving_snd (μ := sampleLaw K b (popP false kap m r d)) (ν := popP false kap m r d))
      (F := fun z => Yf tau (W₀ m r j₀) (V₀ i₀ j₀) z ^ n) (o0.pow n).aes
    rw [← h1, ← h2]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    show Yx tau k (fun p => calmPt tau i₀ j₀ (q.1 p)) (calmPt tau i₀ j₀ q.2) ^ n = _
    rw [hY]
  have ht4 : ∀ k : Fin K, ∀ n : ℕ, ∫ x, tx lam k x ^ n ∂sampleLaw K b (popS tau kap i₀ j₀)
      = ∫ x, tx lam k x ^ n ∂sampleLaw K b (popP false kap m r d) := fun k n =>
    (mp_int mpS (F := fun x => tx lam k x ^ n) ((mt k).pow_const n).aestronglyMeasurable).symm
  have hlam : m4 * lam ^ 4 ≤ C4S m r lam := by
    unfold C4S
    have : 0 ≤ 3 * m4 * ((m : ℝ) * r * ((r : ℝ) * m) ^ 2 + m * m4 ^ r * m + 1) := by positivity
    linarith
  refine
    { mY := mY
      mt := mt
      oY := fun k => mo_push mpJ (mY k) ?_
      oYx := fun k x => mo_push mpZ (mYx k x) ?_
      ot := fun k => mo_push mpS (mt k) (mo_tx hk lam k)
      loc := loc_Yx tau
      sym := fun k x => ?_
      Y4 := fun k => by rw [pw k 4]; exact four_calm hm kap ht lam i₀ j₀
      t4 := fun k => by rw [ht4 k 4]; exact (tx_mom hK hb hk lam k).2.trans hlam
      t2 := fun k => by rw [ht4 k 2]; exact (tx_mom hK hb hk lam k).1
      Y2 := fun k => by rw [pw k 2]; exact two_calm hm kap tau i₀ j₀ }
  · have e : (fun q : (Pt K b → Zp m r d) × Zp m r d => (fun q : (Pt K b → Zp m r d) × Zp m r d => Yx tau k q.1 q.2)
        (Prod.map (fun (x : Pt K b → Zp m r d) p => calmPt tau i₀ j₀ (x p)) (calmPt tau i₀ j₀) q))
        = fun q => Yf tau (W₀ m r j₀) (V₀ i₀ j₀) q.2 := funext fun q => hY k _ q.2
    rw [e]; exact o0.snd
  · simp only [hY]; exact o0
  · have e1 : (popS tau kap i₀ j₀).map (Yx tau k x) = (popP false kap m r d).map (Yf tau (W₀ m r j₀) (V₀ i₀ j₀)) := by
      rw [popS, Measure.map_map (mYx k x) (measurable_calmPt tau i₀ j₀)]
      exact congrArg (fun g => (popP false kap m r d).map g) (funext (hY k x))
    have e2 : (popS tau kap i₀ j₀).map (fun z => -Yx tau k x z)
        = (popP false kap m r d).map fun z => -Yf tau (W₀ m r j₀) (V₀ i₀ j₀) z := by
      have mneg : Measurable fun z => -Yx tau k x z := (mYx k x).neg
      rw [popS, Measure.map_map mneg (measurable_calmPt tau i₀ j₀)]
      exact congrArg (fun g => (popP false kap m r d).map g) (funext fun z => congrArg Neg.neg (hY k x z))
    rw [e1, e2, Yf_sym]

/-! ## The two variances -/

/-- The sum of independent copies of a centred variable. -/
lemma sum_sq {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {R : Z → ℝ} (hR : MemLp R 2 P)
    (h0 : ∫ z, R z ∂P = 0) : ∫ x : Pt K b → Z, (∑ p, R (x p)) ^ 2 ∂sampleLaw K b P = ((K : ℝ) * b) * ∫ z, R z ^ 2 ∂P := by
  have hc : (Fintype.card (Pt K b) : ℝ) = (K : ℝ) * b := by simp [Pt]
  have hi : ∀ p : Pt K b, MemLp (fun x : Pt K b → Z => R (x p)) 2 (sampleLaw K b P) := fun p =>
    hR.comp_measurePreserving (measurePreserving_eval (fun _ : Pt K b => P) p)
  have mean : ∀ p : Pt K b, ∫ x : Pt K b → Z, R (x p) ∂sampleLaw K b P = 0 := fun p => by
    rw [← h0]; exact mp_int (measurePreserving_eval (fun _ : Pt K b => P) p) hR.aestronglyMeasurable
  have hij : ∀ p q : Pt K b, Integrable (fun x : Pt K b → Z => R (x p) * R (x q)) (sampleLaw K b P) := fun p q =>
    (hi p).integrable_mul (hi q)
  have e : ∀ x : Pt K b → Z, (∑ p, R (x p)) ^ 2 = ∑ p, ∑ q, R (x p) * R (x q) := fun x => by
    rw [_root_.sq, Finset.sum_mul_sum]
  have off : ∀ p q : Pt K b, p ≠ q → ∫ x : Pt K b → Z, R (x p) * R (x q) ∂sampleLaw K b P = 0 := by
    intro p q hpq
    have ind : ProbabilityTheory.IndepFun (fun x : Pt K b → Z => R (x p)) (fun x => R (x q)) (sampleLaw K b P) := by
      have h := (iIndepFun_pi (μ := fun _ : Pt K b => P) (X := fun _ => R) fun _ => hR.aestronglyMeasurable.aemeasurable)
      exact h.indepFun hpq
    have h2 := ind.integral_fun_mul_eq_mul_integral (hi p).aestronglyMeasurable (hi q).aestronglyMeasurable
    rw [h2, mean, zero_mul]
  simp only [e]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hij p q]
  have h3 : ∀ p : Pt K b, ∫ x : Pt K b → Z, ∑ q, R (x p) * R (x q) ∂sampleLaw K b P = ∫ z, R z ^ 2 ∂P := by
    intro p
    rw [integral_finsetSum _ fun q _ => hij p q, Finset.sum_eq_single_of_mem p (Finset.mem_univ p) fun q _ hq => off p q (Ne.symm hq)]
    have mR2 : AEStronglyMeasurable (fun z => R z ^ 2) P := hR.aestronglyMeasurable.pow 2
    rw [← mp_int (measurePreserving_eval (fun _ : Pt K b => P) p) mR2]
    exact integral_congr_ae (ae_of_all _ fun x => (_root_.sq _).symm)
  simp only [h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]

lemma var_calm (hK : 2 ≤ K) (hb : 1 ≤ b) (hm : 1 ≤ m) {tau : ℝ} (ht0 : tau ≠ 0) (kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) :
    (∫ x, (∑ p : Pt K b, Yx tau p.1 x (x p)) ^ 2 ∂sampleLaw K b (popS tau kap i₀ j₀)) / ((K : ℝ) * b) = 1 + tau ^ 2 := by
  have hn := nr_pos hK hb
  have o0 : Mo (popP false kap m r d) (Yf tau (W₀ m r j₀) (V₀ i₀ j₀)) := mo_Yf_z tau _ _
  have m0 : ∫ z, Yf tau (W₀ m r j₀) (V₀ i₀ j₀) z ∂popP false kap m r d = 0 := by
    have mY := measurable_Yf₀ tau (W₀ m r j₀) (V₀ i₀ j₀)
    have h1 := integral_map (μ := popP false kap m r d) (φ := Yf tau (W₀ m r j₀) (V₀ i₀ j₀)) (f := fun y : ℝ => y) mY.aemeasurable (by fun_prop)
    have h2 := integral_map (μ := popP false kap m r d) (φ := fun z => -Yf tau (W₀ m r j₀) (V₀ i₀ j₀) z) (f := fun y : ℝ => y)
      mY.neg.aemeasurable (by fun_prop)
    rw [Yf_sym, h1, integral_neg] at h2
    linarith
  have mS : Measurable fun x : Pt K b → Zp m r d => (∑ p : Pt K b, Yx tau p.1 x (x p)) ^ 2 :=
    (Finset.measurable_fun_sum _ fun p _ => (measurable_Yx tau p.1).comp (measurable_id.prodMk (measurable_pi_apply p))).pow_const 2
  rw [← mp_int (mp_calmS (K := K) (b := b) tau kap i₀ j₀) mS.aestronglyMeasurable]
  have e : ∀ x : Pt K b → Zp m r d, (∑ p : Pt K b, Yx tau p.1 (fun p => calmPt tau i₀ j₀ (x p)) (calmPt tau i₀ j₀ (x p))) ^ 2
      = (∑ p : Pt K b, Yf tau (W₀ m r j₀) (V₀ i₀ j₀) (x p)) ^ 2 := fun x => by
    congr 1
    exact Finset.sum_congr rfl fun p _ => Yf_calm ht0 i₀ j₀ _ _ (x p)
  simp only [e]
  rw [sum_sq o0.two m0, two_calm hm, mul_div_cancel_left₀ _ hn.ne']

/-- **True variance and within-fold variance on calm data**: both `1 + τ²` up to `C/H`, uniformly in the sample size. -/
theorem stat_calm (hK : 2 ≤ K) (hb : 1 ≤ b) (hr : 1 ≤ r) (hm : 1 ≤ m) {tau : ℝ} (ht0 : tau ≠ 0) (ht : tau ^ 2 ≤ 1) {kap : ℝ}
    (hk : kap ^ 2 ≤ 1) (lam : ℝ) (i₀ : Sl m r) (j₀ : Fin d) {T : ℕ} (hT : stp r ≤ T) {H : ℝ} (hH : 1 ≤ H) :
    |((specP H tau lam m r d K b).toCV T).s2 (popS tau kap i₀ j₀) - (1 + tau ^ 2)| ≤ (1 + tau ^ 2 + 32 * K * C4S m r lam) / H ∧
      |((specP H tau lam m r d K b).toCV T).Dn (popS tau kap i₀ j₀) - (1 + tau ^ 2)| ≤ (1 + tau ^ 2 + 32 * C4S m r lam) / H := by
  have hH0 : 0 < H := by linarith
  have M := mdl_calm (K := K) (b := b) hK hb hm ht0 ht hk lam i₀ j₀
  have hφ := fun x k ζ => phi_x (K := K) (b := b) (m := m) (d := d) hr H tau lam hT x k ζ
  have hM := fun x k B ζ => bdd_x (K := K) (b := b) (m := m) (r := r) (d := d) hH0 tau lam T x k B ζ
  have h1 := M.s2_near hφ hM hH hK hb
  rw [var_calm hK hb hm ht0] at h1
  exact ⟨h1, M.Dn_near hφ hM hH hK⟩

/-! ## The loss table -/

/-- **The loss table of calm data is the squashed table of label noise.** -/
theorem loss_calm (hr : 1 ≤ r) (hm : 1 ≤ m) {tau : ℝ} (ht0 : tau ≠ 0) (H lam kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) {T : ℕ}
    (hT : stp r ≤ T) (f : Fl K b m r d) (p : Pt K b) :
    ((specP H tau lam m r d K b).toCV T).loss (fun q => calmPt tau i₀ j₀ (smp false kap f q)) p ∅ = sq H (tabS tau lam kap i₀ j₀ f p) := by
  have h1 : ((specP H tau lam m r d K b).toCV T).loss (fun q => calmPt tau i₀ j₀ (smp false kap f q)) p ∅
      = sq H (Yx tau p.1 (fun q => calmPt tau i₀ j₀ (smp false kap f q)) (calmPt tau i₀ j₀ (smp false kap f p))
          + tx lam p.1 (fun q => calmPt tau i₀ j₀ (smp false kap f q))) := phi_x hr H tau lam hT _ p.1 _
  have h2 : tx lam p.1 (fun q => calmPt tau i₀ j₀ (smp false kap f q)) = lam * tk p.1 (rh kap f) := tx_smp (hd := false) lam f p.1
  have h3 : Yx tau p.1 (fun q => calmPt tau i₀ j₀ (smp false kap f q)) (calmPt tau i₀ j₀ (smp false kap f p))
      = Yf tau (W₀ m r j₀) (V₀ i₀ j₀) (smp false kap f p) := Yf_calm ht0 i₀ j₀ _ _ _
  rw [h1, h2, h3, Yf_unit hm]
  rfl

/-- The calm sample made from flat coordinates. -/
lemma mp_smpS (tau kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) :
    MeasurePreserving (fun (f : Fl K b m r d) q => calmPt tau i₀ j₀ (smp false kap f q)) (flM K b m r d)
      (sampleLaw K b (popS tau kap i₀ j₀)) := (mp_calmS tau kap i₀ j₀).comp (mp_smp false kap)

/-! ## The reading of a calm point -/

lemma rd_calm (tau : ℝ) (i₀ : Sl m r) (j₀ : Fin d) (z : Zp m r d) (θ : Tp m r d) : ‖rdP (calmPt tau i₀ j₀ z) θ‖ ≤ ‖rdP z θ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [rdP_ofLp, rdP_ofLp]
  have dz : ∀ u : Fin d → ℝ, dot (0 : Fin d → ℝ) u = 0 := fun u => by simp [NetPrice.dot]
  have z0 : ∀ a c : ℝ, a = 0 → ‖a‖ ^ 2 ≤ ‖c‖ ^ 2 := fun a c h => by rw [h, norm_zero, zero_pow two_ne_zero]; positivity
  rcases i with (i | i) | (i | i) | h | u | u
  · exact z0 _ _ (dz _)
  · exact z0 _ _ (dz _)
  · exact z0 _ _ (dz _)
  · exact z0 _ _ (dz _)
  · exact z0 _ _ (zero_mul _)
  · exact le_of_eq rfl
  · exact le_of_eq rfl

end

/-! ## The class conditions survive a map that shrinks the readings -/
section
variable {Z Θ E : Type*} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ]
  [BorelSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- **Mapping every observation to one with a smaller reading keeps the class conditions**, with the same constants. -/
theorem push_hyp {S : GDSpec Z Θ E K b} {P : Measure Z} [IsProbabilityMeasure P] {T : ℕ} {A C₀ C M : ℝ} {c : ℕ} {Cp : ℕ → ℝ}
    (h : GDHyp S P T A C₀ C M c Cp) {g : Z → Z} (mg : Measurable g) (hg : ∀ z ϑ, ‖S.read (g z) ϑ‖ ≤ ‖S.read z ϑ‖) :
    GDHyp S (P.map g) T A C₀ C M c Cp := by
  have mr : ∀ ϑ : Θ, Measurable fun z => ‖S.read z ϑ‖ := fun ϑ => (S.meas_read ϑ).norm
  have ms : Measurable fun x : Pt K b → Z => stackNorm S.read x := feat_measurable_stackNorm _ mr
  have mG : Measurable fun (x : Pt K b → Z) p => g (x p) := Measurable.of_eval fun p => mg.comp (measurable_pi_apply p)
  have le1 : ∀ (q : ℕ) (ϑ : Θ) z, ‖S.read (g z) ϑ‖ ^ q ≤ ‖S.read z ϑ‖ ^ q := fun q ϑ z => pow_le_pow_left₀ (norm_nonneg _) (hg z ϑ) q
  have le2 : ∀ (q : ℕ) (x : Pt K b → Z), stackNorm S.read (fun p => g (x p)) ^ q ≤ stackNorm S.read x ^ q := fun q x => by
    refine pow_le_pow_left₀ (stackNorm_nonneg _ _) (feat_stackNorm_le _ _ fun ϑ hϑ => ?_) q
    have h1 := stack_le S.read x ϑ
    have h2 : √(∑ s, ‖S.read (g (x s)) ϑ‖ ^ 2) ≤ √(∑ s, ‖S.read (x s) ϑ‖ ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun s _ => le1 2 ϑ (x s))
    exact h2.trans (h1.trans (mul_le_of_le_one_right (stackNorm_nonneg _ _) hϑ))
  have i1 : ∀ (q : ℕ) (ϑ : Θ), Integrable (fun z => ‖S.read (g z) ϑ‖ ^ q) P := fun q ϑ =>
    (h.dir_int q ϑ).mono' (((mr ϑ).comp mg).pow_const q).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (by positivity)]; exact le1 q ϑ z)
  have i2 : ∀ q : ℕ, Integrable (fun x : Pt K b → Z => stackNorm S.read (fun p => g (x p)) ^ q) (sampleLaw K b P) := fun q =>
    (h.op_int q).mono' ((ms.comp mG).pow_const q).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (pow_nonneg (stackNorm_nonneg _ _) q)]; exact le2 q x)
  exact
    { init_le := h.init_le
      keep_le := h.keep_le
      mom_le := h.mom_le
      lr_le := h.lr_le
      ext_le := h.ext_le
      wt_le := h.wt_le
      grad_smooth := h.grad_smooth
      grad_le := h.grad_le
      score_smooth := h.score_smooth
      score_le := h.score_le
      score_bdd := h.score_bdd
      dir_int := fun q ϑ => (integrable_map_measure ((mr ϑ).pow_const q).aestronglyMeasurable mg.aemeasurable).2 (i1 q ϑ)
      dir_mom := fun q ϑ => by
        rw [integral_map mg.aemeasurable ((mr ϑ).pow_const q).aestronglyMeasurable]
        exact (integral_mono (i1 q ϑ) (h.dir_int q ϑ) (le1 q ϑ)).trans (h.dir_mom q ϑ)
      op_int := fun q => by
        rw [sampleLaw_map' P mg]
        exact (integrable_map_measure (ms.pow_const q).aestronglyMeasurable mG.aemeasurable).2 (i2 q)
      op_mom := fun q => by
        rw [sampleLaw_map' P mg, integral_map mG.aemeasurable (ms.pow_const q).aestronglyMeasurable]
        exact (integral_mono (i2 q) (h.op_int q) (le2 q)).trans (h.op_mom q) }

end
end Ladder.Calm
