import NetPrice.Cross
import CVNet.DataMoments.OperatorNorm
import CVNet.Nondeg.GaussianFeatures
/-! # Both populations satisfy the hypotheses with one table of constants -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace NetPrice
open PriceOfTable CVNet

lemma law_two (c₁ c₂ : ℝ) : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ => c₁ * q.1 + c₂ * q.2)
    = gaussianReal 0 (Real.toNNReal (c₁ ^ 2 + c₂ ^ 2)) := by
  have h1 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ => c₁ * q.1) = gaussianReal 0 (Real.toNNReal (c₁ ^ 2)) := by
    have : (fun q : ℝ × ℝ => c₁ * q.1) = (fun x => c₁ * x) ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map (measurable_const_mul c₁) measurable_fst, measurePreserving_fst.map_eq,
      gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; ext; simp [Real.coe_toNNReal _ (sq_nonneg c₁)]
  have h2 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ => c₂ * q.2) = gaussianReal 0 (Real.toNNReal (c₂ ^ 2)) := by
    have : (fun q : ℝ × ℝ => c₂ * q.2) = (fun x => c₂ * x) ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map (measurable_const_mul c₂) measurable_snd, measurePreserving_snd.map_eq,
      gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; ext; simp [Real.coe_toNNReal _ (sq_nonneg c₂)]
  have hi : IndepFun (fun q : ℝ × ℝ => c₁ * q.1) (fun q : ℝ × ℝ => c₂ * q.2) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    indepFun_prod (measurable_const_mul c₁) (measurable_const_mul c₂)
  have m1 : Measurable fun q : ℝ × ℝ => c₁ * q.1 := measurable_fst.const_mul c₁
  have m2 : Measurable fun q : ℝ × ℝ => c₂ * q.2 := measurable_snd.const_mul c₂
  have h := gaussianReal_add_gaussianReal_of_indepFun hi ⟨m1.aemeasurable, h1⟩ ⟨m2.aemeasurable, h2⟩
  rw [add_zero, ← Real.toNNReal_add (sq_nonneg _) (sq_nonneg _)] at h
  exact h

section
variable {d K b : ℕ}

theorem law_raw (w : Fin d → ℝ) (c₁ c₂ : ℝ) (h : Bool) :
    (rawM d).map (fun r => dot w (ch h r.1) + (c₁ * r.2.1.1 + c₂ * r.2.1.2))
      = gaussianReal 0 (Real.toNNReal (dot w w + (c₁ ^ 2 + c₂ ^ 2))) := by
  have m1 : Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) => dot w (ch h q) := (measurable_dot w).comp (measurable_ch h)
  have m2 : Measurable fun q : (ℝ × ℝ) × Bool => c₁ * q.1.1 + c₂ * q.1.2 :=
    ((measurable_fst.comp measurable_fst).const_mul c₁).add ((measurable_snd.comp measurable_fst).const_mul c₂)
  have h1 : (rawM d).map (fun r => dot w (ch h r.1)) = gaussianReal 0 (Real.toNNReal (dot w w)) := by
    have : (fun r : Rw d => dot w (ch h r.1)) = (fun x => dot w x) ∘ (ch h ∘ Prod.fst) := rfl
    rw [this, ← Measure.map_map (measurable_dot w) ((measurable_ch h).comp measurable_fst),
      ← Measure.map_map (measurable_ch h) measurable_fst]
    have h2 : (rawM d).map Prod.fst = (gs (Fin d)).prod (gs (Fin d)) := measurePreserving_fst.map_eq
    rw [h2, map_ch, map_dot_one]
  have h2 : (rawM d).map (fun r => c₁ * r.2.1.1 + c₂ * r.2.1.2) = gaussianReal 0 (Real.toNNReal (c₁ ^ 2 + c₂ ^ 2)) := by
    have : (fun r : Rw d => c₁ * r.2.1.1 + c₂ * r.2.1.2) = (fun q : ℝ × ℝ => c₁ * q.1 + c₂ * q.2) ∘ (Prod.fst ∘ Prod.snd) := rfl
    have m3 : Measurable fun q : ℝ × ℝ => c₁ * q.1 + c₂ * q.2 := by fun_prop
    rw [this, ← Measure.map_map m3 (measurable_fst.comp measurable_snd), ← Measure.map_map measurable_fst measurable_snd]
    have h3 : (rawM d).map Prod.snd = ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod coin := measurePreserving_snd.map_eq
    have h4 : (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod coin).map Prod.fst = (gaussianReal 0 1).prod (gaussianReal 0 1) :=
      measurePreserving_fst.map_eq
    rw [h3, h4, law_two]
  have hi : IndepFun (fun r : Rw d => dot w (ch h r.1)) (fun r : Rw d => c₁ * r.2.1.1 + c₂ * r.2.1.2) (rawM d) :=
    indepFun_prod m1 m2
  have h3 := gaussianReal_add_gaussianReal_of_indepFun hi ⟨(m1.comp measurable_fst).aemeasurable, h1⟩
    ⟨(m2.comp measurable_snd).aemeasurable, h2⟩
  rw [add_zero, ← Real.toNNReal_add (dot_self_nonneg _) (by positivity)] at h3
  exact h3

theorem lint_raw {V : ℝ} (hV : 0 < V) (w : Fin d → ℝ) (c₁ c₂ : ℝ) (h : Bool) (hv : dot w w + (c₁ ^ 2 + c₂ ^ 2) ≤ V) :
    ∫⁻ r, ENNReal.ofReal (Real.exp ((dot w (ch h r.1) + (c₁ * r.2.1.1 + c₂ * r.2.1.2)) ^ 2 / (2 * √V) ^ 2)) ∂rawM d ≤ 2 := by
  have hs : 0 < √V := Real.sqrt_pos.2 hV
  have hsq : √V ^ 2 = V := Real.sq_sqrt hV.le
  have h1 := law_raw (fun i => (√V)⁻¹ * w i) ((√V)⁻¹ * c₁) ((√V)⁻¹ * c₂) h
  have e1 : dot (fun i => (√V)⁻¹ * w i) (fun i => (√V)⁻¹ * w i) + (((√V)⁻¹ * c₁) ^ 2 + ((√V)⁻¹ * c₂) ^ 2)
      = (dot w w + (c₁ ^ 2 + c₂ ^ 2)) / V := by
    rw [dot_smul_left, dot_smul_right]; field_simp; rw [hsq]; ring
  have e2 : 0 ≤ (dot w w + (c₁ ^ 2 + c₂ ^ 2)) / V := by have := dot_self_nonneg w; positivity
  have h2 := nd_lintegral_exp_sq_gaussian (Real.toNNReal ((dot w w + (c₁ ^ 2 + c₂ ^ 2)) / V))
    (by rw [Real.coe_toNNReal _ e2, div_le_one hV]; exact hv)
  have mr : Measurable fun r : Rw d => dot (fun i => (√V)⁻¹ * w i) (ch h r.1)
      + ((√V)⁻¹ * c₁ * r.2.1.1 + (√V)⁻¹ * c₂ * r.2.1.2) :=
    ((measurable_dot _).comp ((measurable_ch h).comp measurable_fst)).add
      (((measurable_fst.comp (measurable_fst.comp measurable_snd)).const_mul _).add
        ((measurable_snd.comp (measurable_fst.comp measurable_snd)).const_mul _))
  rw [e1] at h1
  rw [← h1, lintegral_map (by fun_prop) mr] at h2
  refine le_trans (le_of_eq (lintegral_congr fun r => ?_)) h2
  congr 2
  rw [dot_smul_left, mul_pow, hsq]
  have : (√V)⁻¹ * dot w (ch h r.1) + ((√V)⁻¹ * c₁ * r.2.1.1 + (√V)⁻¹ * c₂ * r.2.1.2)
      = (dot w (ch h r.1) + (c₁ * r.2.1.1 + c₂ * r.2.1.2)) / √V := by field_simp
  rw [this, div_pow, hsq]; field_simp; norm_num

/-- A centred Gaussian feature vector: coordinate zero is `c₁ξ + c₂ζ`, the others are `c₀` times
the features. The label slot is unused. -/
noncomputable def ph (c₀ c₁ c₂ : ℝ) (h : Bool) (r : Rw d) : Smp (d + 1) :=
  (WithLp.toLp 2 (Fin.cons (c₁ * r.2.1.1 + c₂ * r.2.1.2) (fun j => c₀ * ch h r.1 j)), false)

lemma measurable_ph (c₀ c₁ c₂ : ℝ) (h : Bool) : Measurable (ph c₀ c₁ c₂ h : Rw d → Smp (d + 1)) := by
  refine Measurable.prodMk ?_ measurable_const
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact ((measurable_fst.comp (measurable_fst.comp measurable_snd)).const_mul _).add
      ((measurable_snd.comp (measurable_fst.comp measurable_snd)).const_mul _)
  · simp only [Fin.cons_succ]
    exact ((measurable_pi_apply j).comp ((measurable_ch h).comp measurable_fst)).const_mul _

/-- The parameter vector without coordinate zero. -/
def tl (u : Th d) : Fin d → ℝ := fun j => u.ofLp j.succ

lemma norm_split (u : Th d) : ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + dot (tl u) (tl u) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [dot, tl, sq]

lemma inner_ph (c₀ c₁ c₂ : ℝ) (h : Bool) (r : Rw d) (u : Th d) :
    (inner ℝ (ph c₀ c₁ c₂ h r).1 u : ℝ)
      = dot (fun j => c₀ * tl u j) (ch h r.1) + (c₁ * u.ofLp 0 * r.2.1.1 + c₂ * u.ofLp 0 * r.2.1.2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [ph, Fin.cons_zero, Fin.cons_succ, tl, dot, RCLike.inner_apply, conj_trivial]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · ring

theorem subG_ph {V : ℝ} (hV : 0 < V) {c₀ c₁ c₂ : ℝ} (h0 : c₀ ^ 2 ≤ V) (h1 : c₁ ^ 2 + c₂ ^ 2 ≤ V) (h : Bool) :
    SubG (2 * √V) ((rawM d).map (ph c₀ c₁ c₂ h)) := by
  intro u hu
  have mf : Measurable fun z : Smp (d + 1) => ENNReal.ofReal (Real.exp ((inner ℝ z.1 u) ^ 2 / (2 * √V) ^ 2)) :=
    (Real.measurable_exp.comp (((feat_meas_inner u).pow_const 2).div_const _)).ennreal_ofReal
  rw [lintegral_map mf (measurable_ph c₀ c₁ c₂ h)]
  simp only [inner_ph]
  refine lint_raw hV _ _ _ h ?_
  have h2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
  rw [norm_split] at h2
  have h3 := dot_self_nonneg (tl u)
  rw [dot_smul_left, dot_smul_right]
  have h4 : c₀ * (c₀ * dot (tl u) (tl u)) ≤ V * dot (tl u) (tl u) := by nlinarith
  have h5 : (c₁ * u.ofLp 0) ^ 2 + (c₂ * u.ofLp 0) ^ 2 ≤ V * u.ofLp 0 ^ 2 := by nlinarith [sq_nonneg (u.ofLp 0)]
  nlinarith

lemma norm_rd_mk_le (pm : Pm) (h : Bool) (r : Rw d) (u : Th d) :
    ‖rd (mk pm h r) u‖ ^ 2 ≤ (inner ℝ (ph pm.l (pm.be h) (pm.ga h) true r).1 u) ^ 2
      + 2 * (inner ℝ (ph pm.a 0 0 h r).1 u) ^ 2 + 2 * ‖u‖ ^ 2 := by
  rw [norm_rd_sq, inner_ph, inner_ph, norm_split]
  have hu : u.ofLp = Fin.cons (u.ofLp 0) (tl u) := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  have e1 : dot (mk pm h r).1.1 u.ofLp = dot (fun j => pm.l * tl u j) (ch true r.1)
      + (pm.be h * u.ofLp 0 * r.2.1.1 + pm.ga h * u.ofLp 0 * r.2.1.2) := by
    rw [hu]; unfold mk; simp only [Fin.cons_zero]
    rw [dot_cons, dot_smul_left, dot_smul_left, dot_comm (tl u)]
    have : ch true r.1 = r.1.1 := rfl
    have h2 : tl (WithLp.toLp 2 (Fin.cons (u.ofLp 0) (tl u) : Fin (d + 1) → ℝ)) = tl u := by funext j; rfl
    rw [this]; ring
  have e2 : dot (mk pm h r).1.2 u.ofLp = u.ofLp 0 + dot (fun j => pm.a * tl u j) (ch h r.1) := by
    rw [hu]; unfold mk; simp only [Fin.cons_zero]
    rw [dot_cons, dot_smul_left, dot_smul_left, dot_comm (tl u)]; ring
  rw [e1, e2]
  have h3 := dot_self_nonneg (tl u)
  have h4 : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by nlinarith [sq_nonneg (x - y)]
  have h5 := h4 (u.ofLp 0) (dot (fun j => pm.a * tl u j) (ch h r.1))
  have h6 : dot (fun j => pm.a * tl u j) (ch h r.1) + (0 * u.ofLp 0 * r.2.1.1 + 0 * u.ofLp 0 * r.2.1.2)
      = dot (fun j => pm.a * tl u j) (ch h r.1) := by ring
  rw [h6]
  linarith

lemma three_pow {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (q : ℕ) :
    (x + y + z) ^ q ≤ 3 ^ q * (x ^ q + y ^ q + z ^ q) := by
  obtain ⟨m, hm, h1, h2, h3, h4⟩ : ∃ m, 0 ≤ m ∧ x ≤ m ∧ y ≤ m ∧ z ≤ m ∧ (m = x ∨ m = y ∨ m = z) := by
    refine ⟨max x (max y z), le_max_of_le_left hx, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _), ?_⟩
    rcases max_choice x (max y z) with h | h
    · exact Or.inl h
    · rcases max_choice y z with h' | h' <;> rw [h, h'] <;> simp
  have h5 : x + y + z ≤ 3 * m := by linarith
  refine (pow_le_pow_left₀ (by positivity) h5 q).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have a := pow_nonneg hx q; have b := pow_nonneg hy q; have c := pow_nonneg hz q
  rcases h4 with rfl | rfl | rfl <;> linarith

/-- Constant of the directional moments. -/
noncomputable def Cdir (V : ℝ) (q : ℕ) : ℝ :=
  1 + 3 ^ q * ((1 + 2 ^ q) * (((2 * √V) ^ 2) ^ q * (q.factorial * 2)) + 2 ^ q)

lemma Cdir_nonneg (V : ℝ) (q : ℕ) : 0 ≤ Cdir V q := by unfold Cdir; positivity

theorem dir_unit {V : ℝ} (hV : 0 < V) (pm : Pm) (h : Bool) (hl : pm.l ^ 2 ≤ V) (ha : pm.a ^ 2 ≤ V)
    (hbg : pm.be h ^ 2 + pm.ga h ^ 2 ≤ V) (q : ℕ) (u : Th d) (hu : ‖u‖ ≤ 1) :
    Integrable (fun z => ‖rd z u‖ ^ q) (popn pm h d) ∧ ∫ z, ‖rd z u‖ ^ q ∂popn pm h d ≤ Cdir V q := by
  have hs : 0 < 2 * √V := by have := Real.sqrt_pos.2 hV; positivity
  have key : ∀ {c₀ c₁ c₂ : ℝ} (h' : Bool), SubG (2 * √V) ((rawM d).map (ph c₀ c₁ c₂ h')) →
      Integrable (fun r => Real.exp ((inner ℝ (ph c₀ c₁ c₂ h' r).1 u) ^ 2 / (2 * √V) ^ 2)) (rawM d) ∧
        ∫ r, Real.exp ((inner ℝ (ph c₀ c₁ c₂ h' r).1 u) ^ 2 / (2 * √V) ^ 2) ∂rawM d ≤ 2 := by
    intro c₀ c₁ c₂ h' hP
    obtain ⟨g1, g2⟩ := feat_exp_int hP u hu
    have mf : Measurable fun z : Smp (d + 1) => Real.exp ((inner ℝ z.1 u) ^ 2 / (2 * √V) ^ 2) :=
      Real.measurable_exp.comp (((feat_meas_inner u).pow_const 2).div_const _)
    have mp := measurable_ph (d := d) c₀ c₁ c₂ h'
    rw [integrable_map_measure mf.aestronglyMeasurable mp.aemeasurable] at g1
    rw [integral_map mp.aemeasurable mf.aestronglyMeasurable] at g2
    exact ⟨g1, g2⟩
  obtain ⟨i1, l1⟩ := key true (subG_ph (d := d) hV hl hbg true)
  obtain ⟨i2, l2⟩ := key h (subG_ph (d := d) (c₁ := 0) (c₂ := 0) hV ha (by simpa using hV.le) h)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ((2 * √V) ^ 2) ^ q * q.factorial := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  let B : Rw d → ℝ := fun r => 1 + 3 ^ q * (W * Real.exp ((inner ℝ (ph pm.l (pm.be h) (pm.ga h) true r).1 u) ^ 2 / (2 * √V) ^ 2)
    + 2 ^ q * (W * Real.exp ((inner ℝ (ph pm.a 0 0 h r).1 u) ^ 2 / (2 * √V) ^ 2)) + 2 ^ q)
  have iB1 : Integrable (fun r => W * Real.exp ((inner ℝ (ph pm.l (pm.be h) (pm.ga h) true r).1 u) ^ 2 / (2 * √V) ^ 2)
      + 2 ^ q * (W * Real.exp ((inner ℝ (ph pm.a 0 0 h r).1 u) ^ 2 / (2 * √V) ^ 2))) (rawM d) :=
    (i1.const_mul _).add ((i2.const_mul _).const_mul _)
  have iB2 : Integrable (fun r => W * Real.exp ((inner ℝ (ph pm.l (pm.be h) (pm.ga h) true r).1 u) ^ 2 / (2 * √V) ^ 2)
      + 2 ^ q * (W * Real.exp ((inner ℝ (ph pm.a 0 0 h r).1 u) ^ 2 / (2 * √V) ^ 2)) + 2 ^ q) (rawM d) :=
    iB1.add (integrable_const _)
  have iB : Integrable B (rawM d) := (integrable_const _).add (iB2.const_mul _)
  have hpt : ∀ r : Rw d, ‖rd (mk pm h r) u‖ ^ q ≤ B r := by
    intro r
    refine (feat_pow_le_one_add (norm_nonneg _) q).trans ?_
    have h1 := norm_rd_mk_le pm h r u
    have hu2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
    obtain ⟨I₁, hI₁⟩ : ∃ I : ℝ, I = inner ℝ (ph pm.l (pm.be h) (pm.ga h) true r).1 u := ⟨_, rfl⟩
    obtain ⟨I₂, hI₂⟩ : ∃ I : ℝ, I = inner ℝ (ph pm.a 0 0 h r).1 u := ⟨_, rfl⟩
    simp only [B]
    rw [← hI₁, ← hI₂] at h1 ⊢
    have h2 : ‖rd (mk pm h r) u‖ ^ 2 ≤ I₁ ^ 2 + 2 * I₂ ^ 2 + 2 := by linarith
    have h3 := (pow_le_pow_left₀ (sq_nonneg _) h2 q).trans (three_pow (sq_nonneg _) (by positivity) (by norm_num) q)
    have h4 := feat_sq_pow_le hs I₁ q
    have h5 := feat_sq_pow_le hs I₂ q
    rw [← mul_assoc, ← hW] at h4 h5
    have h6 : (2 * I₂ ^ 2) ^ q ≤ 2 ^ q * (W * Real.exp (I₂ ^ 2 / (2 * √V) ^ 2)) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left h5 (by positivity)
    have h7 : (3 : ℝ) ^ q * ((I₁ ^ 2) ^ q + (2 * I₂ ^ 2) ^ q + 2 ^ q)
        ≤ 3 ^ q * (W * Real.exp (I₁ ^ 2 / (2 * √V) ^ 2) + 2 ^ q * (W * Real.exp (I₂ ^ 2 / (2 * √V) ^ 2)) + 2 ^ q) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have mr : Measurable fun z : Zs d => ‖rd z u‖ ^ q := (measurable_rd u).norm.pow_const q
  have mm := measurable_mk (d := d) pm h
  have iF : Integrable (fun r => ‖rd (mk pm h r) u‖ ^ q) (rawM d) :=
    iB.mono' (mr.comp mm).aestronglyMeasurable (ae_of_all _ fun r => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt r)
  have iG : Integrable (fun z => ‖rd z u‖ ^ q) (popn pm h d) :=
    (integrable_map_measure mr.aestronglyMeasurable mm.aemeasurable).2 iF
  refine ⟨iG, ?_⟩
  rw [popn, integral_map mm.aemeasurable mr.aestronglyMeasurable]
  refine (integral_mono iF iB hpt).trans ?_
  simp only [B]
  rw [integral_add (integrable_const _) (iB2.const_mul _), integral_const_mul, integral_add iB1 (integrable_const _),
    integral_add (i1.const_mul _) ((i2.const_mul _).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  unfold Cdir
  have a1 := mul_le_mul_of_nonneg_left l1 hW0
  have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l2 hW0) (by positivity : (0 : ℝ) ≤ 2 ^ q)
  have a3 : (3 : ℝ) ^ q * (W * ∫ r, Real.exp ((inner ℝ (ph pm.l (pm.be h) (pm.ga h) true r).1 u) ^ 2 / (2 * √V) ^ 2) ∂rawM d
      + 2 ^ q * (W * ∫ r, Real.exp ((inner ℝ (ph pm.a 0 0 h r).1 u) ^ 2 / (2 * √V) ^ 2) ∂rawM d) + 2 ^ q)
      ≤ 3 ^ q * (W * 2 + 2 ^ q * (W * 2) + 2 ^ q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine (add_le_add le_rfl a3).trans (le_of_eq ?_)
  rw [hW]; ring

theorem dir_all {V : ℝ} (hV : 0 < V) (pm : Pm) (h : Bool) (hl : pm.l ^ 2 ≤ V) (ha : pm.a ^ 2 ≤ V)
    (hbg : pm.be h ^ 2 + pm.ga h ^ 2 ≤ V) (q : ℕ) (u : Th d) :
    Integrable (fun z => ‖rd z u‖ ^ q) (popn pm h d) ∧ ∫ z, ‖rd z u‖ ^ q ∂popn pm h d ≤ Cdir V q * ‖u‖ ^ q := by
  by_cases h0 : u = 0
  · subst h0
    simp only [map_zero, norm_zero]
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, probReal_univ, one_smul]
    refine le_mul_of_one_le_left (by positivity) ?_
    unfold Cdir
    have : 0 ≤ (3 : ℝ) ^ q * ((1 + 2 ^ q) * (((2 * √V) ^ 2) ^ q * (q.factorial * 2)) + 2 ^ q) := by positivity
    linarith
  · have hn : 0 < ‖u‖ := norm_pos_iff.2 h0
    obtain ⟨i1, l1⟩ := dir_unit (d := d) hV pm h hl ha hbg q (‖u‖⁻¹ • u)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    have e : ∀ z : Zs d, ‖rd z u‖ ^ q = ‖u‖ ^ q * ‖rd z (‖u‖⁻¹ • u)‖ ^ q := by
      intro z
      rw [map_smul, norm_smul, norm_inv, norm_norm, ← mul_pow, mul_inv_cancel_left₀ hn.ne']
    simp only [e]
    refine ⟨i1.const_mul _, ?_⟩
    rw [integral_const_mul, mul_comm (Cdir V q)]
    exact mul_le_mul_of_nonneg_left l1 (by positivity)

lemma sampleLaw_map {Z : Type*} [MeasurableSpace Z] {φ : Rw d → Z} (hφ : Measurable φ) :
    sampleLaw K b ((rawM d).map φ) = (Measure.pi fun _ : Pt K b => rawM d).map (fun r p => φ (r p)) := by
  unfold sampleLaw
  have s1 : ∀ _ : Pt K b, SigmaFinite ((rawM d).map φ) := fun _ => by
    have : IsProbabilityMeasure ((rawM d).map φ) := (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
    infer_instance
  exact (Measure.pi_map_pi (μ := fun _ : Pt K b => rawM d) (f := fun _ => φ) fun _ => hφ.aemeasurable).symm

lemma measurable_each {Z : Type*} [MeasurableSpace Z] {φ : Rw d → Z} (hφ : Measurable φ) :
    Measurable fun (r : Pt K b → Rw d) (p : Pt K b) => φ (r p) :=
  Measurable.of_eval fun p => hφ.comp (measurable_pi_apply p)

theorem stack_sq_le (pm : Pm) (h : Bool) (r : Pt K b → Rw d) :
    stackNorm (rd : Zs d → Th d →L[ℝ] Eo) (fun p => mk pm h (r p)) ^ 2
      ≤ feat_op (fun p => ph pm.l (pm.be h) (pm.ga h) true (r p)) ^ 2
        + 2 * feat_op (fun p => ph pm.a 0 0 h (r p)) ^ 2 + 2 * ((K : ℝ) * b) := by
  obtain ⟨O₁, hO₁⟩ : ∃ O, O = feat_op (fun p => ph pm.l (pm.be h) (pm.ga h) true (r p)) := ⟨_, rfl⟩
  obtain ⟨O₂, hO₂⟩ : ∃ O, O = feat_op (fun p => ph pm.a 0 0 h (r p)) := ⟨_, rfl⟩
  rw [← hO₁, ← hO₂]
  have hn : (0 : ℝ) ≤ (K : ℝ) * b := by positivity
  have h0 : 0 ≤ O₁ ^ 2 + 2 * O₂ ^ 2 + 2 * ((K : ℝ) * b) := by positivity
  have hle : stackNorm (rd : Zs d → Th d →L[ℝ] Eo) (fun p => mk pm h (r p)) ≤ √(O₁ ^ 2 + 2 * O₂ ^ 2 + 2 * ((K : ℝ) * b)) := by
    refine feat_stackNorm_le _ _ fun u hu => Real.sqrt_le_sqrt ?_
    have hu2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
    have h1 := feat_sum_inner_le (fun p => ph pm.l (pm.be h) (pm.ga h) true (r p)) u
    have h2 := feat_sum_inner_le (fun p => ph pm.a 0 0 h (r p)) u
    rw [← hO₁] at h1
    rw [← hO₂] at h2
    have hc : (Fintype.card (Pt K b) : ℝ) = (K : ℝ) * b := by simp [Pt]
    have h3 : ∑ p, ‖rd (mk pm h (r p)) u‖ ^ 2 ≤ ∑ p, ((inner ℝ (ph pm.l (pm.be h) (pm.ga h) true (r p)).1 u) ^ 2
        + 2 * (inner ℝ (ph pm.a 0 0 h (r p)).1 u) ^ 2 + 2 * ‖u‖ ^ 2) :=
      Finset.sum_le_sum fun p _ => norm_rd_mk_le pm h (r p) u
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hc] at h3
    have h4 : O₁ ^ 2 * ‖u‖ ^ 2 ≤ O₁ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hu2
    have h5 : O₂ ^ 2 * ‖u‖ ^ 2 ≤ O₂ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hu2
    have h6 : (K : ℝ) * b * (2 * ‖u‖ ^ 2) ≤ (K : ℝ) * b * 2 := mul_le_mul_of_nonneg_left (by linarith) hn
    linarith
  calc _ ≤ √(O₁ ^ 2 + 2 * O₂ ^ 2 + 2 * ((K : ℝ) * b)) ^ 2 := pow_le_pow_left₀ (stackNorm_nonneg _ _) hle 2
    _ = _ := Real.sq_sqrt h0

/-- Moment constant for the operator norm of one sub-Gaussian matrix. -/
noncomputable def Mop (V C : ℝ) (q : ℕ) : ℝ := (4 * (2 * √V) ^ 2) ^ q * (2 ^ q * (1 + q.factorial) * (2 * C + 1) ^ q)

lemma Mop_nonneg (V : ℝ) {C : ℝ} (hC : 0 < C) (q : ℕ) : 0 ≤ Mop V C q := by unfold Mop; positivity

/-- Constant of the operator moments. -/
noncomputable def Cop (V C : ℝ) (q : ℕ) : ℝ := 1 + 3 ^ q * ((1 + 2 ^ q) * Mop V C q + 2 ^ q)

lemma Cop_nonneg (V : ℝ) {C : ℝ} (hC : 0 < C) (q : ℕ) : 0 ≤ Cop V C q := by
  have := Mop_nonneg V hC q
  unfold Cop; positivity

theorem op_one {V C : ℝ} (hV : 0 < V) (hC : 0 < C) {c₀ c₁ c₂ : ℝ} (h0 : c₀ ^ 2 ≤ V) (h1 : c₁ ^ 2 + c₂ ^ 2 ≤ V) (h : Bool)
    (hn : 1 ≤ (K : ℝ) * b) (hd : ((d + 1 : ℕ) : ℝ) ≤ C * ((K : ℝ) * b)) (q : ℕ) :
    Integrable (fun r : Pt K b → Rw d => (feat_op (fun p => ph c₀ c₁ c₂ h (r p)) ^ 2 / ((K : ℝ) * b)) ^ q)
        (Measure.pi fun _ : Pt K b => rawM d) ∧
      ∫ r : Pt K b → Rw d, (feat_op (fun p => ph c₀ c₁ c₂ h (r p)) ^ 2 / ((K : ℝ) * b)) ^ q
        ∂(Measure.pi fun _ : Pt K b => rawM d) ≤ Mop V C q := by
  have mp := measurable_ph (d := d) c₀ c₁ c₂ h
  have i1 : IsProbabilityMeasure ((rawM d).map (ph c₀ c₁ c₂ h)) :=
    (Measure.isProbabilityMeasure_map_iff mp.aemeasurable).2 inferInstance
  obtain ⟨g1, g2⟩ := feat_op_moment (K := K) (b := b) hC q (subG_ph (d := d) hV h0 h1 h) hn hd
  have hs : 0 < 4 * (2 * √V) ^ 2 := by have := Real.sqrt_pos.2 hV; positivity
  have hn0 : 0 < (K : ℝ) * b := by linarith
  have mf : Measurable fun x : Pt K b → Smp (d + 1) => (feat_op x ^ 2 / (4 * (2 * √V) ^ 2)) ^ q :=
    ((feat_op_measurable.pow_const 2).div_const _).pow_const q
  rw [sampleLaw_map mp, integrable_map_measure mf.aestronglyMeasurable (measurable_each mp).aemeasurable] at g1
  rw [sampleLaw_map mp, integral_map (measurable_each mp).aemeasurable mf.aestronglyMeasurable] at g2
  have e : ∀ r : Pt K b → Rw d, (feat_op (fun p => ph c₀ c₁ c₂ h (r p)) ^ 2 / ((K : ℝ) * b)) ^ q
      = ((4 * (2 * √V) ^ 2) ^ q * (((K : ℝ) * b) ^ q)⁻¹) * (feat_op (fun p => ph c₀ c₁ c₂ h (r p)) ^ 2 / (4 * (2 * √V) ^ 2)) ^ q := by
    intro r
    rw [div_pow, div_pow]; field_simp
  simp only [e]
  refine ⟨g1.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left g2 (by positivity)).trans (le_of_eq ?_)
  unfold Mop
  rw [mul_pow (2 * C + 1)]; field_simp

theorem op_all {V C : ℝ} (hV : 0 < V) (hC : 0 < C) (pm : Pm) (h : Bool) (hl : pm.l ^ 2 ≤ V) (ha : pm.a ^ 2 ≤ V)
    (hbg : pm.be h ^ 2 + pm.ga h ^ 2 ≤ V) (hn : 1 ≤ (K : ℝ) * b) (hd : ((d + 1 : ℕ) : ℝ) ≤ C * ((K : ℝ) * b)) (q : ℕ) :
    Integrable (fun x : Pt K b → Zs d => stackNorm (rd : Zs d → Th d →L[ℝ] Eo) x ^ q) (sampleLaw K b (popn pm h d)) ∧
      ∫ x, stackNorm (rd : Zs d → Th d →L[ℝ] Eo) x ^ q ∂sampleLaw K b (popn pm h d) ≤ Cop V C q * √((K : ℝ) * b) ^ q := by
  obtain ⟨i1, l1⟩ := op_one (d := d) (K := K) (b := b) hV hC hl hbg true hn hd q
  obtain ⟨i2, l2⟩ := op_one (d := d) (K := K) (b := b) (c₁ := 0) (c₂ := 0) hV hC ha (by simpa using hV.le) h hn hd q
  have hn0 : 0 < (K : ℝ) * b := by linarith
  have hr : 0 < √((K : ℝ) * b) := Real.sqrt_pos.2 hn0
  obtain ⟨R, hR⟩ : ∃ R, R = √((K : ℝ) * b) := ⟨_, rfl⟩
  have hRn : R ^ 2 = (K : ℝ) * b := by rw [hR]; exact Real.sq_sqrt hn0.le
  rw [← hR] at hr ⊢
  let μ : Measure (Pt K b → Rw d) := Measure.pi fun _ : Pt K b => rawM d
  let F₁ : (Pt K b → Rw d) → ℝ := fun r => (feat_op (fun p => ph pm.l (pm.be h) (pm.ga h) true (r p)) ^ 2 / ((K : ℝ) * b)) ^ q
  let F₂ : (Pt K b → Rw d) → ℝ := fun r => (feat_op (fun p => ph pm.a 0 0 h (r p)) ^ 2 / ((K : ℝ) * b)) ^ q
  have iB1 : Integrable (fun r => F₁ r + 2 ^ q * F₂ r) μ := Integrable.add i1 (i2.const_mul _)
  have iB2 : Integrable (fun r => F₁ r + 2 ^ q * F₂ r + 2 ^ q) μ := iB1.add (integrable_const _)
  have iB3 : Integrable (fun r => 1 + 3 ^ q * (F₁ r + 2 ^ q * F₂ r + 2 ^ q)) μ := (integrable_const _).add (iB2.const_mul _)
  have iB : Integrable (fun r => R ^ q * (1 + 3 ^ q * (F₁ r + 2 ^ q * F₂ r + 2 ^ q))) μ := iB3.const_mul _
  have hpt : ∀ r : Pt K b → Rw d, stackNorm (rd : Zs d → Th d →L[ℝ] Eo) (fun p => mk pm h (r p)) ^ q
      ≤ R ^ q * (1 + 3 ^ q * (F₁ r + 2 ^ q * F₂ r + 2 ^ q)) := by
    intro r
    have h1 := stack_sq_le (K := K) (b := b) pm h r
    have hS0 := stackNorm_nonneg (rd : Zs d → Th d →L[ℝ] Eo) (fun p => mk pm h (r p))
    obtain ⟨S, hS⟩ : ∃ S, S = stackNorm (rd : Zs d → Th d →L[ℝ] Eo) (fun p => mk pm h (r p)) := ⟨_, rfl⟩
    obtain ⟨O₁, hO₁⟩ : ∃ O, O = feat_op (fun p => ph pm.l (pm.be h) (pm.ga h) true (r p)) := ⟨_, rfl⟩
    obtain ⟨O₂, hO₂⟩ : ∃ O, O = feat_op (fun p => ph pm.a 0 0 h (r p)) := ⟨_, rfl⟩
    simp only [F₁, F₂]
    rw [← hS, ← hO₁, ← hO₂] at h1
    rw [← hS] at hS0
    rw [← hS, ← hO₁, ← hO₂]
    have h2 : S ^ q = R ^ q * (S / R) ^ q := by rw [← mul_pow, mul_div_cancel₀ _ hr.ne']
    rw [h2]
    refine mul_le_mul_of_nonneg_left ((feat_pow_le_one_add (by positivity) q).trans ?_) (by positivity)
    have h3 : (S / R) ^ 2 ≤ O₁ ^ 2 / ((K : ℝ) * b) + 2 * (O₂ ^ 2 / ((K : ℝ) * b)) + 2 := by
      rw [div_pow, hRn, div_le_iff₀ hn0]
      refine h1.trans (le_of_eq ?_)
      have hne := hn0.ne'
      rw [add_mul, add_mul, div_mul_cancel₀ _ hne, mul_assoc 2, div_mul_cancel₀ _ hne]
    have h4 := (pow_le_pow_left₀ (sq_nonneg _) h3 q).trans (three_pow (by positivity) (by positivity) (by norm_num) q)
    rw [mul_pow 2 (O₂ ^ 2 / ((K : ℝ) * b))] at h4
    linarith
  have mm := measurable_mk (d := d) pm h
  have ms : Measurable fun x : Pt K b → Zs d => stackNorm (rd : Zs d → Th d →L[ℝ] Eo) x ^ q :=
    (feat_measurable_stackNorm _ fun u => (measurable_rd u).norm).pow_const q
  have iF : Integrable (fun r : Pt K b → Rw d => stackNorm (rd : Zs d → Th d →L[ℝ] Eo) (fun p => mk pm h (r p)) ^ q) μ :=
    iB.mono' (ms.comp (measurable_each mm)).aestronglyMeasurable (ae_of_all _ fun r => by
      rw [Real.norm_of_nonneg (pow_nonneg (stackNorm_nonneg _ _) q)]; exact hpt r)
  rw [popn, sampleLaw_map mm, integrable_map_measure ms.aestronglyMeasurable (measurable_each mm).aemeasurable,
    integral_map (measurable_each mm).aemeasurable ms.aestronglyMeasurable]
  refine ⟨iF, (integral_mono iF iB hpt).trans ?_⟩
  rw [integral_const_mul, mul_comm (Cop V C q)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [integral_add (integrable_const _) (iB2.const_mul _), integral_const_mul, integral_add iB1 (integrable_const _),
    integral_add i1 (i2.const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  unfold Cop
  have a2 := mul_le_mul_of_nonneg_left l2 (by positivity : (0 : ℝ) ≤ 2 ^ q)
  have a3 : (3 : ℝ) ^ q * (∫ r, F₁ r ∂μ + 2 ^ q * ∫ r, F₂ r ∂μ + 2 ^ q) ≤ 3 ^ q * (Mop V C q + 2 ^ q * Mop V C q + 2 ^ q) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine (add_le_add le_rfl a3).trans (le_of_eq ?_)
  ring

/-- Second coordinate of the readout. -/
noncomputable def pr1 : Eo →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1

lemma norm_pr1_le : ‖pr1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun e => ?_
  rw [one_mul]
  exact PiLp.norm_apply_le e 1

lemma scr_eq (om tau : ℝ) (z : Zs d) :
    scr om tau z = (fun r => tau * Witness.sgn z.2.2 + om⁻¹ * Real.sin (om * (r + z.2.1))) ∘ pr1 := by
  funext e
  show sl om (e 1 + z.2.1) + tau * Witness.sgn z.2.2 = tau * Witness.sgn z.2.2 + om⁻¹ * Real.sin (om * (e 1 + z.2.1))
  unfold sl; rw [div_eq_inv_mul]; ring

lemma abs_scr_le {om : ℝ} (hom : 0 < om) (tau : ℝ) (z : Zs d) (e : Eo) : |scr om tau z e| ≤ 1 + 1 / om + |tau| := by
  unfold scr
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_sl_le hom (e 1 + z.2.1)
  have h2 : |tau * Witness.sgn z.2.2| ≤ |tau| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sgn_le _)
  linarith

lemma scr_smooth (om tau : ℝ) (z : Zs d) : ContDiff ℝ 3 (scr om tau z) := by
  rw [scr_eq]
  refine ContDiff.comp ?_ pr1.contDiff
  fun_prop

lemma deriv_one_le {om : ℝ} (hom : 0 < om) (hom1 : om ≤ 1) (c y r : ℝ) {i : ℕ} (hi : 0 < i) :
    |iteratedDeriv i (fun r => c + om⁻¹ * Real.sin (om * (r + y))) r| ≤ 1 := by
  rw [iteratedDeriv_const_add hi, iteratedDeriv_const_mul_field]
  have h1 : iteratedDeriv i (fun r => Real.sin (om * (r + y))) r = om ^ i * iteratedDeriv i Real.sin (om * (r + y)) := by
    have h2 := congrFun (iteratedDeriv_comp_add_const i (fun r => Real.sin (om * r)) y) r
    rw [h2]
    exact congrFun (iteratedDeriv_comp_const_mul (n := i) (f := Real.sin) (Real.contDiff_sin) om) (r + y)
  rw [h1, ← mul_assoc, abs_mul]
  have h3 : |om⁻¹ * om ^ i| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [pow_succ, mul_comm (om ^ j), inv_mul_cancel_left₀ hom.ne']
    exact pow_le_one₀ hom.le hom1
  exact (mul_le_mul h3 (Real.abs_iteratedDeriv_sin_le_one i _) (abs_nonneg _) zero_le_one).trans (le_of_eq (mul_one 1))

lemma scr_deriv_le {om : ℝ} (hom : 0 < om) (hom1 : om ≤ 1) (tau : ℝ) (z : Zs d) (e : Eo) (i : ℕ) (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (scr om tau z) e‖ ≤ 1 + 1 / om + |tau| := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact abs_scr_le hom tau z e
  · have hg : ContDiff ℝ 3 fun r : ℝ => tau * Witness.sgn z.2.2 + om⁻¹ * Real.sin (om * (r + z.2.1)) := by fun_prop
    rw [scr_eq, ContinuousLinearMap.iteratedFDeriv_comp_right pr1 hg e (by exact_mod_cast hi)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have h1 := deriv_one_le hom hom1 (tau * Witness.sgn z.2.2) z.2.1 (pr1 e) h0
    have h2 : ∏ _j : Fin i, ‖pr1‖ ≤ 1 := by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) norm_pr1_le
    have h3 := (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one).trans (le_of_eq (mul_one 1))
    have h4 : 0 < 1 / om := by positivity
    have h5 := abs_nonneg tau
    linarith

/-- Table of moment constants. -/
noncomputable def Cpf (V C : ℝ) (q : ℕ) : ℝ := 1 + (Cdir V q + Cop V C q)

lemma one_le_Cpf (V : ℝ) {C : ℝ} (hC : 0 < C) (q : ℕ) : 1 ≤ Cpf V C q := by
  have h1 := Cdir_nonneg V q
  have h2 := Cop_nonneg V hC q
  unfold Cpf; linarith

lemma norm_gv : ‖gv‖ = 1 := by
  have h : ‖gv‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [gv]
  nlinarith [norm_nonneg gv]

theorem oneSpec_hyp {V C : ℝ} (hV : 0 < V) (hC : 0 < C) {om : ℝ} (hom : 0 < om) (hom1 : om ≤ 1) (tau : ℝ) (pm : Pm)
    (h : Bool) (hl : pm.l ^ 2 ≤ V) (ha : pm.a ^ 2 ≤ V) (hbg : pm.be h ^ 2 + pm.ga h ^ 2 ≤ V) (hn : 1 ≤ (K : ℝ) * b)
    (hd : ((d + 1 : ℕ) : ℝ) ≤ C * ((K : ℝ) * b)) (T : ℕ) :
    GDHyp (oneSpec om tau d K b) (popn pm h d) T 1 1 (1 + 1 / om + |tau|) (1 + 1 / om + |tau|) 0 (Cpf V C) := by
  have h4 : 0 < 1 / om := by positivity
  have h5 := abs_nonneg tau
  have hdir := fun q u => dir_all (d := d) hV pm h hl ha hbg q u
  have hop := fun q => op_all (d := d) (K := K) (b := b) hV hC pm h hl ha hbg hn hd q
  have c1 := fun q => Cdir_nonneg V q
  have c2 := fun q => Cop_nonneg V hC q
  exact
    { init_le := fun k => by simp [oneSpec]
      keep_le := fun t _ => by simp [oneSpec]
      mom_le := fun t _ => by simp [oneSpec]
      lr_le := fun t _ => by simp only [oneSpec]; split_ifs <;> simp
      ext_le := fun t _ => by simp [oneSpec]
      wt_le := fun k t _ s => by simp [oneSpec]
      grad_smooth := fun z => contDiff_const
      grad_le := fun z e i _ => by
        have e1 : (oneSpec om tau d K b).grad z = fun _ : Eo => gv := rfl
        rw [e1, pow_zero, mul_one]
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · rw [norm_iteratedFDeriv_zero, norm_gv]; linarith
        · rw [iteratedFDeriv_const_of_ne h0.ne']; simp only [Pi.zero_apply, norm_zero]; linarith
      score_smooth := fun z => scr_smooth om tau z
      score_le := fun z e i hi => by
        rw [pow_zero, mul_one]; exact scr_deriv_le hom hom1 tau z e i hi
      score_bdd := fun z e => abs_scr_le hom tau z e
      dir_int := fun q u => (hdir q u).1
      dir_mom := fun q u => (hdir q u).2.trans
        (mul_le_mul_of_nonneg_right (by have := c2 q; unfold Cpf; linarith) (by positivity))
      op_int := fun q => (hop q).1
      op_mom := fun q => (hop q).2.trans
        (mul_le_mul_of_nonneg_right (by have := c1 q; unfold Cpf; linarith) (by positivity)) }

end
end NetPrice
