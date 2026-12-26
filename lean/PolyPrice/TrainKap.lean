import PolyPrice.TrainHyp
/-! # The table of constants of the hard pair -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet

section
variable {m r d K b : ℕ}

lemma three_le : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤)

lemma mp_of_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α}
    {ν : Measure β} {ρ : Measure γ} {f : α → β} {g : β → γ} (hf : MeasurePreserving f μ ν)
    (h : MeasurePreserving (g ∘ f) μ ρ) (hg : Measurable g) : MeasurePreserving g ν ρ :=
  ⟨hg, by rw [← hf.map_eq, Measure.map_map hg hf.measurable]; exact h.map_eq⟩

lemma law_one (c : ℝ) : (gaussianReal 0 1).map (fun x => c * x) = gaussianReal 0 (Real.toNNReal (c * c)) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (mul_self_nonneg c)]
  simp [_root_.sq]

lemma law_rho {kap : ℝ} (h : kap ^ 2 ≤ 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ => kap * q.1 + √(1 - kap ^ 2) * q.2)
      = gaussianReal 0 1 := by
  have m1 : Measurable fun q : ℝ × ℝ => kap * q.1 := measurable_fst.const_mul kap
  have m2 : Measurable fun q : ℝ × ℝ => √(1 - kap ^ 2) * q.2 := measurable_snd.const_mul _
  have h1 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ => kap * q.1)
      = gaussianReal 0 (Real.toNNReal (kap * kap)) := by
    have : (fun q : ℝ × ℝ => kap * q.1) = (fun x => kap * x) ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map (measurable_const_mul kap) measurable_fst, measurePreserving_fst.map_eq, law_one]
  have h2 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ => √(1 - kap ^ 2) * q.2)
      = gaussianReal 0 (Real.toNNReal (√(1 - kap ^ 2) * √(1 - kap ^ 2))) := by
    have : (fun q : ℝ × ℝ => √(1 - kap ^ 2) * q.2) = (fun x => √(1 - kap ^ 2) * x) ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map (measurable_const_mul _) measurable_snd, measurePreserving_snd.map_eq, law_one]
  have hi : IndepFun (fun q : ℝ × ℝ => kap * q.1) (fun q : ℝ × ℝ => √(1 - kap ^ 2) * q.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    indepFun_prod (measurable_const_mul kap) (measurable_const_mul (√(1 - kap ^ 2)))
  have h := gaussianReal_add_gaussianReal_of_indepFun hi ⟨m1.aemeasurable, h1⟩ ⟨m2.aemeasurable, h2⟩
  rw [add_zero, ← Real.toNNReal_add (mul_self_nonneg _) (mul_self_nonneg _), Real.mul_self_sqrt (by linarith)] at h
  have e : kap * kap + (1 - kap ^ 2) = 1 := by ring
  rw [e, Real.toNNReal_one] at h
  exact h

lemma mp_mkP (hd : Bool) (kap : ℝ) : MeasurePreserving (mkP hd kap) (rawP m r d) (popP hd kap m r d) :=
  ⟨measurable_mkP hd kap, rfl⟩

lemma raw_A (i : Sl m r) : MeasurePreserving (fun q : Zp m r d => q.1.1 i) (rawP m r d) (gs (Fin d)) :=
  (measurePreserving_eval (fun _ : Sl m r => gs (Fin d)) i).comp
    ((measurePreserving_fst (μ := FM m r d) (ν := (FM m r d).prod (FM m r d))).comp
      (measurePreserving_fst (ν := (gs (Fin m)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)))))

lemma raw_BB : MeasurePreserving (fun q : Zp m r d => q.1.2) (rawP m r d) ((FM m r d).prod (FM m r d)) :=
  (measurePreserving_snd (μ := FM m r d) (ν := (FM m r d).prod (FM m r d))).comp
    (measurePreserving_fst (ν := (gs (Fin m)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))))

lemma raw_B (i : Sl m r) : MeasurePreserving (fun q : Zp m r d => q.1.2.1 i) (rawP m r d) (gs (Fin d)) :=
  (measurePreserving_eval (fun _ : Sl m r => gs (Fin d)) i).comp
    ((measurePreserving_fst (μ := FM m r d) (ν := FM m r d)).comp raw_BB)

lemma raw_B' (i : Sl m r) : MeasurePreserving (fun q : Zp m r d => q.1.2.2 i) (rawP m r d) (gs (Fin d)) :=
  (measurePreserving_eval (fun _ : Sl m r => gs (Fin d)) i).comp
    ((measurePreserving_snd (μ := FM m r d) (ν := FM m r d)).comp raw_BB)

lemma raw_2 : MeasurePreserving (fun q : Zp m r d => q.2) (rawP m r d)
    ((gs (Fin m)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) :=
  measurePreserving_snd (μ := (FM m r d).prod ((FM m r d).prod (FM m r d)))

lemma raw_g : MeasurePreserving (fun q : Zp m r d => q.2.1) (rawP m r d) (gs (Fin m)) :=
  (measurePreserving_fst (μ := gs (Fin m)) (ν := (gaussianReal 0 1).prod (gaussianReal 0 1))).comp raw_2

lemma raw_22 : MeasurePreserving (fun q : Zp m r d => q.2.2) (rawP m r d) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  (measurePreserving_snd (μ := gs (Fin m)) (ν := (gaussianReal 0 1).prod (gaussianReal 0 1))).comp raw_2

lemma mp_A (hd : Bool) (kap : ℝ) (i : Sl m r) :
    MeasurePreserving (fun z : Zp m r d => z.1.1 i) (popP hd kap m r d) (gs (Fin d)) :=
  mp_of_comp (mp_mkP hd kap) (raw_A i) ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))

lemma mp_B (hd : Bool) (kap : ℝ) (i : Sl m r) :
    MeasurePreserving (fun z : Zp m r d => z.1.2.1 i) (popP hd kap m r d) (gs (Fin d)) :=
  mp_of_comp (mp_mkP hd kap) (raw_B i)
    ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))

lemma mp_Be (hd : Bool) (kap : ℝ) (i : Sl m r) :
    MeasurePreserving (fun z : Zp m r d => z.1.2.2 i) (popP hd kap m r d) (gs (Fin d)) := by
  have ms : Measurable fun z : Zp m r d => z.1.2.2 i :=
    (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  cases hd
  · exact mp_of_comp (mp_mkP false kap) (raw_B' i) ms
  · exact mp_of_comp (mp_mkP true kap) (raw_B i) ms

lemma mp_g (hd : Bool) (kap : ℝ) :
    MeasurePreserving (fun z : Zp m r d => z.2.1) (popP hd kap m r d) (gs (Fin m)) :=
  mp_of_comp (mp_mkP hd kap) raw_g (measurable_fst.comp measurable_snd)

lemma mp_xi (hd : Bool) (kap : ℝ) :
    MeasurePreserving (fun z : Zp m r d => z.2.2.1) (popP hd kap m r d) (gaussianReal 0 1) := by
  have h : MeasurePreserving (fun q : Zp m r d => q.2.2.1) (rawP m r d) (gaussianReal 0 1) :=
    (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).comp raw_22
  exact mp_of_comp (mp_mkP hd kap) h (measurable_fst.comp (measurable_snd.comp measurable_snd))

lemma mp_rho (hd : Bool) {kap : ℝ} (hk : kap ^ 2 ≤ 1) :
    MeasurePreserving (fun z : Zp m r d => z.2.2.2) (popP hd kap m r d) (gaussianReal 0 1) := by
  have h1 : MeasurePreserving (fun q : ℝ × ℝ => kap * q.1 + √(1 - kap ^ 2) * q.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gaussianReal 0 1) := ⟨by fun_prop, law_rho hk⟩
  have h : MeasurePreserving (fun q : Zp m r d => kap * q.2.2.1 + √(1 - kap ^ 2) * q.2.2.2) (rawP m r d)
      (gaussianReal 0 1) := h1.comp raw_22
  exact mp_of_comp (mp_mkP hd kap) h (measurable_snd.comp (measurable_snd.comp measurable_snd))

/-- Indices of the feature family: `⟨A,w⟩ ⟨A,v⟩ ⟨B,w⟩ ⟨Bᵉ,v⟩ g·q ρ·p`. -/
abbrev Ofe (m r : ℕ) := (Sl m r ⊕ Sl m r) ⊕ ((Sl m r ⊕ Sl m r) ⊕ (Fin m ⊕ Unit))
/-- Dimension of each feature. -/
def Dfe (m r d : ℕ) : Ofe m r → ℕ
  | .inl _ => d
  | .inr (.inl _) => d
  | .inr (.inr _) => 1
/-- The features. -/
def Xfe (m r d : ℕ) : ∀ o : Ofe m r, Zp m r d → Fin (Dfe m r d o) → ℝ
  | .inl (.inl i) => fun z => z.1.1 i
  | .inl (.inr i) => fun z => z.1.1 i
  | .inr (.inl (.inl i)) => fun z => z.1.2.1 i
  | .inr (.inl (.inr i)) => fun z => z.1.2.2 i
  | .inr (.inr (.inl h)) => fun z _ => z.2.1 h
  | .inr (.inr (.inr _)) => fun z _ => z.2.2.2
/-- The matching parameter blocks. -/
def Ufe (m r d : ℕ) : ∀ o : Ofe m r, Tp m r d → Fin (Dfe m r d o) → ℝ
  | .inl (.inl i) => fun θ => pw θ i
  | .inl (.inr i) => fun θ => pv θ i
  | .inr (.inl (.inl i)) => fun θ => pw θ i
  | .inr (.inl (.inr i)) => fun θ => pv θ i
  | .inr (.inr (.inl h)) => fun θ _ => pq θ h
  | .inr (.inr (.inr _)) => fun θ _ => pp θ

lemma normsq_parts (θ : Tp m r d) : ‖θ‖ ^ 2 = ∑ i, dot (pw θ i) (pw θ i) + (∑ i, dot (pv θ i) (pv θ i)
    + (∑ h, pq θ h * pq θ h + pp θ * pp θ)) := by
  rw [← real_inner_self_eq_norm_sq, inner_parts]

lemma normsq_rdP (z : Zp m r d) (θ : Tp m r d) : ‖rdP z θ‖ ^ 2
    = ∑ i, dot (z.1.1 i) (pw θ i) ^ 2 + ∑ i, dot (z.1.1 i) (pv θ i) ^ 2
      + (∑ i, dot (z.1.2.1 i) (pw θ i) ^ 2 + ∑ i, dot (z.1.2.2 i) (pv θ i) ^ 2
        + (∑ h, (z.2.1 h * pq θ h) ^ 2 + ((z.2.2.2 * pp θ) ^ 2 + pp θ ^ 2))) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [rdP_ofLp, rdF, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs, Finset.univ_unique,
    Finset.sum_singleton]

theorem gf_pop (hd : Bool) {kap : ℝ} (hk : kap ^ 2 ≤ 1) :
    GF (popP hd kap m r d) (rdP : Zp m r d → _) (Dfe m r d) (Xfe m r d) (Ufe m r d) := by
  have s1 : ∀ (f : Sl m r → ℝ), (∀ i, 0 ≤ f i) → ∀ i, f i ≤ ∑ i, f i := fun f hf i =>
    Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
  have mg := mp_g (m := m) (r := r) (d := d) hd kap
  have mr := mp_rho (m := m) (r := r) (d := d) hd hk
  have d1 : ∀ (w : Fin 1 → ℝ) (x : ℝ), dot w (fun _ => x) = w 0 * x := fun w x => by simp [dot]
  have one : ∀ {ζ : Zp m r d → ℝ}, MeasurePreserving ζ (popP hd kap m r d) (gaussianReal 0 1) → ∀ w : Fin 1 → ℝ,
      (popP hd kap m r d).map (fun z => dot w fun _ => ζ z) = gaussianReal 0 (Real.toNNReal (dot w w)) := by
    intro ζ hζ w
    have e : (fun z => dot w fun _ => ζ z) = (fun x => w 0 * x) ∘ ζ := by funext z; exact d1 w _
    rw [e, ← Measure.map_map (measurable_const_mul _) hζ.measurable, hζ.map_eq, law_one]
    congr 2
    simp [dot]
  have vec : ∀ {F : Zp m r d → Fin d → ℝ}, MeasurePreserving F (popP hd kap m r d) (gs (Fin d)) → ∀ w : Fin d → ℝ,
      (popP hd kap m r d).map (fun z => dot w (F z)) = gaussianReal 0 (Real.toNNReal (dot w w)) := by
    intro F hF w
    have e : (fun z => dot w (F z)) = (fun x => dot w x) ∘ F := rfl
    rw [e, ← Measure.map_map (measurable_dot w) hF.measurable, hF.map_eq, map_dot_one]
  refine ⟨?_, ?_, ?_, ?_, fun ϑ => (measurable_rdP ϑ).norm⟩
  · rintro ((i | i) | (i | i) | h | u)
    · exact (mp_A hd kap i).measurable
    · exact (mp_A hd kap i).measurable
    · exact (mp_B hd kap i).measurable
    · exact (mp_Be hd kap i).measurable
    · exact Measurable.of_eval fun _ => (measurable_pi_apply h).comp mg.measurable
    · exact Measurable.of_eval fun _ => mr.measurable
  · rintro ((i | i) | (i | i) | h | u)
    · exact vec (mp_A hd kap i)
    · exact vec (mp_A hd kap i)
    · exact vec (mp_B hd kap i)
    · exact vec (mp_Be hd kap i)
    · exact one ((measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) h).comp mg)
    · exact one mr
  · have n0 : ∀ (θ : Tp m r d) i, 0 ≤ dot (pw θ i) (pw θ i) := fun θ i => dot_self_nonneg _
    have n1 : ∀ (θ : Tp m r d) i, 0 ≤ dot (pv θ i) (pv θ i) := fun θ i => dot_self_nonneg _
    have n2 : ∀ (θ : Tp m r d) h, 0 ≤ pq θ h * pq θ h := fun θ h => mul_self_nonneg _
    have hw : ∀ (θ : Tp m r d) i, dot (pw θ i) (pw θ i) ≤ ‖θ‖ ^ 2 := fun θ i => by
      rw [normsq_parts]
      have a1 := s1 _ (n0 θ) i
      have a2 := Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset (Sl m r))) => n1 θ i
      have a3 := Finset.sum_nonneg fun h (_ : h ∈ (univ : Finset (Fin m))) => n2 θ h
      have a4 := mul_self_nonneg (pp θ)
      linarith
    have hv : ∀ (θ : Tp m r d) i, dot (pv θ i) (pv θ i) ≤ ‖θ‖ ^ 2 := fun θ i => by
      rw [normsq_parts]
      have a1 := s1 _ (n1 θ) i
      have a2 := Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset (Sl m r))) => n0 θ i
      have a3 := Finset.sum_nonneg fun h (_ : h ∈ (univ : Finset (Fin m))) => n2 θ h
      have a4 := mul_self_nonneg (pp θ)
      linarith
    rintro ((i | i) | (i | i) | h | u) θ
    · exact hw θ i
    · exact hv θ i
    · exact hw θ i
    · exact hv θ i
    · have e : dot (Ufe m r d (.inr (.inr (.inl h))) θ) (Ufe m r d (.inr (.inr (.inl h))) θ) = pq θ h * pq θ h := by
        show dot (fun _ : Fin 1 => pq θ h) (fun _ : Fin 1 => pq θ h) = _
        rw [d1]
      rw [e, normsq_parts]
      have a1 := Finset.single_le_sum (fun j _ => n2 θ j) (Finset.mem_univ h)
      have a2 := Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset (Sl m r))) => n0 θ i
      have a3 := Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset (Sl m r))) => n1 θ i
      have a4 := mul_self_nonneg (pp θ)
      linarith
    · have e : dot (Ufe m r d (.inr (.inr (.inr u))) θ) (Ufe m r d (.inr (.inr (.inr u))) θ) = pp θ * pp θ := by
        show dot (fun _ : Fin 1 => pp θ) (fun _ : Fin 1 => pp θ) = _
        rw [d1]
      rw [e, normsq_parts]
      have a1 := Finset.sum_nonneg fun h (_ : h ∈ (univ : Finset (Fin m))) => n2 θ h
      have a2 := Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset (Sl m r))) => n0 θ i
      have a3 := Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset (Sl m r))) => n1 θ i
      linarith
  · intro z θ
    rw [normsq_rdP, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    have hp : pp θ ^ 2 ≤ ‖θ‖ ^ 2 := by
      rw [normsq_parts]
      have a1 := Finset.sum_nonneg fun h (_ : h ∈ (univ : Finset (Fin m))) => mul_self_nonneg (pq θ h)
      have a2 := Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset (Sl m r))) => dot_self_nonneg (pw θ i)
      have a3 := Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset (Sl m r))) => dot_self_nonneg (pv θ i)
      nlinarith
    have e1 : ∀ i, dot (Ufe m r d (.inl (.inl i)) θ) (Xfe m r d (.inl (.inl i)) z) = dot (z.1.1 i) (pw θ i) :=
      fun i => dot_comm _ _
    have e2 : ∀ i, dot (Ufe m r d (.inl (.inr i)) θ) (Xfe m r d (.inl (.inr i)) z) = dot (z.1.1 i) (pv θ i) :=
      fun i => dot_comm _ _
    have e3 : ∀ i, dot (Ufe m r d (.inr (.inl (.inl i))) θ) (Xfe m r d (.inr (.inl (.inl i))) z)
        = dot (z.1.2.1 i) (pw θ i) := fun i => dot_comm _ _
    have e4 : ∀ i, dot (Ufe m r d (.inr (.inl (.inr i))) θ) (Xfe m r d (.inr (.inl (.inr i))) z)
        = dot (z.1.2.2 i) (pv θ i) := fun i => dot_comm _ _
    have e5 : ∀ h, dot (Ufe m r d (.inr (.inr (.inl h))) θ) (Xfe m r d (.inr (.inr (.inl h))) z)
        = z.2.1 h * pq θ h := fun h => (d1 (fun _ => pq θ h) (z.2.1 h)).trans (mul_comm _ _)
    have e6 : ∀ u, dot (Ufe m r d (.inr (.inr (.inr u))) θ) (Xfe m r d (.inr (.inr (.inr u))) z)
        = z.2.2.2 * pp θ := fun u => (d1 (fun _ => pp θ) z.2.2.2).trans (mul_comm _ _)
    simp only [e1, e2, e3, e4, e5, e6, Finset.univ_unique, Finset.sum_singleton]
    linarith

lemma abs_sq_le {H : ℝ} (hH : 0 < H) (x : ℝ) : |sq H x| ≤ H := by
  unfold sq
  rw [abs_mul, abs_of_pos hH]
  exact mul_le_of_le_one_right hH.le (Real.abs_tanh_lt_one _).le

lemma hasDerivAt_sq {H : ℝ} (hH : 0 < H) (x : ℝ) : HasDerivAt (sq H) (1 - (sq H x / H) ^ 2) x := by
  have h := ((tg_hasDerivAt_tanh (x / H)).comp x ((hasDerivAt_id x).div_const H)).const_mul H
  have e : sq H = fun y => H * (Real.tanh ∘ fun y => id y / H) y := by funext y; rfl
  rw [e]
  convert h using 1
  simp only [Function.comp, id]
  field_simp

lemma smooth_sq {H : ℝ} (_hH : 0 < H) : ContDiff ℝ 3 (sq H) := by
  unfold sq
  exact contDiff_const.mul ((tg_temperate_tanh.1.of_le (three_le)).comp (contDiff_id.div_const H))

lemma sq_deriv_bdd {H : ℝ} (hH : 0 < H) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i (sq H) x‖ ≤ C := by
  have h : ∀ i : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i (sq H) x‖ ≤ C := by
    intro n
    obtain ⟨p, hp⟩ := tg_iteratedDeriv_poly (f := sq H) (q := 1 - (Polynomial.C H⁻¹ * Polynomial.X) ^ 2) (fun x => by
      have := hasDerivAt_sq hH x
      simpa [div_eq_inv_mul] using this) n
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -H) (b := H)).exists_bound_of_continuousOn p.continuous.continuousOn
    refine ⟨C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hp]
    exact hC _ (abs_le.mp (abs_sq_le hH x))
  choose C hC using h
  have hC0 : ∀ i, 0 ≤ C i := fun i => (norm_nonneg _).trans (hC i 0)
  refine ⟨∑ i ∈ Finset.range 4, C i, Finset.sum_nonneg fun i _ => hC0 i, fun i hi x => (hC i x).trans ?_⟩
  exact Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_range.2 (by omega))

theorem consts (m r : ℕ) {H : ℝ} (hH : 0 < H) (lam : ℝ) : ∃ (c : ℕ) (C : ℝ), 1 ≤ C ∧
    (∀ e : Ep m r, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (gradP : Ep m r → Ep m r) e‖ ≤ C * (1 + ‖e‖) ^ c) ∧
    ∀ (a : ℝ) (e : Ep m r), ∀ i ≤ 3,
      ‖iteratedFDeriv ℝ i (fun e : Ep m r => sq H (poly lam (stp r) e + a)) e‖ ≤ C * (1 + ‖e‖) ^ c := by
  obtain ⟨c₁, C₁, hC₁, h₁⟩ := (temperate_gradP (m := m) (r := r)).norm_iteratedFDeriv_le_uniform 3
  obtain ⟨c₂, C₂, hC₂, h₂⟩ := (temperate_poly (m := m) (r := r) lam (stp r)).norm_iteratedFDeriv_le_uniform 3
  obtain ⟨C₃, hC₃, h₃⟩ := sq_deriv_bdd hH
  have hg : ContDiff ℝ 3 (sq H) := smooth_sq hH
  have mono : ∀ (e : Ep m r) {c c' : ℕ}, c ≤ c' → (1 + ‖e‖) ^ c ≤ (1 + ‖e‖) ^ c' := fun e c c' h =>
    pow_le_pow_right₀ (by linarith [norm_nonneg e]) h
  refine ⟨max c₁ (c₂ * 3), max 1 (max C₁ (6 * C₃ * (1 + C₂) ^ 3)), le_max_left _ _, fun e i hi => ?_, fun a e i hi => ?_⟩
  · refine (h₁ i hi e).trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (mono e (le_max_left _ _)) (by positivity)
      (by positivity))
  · have hf : ContDiff ℝ 3 fun e : Ep m r => poly lam (stp r) e + a :=
      ((temperate_poly lam (stp r)).1.of_le (three_le)).add contDiff_const
    have hx : (1 : ℝ) ≤ 1 + ‖e‖ := by linarith [norm_nonneg e]
    have hD1 : 1 ≤ (1 + C₂) * (1 + ‖e‖) ^ c₂ := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hx)
    have hD : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j (fun e : Ep m r => poly lam (stp r) e + a) e‖
        ≤ ((1 + C₂) * (1 + ‖e‖) ^ c₂) ^ j := by
      intro j hj hji
      rw [iteratedFDeriv_add_const_apply hj]
      refine (h₂ j (hji.trans hi) e).trans ?_
      refine le_trans ?_ (le_self_pow₀ hD1 (by omega))
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 := norm_iteratedFDeriv_comp_le hg hf (n := i) (by exact_mod_cast hi) e
      (fun j hj => h₃ j (hj.trans hi) (poly lam (stp r) e + a)) hD
    refine h4.trans ?_
    have h5 : (i.factorial : ℝ) ≤ 6 := by
      have : i.factorial ≤ Nat.factorial 3 := Nat.factorial_le hi
      have h6 : Nat.factorial 3 = 6 := by norm_num [Nat.factorial]
      exact_mod_cast this.trans h6.le
    have h6 : ((1 + C₂) * (1 + ‖e‖) ^ c₂) ^ i ≤ (1 + C₂) ^ 3 * (1 + ‖e‖) ^ (c₂ * 3) := by
      refine (pow_le_pow_right₀ hD1 hi).trans (le_of_eq ?_)
      rw [mul_pow, ← pow_mul]
    calc (i.factorial : ℝ) * C₃ * ((1 + C₂) * (1 + ‖e‖) ^ c₂) ^ i
        ≤ 6 * C₃ * ((1 + C₂) ^ 3 * (1 + ‖e‖) ^ (c₂ * 3)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h5 hC₃) h6 (by positivity) (by positivity)
      _ = 6 * C₃ * (1 + C₂) ^ 3 * (1 + ‖e‖) ^ (c₂ * 3) := by ring
      _ ≤ _ := mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) (mono e (le_max_right _ _)) (by positivity)
          (by positivity)

/-- Moment constants. -/
noncomputable def Cpk (m r q : ℕ) : ℝ := 1 + (Cdr (Fintype.card (Ofe m r)) q + Cor (Fintype.card (Ofe m r)) q)

lemma one_le_Cpk (m r q : ℕ) : 1 ≤ Cpk m r q := by
  have h1 := Cdr_nonneg (Fintype.card (Ofe m r)) q
  have h2 := Cor_nonneg (Fintype.card (Ofe m r)) q
  unfold Cpk; linarith

/-- The table of constants: it contains only `K, T, m, r, H, λ`, not `b`. -/
noncomputable def tabK (K T m r : ℕ) (hK : 2 ≤ K) {H : ℝ} (hH : 0 < H) (lam : ℝ) : Const where
  K := K
  T := T
  c := (consts m r hH lam).choose
  A := 1
  C₀ := max 1 √(m : ℝ)
  C := (consts m r hH lam).choose_spec.choose
  M := max 1 H
  Cp := Cpk m r
  two_le_K := hK
  one_le_A := le_rfl
  one_le_C₀ := le_max_left _ _
  one_le_C := (consts m r hH lam).choose_spec.choose_spec.1
  one_le_M := le_max_left _ _
  one_le_Cp := one_le_Cpk m r

lemma norm_init : ‖(mkT 0 0 (fun _ => 1) 0 : Tp m r d)‖ = √(m : ℝ) := by
  have h : ‖(mkT 0 0 (fun _ => 1) 0 : Tp m r d)‖ ^ 2 = m := by
    rw [normsq_parts]
    simp [dot]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem hyp_all (hK : 2 ≤ K) (hb : 1 ≤ b) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) (hd : Bool) {kap : ℝ} (hk : kap ^ 2 ≤ 1)
    (T m r : ℕ) (hdL : (d : ℝ) ≤ (K : ℝ) * b) :
    GDHyp (specP H tau lam m r d K b) (popP hd kap m r d) T (tabK K T m r hK hH lam).A (tabK K T m r hK hH lam).C₀
      (tabK K T m r hK hH lam).C (tabK K T m r hK hH lam).M (tabK K T m r hK hH lam).c (tabK K T m r hK hH lam).Cp := by
  have hn : 1 ≤ (K : ℝ) * b := by
    have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have hG := gf_pop (m := m) (r := r) (d := d) hd hk
  have hdir := fun q ϑ => hG.dir_all q ϑ
  have hop := fun q => hG.op_all (K := K) (b := b) hn (fun o => by
    rcases o with (i | i) | (i | i) | h | u
    · exact hdL
    · exact hdL
    · exact hdL
    · exact hdL
    · show ((1 : ℕ) : ℝ) ≤ _; rwa [Nat.cast_one]
    · show ((1 : ℕ) : ℝ) ≤ _; rwa [Nat.cast_one]) q
  have c1 := fun q => Cdr_nonneg (Fintype.card (Ofe m r)) q
  have c2 := fun q => Cor_nonneg (Fintype.card (Ofe m r)) q
  obtain ⟨-, hgr, hsc⟩ := (consts m r hH lam).choose_spec.choose_spec
  exact
    { init_le := fun k => by
        have : (specP H tau lam m r d K b).init k = mkT 0 0 (fun _ => 1) 0 := rfl
        rw [this, norm_init]; exact le_max_right _ _
      keep_le := fun t _ => by simp [specP, tabK]
      mom_le := fun t _ => by simp [specP, tabK]
      lr_le := fun t _ => by simp only [specP, tabK]; split_ifs <;> simp
      ext_le := fun t _ => by simp [specP, tabK]
      wt_le := fun k t _ s => by simp [specP, tabK]
      grad_smooth := fun z => (temperate_gradP (m := m) (r := r)).1.of_le (three_le)
      grad_le := fun z e i hi => hgr e i hi
      score_smooth := fun z => (smooth_sq hH).comp
        (((temperate_poly (m := m) (r := r) lam (stp r)).1.of_le (three_le)).add contDiff_const)
      score_le := fun z e i hi => hsc (tau * z.2.2.1) e i hi
      score_bdd := fun z e => (abs_sq_le hH _).trans (le_max_right _ _)
      dir_int := fun q ϑ => (hdir q ϑ).1
      dir_mom := fun q ϑ => (hdir q ϑ).2.trans
        (mul_le_mul_of_nonneg_right (by have := c2 q; show _ ≤ Cpk m r q; unfold Cpk; linarith) (by positivity))
      op_int := fun q => (hop q).1
      op_mom := fun q => (hop q).2.trans
        (mul_le_mul_of_nonneg_right (by have := c1 q; show _ ≤ Cpk m r q; unfold Cpk; linarith) (by positivity)) }

end
end PolyPrice.Train
