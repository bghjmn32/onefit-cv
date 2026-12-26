import NetPrice.Wish
import CVNet.Base
/-! # Linear score tables on the hard and the easy side -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace NetPrice
open PriceOfTable CVNet

theorem map_orth {ι τ κ : Type*} [Fintype ι] [Fintype τ] [Fintype κ] [DecidableEq τ] (A : τ → ι → ℝ)
    (h : ∀ s t, dot (A s) (A t) = if s = t then 1 else 0) :
    (gaussCoord ι κ).map (fun G t j => ∑ a, A t a * G a j) = gaussCoord τ κ := by
  classical
  have h1 := map_lin_eq_of_ip_eq (ι := ι) (κ := κ) (ι' := τ) (κ' := κ) (τ := τ × κ)
    (fun p a c => A p.1 a * if c = p.2 then 1 else 0) (fun p => unitVec p.1 p.2) (fun s t => by
      rw [ip_unitVec_left]
      have : ip (fun a c => A s.1 a * if c = s.2 then (1 : ℝ) else 0) (fun a c => A t.1 a * if c = t.2 then 1 else 0)
          = dot (A s.1) (A t.1) * if s.2 = t.2 then 1 else 0 := by
        unfold ip dot
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single s.2]
        · by_cases hh : s.2 = t.2 <;> simp [hh]
        · intro c _ hc; simp [hc]
        · simp
      rw [this, h, unitVec]
      by_cases h1 : s.1 = t.1 <;> by_cases h2 : s.2 = t.2 <;> simp [h1, h2])
  have mc : Measurable fun (x : τ × κ → ℝ) (t : τ) (j : κ) => x (t, j) := by fun_prop
  have h2 := congrArg (fun μ : Measure (τ × κ → ℝ) => μ.map fun x t j => x (t, j)) h1
  have m1 : Measurable fun (γ : ι → κ → ℝ) (p : τ × κ) => lin (fun a c => A p.1 a * if c = p.2 then (1 : ℝ) else 0) γ :=
    Measurable.of_eval fun p => measurable_lin _
  have m2 : Measurable fun (γ : τ → κ → ℝ) (p : τ × κ) => lin (unitVec p.1 p.2) γ :=
    Measurable.of_eval fun p => measurable_lin _
  rw [Measure.map_map mc m1, Measure.map_map mc m2] at h2
  have e1 : ((fun (x : τ × κ → ℝ) (t : τ) (j : κ) => x (t, j)) ∘ fun (γ : ι → κ → ℝ) (p : τ × κ) =>
      lin (fun a c => A p.1 a * if c = p.2 then (1 : ℝ) else 0) γ) = fun G t j => ∑ a, A t a * G a j := by
    funext G t j
    simp [lin]
  have e2 : ((fun (x : τ × κ → ℝ) (t : τ) (j : κ) => x (t, j)) ∘ fun (γ : τ → κ → ℝ) (p : τ × κ) =>
      lin (unitVec p.1 p.2) γ) = id := by
    funext G t j
    simp [lin_unitVec]
  rw [e1, e2, Measure.map_id] at h2
  exact h2

theorem map_comb {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → ℝ) (h : dot A A = 1) :
    (gaussCoord ι κ).map (fun G j => ∑ a, A a * G a j) = gs κ := by
  have h1 := map_orth (κ := κ) (fun _ : Unit => A) (fun s t => by simp [h])
  rw [gs_eq, ← h1, Measure.map_map (measurable_pi_apply ()) (by fun_prop)]
  rfl

theorem map_rowdot {τ κ : Type*} [Fintype τ] [Fintype κ] (ρ : τ → κ → ℝ) :
    (gaussCoord τ κ).map (fun X t => dot (ρ t) (X t)) = (gs τ).map (fun N t => √(dot (ρ t) (ρ t)) * N t) := by
  have h1 : ∀ t, (gs κ).map (dot (ρ t)) = gaussianReal 0 (Real.toNNReal (dot (ρ t) (ρ t))) := fun t => map_dot_one (ρ t)
  have h2 : ∀ t, (gaussianReal 0 1).map (fun y => √(dot (ρ t) (ρ t)) * y)
      = gaussianReal 0 (Real.toNNReal (dot (ρ t) (ρ t))) := by
    intro t
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt (dot_self_nonneg (ρ t)), dot_self_nonneg (ρ t)]
  have s1 : ∀ t, SigmaFinite ((gs κ).map (dot (ρ t))) := fun t => by rw [h1]; infer_instance
  have s2 : ∀ t, SigmaFinite ((gaussianReal 0 1).map (fun y => √(dot (ρ t) (ρ t)) * y)) := fun t => by
    rw [h2]; infer_instance
  have e1 := Measure.pi_map_pi (μ := fun _ : τ => gs κ) (f := fun t => dot (ρ t)) fun t => (measurable_dot _).aemeasurable
  have e2 := Measure.pi_map_pi (μ := fun _ : τ => gaussianReal 0 1) (f := fun t y => √(dot (ρ t) (ρ t)) * y)
    fun t => (by fun_prop)
  have e3 : (gaussCoord τ κ).map (fun X t => dot (ρ t) (X t)) = Measure.pi fun t => (gs κ).map (dot (ρ t)) := e1
  have e4 : (gs τ).map (fun N t => √(dot (ρ t) (ρ t)) * N t)
      = Measure.pi fun t => (gaussianReal 0 1).map (fun y => √(dot (ρ t) (ρ t)) * y) := e2
  rw [e3, e4]
  simp only [h1, h2]

theorem tvLe_rowdot {τ κ : Type*} [Fintype τ] [Fintype κ] (ρ : τ → κ → ℝ) :
    TVLe ((gaussCoord τ κ).map (fun X t => dot (ρ t) (X t))) (gs τ) (√(2 * ∑ t, (dot (ρ t) (ρ t) - 1) ^ 2)) := by
  rw [map_rowdot]
  have h := tvLe_scale (fun t => √(dot (ρ t) (ρ t))) fun t => Real.sqrt_nonneg _
  simpa only [Real.sq_sqrt (dot_self_nonneg _)] using h

section
variable {K b d : ℕ}

/-- `L = (K-1) b`. -/
noncomputable def Lr (K b : ℕ) : ℝ := ((K : ℝ) - 1) * b

/-- Weights of fold `k`: `c ∑_{a ∉ k} X_a`. -/
noncomputable def wv (c : ℝ) (X : Pt K b → Fin d → ℝ) (k : Fin K) : Fin d → ℝ :=
  fun j => c * ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ k), X a j

/-- Score table of the hard side. -/
noncomputable def hT (c : ℝ) (X : Pt K b → Fin d → ℝ) (p : Pt K b) : ℝ := dot (wv c X p.1) (X p)

/-- Score table of the easy side. -/
noncomputable def eT (c : ℝ) (X X' : Pt K b → Fin d → ℝ) (p : Pt K b) : ℝ := dot (wv c X p.1) (X' p)

lemma measurable_wv (c : ℝ) (k : Fin K) : Measurable fun X : Pt K b → Fin d → ℝ => wv c X k := by
  unfold wv; fun_prop

lemma measurable_hT (c : ℝ) : Measurable (hT c : (Pt K b → Fin d → ℝ) → _) :=
  Measurable.of_eval fun p => measurable_dot₂ (measurable_wv c p.1) (measurable_pi_apply p)

lemma measurable_eT (c : ℝ) :
    Measurable fun q : (Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ) => eT c q.1 q.2 :=
  Measurable.of_eval fun p =>
    measurable_dot₂ ((measurable_wv c p.1).comp measurable_fst) ((measurable_pi_apply p).comp measurable_snd)

lemma Lr_pos (hK : 2 ≤ K) (hb : 1 ≤ b) : 0 < Lr K b := by
  have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  unfold Lr; nlinarith

lemma sum_off (k : Fin K) (f : Pt K b → ℝ) :
    ∑ a ∈ univ.filter (fun a : Pt K b => a.1 ≠ k), f a = ∑ l ∈ univ.filter (fun l : Fin K => l ≠ k), ∑ i, f (l, i) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : l = k <;> simp [h]

lemma card_ne (hK : 2 ≤ K) (k : Fin K) : ((univ.filter (fun l : Fin K => l ≠ k)).card : ℝ) = (K : ℝ) - 1 := by
  rw [Finset.filter_ne' univ k, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (by omega), Nat.cast_one]

lemma card_off (hK : 2 ≤ K) (k : Fin K) : ∑ _a ∈ univ.filter (fun a : Pt K b => a.1 ≠ k), (1 : ℝ) = Lr K b := by
  rw [sum_off k fun _ => 1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [card_ne hK, Lr]

lemma integral_len {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (hd : 0 < d) {w : Ω → Fin d → ℝ}
    (hw : Measurable w) (h : μ.map (fun ω j => √d * w ω j) = gs (Fin d)) :
    Integrable (fun ω => (dot (w ω) (w ω) - 1) ^ 2) μ ∧ ∫ ω, (dot (w ω) (w ω) - 1) ^ 2 ∂μ = c4 / d := by
  obtain ⟨i1, i2⟩ := integral_normsq_div d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have mf : Measurable fun h : Fin d → ℝ => (dot h h / d - 1) ^ 2 :=
    (((measurable_dot₂ measurable_id measurable_id).div_const _).sub_const _).pow_const 2
  have mg : Measurable fun (ω : Ω) (j : Fin d) => √d * w ω j :=
    Measurable.of_eval fun j => ((measurable_pi_apply j).comp hw).const_mul _
  rw [← h] at i1 i2
  rw [integrable_map_measure mf.aestronglyMeasurable mg.aemeasurable] at i1
  rw [integral_map mg.aemeasurable mf.aestronglyMeasurable] at i2
  have e : ∀ ω, dot (fun j => √d * w ω j) (fun j => √d * w ω j) / d = dot (w ω) (w ω) := by
    intro ω
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, Real.mul_self_sqrt hd'.le]; field_simp
  simp only [e] at i2
  refine ⟨i1.congr (ae_of_all _ fun ω => ?_), i2⟩
  simp only [Function.comp, e]

/-- Normalising constant `c = 1/(√L √d)`. -/
noncomputable def cw (K b d : ℕ) : ℝ := (√(Lr K b))⁻¹ * (√d)⁻¹

theorem map_wv (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (k : Fin K) :
    (gaussCoord (Pt K b) (Fin d)).map (fun X j => √d * wv (cw K b d) X k j) = gs (Fin d) := by
  have hL := Lr_pos hK hb
  have hd' : (0 : ℝ) < √d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have h := map_comb (ι := Pt K b) (κ := Fin d) (fun a => if a.1 ≠ k then (√(Lr K b))⁻¹ else 0) (by
    have : ∀ a : Pt K b, (if a.1 ≠ k then (√(Lr K b))⁻¹ else 0) * (if a.1 ≠ k then (√(Lr K b))⁻¹ else 0)
        = (Lr K b)⁻¹ * if a.1 ≠ k then (1 : ℝ) else 0 := by
      intro a
      by_cases h : a.1 = k
      · simp [h]
      · simp only [h, ne_eq, not_false_eq_true, ite_true, mul_one]
        rw [← mul_inv, Real.mul_self_sqrt hL.le]
    simp only [dot, this]
    rw [← Finset.mul_sum, ← Finset.sum_filter, card_off hK, inv_mul_cancel₀ hL.ne'])
  rw [← h]
  congr 1
  funext X j
  simp only [wv, cw, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum, ← mul_assoc, mul_comm (√(d : ℝ)), mul_assoc (√(Lr K b))⁻¹,
    inv_mul_cancel₀ hd'.ne', mul_one]

lemma integral_wv (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (k : Fin K) :
    Integrable (fun X : Pt K b → Fin d → ℝ => (dot (wv (cw K b d) X k) (wv (cw K b d) X k) - 1) ^ 2)
        (gaussCoord (Pt K b) (Fin d)) ∧
      ∫ X, (dot (wv (cw K b d) X k) (wv (cw K b d) X k) - 1) ^ 2 ∂gaussCoord (Pt K b) (Fin d) = c4 / d :=
  integral_len _ hd (measurable_wv _ k) (map_wv hK hb hd k)

lemma integral_fold_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Fin K → Ω → ℝ} {v : ℝ} (h : ∀ k, Integrable (f k) μ) (h' : ∀ k, ∫ ω, f k ω ∂μ = v)
    (h0 : ∀ k ω, 0 ≤ f k ω) :
    Integrable (fun ω => √(2 * ∑ p : Pt K b, f p.1 ω)) μ ∧
      ∫ ω, √(2 * ∑ p : Pt K b, f p.1 ω) ∂μ ≤ √(2 * ((K : ℝ) * b * v)) := by
  have i1 : Integrable (fun ω => ∑ p : Pt K b, f p.1 ω) μ := integrable_finsetSum _ fun p _ => h p.1
  have hi : Integrable (fun ω => 2 * ∑ p : Pt K b, f p.1 ω) μ := i1.const_mul 2
  have hn : ∀ ω, 0 ≤ 2 * ∑ p : Pt K b, f p.1 ω := fun ω =>
    mul_nonneg zero_le_two (Finset.sum_nonneg fun p _ => h0 p.1 ω)
  obtain ⟨h1, h2⟩ := integral_sqrt_le μ hi hn
  refine ⟨h1, h2.trans (Real.sqrt_le_sqrt (le_of_eq ?_))⟩
  rw [integral_const_mul, integral_finsetSum _ fun p _ => h p.1]
  simp only [h']
  simp [Pt]

lemma integral_len_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {w : Ω → Fin K → Fin d → ℝ}
    (h : ∀ k, Integrable (fun ω => (dot (w ω k) (w ω k) - 1) ^ 2) μ ∧
      ∫ ω, (dot (w ω k) (w ω k) - 1) ^ 2 ∂μ = c4 / d) :
    Integrable (fun ω => √(2 * ∑ p : Pt K b, (dot (w ω p.1) (w ω p.1) - 1) ^ 2)) μ ∧
      ∫ ω, √(2 * ∑ p : Pt K b, (dot (w ω p.1) (w ω p.1) - 1) ^ 2) ∂μ ≤ √(2 * ((K : ℝ) * b * (c4 / d))) :=
  integral_fold_sum (b := b) μ (f := fun k ω => (dot (w ω k) (w ω k) - 1) ^ 2) (fun k => (h k).1) (fun k => (h k).2)
    fun _k _ω => sq_nonneg _

theorem tvLe_easyT (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) :
    TVLe (((gaussCoord (Pt K b) (Fin d)).prod (gaussCoord (Pt K b) (Fin d))).map fun q => eT (cw K b d) q.1 q.2)
      (gs (Pt K b)) (√(2 * ((K : ℝ) * b * (c4 / d)))) := by
  generalize hc : cw K b d = c
  have h0 : ∀ k : Fin K, Integrable (fun X : Pt K b → Fin d → ℝ => (dot (wv c X k) (wv c X k) - 1) ^ 2)
        (gaussCoord (Pt K b) (Fin d)) ∧
      ∫ X, (dot (wv c X k) (wv c X k) - 1) ^ 2 ∂gaussCoord (Pt K b) (Fin d) = c4 / d := by
    intro k; rw [← hc]; exact integral_wv hK hb hd k
  obtain ⟨h1, h2⟩ := integral_len_sum (b := b) (gaussCoord (Pt K b) (Fin d))
    (w := fun X k => wv c X k) h0
  have hF : Measurable fun q : (Pt K b → Fin d → ℝ) × (Pt K b → Fin d → ℝ) => eT c q.1 q.2 := measurable_eT c
  have hF' : Measurable fun q : (Pt K b → Fin d → ℝ) × (Pt K b → ℝ) => q.2 := measurable_snd
  have h4 : ∀ X : Pt K b → Fin d → ℝ, TVLe ((gaussCoord (Pt K b) (Fin d)).map fun X' => eT c X X')
      ((gs (Pt K b)).map fun N => N) (√(2 * ∑ p : Pt K b, (dot (wv c X p.1) (wv c X p.1) - 1) ^ 2)) := by
    intro X
    rw [Measure.map_id']
    exact tvLe_rowdot fun p : Pt K b => wv c X p.1
  have h := tvLe_kernel (gaussCoord (Pt K b) (Fin d)) (gaussCoord (Pt K b) (Fin d)) (gs (Pt K b)) hF hF' h1 h4
  have h5 : ((gaussCoord (Pt K b) (Fin d)).prod (gs (Pt K b))).map (fun q => q.2) = gs (Pt K b) := by
    have := Measure.map_snd_prod (μ := gaussCoord (Pt K b) (Fin d)) (ν := gs (Pt K b))
    rw [measure_univ, one_smul] at this
    exact this
  rw [h5] at h
  exact h.mono h2

end
end NetPrice
