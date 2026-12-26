import Freeze.Compare
/-! # Coverage by comparison with a reference learner -/

open MeasureTheory ProbabilityTheory Finset CVNet

namespace Freeze
universe u

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- The hypotheses of the comparison: reference learner `A`, learner in use `F`, event `G`, events `N k` (the model of
fold `k` is inside its window), table `D`. -/
structure Close (P : Measure Z) (F : Fitted Z K b) (A : CVArray Z K b) (G : Set (Pt K b → Z))
    (N : Fin K → Set (Pt K b → Z)) (D : (Pt K b → Z) → Pt K b → Pt K b → ℝ) (A₀ c₀ Cω ℓ ϱ ε₁ : ℝ) : Prop where
  one_le : 1 ≤ ℓ
  log_le : Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2
  bddF : ∀ x k ζ, |F.f x k ζ| ≤ A₀
  bddA : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀
  measG : MeasurableSet G
  probG : (sampleLaw K b P).real Gᶜ ≤ Cω / ((K : ℝ) * b) ^ 8
  tables : c₀ ≤ A.s2 P → ∃ T : A.DeletionTables P A₀ c₀ Cω ℓ, T.good = G
  measN : ∀ k, MeasurableSet (N k)
  refillN : ∀ k x y, refill k x y ∈ N k ↔ x ∈ N k
  probN : ∀ k, (sampleLaw K b P).real (N k)ᶜ ≤ ε₁
  loss : ∀ x ∈ G, ∀ k, x ∈ N k → ∀ i : Fin b, |F.f x k (x (k, i)) - A.loss x (k, i) ∅| ≤ ϱ
  table : ∀ x ∈ G, (∀ k, x ∈ N k) → ∀ p q : Pt K b, p.1 ≠ q.1 → |D x p q - A.delTable x p q| ≤ ϱ * ℓ / √((K : ℝ) * b)
  nondeg : 2 * c₀ ≤ ∫ x, F.stat P x ^ 2 ∂sampleLaw K b P

variable {P : Measure Z} [IsProbabilityMeasure P] {F : Fitted Z K b} {A : CVArray Z K b} {G : Set (Pt K b → Z)}
  {N : Fin K → Set (Pt K b → Z)} {D : (Pt K b → Z) → Pt K b → Pt K b → ℝ} {A₀ c₀ Cω ℓ ϱ ε₁ : ℝ}

omit [IsProbabilityMeasure P] in
theorem Close.gap_le (H : Close P F A G N D A₀ c₀ Cω ℓ ϱ ε₁) (x : Pt K b → Z) (k : Fin K) (ζ : Z) :
    |(F.gap A).f x k ζ| ≤ 2 * |A₀| :=
  (abs_sub _ _).trans (by linarith [H.bddF x k ζ, H.bddA x k ∅ ζ, le_abs_self A₀])

omit [IsProbabilityMeasure P] in
/-- The variance reading of the learner in use is close to that of the reference learner. -/
theorem Close.abs_reading_sub_le (H : Close P F A G N D A₀ c₀ Cω ℓ ϱ ε₁) (hK : 2 ≤ K) (hb : 2 ≤ b) (hϱ : 0 ≤ ϱ)
    (hϱ1 : ϱ ≤ 1) (T : A.DeletionTables P A₀ c₀ Cω ℓ) (hT : T.good = G) {x : Pt K b → Z} (hx : x ∈ G)
    (hN : ∀ k, x ∈ N k) :
    |F.Dhat x + Qform (center (D x)) - A.Vhat x| ≤ (16 * |A₀| + 12) * (ℓ ^ 2 * ϱ) := by
  have hn4 := four_le_size hK hb
  have hn : 0 < (K : ℝ) * b := by linarith
  have hs := Real.sqrt_pos.mpr hn
  have hK0 : (0 : ℝ) < K := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hℓ := H.one_le
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hℓ2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ
  have h1 : |F.Dhat x - A.Dhat x| ≤ 16 * |A₀| * ϱ := by
    unfold Fitted.Dhat CVArray.Dhat
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hK0, div_le_iff₀ hK0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (16 * |A₀| * ϱ) fun k _ => ?_).trans
      (le_of_eq ?_))
    · exact abs_sampleVar_sub_le hb (abs_nonneg _) hϱ (fun i => (H.bddF x k _).trans (le_abs_self _))
        (fun i => (H.bddA x k ∅ _).trans (le_abs_self _)) (fun i => H.loss x hx k (hN k) i)
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have h2 : ∑ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else (D x p q - A.delTable x p q) ^ 2)
      ≤ (ϱ * ℓ) ^ 2 * ((K : ℝ) * b) := by
    have h3 : ∀ p q : Pt K b, (if p.1 = q.1 then 0 else (D x p q - A.delTable x p q) ^ 2) ≤ (ϱ * ℓ) ^ 2 / ((K : ℝ) * b) := by
      intro p q
      split_ifs with hpq
      · positivity
      · rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) (H.table x hx hN p q hpq) 2).trans (le_of_eq ?_)
        rw [div_pow, Real.sq_sqrt hn.le]
    refine (Finset.sum_le_sum fun p _ => Finset.sum_le_card_nsmul _ _ _ fun q _ => h3 p q).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ]
    simp only [Pt, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    field_simp
  have h4 := abs_Qform_center_sub_le hn hb (A.delTable x) (D x) hℓ0 (by positivity : 0 ≤ ϱ * ℓ)
    (T.sum_delTable_sq_le hK hb (by rw [hT]; exact hx)) h2
  have e1 : F.Dhat x + Qform (center (D x)) - A.Vhat x
      = (F.Dhat x - A.Dhat x) + (Qform (center (D x)) - Qform (center (A.delTable x))) := by
    unfold CVArray.Vhat; ring
  rw [e1]
  refine (abs_add_le _ _).trans ((add_le_add h1 h4).trans ?_)
  have h5 : ϱ ^ 2 ≤ ϱ := by nlinarith
  have h6 : ϱ ≤ ℓ ^ 2 * ϱ := le_mul_of_one_le_left hϱ hℓ2
  have h7 := mul_le_mul_of_nonneg_left h6 (abs_nonneg A₀)
  have h8 := mul_le_mul_of_nonneg_left h5 (sq_nonneg ℓ)
  nlinarith

/-- The reference learner inherits a lower bound for its variance. -/
theorem Close.nondeg_ref (H : Close P F A G N D A₀ c₀ Cω ℓ ϱ ε₁) (hK : 2 ≤ K) (hb : 2 ≤ b)
    (hsmall : K * (ϱ ^ 2 + (2 * |A₀|) ^ 2 * (Cω / ((K : ℝ) * b) ^ 8 + ε₁)) ≤ c₀ / 6) : c₀ ≤ A.s2 P := by
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hF' : ∀ x k ζ, |F.f x k ζ| ≤ |A₀| := fun x k ζ => (H.bddF x k ζ).trans (le_abs_self _)
  have hA' : ∀ x k B ζ, |A.φ x k B ζ| ≤ |A₀| := fun x k B ζ => (H.bddA x k B ζ).trans (le_abs_self _)
  have h1 := ((F.gap A).integral_stat_sq_le P hK hb (by positivity) H.gap_le H.measG H.measN H.probG H.probN
    (fun x hx k hk i => H.loss x hx k hk i)).trans hsmall
  have bF := F.bm_stat P hF'
  have bg := (F.gap A).bm_stat P H.gap_le
  have e1 : ∫ x, (√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)) ^ 2 ∂sampleLaw K b P = A.s2 P := by
    unfold CVArray.s2
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show (√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)) ^ 2 = (K : ℝ) * b * (A.Rhat x - A.Rbar P x) ^ 2
    rw [mul_pow, Real.sq_sqrt hn.le]
  have bA : BM fun x => √((K : ℝ) * b) * (A.Rhat x - A.Rbar P x) := by
    have e : (fun x => √((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)) = fun x => F.stat P x - (F.gap A).stat P x := by
      funext x; rw [F.stat_gap A P hF' hA' x]; ring
    rw [e]; exact bF.sub bg
  have h2 : ∫ x, F.stat P x ^ 2 ∂sampleLaw K b P
      ≤ 3 / 2 * A.s2 P + 3 * ∫ x, (F.gap A).stat P x ^ 2 ∂sampleLaw K b P := by
    rw [← e1, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((bA.pow 2).const_mul _).integrable ((bg.pow 2).const_mul _).integrable]
    refine integral_mono (bF.pow 2).integrable (((bA.pow 2).const_mul _).add ((bg.pow 2).const_mul _)).integrable fun x => ?_
    show F.stat P x ^ 2 ≤ 3 / 2 * (√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)) ^ 2 + 3 * (F.gap A).stat P x ^ 2
    have e2 : F.stat P x = √((K : ℝ) * b) * (A.Rhat x - A.Rbar P x) + (F.gap A).stat P x := by
      rw [F.stat_gap A P hF' hA' x]; ring
    rw [e2]
    nlinarith [sq_nonneg (√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x) - 2 * (F.gap A).stat P x)]
  have h3 := H.nondeg
  linarith

end

/-- Elementary sizes. -/
theorem size_facts {K b : ℕ} (hK : 2 ≤ K) (hb : 2 ≤ b) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (Cω : ℝ) :
    1 / √((K : ℝ) * b) ≤ ℓ ^ 4 / √((K : ℝ) * b)
    ∧ Real.exp (-(2 * Real.log (Real.exp 1 * ((K : ℝ) * b)))) ≤ ℓ ^ 4 / √((K : ℝ) * b)
    ∧ Cω / ((K : ℝ) * b) ^ 8 ≤ |Cω| * (ℓ ^ 4 / √((K : ℝ) * b))
    ∧ (K : ℝ) * b * (Cω / ((K : ℝ) * b) ^ 8) ≤ |Cω| * (ℓ ^ 4 / √((K : ℝ) * b)) := by
  have hn4 := four_le_size hK hb
  have hn : 0 < (K : ℝ) * b := by linarith
  have hs := Real.sqrt_pos.mpr hn
  set n := (K : ℝ) * b with hnd
  have hsn : √n ≤ n := by rw [Real.sqrt_le_left hn.le]; nlinarith
  have h1 : 1 / √n ≤ ℓ ^ 4 / √n := div_le_div_of_nonneg_right (one_le_pow₀ hℓ) hs.le
  have h2 : ∀ m : ℕ, m ≠ 0 → 1 / n ^ m ≤ 1 / √n := fun m hm =>
    one_div_le_one_div_of_le hs (hsn.trans (le_self_pow₀ (by linarith) hm))
  refine ⟨h1, ?_, ?_, ?_⟩
  · have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h3 : Real.exp (-(2 * Real.log (Real.exp 1 * n))) = 1 / (Real.exp 1 * n) ^ 2 := by
      rw [Real.exp_neg, mul_comm, ← Real.rpow_def_of_pos (by positivity), one_div]
      norm_num
    rw [h3]
    refine le_trans ?_ ((h2 1 (by norm_num)).trans h1)
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h4 : n ≤ Real.exp 1 * n := le_mul_of_one_le_left hn.le he
    nlinarith
  · calc Cω / n ^ 8 ≤ |Cω| / n ^ 8 := by gcongr; exact le_abs_self _
      _ = |Cω| * (1 / n ^ 8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((h2 8 (by norm_num)).trans h1) (abs_nonneg _)
  · calc n * (Cω / n ^ 8) = Cω / n ^ 7 := by field_simp
      _ ≤ |Cω| / n ^ 7 := by gcongr; exact le_abs_self _
      _ = |Cω| * (1 / n ^ 7) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((h2 7 (by norm_num)).trans h1) (abs_nonneg _)

/-- The sum of all error terms in the comparison. -/
theorem compare_sum_le {K C₁ C₂ W c1 c2 κi u v ε₁ ex w1 w2 a : ℝ} (hK : 0 ≤ K) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂)
    (hW : 0 ≤ W) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hκ : 0 ≤ κi) (hu : 0 ≤ u) (hv : 0 ≤ v) (hε : 0 ≤ ε₁) (hex : ex ≤ u)
    (hw1 : w1 ≤ W * u) (hw2 : w2 ≤ W * u) (ha : a ≤ c1 * (u + v)) :
    C₁ * u + C₂ * u + (w1 + K * (ε₁ + 2 * ex + w2)) + a + C₂ * u + (w1 + K * ε₁) + c2 * v
      ≤ (C₁ + 2 * C₂ + 2 * W + K * (4 + W) + c1 + c2 + κi) * (u + v + ε₁) := by
  have h3 : K * (ε₁ + 2 * ex + w2) ≤ K * (ε₁ + 2 * u + W * u) := mul_le_mul_of_nonneg_left (by linarith) hK
  have h4 : C₁ * u + C₂ * u + (w1 + K * (ε₁ + 2 * ex + w2)) + a + C₂ * u + (w1 + K * ε₁) + c2 * v
      ≤ C₁ * u + C₂ * u + (W * u + K * (ε₁ + 2 * u + W * u)) + c1 * (u + v) + C₂ * u + (W * u + K * ε₁) + c2 * v := by
    linarith
  refine h4.trans ?_
  have e : (C₁ + 2 * C₂ + 2 * W + K * (4 + W) + c1 + c2 + κi) * (u + v + ε₁)
      = (C₁ * u + C₂ * u + (W * u + K * (ε₁ + 2 * u + W * u)) + c1 * (u + v) + C₂ * u + (W * u + K * ε₁) + c2 * v)
        + (C₁ * (v + ε₁) + 2 * C₂ * (v + ε₁) + 2 * W * (v + ε₁) + K * (4 * v + 2 * u + 2 * ε₁) + K * W * (v + ε₁) + c1 * ε₁
          + c2 * (u + ε₁) + κi * (u + v + ε₁)) := by ring
  rw [e]
  exact le_add_of_nonneg_right (by positivity)

end Freeze
