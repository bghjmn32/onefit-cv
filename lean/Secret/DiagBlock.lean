import Secret.MomentIds
import Secret.RawLaw
import PriceLean.Moment
/-! # Diagonal terms of the error variance

Block `k` of the sample is independent of the output weights of fold `k`. So for every choice of
the hidden constants `E Y_k² = E |w_k|² / K`, with both sides finite. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_self_nonneg measurable_dot₂)
open PriceOfTable (AllLp)
open scoped ENNReal NNReal

namespace Secret
variable {K b d : ℕ}

/-- The first sample with block `k` replaced by block `k` of the second sample. -/
def mix (k : Fin K) (q : (Pt K b → Raw d) × (Pt K b → Raw d)) : Pt K b → Raw d := fun p => if p.1 = k then q.2 p else q.1 p

/-- Replacing one block by an independent copy keeps the law of the sample. -/
theorem mp_mix (k : Fin K) : MeasurePreserving (mix (b := b) (d := d) k)
    ((sampleLaw K b (pop 0)).prod (sampleLaw K b (pop 0))) (sampleLaw K b (pop 0)) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow (Raw d) (Raw d) (Pt K b) (fun _ => pop 0) (fun _ => pop 0)).symm
  have h2 : ∀ p : Pt K b, MeasurePreserving (fun z : Raw d × Raw d => if p.1 = k then z.2 else z.1)
      ((pop (0 : Fin d → ℝ)).prod (pop 0)) (pop 0) := fun p => by
    by_cases h : p.1 = k
    · simp only [h, ite_true]; exact measurePreserving_snd
    · simp only [h, ite_false]; exact measurePreserving_fst
  exact (measurePreserving_pi _ _ h2).comp h1

/-- The output weights of fold `k` do not read block `k`. -/
theorem wh0_congr (hard : Bool) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (k : Fin K) {ξ ξ' : Pt K b → Raw d}
    (e : ∀ p : Pt K b, p.1 ≠ k → ξ p = ξ' p) : wh0 hard e0 κ h ξ k = wh0 hard e0 κ h ξ' k := by
  have hs : ∀ s ∈ GDSpec.trainPts k (∅ : Finset (Pt K b)), shift h.2 ξ s = shift h.2 ξ' s := fun s hs => by
    have h1 : s.1 ≠ k := by simpa [GDSpec.trainPts] using hs
    unfold shift; rw [e s h1]
  have ha : avec (shift h.2 ξ) k = avec (shift h.2 ξ') k := by
    funext j; unfold avec
    rw [Finset.sum_congr rfl fun s h' => by rw [hs s h']]
  funext j
  unfold wh0 wvec
  rw [ha, Finset.sum_congr rfl fun s h' => by rw [hs s h']]

theorem sum_own_block (k : Fin K) (F : Pt K b × Fin d → ℝ) :
    ∑ q : Pt K b × Fin d, (if q.1.1 = k then F q else 0) = ∑ i : Fin b, ∑ j, F ((k, i), j) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For fixed weights `w`, the scaled block sum in direction `w` has second moment `|w|² / K`. -/
theorem lint_xib (hK : 1 ≤ K) (hb : 1 ≤ b) (k : Fin K) (w : Fin d → ℝ) :
    ∫⁻ ξ : Pt K b → Raw d, ENNReal.ofReal (dot (xib ξ k) w ^ 2) ∂sampleLaw K b (pop 0) = ENNReal.ofReal (dot w w / K) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  set r : ℝ := (√((K : ℝ) * b))⁻¹ with hr
  have hrr : r * r = ((K : ℝ) * b)⁻¹ := by rw [hr, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  set c : Sx K b d → ℝ := Sum.elim (fun q => if q.1.1 = k then r * w q.2 else 0) fun _ => 0 with hc
  have e1 : ∀ y : Sx K b d → ℝ, dot (xib (smp y) k) w = dot c y := fun y => by
    have h1 : dot c y = ∑ q : Pt K b × Fin d, if q.1.1 = k then r * w q.2 * y (Sum.inl q) else 0 := by
      simp only [dot, hc, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, ite_mul]
    rw [h1, sum_own_block k fun q => r * w q.2 * y (Sum.inl q), Finset.sum_comm]
    unfold dot xib smp
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hr]; ring
  have e2 : dot c c = dot w w / K := by
    have h1 : dot c c = ∑ q : Pt K b × Fin d, if q.1.1 = k then r * r * (w q.2 * w q.2) else 0 := by
      simp only [dot, hc, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    rw [h1, sum_own_block k fun q => r * r * (w q.2 * w q.2)]
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hrr]
    unfold dot
    field_simp
  have m1 : Measurable fun ξ : Pt K b → Raw d => ENNReal.ofReal (dot (xib ξ k) w ^ 2) :=
    ((measurable_dot₂ (measurable_xib k) measurable_const).pow_const 2).ennreal_ofReal
  rw [sample_gs, lintegral_map m1 measurable_smp]
  simp only [e1]
  rw [lint_sq, e2]

theorem measurable_Yk1 (hard : Bool) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (k : Fin K) :
    Measurable fun ξ : Pt K b → Raw d => Yk hard e0 κ h ξ k := by
  have m1 : Measurable fun ξ : Pt K b → Raw d => (h, ξ) := measurable_const.prodMk measurable_id
  have m2 := (measurable_Yk (K := K) (b := b) (d := d) hard e0 κ k).comp m1
  simp only [Function.comp_def] at m2
  exact m2

/-- The identity for the diagonal terms, as extended integrals. -/
theorem lint_Yk (hK : 1 ≤ K) (hb : 1 ≤ b) (hard : Bool) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (k : Fin K) :
    ∫⁻ ξ : Pt K b → Raw d, ENNReal.ofReal (Yk hard e0 κ h ξ k ^ 2) ∂sampleLaw K b (pop 0)
      = ∫⁻ ξ : Pt K b → Raw d, ENNReal.ofReal (dot (wh0 hard e0 κ h ξ k) (wh0 hard e0 κ h ξ k) / K) ∂sampleLaw K b (pop 0) := by
  have mY := measurable_Yk1 (b := b) hard e0 κ h k
  have m : Measurable fun ξ : Pt K b → Raw d => ENNReal.ofReal (Yk hard e0 κ h ξ k ^ 2) := (mY.pow_const 2).ennreal_ofReal
  have m2 : Measurable fun q : (Pt K b → Raw d) × (Pt K b → Raw d) => ENNReal.ofReal (Yk hard e0 κ h (mix k q) k ^ 2) :=
    m.comp (mp_mix k).measurable
  have e : ∀ ξ ξ' : Pt K b → Raw d, Yk hard e0 κ h (mix k (ξ, ξ')) k = dot (xib ξ' k) (wh0 hard e0 κ h ξ k) := fun ξ ξ' => by
    have h1 : wh0 hard e0 κ h (mix k (ξ, ξ')) k = wh0 hard e0 κ h ξ k := wh0_congr hard e0 κ h k fun p hp => by simp [mix, hp]
    have h2 : xib (mix k (ξ, ξ')) k = xib ξ' k := by funext j; simp [xib, mix]
    unfold Yk; rw [h1, h2]
  rw [← (mp_mix k).lintegral_comp m, lintegral_prod _ m2.aemeasurable]
  refine lintegral_congr fun ξ => ?_
  simp only [e]
  exact lint_xib hK hb k _

/-! ### Every coordinate of the output weights has moments of all orders -/

theorem allLp_prod {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset ι) {f : ι → Ω → ℝ}
    (h : ∀ i ∈ s, AllLp (f i) μ) : AllLp (fun x => ∏ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AllLp.const (μ := μ) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem allLp_dot {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → Fin d → ℝ}
    (hf : ∀ i, AllLp (fun ω => f ω i) μ) (hg : ∀ i, AllLp (fun ω => g ω i) μ) : AllLp (fun ω => dot (f ω) (g ω)) μ :=
  AllLp.sum _ fun i _ => (hf i).mul (hg i)

/-- The secret term, for fixed hidden constants, is a polynomial of its random arguments. -/
theorem allLp_sec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hard : Bool) (e0 : ℝ) (κ : ℕ) (h : Secrets K d)
    {z : Ω → Raw d} {a : Ω → Fin d → ℝ} (w : Fin d → ℝ) (h1 : ∀ i, AllLp (fun ω => (z ω).1 i) μ)
    (h2 : ∀ i, AllLp (fun ω => (z ω).2 i) μ) (ha : ∀ i, AllLp (fun ω => a ω i) μ) :
    AllLp (fun ω => sec hard e0 κ h (z ω) (a ω) w) μ := by
  have hs : ∀ (s m : Fin K) (i : Fin d), AllLp (fun ω => slot (a ω) w s m i) μ := fun s m i => by
    simp only [slot_apply]
    split_ifs
    · exact AllLp.const _
    · exact ha i
  have t1 : ∀ s : Fin K, AllLp (fun ω => tform h.1 (tagOf hard s) (slot (a ω) w s)) μ := fun s =>
    (AllLp.sum _ fun J _ => (allLp_prod _ fun m _ => hs s m (J m)).const_mul _).const_mul _
  have t2 : AllLp (fun ω => form0 h.1 w (a ω)) μ :=
    (AllLp.sum _ fun i _ => AllLp.sum _ fun j _ => ((ha j).const_mul (w i)).const_mul _).const_mul _
  have t3 : AllLp (fun ω => form1 h.1 (z ω).2 (a ω)) μ :=
    (AllLp.sum _ fun i _ => AllLp.sum _ fun j _ => ((h2 i).mul (ha j)).const_mul _).const_mul _
  have t4 : AllLp (fun ω => dot (z ω).1 w) μ := allLp_dot h1 fun i => AllLp.const _
  have t5 : AllLp (fun ω => dot (sig h.1) (a ω)) μ := allLp_dot (fun i => AllLp.const _) ha
  have t6 : AllLp (fun _ : Ω => dot (meanOf h.2) w) μ := AllLp.const _
  unfold sec
  exact ((((AllLp.sum _ fun s _ => t1 s).const_mul _).const_mul _).add (t2.const_mul _)).add ((t3.mul t4).const_mul _)
    |>.add ((t5.mul t6).const_mul _)

theorem allLp_x1 (v : Fin d → ℝ) (p : Pt K b) (j : Fin d) :
    AllLp (fun ξ : Pt K b → Raw d => (shift v ξ p).1 j) (sampleLaw K b (pop 0)) := by
  have m : MeasurePreserving (fun ξ : Pt K b → Raw d => (ξ p).1 j) (sampleLaw K b (pop 0)) (gaussianReal 0 1) :=
    ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j).comp
      (measurePreserving_fst (μ := gs (Fin d)) (ν := gs (Fin d)))).comp (measurePreserving_eval (fun _ : Pt K b => pop (0 : Fin d → ℝ)) p)
  exact (AllLp.const _).add (PriceOfTable.allLp_id.comp m)

theorem allLp_x2 (v : Fin d → ℝ) (p : Pt K b) (j : Fin d) :
    AllLp (fun ξ : Pt K b → Raw d => (shift v ξ p).2 j) (sampleLaw K b (pop 0)) := by
  have m : MeasurePreserving (fun ξ : Pt K b → Raw d => (ξ p).2 j) (sampleLaw K b (pop 0)) (gaussianReal 0 1) :=
    ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j).comp
      (measurePreserving_snd (μ := gs (Fin d)) (ν := gs (Fin d)))).comp (measurePreserving_eval (fun _ : Pt K b => pop (0 : Fin d → ℝ)) p)
  exact PriceOfTable.allLp_id.comp m

/-- For fixed hidden constants, every coordinate of the output weights has all moments. -/
theorem allLp_wh0 (hard : Bool) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (k : Fin K) (j : Fin d) :
    AllLp (fun ξ : Pt K b → Raw d => wh0 hard e0 κ h ξ k j) (sampleLaw K b (pop 0)) := by
  have ha : ∀ i, AllLp (fun ξ : Pt K b → Raw d => avec (shift h.2 ξ) k i) (sampleLaw K b (pop 0)) := fun i =>
    (AllLp.sum _ fun s _ => allLp_x1 h.2 s i).const_mul _
  exact (AllLp.sum _ fun s _ => allLp_sec hard e0 κ h (Pi.single j 1) (allLp_x1 h.2 s) (allLp_x2 h.2 s) ha).const_mul _

theorem integrable_len (hard : Bool) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (k : Fin K) :
    Integrable (fun ξ : Pt K b → Raw d => dot (wh0 hard e0 κ h ξ k) (wh0 hard e0 κ h ξ k)) (sampleLaw K b (pop 0)) :=
  (allLp_dot (allLp_wh0 hard e0 κ h k) (allLp_wh0 hard e0 κ h k)).integrable

/-- **The diagonal block.** -/
theorem diagBlock : DiagBlock := by
  intro K b d hK hb _ hard e0 κ h k
  have hi := integrable_len (b := b) hard e0 κ h k
  have mY := measurable_Yk1 (b := b) hard e0 κ h k
  have hl := lint_Yk (b := b) (by omega) hb hard e0 κ h k
  have h0 : ∀ ξ : Pt K b → Raw d, 0 ≤ dot (wh0 hard e0 κ h ξ k) (wh0 hard e0 κ h ξ k) / K := fun ξ =>
    div_nonneg (dot_self_nonneg _) (Nat.cast_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (ae_of_all _ h0)] at hl
  have hY2 : Integrable (fun ξ : Pt K b → Raw d => Yk hard e0 κ h ξ k ^ 2) (sampleLaw K b (pop 0)) :=
    ⟨(mY.pow_const 2).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _), hl]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨(memLp_two_iff_integrable_sq mY.aestronglyMeasurable).2 hY2, hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hY2 (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg h0), integral_div] at hl
  exact hl

end Secret
