import CVNet.Unbounded.Refit
import CVNet.Reading.OneSign
/-! # Quadratic forms of the table and their truncation errors -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

section
variable {K b : ℕ}

/-- Keeps only the columns of the sources. -/
noncomputable def msk (a : Fin K → Finset (Fin b)) (D : Pt K b → Pt K b → ℝ) (f : Pt K b × Pt K b) : ℝ :=
  if f.2.2 ∈ a f.2.1 then D f.1 f.2 else 0

theorem msk_of_mem {a : Fin K → Finset (Fin b)} {D : Pt K b → Pt K b → ℝ} {l : Fin K} {j : Fin b} (hj : j ∈ a l) (p : Pt K b) :
    msk a D (p, (l, j)) = D p (l, j) := ite_eq_left hj

theorem center_congr {T T' : Pt K b → Pt K b → ℝ} {q : Pt K b} (h : ∀ p, T p q = T' p q) (p : Pt K b) :
    center T p q = center T' p q := by
  unfold center; simp only [h]

theorem center_msk {a : Fin K → Finset (Fin b)} (D : Pt K b → Pt K b → ℝ) {l : Fin K} {j : Fin b} (hj : j ∈ a l) (p : Pt K b) :
    center (fun i j => msk a D (i, j)) p (l, j) = center D p (l, j) :=
  center_congr (T := fun i j => msk a D (i, j)) (T' := D) (q := (l, j)) (fun p => msk_of_mem hj p) p

theorem abs_sg (e : Bool) : |sg e| = 1 := by unfold sg; split_ifs <;> simp

/-- The version without signs, as a function of the table. -/
noncomputable def Fdet (h : ℕ) (a : Fin K → Finset (Fin b)) (v : Pt K b × Pt K b → ℝ) : ℝ := chatOf h a fun i j => v (i, j)

/-- The version with one sign per source, as a function of the table. -/
noncomputable def Fsign (h : ℕ) (a : Fin K → Finset (Fin b)) (e : PairSigns K b) (v : Pt K b × Pt K b → ℝ) : ℝ :=
  chatSignOf h a e fun i j => v (i, j)

theorem Fdet_msk (h : ℕ) (a : Fin K → Finset (Fin b)) (D : Pt K b → Pt K b → ℝ) : Fdet h a (msk a D) = chatOf h a D := by
  unfold Fdet chatOf
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  split_ifs
  · rfl
  · refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [center_msk D hj, center_msk D hi]

theorem Fsign_msk (h : ℕ) (a : Fin K → Finset (Fin b)) (e : PairSigns K b) (D : Pt K b → Pt K b → ℝ) :
    Fsign h a e (msk a D) = chatSignOf h a e D := by
  have h1 : ∀ k l : Fin K, (if k = l then 0 else ∑ i ∈ a k,
      (∑ j ∈ a l, sg (e k (l, j)) * center (fun i j => msk a D (i, j)) (k, i) (l, j))
        * (∑ j ∈ a l, sg (e k (l, j)) * center (fun i j => msk a D (i, j)) (l, j) (k, i)) : ℝ)
      = if k = l then 0 else ∑ i ∈ a k, (∑ j ∈ a l, sg (e k (l, j)) * center D (k, i) (l, j))
        * (∑ j ∈ a l, sg (e k (l, j)) * center D (l, j) (k, i)) := by
    intro k l
    by_cases hkl : k = l
    · rw [ite_eq_left hkl, ite_eq_left hkl]
    · rw [ite_eq_right hkl, ite_eq_right hkl]
      refine sum_congr rfl fun i hi => ?_
      have e1 : ∑ j ∈ a l, sg (e k (l, j)) * center (fun i j => msk a D (i, j)) (k, i) (l, j)
          = ∑ j ∈ a l, sg (e k (l, j)) * center D (k, i) (l, j) := sum_congr rfl fun j hj => by rw [center_msk D hj]
      have e2 : ∑ j ∈ a l, sg (e k (l, j)) * center (fun i j => msk a D (i, j)) (l, j) (k, i)
          = ∑ j ∈ a l, sg (e k (l, j)) * center D (l, j) (k, i) := sum_congr rfl fun j _ => by rw [center_msk D hi]
      rw [e1, e2]
  unfold Fsign chatSignOf
  simp only [h1]

theorem coef_le (hK : 1 ≤ K) (hb : 2 ≤ b) {h : ℕ} (hh : 1 ≤ h) (hhb : h ≤ b) {S B : ℝ} (hB : 0 ≤ B)
    (hS : |S| ≤ (K : ℝ) * ((K : ℝ) * ((h : ℝ) ^ 3 * B))) :
    |(b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) * S| ≤ ((K : ℝ) * b) ^ 2 * B := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hb1 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hhb1 : (h : ℝ) ≤ b := by exact_mod_cast hhb
  have h0 : 0 ≤ (b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) := by positivity
  rw [abs_mul, abs_of_nonneg h0]
  refine (mul_le_mul_of_nonneg_left hS h0).trans ?_
  have e : (b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) * ((K : ℝ) * ((K : ℝ) * ((h : ℝ) ^ 3 * B))) = (K : ℝ) * b * h * B := by
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hB
  have h1 : (h : ℝ) ≤ (K : ℝ) * b := by nlinarith
  calc (K : ℝ) * b * h ≤ (K : ℝ) * b * ((K : ℝ) * b) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

theorem quad_Fdet (hK : 1 ≤ K) (hb : 2 ≤ b) {h : ℕ} (hh : 1 ≤ h) (hhb : h ≤ b) {a : Fin K → Finset (Fin b)}
    (ha : ∀ l, (a l).card = h) : Quad (Fdet h a) (4 * ((K : ℝ) * b) ^ 2) where
  nonneg := by positivity
  hom t v := by
    unfold Fdet chatOf
    have h1 : ∀ p q, center (fun i j => t * v (i, j)) p q = t * center (fun i j => v (i, j)) p q := fun p q =>
      center_smul t (fun i j => v (i, j)) p q
    have h3 : ∀ k l : Fin K, (if k = l then 0 else ∑ i ∈ a k, ∑ j ∈ a l,
        t * center (fun i j => v (i, j)) (k, i) (l, j) * (t * center (fun i j => v (i, j)) (l, j) (k, i)) : ℝ)
        = t ^ 2 * (if k = l then 0 else ∑ i ∈ a k, ∑ j ∈ a l,
          center (fun i j => v (i, j)) (k, i) (l, j) * center (fun i j => v (i, j)) (l, j) (k, i)) := by
      intro k l
      split_ifs
      · rw [mul_zero]
      · rw [Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact sum_congr rfl fun j _ => by ring
    simp only [h1, h3, ← Finset.mul_sum]
    ring
  le v U hU hv := by
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hc : ∀ p q, |center (fun i j => v (i, j)) p q| ≤ 2 * U := fun p q => abs_center_le hb q (fun p => hv (p, q)) p
    have h1 : ∀ k l : Fin K, |(if k = l then 0 else ∑ i ∈ a k, ∑ j ∈ a l,
        center (fun i j => v (i, j)) (k, i) (l, j) * center (fun i j => v (i, j)) (l, j) (k, i) : ℝ)| ≤ (h : ℝ) ^ 3 * (4 * U ^ 2) := by
      intro k l
      split_ifs
      · rw [abs_zero]; positivity
      · have h2 : ∀ i ∈ a k, |∑ j ∈ a l, center (fun i j => v (i, j)) (k, i) (l, j) * center (fun i j => v (i, j)) (l, j) (k, i)|
            ≤ h * (2 * U * (2 * U)) := fun i _ => by
          have h3 := abs_sum_le_card (a l) (f := fun j => center (fun i j => v (i, j)) (k, i) (l, j) * center (fun i j => v (i, j)) (l, j) (k, i))
            (c := 2 * U * (2 * U)) fun j _ => by
              rw [abs_mul]; exact mul_le_mul (hc _ _) (hc _ _) (abs_nonneg _) (by positivity)
          rwa [ha l] at h3
        have h4 := abs_sum_le_card (a k) h2
        rw [ha k] at h4
        refine h4.trans ?_
        have h5 : (h : ℝ) ^ 2 ≤ (h : ℝ) ^ 3 := pow_le_pow_right₀ hh1 (by norm_num)
        calc (h : ℝ) * (h * (2 * U * (2 * U))) = (h : ℝ) ^ 2 * (4 * U ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)
    have h6 := coef_le (S := ∑ k : Fin K, ∑ l : Fin K, if k = l then 0 else ∑ i ∈ a k, ∑ j ∈ a l,
        center (fun i j => v (i, j)) (k, i) (l, j) * center (fun i j => v (i, j)) (l, j) (k, i)) (B := 4 * U ^ 2) hK hb hh hhb (by positivity) (by
      have h7 := abs_sum_le_card (univ : Finset (Fin K)) fun k _ => abs_sum_le_card (univ : Finset (Fin K)) fun l _ => h1 k l
      rwa [Finset.card_univ, Fintype.card_fin] at h7)
    refine h6.trans (le_of_eq (by ring))

theorem quad_Fsign (hK : 1 ≤ K) (hb : 2 ≤ b) {h : ℕ} (hh : 1 ≤ h) (hhb : h ≤ b) {a : Fin K → Finset (Fin b)}
    (ha : ∀ l, (a l).card = h) (e : PairSigns K b) : Quad (Fsign h a e) (4 * ((K : ℝ) * b) ^ 2) where
  nonneg := by positivity
  hom t v := by
    unfold Fsign chatSignOf
    have h1 : ∀ p q, center (fun i j => t * v (i, j)) p q = t * center (fun i j => v (i, j)) p q := fun p q =>
      center_smul t (fun i j => v (i, j)) p q
    have h2 : ∀ (l : Fin K) (f g : Fin b → ℝ), ∑ j ∈ a l, g j * (t * f j) = t * ∑ j ∈ a l, g j * f j := fun l f g => by
      rw [Finset.mul_sum]; exact sum_congr rfl fun j _ => by ring
    have h3 : ∀ k l : Fin K, (if k = l then 0 else ∑ i ∈ a k,
        (∑ j ∈ a l, sg (e k (l, j)) * (t * center (fun i j => v (i, j)) (k, i) (l, j)))
          * (∑ j ∈ a l, sg (e k (l, j)) * (t * center (fun i j => v (i, j)) (l, j) (k, i))) : ℝ)
        = t ^ 2 * (if k = l then 0 else ∑ i ∈ a k,
          (∑ j ∈ a l, sg (e k (l, j)) * center (fun i j => v (i, j)) (k, i) (l, j))
            * (∑ j ∈ a l, sg (e k (l, j)) * center (fun i j => v (i, j)) (l, j) (k, i))) := by
      intro k l
      split_ifs
      · rw [mul_zero]
      · rw [Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [h2 l (fun j => center (fun i j => v (i, j)) (k, i) (l, j)) (fun j => sg (e k (l, j))),
          h2 l (fun j => center (fun i j => v (i, j)) (l, j) (k, i)) (fun j => sg (e k (l, j)))]
        ring
    simp only [h1, h3, ← Finset.mul_sum]
    ring
  le v U hU hv := by
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hc : ∀ p q, |center (fun i j => v (i, j)) p q| ≤ 2 * U := fun p q => abs_center_le hb q (fun p => hv (p, q)) p
    have h0 : ∀ (k l : Fin K) (f : Fin b → ℝ), (∀ j, |f j| ≤ 2 * U) → |∑ j ∈ a l, sg (e k (l, j)) * f j| ≤ h * (2 * U) := fun k l f hf => by
      have h3 := abs_sum_le_card (a l) (f := fun j => sg (e k (l, j)) * f j) (c := 2 * U) fun j _ => by
        rw [abs_mul, abs_sg, one_mul]; exact hf j
      rwa [ha l] at h3
    have h1 : ∀ k l : Fin K, |(if k = l then 0 else ∑ i ∈ a k,
        (∑ j ∈ a l, sg (e k (l, j)) * center (fun i j => v (i, j)) (k, i) (l, j))
          * (∑ j ∈ a l, sg (e k (l, j)) * center (fun i j => v (i, j)) (l, j) (k, i)) : ℝ)| ≤ (h : ℝ) ^ 3 * (4 * U ^ 2) := by
      intro k l
      split_ifs
      · rw [abs_zero]; positivity
      · have h4 := abs_sum_le_card (a k) (f := fun i => (∑ j ∈ a l, sg (e k (l, j)) * center (fun i j => v (i, j)) (k, i) (l, j))
          * (∑ j ∈ a l, sg (e k (l, j)) * center (fun i j => v (i, j)) (l, j) (k, i))) (c := h * (2 * U) * (h * (2 * U))) fun i _ => by
            rw [abs_mul]
            exact mul_le_mul (h0 k l _ fun j => hc _ _) (h0 k l _ fun j => hc _ _) (abs_nonneg _) (by positivity)
        rw [ha k] at h4
        exact h4.trans (le_of_eq (by ring))
    have h6 := coef_le (S := ∑ k : Fin K, ∑ l : Fin K, if k = l then 0 else ∑ i ∈ a k,
        (∑ j ∈ a l, sg (e k (l, j)) * center (fun i j => v (i, j)) (k, i) (l, j))
          * (∑ j ∈ a l, sg (e k (l, j)) * center (fun i j => v (i, j)) (l, j) (k, i))) (B := 4 * U ^ 2) hK hb hh hhb (by positivity) (by
      have h7 := abs_sum_le_card (univ : Finset (Fin K)) fun k _ => abs_sum_le_card (univ : Finset (Fin K)) fun l _ => h1 k l
      rwa [Finset.card_univ, Fintype.card_fin] at h7)
    refine h6.trans (le_of_eq (by ring))

section
variable {Ω : Type*} [MeasurableSpace Ω] {D : Ω → Pt K b → Pt K b → ℝ}

theorem measurable_msk (a : Fin K → Finset (Fin b)) (h : ∀ i j, Measurable fun x => D x i j) (f : Pt K b × Pt K b) :
    Measurable fun x => msk a (D x) f := by
  unfold msk; split_ifs
  · exact h f.1 f.2
  · exact measurable_const

theorem measurable_Fdet (h : ℕ) (a : Fin K → Finset (Fin b)) (hD : ∀ i j, Measurable fun x => D x i j) :
    Measurable fun x => Fdet h a (msk a (D x)) := by
  unfold Fdet chatOf
  have hc : ∀ p q, Measurable fun x => center (fun i j => msk a (D x) (i, j)) p q := fun p q =>
    measurable_center q (fun p => measurable_msk a hD (p, q)) p
  refine (Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun l _ => ?_).const_mul _
  split_ifs
  · exact measurable_const
  · exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => (hc _ _).mul (hc _ _)

theorem measurable_Fsign (h : ℕ) (a : Fin K → Finset (Fin b)) (e : PairSigns K b) (hD : ∀ i j, Measurable fun x => D x i j) :
    Measurable fun x => Fsign h a e (msk a (D x)) := by
  unfold Fsign chatSignOf
  have hc : ∀ p q, Measurable fun x => center (fun i j => msk a (D x) (i, j)) p q := fun p q =>
    measurable_center q (fun p => measurable_msk a hD (p, q)) p
  refine (Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun l _ => ?_).const_mul _
  split_ifs
  · exact measurable_const
  · exact Finset.measurable_fun_sum _ fun i _ => (Finset.measurable_fun_sum _ fun j _ => (hc _ _).const_mul _).mul
      (Finset.measurable_fun_sum _ fun j _ => (hc _ _).const_mul _)

end

theorem srcMean_tr {h : ℕ} (hb : h ≤ b) {f g : (Fin K → Finset (Fin b)) → ℝ} {E M : ℝ} (H : ∀ a ∈ srcs K b h, f a ≤ E + M * g a) :
    srcMean h f ≤ E + M * srcMean h g := by
  refine (dsg_srcMean_mono H).trans (le_of_eq ?_)
  rw [dsg_srcMean_add, dsg_srcMean_const hb, Pooled.srcMean_eq, Pooled.srcMean_eq, Pooled.avg_const_mul]

theorem signMean_tr {f g : (Pt K b → Bool) → ℝ} {E M : ℝ} (H : ∀ ξ, f ξ ≤ E + M * g ξ) : signMean f ≤ E + M * signMean g := by
  refine (dsg_signMean_mono H).trans (le_of_eq ?_)
  rw [dsg_signMean_add, dsg_signMean_const, dsg_signMean_const_mul]

end

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

/-- `D'` is the table of readings of the cut-off procedure and `D` that of the original one; the
columns of the sources are controlled by `Y`. -/
structure IsCutTab (A : CVArray Z K b) (a : Fin K → Finset (Fin b)) (D D' : (Pt K b → Z) → Pt K b → Pt K b → ℝ) (m : ℝ)
    (Y : (Pt K b → Z) → ℝ) : Prop where
  meas : ∀ i j, Measurable fun x => D x i j
  meas' : ∀ i j, Measurable fun x => D' x i j
  le : ∀ x i j, j.2 ∈ a j.1 → |D x i j| ≤ Y x
  cut_le : ∀ x i j, |m * D' x i j| ≤ cutC * |D x i j|
  cut_eq : ∀ x i j, |A.loss x i ∅| < m → m * D' x i j = D x i j

namespace Env
variable {A A' : CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P] {N J : ℕ} {R m : ℝ} {Y : (Pt K b → Z) → ℝ}

omit [IsProbabilityMeasure P] in
theorem add (E : Env A P N J R Y) {V : (Pt K b → Z) → ℝ} (hV : Measurable V) (h0 : ∀ x, 0 ≤ V x) {R' : ℝ}
    (iV : Integrable (fun x => V x ^ J) (sampleLaw K b P)) (mV : ∫ x, V x ^ J ∂sampleLaw K b P ≤ R') :
    Env A P N J (2 ^ J * (R + R')) fun x => Y x + V x := by
  have h1 : ∀ x, (Y x + V x) ^ J ≤ 2 ^ J * (Y x ^ J + V x ^ J) := fun x => by
    have hY := zero_le_one.trans (E.one_le x)
    have hV0 := h0 x
    rcases le_total (Y x) (V x) with h | h
    · calc (Y x + V x) ^ J ≤ (2 * V x) ^ J := pow_le_pow_left₀ (add_nonneg hY hV0) (by linarith) J
        _ = 2 ^ J * V x ^ J := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hY J)) (by positivity)
    · calc (Y x + V x) ^ J ≤ (2 * Y x) ^ J := pow_le_pow_left₀ (add_nonneg hY hV0) (by linarith) J
        _ = 2 ^ J * Y x ^ J := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hV0 J)) (by positivity)
  have i1 : Integrable (fun x => 2 ^ J * (Y x ^ J + V x ^ J)) (sampleLaw K b P) := (E.intY.add iV).const_mul _
  have i2 : Integrable (fun x => (Y x + V x) ^ J) (sampleLaw K b P) :=
    i1.mono' ((E.meas.add hV).pow_const J).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg (zero_le_one.trans (E.one_le x)) (h0 x)) J)]; exact h1 x)
  exact
    { meas := E.meas.add hV
      one_le := fun x => (E.one_le x).trans (le_add_of_nonneg_right (h0 x))
      loss_le := fun x p B hB => (E.loss_le x p B hB).trans (le_add_of_nonneg_right (h0 x))
      int := E.int
      risk_le := fun x k B hB => (E.risk_le x k B hB).trans (le_add_of_nonneg_right (h0 x))
      intY := i2
      momY := by
        refine (integral_mono i2 i1 h1).trans ?_
        rw [integral_const_mul, integral_add E.intY iV]
        exact mul_le_mul_of_nonneg_left (add_le_add E.momY mV) (by positivity) }

variable {a : Fin K → Finset (Fin b)} {D D' : (Pt K b → Z) → Pt K b → Pt K b → ℝ} {F : (Pt K b × Pt K b → ℝ) → ℝ} {c : ℝ}

omit [IsProbabilityMeasure P] in
theorem abs_msk_le (E : Env A P N J R Y) (T : IsCutTab A a D D' m Y) (x : Pt K b → Z) (f : Pt K b × Pt K b) :
    |msk a (D x) f| ≤ cutC * Y x := by
  have hY := zero_le_one.trans (E.one_le x)
  have hcc := one_le_cutC
  unfold msk; split_ifs with h
  · exact (T.le x f.1 f.2 h).trans (le_mul_of_one_le_left hY hcc)
  · rw [abs_zero]; positivity

omit [IsProbabilityMeasure P] in
theorem abs_msk'_le (E : Env A P N J R Y) (T : IsCutTab A a D D' m Y) (x : Pt K b → Z) (f : Pt K b × Pt K b) :
    |m * msk a (D' x) f| ≤ cutC * Y x := by
  have hY := zero_le_one.trans (E.one_le x)
  have hcc := one_le_cutC
  unfold msk; split_ifs with h
  · exact (T.cut_le x f.1 f.2).trans (mul_le_mul_of_nonneg_left (T.le x f.1 f.2 h) (by linarith))
  · rw [mul_zero, abs_zero]; positivity

omit [IsProbabilityMeasure P] in
theorem tab_err (E : Env A P N J R Y) (hm : 1 ≤ m) (T : IsCutTab A a D D' m Y) (hF : Quad F c) (q : ℕ) (x : Pt K b → Z) :
    |F (msk a (D x)) - m ^ 2 * F (msk a (D' x))| ≤ 2 * c * cutC ^ (q + 2) / m ^ q * Y x ^ (q + 2) := by
  have hY := zero_le_one.trans (E.one_le x)
  have hcc := one_le_cutC
  have heq : cutC * Y x < m → ∀ f, m * msk a (D' x) f = msk a (D x) f := fun h f => by
    unfold msk; split_ifs
    · exact T.cut_eq x f.1 f.2 (lt_of_le_of_lt ((E.loss_le x f.1 ∅ (by simp)).trans (le_mul_of_one_le_left hY hcc)) h)
    · rw [mul_zero]
  refine (hF.diff (by linarith) (by positivity) (E.abs_msk_le T x) (E.abs_msk'_le T x) heq q).trans (le_of_eq ?_)
  rw [mul_pow]; ring

omit [IsProbabilityMeasure P] in
theorem tab_L1 (E : Env A P N J R Y) (hm : 1 ≤ m) (T : IsCutTab A a D D' m Y) (hF : Quad F c)
    (hFm : ∀ G : (Pt K b → Z) → Pt K b → Pt K b → ℝ, (∀ i j, Measurable fun x => G x i j) → Measurable fun x => F (msk a (G x)))
    {q : ℕ} (hJ : q + 2 ≤ J) :
    Integrable (fun x => F (msk a (D x))) (sampleLaw K b P) ∧ Integrable (fun x => F (msk a (D' x))) (sampleLaw K b P) ∧
    ∫ x, |F (msk a (D x)) - m ^ 2 * F (msk a (D' x))| ∂sampleLaw K b P ≤ 2 * c * cutC ^ (q + 2) / m ^ q * R := by
  have hc := hF.nonneg
  have hcc := one_le_cutC
  have hm0 : 0 < m := by linarith
  have hY : ∀ x, 0 ≤ Y x := fun x => zero_le_one.trans (E.one_le x)
  have i1 := (E.int_le (hFm D T.meas) (c := c * cutC ^ 2) (by positivity) (k := 2) (by omega) fun x =>
    (hF.le _ (cutC * Y x) (mul_nonneg (by linarith) (hY x)) (E.abs_msk_le T x)).trans (le_of_eq (by ring))).1
  have i2 := (E.int_le (f := fun x => m ^ 2 * F (msk a (D' x))) ((hFm D' T.meas').const_mul _) (c := c * cutC ^ 2) (by positivity) (k := 2)
    (by omega) fun x => by
      rw [← hF.hom]
      exact (hF.le _ (cutC * Y x) (mul_nonneg (by linarith) (hY x)) (E.abs_msk'_le T x)).trans (le_of_eq (by ring))).1
  refine ⟨i1, ?_, (E.int_le ((hFm D T.meas).sub ((hFm D' T.meas').const_mul _)) (by positivity) hJ fun x => E.tab_err hm T hF q x).2⟩
  have h3 : (fun x => F (msk a (D' x))) = fun x => (m ^ 2)⁻¹ * (m ^ 2 * F (msk a (D' x))) := by
    funext x; field_simp
  rw [h3]; exact i2.const_mul _

theorem Dhat_L1 (E : Env A P N J R Y) (hc : IsCut A A' m) (hK : 2 ≤ K) (hb : 2 ≤ b) {q : ℕ} (hJ : q + 2 ≤ J) :
    Integrable (fun x => A.Dhat x) (sampleLaw K b P) ∧ Integrable (fun x => A'.Dhat x) (sampleLaw K b P) ∧
    ∫ x, |A.Dhat x - m ^ 2 * A'.Dhat x| ∂sampleLaw K b P ≤ 16 / m ^ q * R := by
  have hm0 : 0 < m := by linarith [hc.one_le]
  refine ⟨(E.int_le (measurable_Dhat A) (by norm_num) (k := 2) (by omega) fun x => E.abs_Dhat_le hK hb x).1, ?_,
    (E.int_le ((measurable_Dhat A).sub ((measurable_Dhat A').const_mul _)) (by positivity) hJ fun x => E.Dhat_err hc hK hb q x).2⟩
  exact (A'.bm_Dhat fun x k B ζ => by rw [hc.eq]; exact abs_cutφ_le_two _).integrable

theorem tr_tab (E : Env A P N J R Y) (hm : 1 ≤ m) (T : IsCutTab A a D D' m Y) (hF : Quad F c)
    (hFm : ∀ G : (Pt K b → Z) → Pt K b → Pt K b → ℝ, (∀ i j, Measurable fun x => G x i j) → Measurable fun x => F (msk a (G x)))
    {q : ℕ} (hJ : q + 2 ≤ J) (s s' : ℝ) :
    ∫ x, |F (msk a (D x)) - s| ∂sampleLaw K b P ≤ (2 * c * cutC ^ (q + 2) / m ^ q * R + |s - m ^ 2 * s'|)
      + m ^ 2 * ∫ x, |F (msk a (D' x)) - s'| ∂sampleLaw K b P := by
  obtain ⟨i1, i2, h⟩ := E.tab_L1 hm T hF hFm hJ
  have h1 := L1_transfer m s s' i1 i2
  linarith

theorem tr_var (E : Env A P N J R Y) (hc : IsCut A A' m) (hK : 2 ≤ K) (hb : 2 ≤ b) (T : IsCutTab A a D D' m Y) (hF : Quad F c)
    (hFm : ∀ G : (Pt K b → Z) → Pt K b → Pt K b → ℝ, (∀ i j, Measurable fun x => G x i j) → Measurable fun x => F (msk a (G x)))
    {q : ℕ} (hJ : q + 2 ≤ J) (s s' : ℝ) :
    Integrable (fun x => A.Dhat x + F (msk a (D x))) (sampleLaw K b P) ∧
    ∫ x, |A.Dhat x + F (msk a (D x)) - s| ∂sampleLaw K b P
      ≤ (16 / m ^ q * R + 2 * c * cutC ^ (q + 2) / m ^ q * R + |s - m ^ 2 * s'|)
        + m ^ 2 * ∫ x, |A'.Dhat x + F (msk a (D' x)) - s'| ∂sampleLaw K b P := by
  obtain ⟨i1, i2, h⟩ := E.tab_L1 hc.one_le T hF hFm hJ
  obtain ⟨j1, j2, g⟩ := E.Dhat_L1 hc hK hb hJ
  have k1 : Integrable (fun x => A.Dhat x + F (msk a (D x))) (sampleLaw K b P) := j1.add i1
  have k2 : Integrable (fun x => A'.Dhat x + F (msk a (D' x))) (sampleLaw K b P) := j2.add i2
  refine ⟨k1, ?_⟩
  have h1 := L1_transfer m s s' k1 k2
  have a1 : Integrable (fun x => |A.Dhat x - m ^ 2 * A'.Dhat x|) (sampleLaw K b P) := (j1.sub (j2.const_mul _)).abs
  have a2 : Integrable (fun x => |F (msk a (D x)) - m ^ 2 * F (msk a (D' x))|) (sampleLaw K b P) := (i1.sub (i2.const_mul _)).abs
  have h2 : ∫ x, |A.Dhat x + F (msk a (D x)) - m ^ 2 * (A'.Dhat x + F (msk a (D' x)))| ∂sampleLaw K b P
      ≤ ∫ x, |A.Dhat x - m ^ 2 * A'.Dhat x| ∂sampleLaw K b P
        + ∫ x, |F (msk a (D x)) - m ^ 2 * F (msk a (D' x))| ∂sampleLaw K b P := by
    rw [← integral_add a1 a2]
    refine integral_mono (k1.sub (k2.const_mul _)).abs (a1.add a2) fun x => ?_
    show |A.Dhat x + F (msk a (D x)) - m ^ 2 * (A'.Dhat x + F (msk a (D' x)))|
      ≤ |A.Dhat x - m ^ 2 * A'.Dhat x| + |F (msk a (D x)) - m ^ 2 * F (msk a (D' x))|
    refine (le_of_eq ?_).trans (abs_add_le _ _)
    congr 1; ring
  linarith

end Env

end

end CVNet
