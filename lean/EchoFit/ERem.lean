import EchoFit.BDeriv
/-! # The remainder of the first-order expansion of an average

`Rem χ p i` is the error of the first-order expansion of the average of `χ · i` over a random subset with selection
probabilities `p`. Its change between two probability vectors is controlled by the first-order table averaged at the
second one. -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit.BlkE

variable [Tuning] {A₁ : ℕ}

/-- The averaged first-order table is Lipschitz in the selection probabilities. -/
def KappaLip (A₁ : ℕ) (A₀ : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), Scale A₁ b h ℓ →
  ∀ Φ : Finset (Fin b) → Fin b → ℝ, Tame Φ A₀ ℓ (2 * h) →
  ∀ p p' : Fin b → ℝ, (∀ j, 0 ≤ p j) → (∀ j, p j ≤ theta) → ∑ j, p j ≤ h →
    (∀ j, 0 ≤ p' j) → (∀ j, p' j ≤ theta) → ∑ j, p' j ≤ h →
    ∑ i, ∑ r, (Ex p (fun H => d1 Φ (H.erase r) r i) - Ex p' (fun H => d1 Φ (H.erase r) r i)) ^ 2
      ≤ C * ℓ ^ 2 * ∑ r, (p r - p' r) ^ 2

section Rem
variable {b : ℕ}

/-- Error of the first-order expansion of the average. -/
noncomputable def Rem (χ : Finset (Fin b) → Fin b → ℝ) (p : Fin b → ℝ) (i : Fin b) : ℝ :=
  Ex p (fun H => χ H i) - χ ∅ i + ∑ r, p r * d1 χ ∅ r i

/-- Averaged first-order table minus the first-order table at the empty set. -/
noncomputable def kap (χ : Finset (Fin b) → Fin b → ℝ) (p : Fin b → ℝ) (i r : Fin b) : ℝ :=
  Ex p (fun H => d1 χ (H.erase r) r i) - d1 χ ∅ r i

/-- Admissible selection probabilities. -/
structure Adm (h : ℕ) (p : Fin b → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ p j
  le : ∀ j, p j ≤ theta
  sum_le : ∑ j, p j ≤ h

theorem Adm.seg {h : ℕ} {p p' : Fin b → ℝ} (hp : Adm h p) (hp' : Adm h p') {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Adm h (fun j => p' j + s * (p j - p' j)) where
  nonneg j := by nlinarith [mul_nonneg h0 (hp.nonneg j), mul_nonneg (sub_nonneg.mpr h1) (hp'.nonneg j)]
  le j := by nlinarith [mul_le_mul_of_nonneg_left (hp.le j) h0, mul_le_mul_of_nonneg_left (hp'.le j) (sub_nonneg.mpr h1)]
  sum_le := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    nlinarith [mul_le_mul_of_nonneg_left hp.sum_le h0, mul_le_mul_of_nonneg_left hp'.sum_le (sub_nonneg.mpr h1)]

theorem Adm.zero (h : ℕ) : Adm h (fun _ : Fin b => (0 : ℝ)) :=
  ⟨fun _ => le_rfl, fun _ => theta_pos.le, by simp⟩

omit [Tuning] in
/-- With probability zero nothing is selected. -/
theorem Ex_zero (F : Finset (Fin b) → ℝ) : Ex (fun _ : Fin b => (0 : ℝ)) F = F ∅ := by
  unfold Ex
  rw [Finset.sum_eq_single ∅]
  · simp [wt]
  · intro G _ hG
    obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp hG
    rw [wt, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Tuning] in
/-- Derivative of the remainder along a segment. -/
theorem hasDerivAt_Rem (χ : Finset (Fin b) → Fin b → ℝ) (p' δ : Fin b → ℝ) (i : Fin b) (s : ℝ) :
    HasDerivAt (fun s => Rem χ (fun j => p' j + s * δ j) i)
      (-∑ r, δ r * kap χ (fun j => p' j + s * δ j) i r) s := by
  have h1 := BlkB.hasDerivAt_Ex p' δ (fun H => χ H i) s
  have h2 : HasDerivAt (fun s : ℝ => ∑ r, (p' r + s * δ r) * d1 χ ∅ r i) (∑ r, δ r * d1 χ ∅ r i) s := by
    refine HasDerivAt.fun_sum fun r _ => ?_
    have h3 : HasDerivAt (fun s : ℝ => p' r + s * δ r) (δ r) s := by
      simpa using ((hasDerivAt_id s).mul_const (δ r)).const_add (p' r)
    exact h3.mul_const _
  have h4 := (h1.sub_const (χ ∅ i)).add h2
  refine h4.congr_deriv ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h5 : Ex (fun j => p' j + s * δ j) (fun G => χ (insert r G) i - χ (G.erase r) i)
      = -Ex (fun j => p' j + s * δ j) (fun H => d1 χ (H.erase r) r i) := by
    rw [← Ex_neg]
    refine Ex_congr fun G => ?_
    simp only [d1, Finset.insert_erase_eq_insert]; ring
  rw [h5, kap]; ring

omit [Tuning] in
/-- **Mean value inequality** for the remainder, on any set of coordinates. -/
theorem Rem_sub_sq_le (χ : Finset (Fin b) → Fin b → ℝ) (p p' : Fin b → ℝ) (I : Finset (Fin b)) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∑ i ∈ I, (Rem χ p i - Rem χ p' i) ^ 2
      ≤ (∑ r, (p r - p' r) ^ 2) * ∑ i ∈ I, ∑ r, kap χ (fun j => p' j + s * (p j - p' j)) i r ^ 2 := by
  set a : Fin b → ℝ := fun i => Rem χ p i - Rem χ p' i with ha
  set δ : Fin b → ℝ := fun j => p j - p' j with hδ
  set g : ℝ → ℝ := fun s => ∑ i ∈ I, a i * Rem χ (fun j => p' j + s * δ j) i with hg
  set g' : ℝ → ℝ := fun s => ∑ i ∈ I, a i * -∑ r, δ r * kap χ (fun j => p' j + s * δ j) i r with hg'
  have hd : ∀ s, HasDerivAt g (g' s) s := fun s =>
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_Rem χ p' δ i s).const_mul (a i)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  refine ⟨s, hs.1.le, hs.2.le, ?_⟩
  have h1 : (fun j => p' j + 1 * δ j) = p := funext fun j => by simp [hδ]
  have h0 : (fun j => p' j + 0 * δ j) = p' := funext fun j => by simp
  have e1 : g 1 - g 0 = ∑ i ∈ I, a i ^ 2 := by
    simp only [hg, h1, h0]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [ha]; ring
  rw [e1, sub_zero, div_one] at he
  have hA : 0 ≤ ∑ i ∈ I, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq I a fun i => -∑ r, δ r * kap χ (fun j => p' j + s * δ j) i r
  have h3 : ∑ i ∈ I, (-∑ r, δ r * kap χ (fun j => p' j + s * δ j) i r) ^ 2
      ≤ (∑ r, δ r ^ 2) * ∑ i ∈ I, ∑ r, kap χ (fun j => p' j + s * δ j) i r ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [neg_sq]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h4 : (∑ i ∈ I, a i ^ 2) ^ 2
      ≤ (∑ i ∈ I, a i ^ 2) * ((∑ r, δ r ^ 2) * ∑ i ∈ I, ∑ r, kap χ (fun j => p' j + s * δ j) i r ^ 2) := by
    refine le_trans (le_of_eq ?_) (h2.trans (mul_le_mul_of_nonneg_left h3 hA))
    rw [← he]
  rcases hA.eq_or_lt with h5 | h5
  · rw [← h5]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [sq] at h4
    exact le_of_mul_le_mul_left h4 h5

omit [Tuning] in
theorem kap_zero (χ : Finset (Fin b) → Fin b → ℝ) (i r : Fin b) : kap χ (fun _ => (0 : ℝ)) i r = 0 := by
  rw [kap, Ex_zero]; simp

variable {h : ℕ} {ℓ Ck : ℝ} {χ : Finset (Fin b) → Fin b → ℝ}

/-- The Lipschitz bound on the averaged first-order table, for one set function. -/
def KapLip (h : ℕ) (ℓ Ck : ℝ) (χ : Finset (Fin b) → Fin b → ℝ) : Prop := ∀ p p' : Fin b → ℝ, Adm h p → Adm h p' →
  ∑ i, ∑ r, (kap χ p i r - kap χ p' i r) ^ 2 ≤ Ck * ℓ ^ 2 * ∑ r, (p r - p' r) ^ 2

theorem KapLip.sq_le (hK : KapLip h ℓ Ck χ) {p : Fin b → ℝ} (hp : Adm h p) :
    ∑ i, ∑ r, kap χ p i r ^ 2 ≤ Ck * ℓ ^ 2 * ∑ r, p r ^ 2 := by
  have h1 := hK p _ hp (Adm.zero h)
  simpa only [kap_zero, sub_zero] using h1

/-- Change of the whole remainder vector. -/
theorem Rem_sub_le (hK : KapLip h ℓ Ck χ) (hC : 0 ≤ Ck) {p p' : Fin b → ℝ} (hp : Adm h p) (hp' : Adm h p') :
    ∑ i, (Rem χ p i - Rem χ p' i) ^ 2
      ≤ (∑ r, (p r - p' r) ^ 2) * (Ck * ℓ ^ 2 * (∑ r, p r ^ 2 + ∑ r, p' r ^ 2)) := by
  obtain ⟨s, h0, h1, h2⟩ := Rem_sub_sq_le χ p p' univ
  refine h2.trans (mul_le_mul_of_nonneg_left ((hK.sq_le (hp.seg hp' h0 h1)).trans ?_)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (p r - p' r)),
    mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (p r)), mul_nonneg h0 (sq_nonneg (p' r))]

/-- Change of one coordinate of the remainder. -/
theorem Rem_sub_coord_le (hK : KapLip h ℓ Ck χ) {p p' : Fin b → ℝ} (hp : Adm h p) (hp' : Adm h p')
    (hC : 0 ≤ Ck) (i : Fin b) : (Rem χ p i - Rem χ p' i) ^ 2
      ≤ (∑ r, (p r - p' r) ^ 2) * (2 * ∑ r, kap χ p' i r ^ 2 + 2 * (Ck * ℓ ^ 2 * ∑ r, (p r - p' r) ^ 2)) := by
  obtain ⟨s, h0, h1, h2⟩ := Rem_sub_sq_le χ p p' {i}
  rw [Finset.sum_singleton, Finset.sum_singleton] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  set q : Fin b → ℝ := fun j => p' j + s * (p j - p' j) with hq
  have h3 : ∑ r, (kap χ q i r - kap χ p' i r) ^ 2 ≤ Ck * ℓ ^ 2 * ∑ r, (p r - p' r) ^ 2 := by
    have h4 := hK q p' (hp.seg hp' h0 h1) hp'
    have h5 : ∑ r, (kap χ q i r - kap χ p' i r) ^ 2 ≤ ∑ i, ∑ r, (kap χ q i r - kap χ p' i r) ^ 2 :=
      Finset.single_le_sum (f := fun i => ∑ r, (kap χ q i r - kap χ p' i r) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    refine h5.trans (h4.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)))
    have h6 : q r - p' r = s * (p r - p' r) := by simp [hq]
    rw [h6, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have h4 : ∑ r, kap χ q i r ^ 2 ≤ ∑ r, (2 * kap χ p' i r ^ 2 + 2 * (kap χ q i r - kap χ p' i r) ^ 2) :=
    Finset.sum_le_sum fun r _ => by nlinarith [sq_nonneg (kap χ p' i r - (kap χ q i r - kap χ p' i r))]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h4
  linarith

/-- The statement of the Lipschitz bound for one set function, with an explicit constant. -/
theorem KappaLip.local {A₀ : ℝ} (hK : KappaLip A₁ A₀) : ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ (b h : ℕ) (ℓ : ℝ), Scale A₁ b h ℓ →
    ∀ χ : Finset (Fin b) → Fin b → ℝ, Tame χ A₀ ℓ (2 * h) → KapLip h ℓ Ck χ := by
  obtain ⟨Ck, hC, H⟩ := hK
  refine ⟨Ck, hC, fun b h ℓ S χ hχ p p' hp hp' => ?_⟩
  have h1 := H b h ℓ S χ hχ p p' hp.nonneg hp.le hp.sum_le hp'.nonneg hp'.le hp'.sum_le
  refine le_trans (le_of_eq ?_) h1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by simp only [kap]; ring

end Rem

end EchoFit.BlkE
