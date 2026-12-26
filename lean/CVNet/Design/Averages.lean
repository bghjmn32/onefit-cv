import CVNet.TraceDef
/-! # Averages over designs of sources and over signs -/

open MeasureTheory Finset

namespace CVNet

section Avg
variable {α β : Type*}

/-- Arithmetic mean over a finite set. -/
noncomputable def dsg_avg (S : Finset α) (f : α → ℝ) : ℝ := (∑ a ∈ S, f a) / S.card

theorem dsg_avg_congr {S : Finset α} {f g : α → ℝ} (H : ∀ a ∈ S, f a = g a) : dsg_avg S f = dsg_avg S g := by
  unfold dsg_avg; rw [sum_congr rfl H]

theorem dsg_avg_add (S : Finset α) (f g : α → ℝ) :
    dsg_avg S (fun a => f a + g a) = dsg_avg S f + dsg_avg S g := by
  unfold dsg_avg; rw [sum_add_distrib, add_div]

theorem dsg_avg_neg (S : Finset α) (f : α → ℝ) : dsg_avg S (fun a => -f a) = -dsg_avg S f := by
  unfold dsg_avg; rw [sum_neg_distrib, neg_div]

theorem dsg_avg_sub (S : Finset α) (f g : α → ℝ) :
    dsg_avg S (fun a => f a - g a) = dsg_avg S f - dsg_avg S g := by
  unfold dsg_avg; rw [sum_sub_distrib, sub_div]

theorem dsg_avg_const_mul (S : Finset α) (c : ℝ) (f : α → ℝ) :
    dsg_avg S (fun a => c * f a) = c * dsg_avg S f := by
  unfold dsg_avg; rw [← mul_sum, mul_div_assoc]

theorem dsg_avg_mul_const (S : Finset α) (c : ℝ) (f : α → ℝ) :
    dsg_avg S (fun a => f a * c) = dsg_avg S f * c := by
  simp only [mul_comm _ c]; exact dsg_avg_const_mul S c f

theorem dsg_avg_div_const (S : Finset α) (c : ℝ) (f : α → ℝ) :
    dsg_avg S (fun a => f a / c) = dsg_avg S f / c := by
  simp only [div_eq_mul_inv]; exact dsg_avg_mul_const S c⁻¹ f

theorem dsg_avg_sum (S : Finset α) (T : Finset β) (f : β → α → ℝ) :
    dsg_avg S (fun a => ∑ t ∈ T, f t a) = ∑ t ∈ T, dsg_avg S (f t) := by
  unfold dsg_avg; rw [sum_comm, Finset.sum_div]

theorem dsg_avg_comm (S : Finset α) (T : Finset β) (f : α → β → ℝ) :
    dsg_avg S (fun a => dsg_avg T (f a)) = dsg_avg T (fun t => dsg_avg S (fun a => f a t)) := by
  unfold dsg_avg
  rw [← Finset.sum_div, ← Finset.sum_div, sum_comm, div_right_comm]

theorem dsg_avg_const {S : Finset α} (hS : S.Nonempty) (c : ℝ) : dsg_avg S (fun _ => c) = c := by
  unfold dsg_avg
  have h0 : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ h0]

theorem dsg_avg_mono {S : Finset α} {f g : α → ℝ} (H : ∀ a ∈ S, f a ≤ g a) : dsg_avg S f ≤ dsg_avg S g :=
  div_le_div_of_nonneg_right (sum_le_sum H) (Nat.cast_nonneg _)

theorem dsg_avg_nonneg {S : Finset α} {f : α → ℝ} (H : ∀ a ∈ S, 0 ≤ f a) : 0 ≤ dsg_avg S f :=
  div_nonneg (sum_nonneg H) (Nat.cast_nonneg _)

theorem dsg_avg_le_const {S : Finset α} {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (H : ∀ a ∈ S, f a ≤ c) :
    dsg_avg S f ≤ c := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa [dsg_avg] using hc
  · exact (dsg_avg_mono H).trans_eq (dsg_avg_const hS c)

theorem dsg_abs_avg_le (S : Finset α) (f : α → ℝ) : |dsg_avg S f| ≤ dsg_avg S (fun a => |f a|) := by
  unfold dsg_avg
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) S.card)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem dsg_avg_sq_le (S : Finset α) (f : α → ℝ) : dsg_avg S f ^ 2 ≤ dsg_avg S (fun a => f a ^ 2) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [dsg_avg]
  · unfold dsg_avg
    have h0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    rw [div_pow, div_le_div_iff₀ (by positivity) h0]
    have := sq_sum_le_card_mul_sum_sq (s := S) (f := f)
    nlinarith

theorem dsg_avg_abs_sq_le (S : Finset α) (f : α → ℝ) :
    dsg_avg S (fun a => |f a|) ^ 2 ≤ dsg_avg S (fun a => f a ^ 2) := by
  simpa only [sq_abs] using dsg_avg_sq_le S fun a => |f a|

theorem dsg_avg_abs_le_sqrt (S : Finset α) (f : α → ℝ) :
    dsg_avg S (fun a => |f a|) ≤ √(dsg_avg S (fun a => f a ^ 2)) :=
  Real.le_sqrt_of_sq_le (dsg_avg_abs_sq_le S f)

theorem dsg_integrable_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Finset α} {f : α → Ω → ℝ}
    (H : ∀ a ∈ S, Integrable (f a) μ) : Integrable (fun x => dsg_avg S (fun a => f a x)) μ := by
  unfold dsg_avg
  exact (integrable_finsetSum S H).div_const _

theorem dsg_integral_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Finset α} {f : α → Ω → ℝ}
    (H : ∀ a ∈ S, Integrable (f a) μ) :
    ∫ x, dsg_avg S (fun a => f a x) ∂μ = dsg_avg S (fun a => ∫ x, f a x ∂μ) := by
  unfold dsg_avg
  rw [integral_div, integral_finsetSum S H]

end Avg

variable {K b : ℕ}

theorem dsg_mem_srcs {h : ℕ} {a : Fin K → Finset (Fin b)} : a ∈ srcs K b h ↔ ∀ k, (a k).card = h := by
  simp [srcs]

theorem dsg_card_srcs (K b h : ℕ) : (srcs K b h).card = b.choose h ^ K := by
  simp [srcs]

theorem dsg_srcs_nonempty {h : ℕ} (hb : h ≤ b) : (srcs K b h).Nonempty := by
  rw [← card_pos, dsg_card_srcs]; exact pow_pos (Nat.choose_pos hb) _

theorem dsg_mem_srcPts {a : Fin K → Finset (Fin b)} {p : Pt K b} : p ∈ srcPts a ↔ p.2 ∈ a p.1 := by
  simp [srcPts]

theorem dsg_sum_srcPts {M : Type*} [AddCommMonoid M] (a : Fin K → Finset (Fin b)) (f : Pt K b → M) :
    ∑ p ∈ srcPts a, f p = ∑ k, ∑ i ∈ a k, f (k, i) := by
  unfold srcPts
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  simp

theorem dsg_card_srcPts {h : ℕ} {a : Fin K → Finset (Fin b)} (ha : a ∈ srcs K b h) :
    (srcPts a).card = K * h := by
  rw [card_eq_sum_ones, dsg_sum_srcPts]
  simp [dsg_mem_srcs.1 ha]

/-! ## `srcMean` -/

theorem dsg_srcMean_eq_avg (h : ℕ) (f : (Fin K → Finset (Fin b)) → ℝ) :
    srcMean h f = dsg_avg (srcs K b h) f := rfl

theorem dsg_srcMean_congr {h : ℕ} {f g : (Fin K → Finset (Fin b)) → ℝ} (H : ∀ a ∈ srcs K b h, f a = g a) :
    srcMean h f = srcMean h g := dsg_avg_congr H

theorem dsg_srcMean_add (h : ℕ) (f g : (Fin K → Finset (Fin b)) → ℝ) :
    srcMean h (fun a => f a + g a) = srcMean h f + srcMean h g := dsg_avg_add _ f g

theorem dsg_srcMean_neg (h : ℕ) (f : (Fin K → Finset (Fin b)) → ℝ) :
    srcMean h (fun a => -f a) = -srcMean h f := dsg_avg_neg _ f

theorem dsg_srcMean_sub (h : ℕ) (f g : (Fin K → Finset (Fin b)) → ℝ) :
    srcMean h (fun a => f a - g a) = srcMean h f - srcMean h g := dsg_avg_sub _ f g

theorem dsg_srcMean_const_mul (h : ℕ) (c : ℝ) (f : (Fin K → Finset (Fin b)) → ℝ) :
    srcMean h (fun a => c * f a) = c * srcMean h f := dsg_avg_const_mul _ c f

theorem dsg_srcMean_mul_const (h : ℕ) (c : ℝ) (f : (Fin K → Finset (Fin b)) → ℝ) :
    srcMean h (fun a => f a * c) = srcMean h f * c := dsg_avg_mul_const _ c f

theorem dsg_srcMean_div_const (h : ℕ) (c : ℝ) (f : (Fin K → Finset (Fin b)) → ℝ) :
    srcMean h (fun a => f a / c) = srcMean h f / c := dsg_avg_div_const _ c f

theorem dsg_srcMean_sum {ι : Type*} (h : ℕ) (T : Finset ι) (f : ι → (Fin K → Finset (Fin b)) → ℝ) :
    srcMean h (fun a => ∑ t ∈ T, f t a) = ∑ t ∈ T, srcMean h (f t) := dsg_avg_sum _ T f

theorem dsg_srcMean_const {h : ℕ} (hb : h ≤ b) (c : ℝ) :
    srcMean h (fun _ : Fin K → Finset (Fin b) => c) = c := dsg_avg_const (dsg_srcs_nonempty hb) c

theorem dsg_srcMean_mono {h : ℕ} {f g : (Fin K → Finset (Fin b)) → ℝ} (H : ∀ a ∈ srcs K b h, f a ≤ g a) :
    srcMean h f ≤ srcMean h g := dsg_avg_mono H

theorem dsg_srcMean_nonneg {h : ℕ} {f : (Fin K → Finset (Fin b)) → ℝ} (H : ∀ a ∈ srcs K b h, 0 ≤ f a) :
    0 ≤ srcMean h f := dsg_avg_nonneg H

theorem dsg_srcMean_le_const {h : ℕ} {f : (Fin K → Finset (Fin b)) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (H : ∀ a ∈ srcs K b h, f a ≤ c) : srcMean h f ≤ c := dsg_avg_le_const hc H

theorem dsg_abs_srcMean_le (h : ℕ) (f : (Fin K → Finset (Fin b)) → ℝ) :
    |srcMean h f| ≤ srcMean h (fun a => |f a|) := dsg_abs_avg_le _ f

theorem dsg_srcMean_sq_le (h : ℕ) (f : (Fin K → Finset (Fin b)) → ℝ) :
    srcMean h f ^ 2 ≤ srcMean h (fun a => f a ^ 2) := dsg_avg_sq_le _ f

theorem dsg_srcMean_abs_sq_le (h : ℕ) (f : (Fin K → Finset (Fin b)) → ℝ) :
    srcMean h (fun a => |f a|) ^ 2 ≤ srcMean h (fun a => f a ^ 2) := dsg_avg_abs_sq_le _ f

theorem dsg_srcMean_abs_le_sqrt (h : ℕ) (f : (Fin K → Finset (Fin b)) → ℝ) :
    srcMean h (fun a => |f a|) ≤ √(srcMean h (fun a => f a ^ 2)) := dsg_avg_abs_le_sqrt _ f

theorem dsg_abs_srcMean_sub_const_le {h : ℕ} (hb : h ≤ b) (f : (Fin K → Finset (Fin b)) → ℝ) (c : ℝ) :
    |srcMean h f - c| ≤ srcMean h (fun a => |f a - c|) := by
  have := dsg_abs_srcMean_le h fun a => f a - c
  rwa [dsg_srcMean_sub, dsg_srcMean_const hb] at this

theorem dsg_integrable_srcMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {h : ℕ}
    {f : (Fin K → Finset (Fin b)) → Ω → ℝ} (H : ∀ a ∈ srcs K b h, Integrable (f a) μ) :
    Integrable (fun x => srcMean h (fun a => f a x)) μ := dsg_integrable_avg H

theorem dsg_integral_srcMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {h : ℕ}
    {f : (Fin K → Finset (Fin b)) → Ω → ℝ} (H : ∀ a ∈ srcs K b h, Integrable (f a) μ) :
    ∫ x, srcMean h (fun a => f a x) ∂μ = srcMean h (fun a => ∫ x, f a x ∂μ) := dsg_integral_avg H

/-! ## `signMean` -/

theorem dsg_signMean_eq_avg (f : (Pt K b → Bool) → ℝ) : signMean f = dsg_avg univ f := by
  unfold signMean dsg_avg
  simp

theorem dsg_signMean_congr {f g : (Pt K b → Bool) → ℝ} (H : ∀ e, f e = g e) : signMean f = signMean g := by
  rw [funext H]

theorem dsg_signMean_add (f g : (Pt K b → Bool) → ℝ) :
    signMean (fun e => f e + g e) = signMean f + signMean g := by
  simp only [dsg_signMean_eq_avg]; exact dsg_avg_add _ f g

theorem dsg_signMean_neg (f : (Pt K b → Bool) → ℝ) : signMean (fun e => -f e) = -signMean f := by
  simp only [dsg_signMean_eq_avg]; exact dsg_avg_neg _ f

theorem dsg_signMean_sub (f g : (Pt K b → Bool) → ℝ) :
    signMean (fun e => f e - g e) = signMean f - signMean g := by
  simp only [dsg_signMean_eq_avg]; exact dsg_avg_sub _ f g

theorem dsg_signMean_const_mul (c : ℝ) (f : (Pt K b → Bool) → ℝ) :
    signMean (fun e => c * f e) = c * signMean f := by
  simp only [dsg_signMean_eq_avg]; exact dsg_avg_const_mul _ c f

theorem dsg_signMean_mul_const (c : ℝ) (f : (Pt K b → Bool) → ℝ) :
    signMean (fun e => f e * c) = signMean f * c := by
  simp only [dsg_signMean_eq_avg]; exact dsg_avg_mul_const _ c f

theorem dsg_signMean_div_const (c : ℝ) (f : (Pt K b → Bool) → ℝ) :
    signMean (fun e => f e / c) = signMean f / c := by
  simp only [dsg_signMean_eq_avg]; exact dsg_avg_div_const _ c f

theorem dsg_signMean_sum {ι : Type*} (T : Finset ι) (f : ι → (Pt K b → Bool) → ℝ) :
    signMean (fun e => ∑ t ∈ T, f t e) = ∑ t ∈ T, signMean (f t) := by
  simp only [dsg_signMean_eq_avg]; exact dsg_avg_sum _ T f

theorem dsg_signMean_const (c : ℝ) : signMean (fun _ : Pt K b → Bool => c) = c := by
  rw [dsg_signMean_eq_avg]; exact dsg_avg_const univ_nonempty c

theorem dsg_signMean_mono {f g : (Pt K b → Bool) → ℝ} (H : ∀ e, f e ≤ g e) : signMean f ≤ signMean g := by
  simp only [dsg_signMean_eq_avg]; exact dsg_avg_mono fun e _ => H e

theorem dsg_signMean_nonneg {f : (Pt K b → Bool) → ℝ} (H : ∀ e, 0 ≤ f e) : 0 ≤ signMean f := by
  rw [dsg_signMean_eq_avg]; exact dsg_avg_nonneg fun e _ => H e

theorem dsg_signMean_le_const {f : (Pt K b → Bool) → ℝ} {c : ℝ} (H : ∀ e, f e ≤ c) : signMean f ≤ c :=
  (dsg_signMean_mono H).trans_eq (dsg_signMean_const c)

theorem dsg_abs_signMean_le (f : (Pt K b → Bool) → ℝ) : |signMean f| ≤ signMean (fun e => |f e|) := by
  simp only [dsg_signMean_eq_avg]; exact dsg_abs_avg_le _ f

theorem dsg_signMean_sq_le (f : (Pt K b → Bool) → ℝ) : signMean f ^ 2 ≤ signMean (fun e => f e ^ 2) := by
  simp only [dsg_signMean_eq_avg]; exact dsg_avg_sq_le _ f

theorem dsg_signMean_abs_sq_le (f : (Pt K b → Bool) → ℝ) :
    signMean (fun e => |f e|) ^ 2 ≤ signMean (fun e => f e ^ 2) := by
  simp only [dsg_signMean_eq_avg]; exact dsg_avg_abs_sq_le _ f

theorem dsg_signMean_abs_le_sqrt (f : (Pt K b → Bool) → ℝ) :
    signMean (fun e => |f e|) ≤ √(signMean (fun e => f e ^ 2)) := by
  simp only [dsg_signMean_eq_avg]; exact dsg_avg_abs_le_sqrt _ f

theorem dsg_abs_signMean_sub_const_le (f : (Pt K b → Bool) → ℝ) (c : ℝ) :
    |signMean f - c| ≤ signMean (fun e => |f e - c|) := by
  have := dsg_abs_signMean_le fun e => f e - c
  rwa [dsg_signMean_sub, dsg_signMean_const] at this

theorem dsg_integrable_signMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : (Pt K b → Bool) → Ω → ℝ} (H : ∀ e, Integrable (f e) μ) :
    Integrable (fun x => signMean (fun e => f e x)) μ := by
  simp only [dsg_signMean_eq_avg]; exact dsg_integrable_avg fun e _ => H e

theorem dsg_integral_signMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : (Pt K b → Bool) → Ω → ℝ} (H : ∀ e, Integrable (f e) μ) :
    ∫ x, signMean (fun e => f e x) ∂μ = signMean (fun e => ∫ x, f e x ∂μ) := by
  simp only [dsg_signMean_eq_avg]; exact dsg_integral_avg fun e _ => H e

theorem dsg_srcMean_signMean_comm (h : ℕ) (f : (Fin K → Finset (Fin b)) → (Pt K b → Bool) → ℝ) :
    srcMean h (fun a => signMean (f a)) = signMean (fun e => srcMean h (fun a => f a e)) := by
  simp only [dsg_signMean_eq_avg]; exact dsg_avg_comm _ _ f

theorem dsg_srcMean_signMean_mono {h : ℕ} {f g : (Fin K → Finset (Fin b)) → (Pt K b → Bool) → ℝ}
    (H : ∀ a ∈ srcs K b h, ∀ e, f a e ≤ g a e) :
    srcMean h (fun a => signMean (f a)) ≤ srcMean h (fun a => signMean (g a)) :=
  dsg_srcMean_mono fun a ha => dsg_signMean_mono (H a ha)

theorem dsg_abs_srcMean_signMean_sub_const_le {h : ℕ} (hb : h ≤ b)
    (f : (Fin K → Finset (Fin b)) → (Pt K b → Bool) → ℝ) (c : ℝ) :
    |srcMean h (fun a => signMean (f a)) - c| ≤ srcMean h (fun a => signMean fun e => |f a e - c|) :=
  (dsg_abs_srcMean_sub_const_le hb _ c).trans
    (dsg_srcMean_mono fun a _ => dsg_abs_signMean_sub_const_le (f a) c)

theorem dsg_srcMean_signMean_abs_le_sqrt (h : ℕ) (f : (Fin K → Finset (Fin b)) → (Pt K b → Bool) → ℝ) :
    srcMean h (fun a => signMean fun e => |f a e|) ≤ √(srcMean h (fun a => signMean fun e => f a e ^ 2)) := by
  refine Real.le_sqrt_of_sq_le ((dsg_srcMean_sq_le h _).trans (dsg_srcMean_mono fun a _ => ?_))
  exact dsg_signMean_abs_sq_le (f a)

end CVNet
