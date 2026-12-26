import NoSignal.Defs

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### the finite average -/

lemma two_pow_card_pos : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity

lemma avg_add (F G : (ι → Bool) → ℝ) : avg (fun s => F s + G s) = avg F + avg G := by
  simp only [avg, sum_add_distrib, add_div]

lemma avg_sub (F G : (ι → Bool) → ℝ) : avg (fun s => F s - G s) = avg F - avg G := by
  simp only [avg, sum_sub_distrib, sub_div]

lemma avg_const_mul (c : ℝ) (F : (ι → Bool) → ℝ) : avg (fun s => c * F s) = c * avg F := by
  simp only [avg, ← mul_sum, mul_div_assoc]

lemma avg_mul_const (c : ℝ) (F : (ι → Bool) → ℝ) : avg (fun s => F s * c) = avg F * c := by
  simp only [avg, ← sum_mul]; ring

lemma avg_sum {κ : Type*} (t : Finset κ) (F : κ → (ι → Bool) → ℝ) :
    avg (fun s => ∑ k ∈ t, F k s) = ∑ k ∈ t, avg (F k) := by
  simp only [avg, sum_div]
  rw [sum_comm]

lemma avg_const (c : ℝ) : avg (fun _ : ι → Bool => c) = c := by
  have h : (0 : ℝ) < 2 ^ Fintype.card ι := two_pow_card_pos
  simp only [avg, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool]
  push_cast
  field_simp

lemma avg_mono {F G : (ι → Bool) → ℝ} (h : ∀ s, F s ≤ G s) : avg F ≤ avg G := by
  unfold avg
  gcongr with s _
  exact h s

lemma avg_nonneg {F : (ι → Bool) → ℝ} (h : ∀ s, 0 ≤ F s) : 0 ≤ avg F := by
  unfold avg
  have := sum_nonneg fun s (_ : s ∈ univ) => h s
  positivity

lemma abs_avg_le (F : (ι → Bool) → ℝ) : |avg F| ≤ avg (fun s => |F s|) := by
  unfold avg
  rw [abs_div, abs_of_pos (two_pow_card_pos (ι := ι))]
  gcongr
  exact abs_sum_le_sum_abs _ _

/-- Cauchy–Schwarz for the finite average -/
lemma abs_avg_mul_le (F G : (ι → Bool) → ℝ) :
    |avg (fun s => F s * G s)| ≤ √(avg fun s => F s ^ 2) * √(avg fun s => G s ^ 2) := by
  have hp : (0 : ℝ) < 2 ^ Fintype.card ι := two_pow_card_pos
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι → Bool)) F G
  rw [← Real.sqrt_mul (avg_nonneg fun s => sq_nonneg _)]
  apply Real.abs_le_sqrt
  unfold avg
  rw [div_pow, div_mul_div_comm, ← sq]
  gcongr

/-- a function that does not involve coordinate `i`, times the label `i`, averages to zero -/
lemma avg_sg_mul_eq_zero (i : ι) (G : (ι → Bool) → ℝ)
    (hG : ∀ s b, G (Function.update s i b) = G s) : avg (fun s => sg (s i) * G s) = 0 := by
  have key : ∑ s : ι → Bool, sg (s i) * G s = 0 := by
    have hinv : Function.Involutive (fun s : ι → Bool => Function.update s i (!(s i))) := by
      intro s
      simp
    have h := Equiv.sum_comp (Function.Involutive.toPerm _ hinv) (fun s : ι → Bool => sg (s i) * G s)
    have h2 : ∑ s : ι → Bool, sg ((Function.Involutive.toPerm _ hinv s) i) *
        G (Function.Involutive.toPerm _ hinv s)
        = - ∑ s : ι → Bool, sg (s i) * G s := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun s _ => ?_
      simp only [Function.Involutive.coe_toPerm, Function.update_self, hG, sg_not]
      ring
    linarith [h, h2]
  simp [avg, key]

/-! ### products over coordinates -/

lemma sum_prod_bool {R : Type*} [CommRing R] (g : ι → Bool → R) :
    ∑ s : ι → Bool, ∏ i, g i (s i) = ∏ i, (g i true + g i false) := by
  have h := prod_univ_sum (fun _ : ι => (univ : Finset Bool)) g
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact prod_congr rfl fun i _ => by simp

lemma cos_lin (x : ι → ℝ) (s : ι → Bool) :
    ((Real.cos (lin x s) : ℝ) : ℂ) =
      ((∏ l, Complex.exp (Complex.I * ((x l * sg (s l) : ℝ) : ℂ))) +
        (∏ l, Complex.exp (-(Complex.I * ((x l * sg (s l) : ℝ) : ℂ))))) / 2 := by
  rw [← Complex.exp_sum, ← Complex.exp_sum, sum_neg_distrib, ← mul_sum, ← Complex.ofReal_sum]
  rw [Complex.ofReal_cos, Complex.cos, lin]
  congr 2
  · congr 1; ring
  · congr 1; ring

lemma avg_cos_lin (x : ι → ℝ) : avg (fun s => Real.cos (lin x s)) = ∏ l, Real.cos (x l) := by
  have hp : (2 : ℂ) ^ Fintype.card ι ≠ 0 := by positivity
  apply Complex.ofReal_injective
  unfold avg
  push_cast
  simp_rw [← Complex.ofReal_cos, cos_lin]
  rw [← sum_div, sum_add_distrib,
    sum_prod_bool (fun l b => Complex.exp (Complex.I * ((x l * sg b : ℝ) : ℂ))),
    sum_prod_bool (fun l b => Complex.exp (-(Complex.I * ((x l * sg b : ℝ) : ℂ))))]
  have h1 : ∀ l, Complex.exp (Complex.I * ((x l * sg true : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((x l * sg false : ℝ) : ℂ)) = 2 * ((Real.cos (x l) : ℝ) : ℂ) := by
    intro l
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [sg_true, sg_false, mul_one, mul_neg, Complex.ofReal_neg]
    rw [mul_comm Complex.I]
    ring_nf
  have h2 : ∀ l, Complex.exp (-(Complex.I * ((x l * sg true : ℝ) : ℂ))) +
      Complex.exp (-(Complex.I * ((x l * sg false : ℝ) : ℂ))) = 2 * ((Real.cos (x l) : ℝ) : ℂ) := by
    intro l
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [sg_true, sg_false, mul_one, mul_neg, Complex.ofReal_neg]
    rw [mul_comm Complex.I]
    ring_nf
  simp_rw [h1, h2]
  rw [prod_mul_distrib, prod_const, card_univ]
  field_simp
  ring

/-- the pair identity: two labels times a cosine -/
lemma avg_sg_sg_cos (x : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    avg (fun s => sg (s i) * sg (s j) * Real.cos (lin x s)) =
      - (Real.sin (x i) * Real.sin (x j) * ∏ l ∈ univ.erase i |>.erase j, Real.cos (x l)) := by
  have hp : (2 : ℂ) ^ Fintype.card ι ≠ 0 := by positivity
  have hsplit : ∀ F : ι → ℂ, ∏ l, F l = F i * (F j * ∏ l ∈ (univ.erase i).erase j, F l) := by
    intro F
    rw [← mul_prod_erase univ F (mem_univ i),
      ← mul_prod_erase (univ.erase i) F (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
  apply Complex.ofReal_injective
  unfold avg
  push_cast
  simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_lin]
  -- one generic computation for each of the two exponentials
  have gen : ∀ c : ℂ, c = Complex.I ∨ c = -Complex.I →
      ∑ s : ι → Bool, (sg (s i) : ℂ) * (sg (s j) : ℂ) *
        ∏ l, Complex.exp (c * ((x l * sg (s l) : ℝ) : ℂ)) =
      - (2 ^ Fintype.card ι * ((Real.sin (x i) : ℂ) * (Real.sin (x j) : ℂ) *
        ∏ l ∈ (univ.erase i).erase j, ((Real.cos (x l) : ℝ) : ℂ))) := by
    intro c hc
    have hrew : ∀ s : ι → Bool, (sg (s i) : ℂ) * (sg (s j) : ℂ) *
        ∏ l, Complex.exp (c * ((x l * sg (s l) : ℝ) : ℂ)) =
        ∏ l, ((if l = i then (sg (s l) : ℂ) else 1) * (if l = j then (sg (s l) : ℂ) else 1) *
          Complex.exp (c * ((x l * sg (s l) : ℝ) : ℂ))) := by
      intro s
      rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq' univ i, prod_ite_eq' univ j]
      simp
    simp_rw [hrew]
    rw [sum_prod_bool (fun l b => (if l = i then (sg b : ℂ) else 1) *
      (if l = j then (sg b : ℂ) else 1) * Complex.exp (c * ((x l * sg b : ℝ) : ℂ)))]
    rw [hsplit]
    have hcos : ∀ l ∈ (univ.erase i).erase j,
        ((if l = i then (sg true : ℂ) else 1) * (if l = j then (sg true : ℂ) else 1) *
          Complex.exp (c * ((x l * sg true : ℝ) : ℂ)) +
        (if l = i then (sg false : ℂ) else 1) * (if l = j then (sg false : ℂ) else 1) *
          Complex.exp (c * ((x l * sg false : ℝ) : ℂ))) = 2 * ((Real.cos (x l) : ℝ) : ℂ) := by
      intro l hl
      have hl1 : l ≠ j := (mem_erase.1 hl).1
      have hl2 : l ≠ i := (mem_erase.1 (mem_erase.1 hl).2).1
      rw [Complex.ofReal_cos, Complex.cos]
      simp only [hl1, hl2, ite_false, sg_true, sg_false, mul_one, mul_neg, Complex.ofReal_neg]
      rcases hc with rfl | rfl
      · rw [mul_comm Complex.I]; ring_nf
      · rw [neg_mul, neg_neg, mul_comm Complex.I]; ring_nf
    rw [prod_congr rfl hcos, prod_mul_distrib, prod_const]
    have hcard : #((univ.erase i).erase j) + 2 = Fintype.card ι := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hij.symm, mem_univ j⟩), card_erase_of_mem (mem_univ i),
        card_univ]
      have : 2 ≤ Fintype.card ι := by
        have := card_le_univ ({i, j} : Finset ι)
        rwa [card_pair hij] at this
      omega
    rw [← hcard, pow_add]
    simp only [ite_true, hij, hij.symm, ite_false, sg_true, sg_false, mul_one, mul_neg, one_mul,
      Complex.ofReal_neg, Complex.ofReal_one]
    rw [Complex.ofReal_sin, Complex.ofReal_sin, Complex.sin, Complex.sin]
    rcases hc with rfl | rfl
    · rw [mul_comm Complex.I ((x i : ℝ) : ℂ), mul_comm Complex.I ((x j : ℝ) : ℂ)]
      ring_nf
      simp only [Complex.I_sq]
      ring
    · simp only [neg_mul, neg_neg, mul_comm Complex.I ((x i : ℝ) : ℂ),
        mul_comm Complex.I ((x j : ℝ) : ℂ)]
      ring_nf
      simp only [Complex.I_sq]
      ring
  have h1 := gen Complex.I (Or.inl rfl)
  have h2 := gen (-Complex.I) (Or.inr rfl)
  simp_rw [neg_mul] at h2
  have : ∑ s : ι → Bool, (sg (s i) : ℂ) * (sg (s j) : ℂ) *
      (((∏ l, Complex.exp (Complex.I * ((x l * sg (s l) : ℝ) : ℂ))) +
        (∏ l, Complex.exp (-(Complex.I * ((x l * sg (s l) : ℝ) : ℂ))))) / 2) =
      - (2 ^ Fintype.card ι * ((Real.sin (x i) : ℂ) * (Real.sin (x j) : ℂ) *
        ∏ l ∈ (univ.erase i).erase j, ((Real.cos (x l) : ℝ) : ℂ))) := by
    calc _ = (∑ s : ι → Bool, (sg (s i) : ℂ) * (sg (s j) : ℂ) *
          ∏ l, Complex.exp (Complex.I * ((x l * sg (s l) : ℝ) : ℂ)) +
        ∑ s : ι → Bool, (sg (s i) : ℂ) * (sg (s j) : ℂ) *
          ∏ l, Complex.exp (-(Complex.I * ((x l * sg (s l) : ℝ) : ℂ)))) / 2 := by
          rw [← sum_add_distrib, sum_div]
          exact sum_congr rfl fun s _ => by ring
      _ = _ := by rw [h1, h2]; ring
  rw [this]
  field_simp

end NoSignal
