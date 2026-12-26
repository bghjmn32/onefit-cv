import Secret.RankOne
import Secret.RelCov
/-! # The covariance comparison for one good set of raw data -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open PriceOfTable (TVLe)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret

variable {K b d κ : ℕ} {t e0 R h : ℝ} {x : Pt K b → Raw d}

/-- Blocks of a vector indexed by `Ix`. -/
def blk (c : Ix K d → ℝ) (k : Fin K) : Fin d → ℝ := fun j => c (Sum.inl (k, j))

/-- Square root of the reference variance of a linear combination. -/
noncomputable def Nr (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (v : ℝ) (c : Ix K d → ℝ) : ℝ :=
  √(dot (fun i => ∑ s, c s * uE e0 κ x v s i) (fun i => ∑ s, c s * uE e0 κ x v s i))

theorem sum_blk (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (c : Ix K d → ℝ) (i : Hid K d) :
    ∑ q : Fin K × Fin d, c (Sum.inl q) * cV hard e0 κ x q.1 (Pi.single q.2 1) (uc x q.2) i
      = ∑ k, cV hard e0 κ x k (blk c k) (dot (blk c k) (uc x)) i := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ => cV_coord hard e0 κ x k (blk c k) (uc x) i

theorem ref_var (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) {v : ℝ} (hv : 0 ≤ v) (c : Ix K d → ℝ) :
    dot (fun i => ∑ s, c s * uE e0 κ x v s i) (fun i => ∑ s, c s * uE e0 κ x v s i)
      = dot (fun i => ∑ k, cV false e0 κ x k (blk c k) (dot (blk c k) (uc x)) i) (fun i => ∑ k, cV false e0 κ x k (blk c k) (dot (blk c k) (uc x)) i)
        + c (Sum.inr ()) ^ 2 * v := by
  have h1 : (fun i => ∑ s, c s * uE e0 κ x v s i)
      = Sum.elim (fun i => ∑ k, cV false e0 κ x k (blk c k) (dot (blk c k) (uc x)) i) fun _ => c (Sum.inr ()) * √v := by
    funext i
    rw [Fintype.sum_sum_type]
    rcases i with i | i
    · simp only [uE, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
      exact sum_blk false e0 κ x c i
    · simp only [uE, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add, Finset.univ_unique, Finset.sum_singleton]
  rw [h1]
  have h2 : ∀ f : Hid K d → ℝ, ∀ a : ℝ, dot (Sum.elim f fun _ : Unit => a) (Sum.elim f fun _ : Unit => a) = dot f f + a * a := fun f a => by
    simp [dot, Fintype.sum_sum_type]
  rw [h2, mul_mul_mul_comm, Real.mul_self_sqrt hv, sq]

theorem Nr_sq (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (v : ℝ) (c : Ix K d → ℝ) :
    Nr e0 κ x v c ^ 2 = dot (fun i => ∑ s, c s * uE e0 κ x v s i) (fun i => ∑ s, c s * uE e0 κ x v s i) := Real.sq_sqrt (dot_self_nonneg _)

theorem dir_Nr (C : Cmp K b d κ t e0 R h x) {v : ℝ} (hv : 1 ≤ v) (c : Ix K d → ℝ) : Dir R e0 t κ x (blk c) (Nr e0 κ x v c) := by
  refine dir_of_var C.S C.he C.he1 C.hx C.hR (blk c) (Real.sqrt_nonneg _) ?_
  rw [Nr_sq, ref_var e0 κ x (by linarith)]
  have : 0 ≤ c (Sum.inr ()) ^ 2 * v := by positivity
  linarith

theorem err_Nr {v : ℝ} (hv : 1 ≤ v) (c : Ix K d → ℝ) : |c (Sum.inr ())| ≤ 1 * Nr e0 κ x v c := by
  rw [one_mul]
  refine Real.abs_le_sqrt ?_
  rw [ref_var e0 κ x (by linarith)]
  have h1 := dot_self_nonneg fun i => ∑ k, cV false e0 κ x k (blk c k) (dot (blk c k) (uc x)) i
  nlinarith [sq_nonneg (c (Sum.inr ()))]

theorem sum_oneF (c : Ix K d → ℝ) : ∑ s, c s * oneF K d s = c (Sum.inr ()) := by
  simp [Fintype.sum_sum_type, oneF]

theorem sum_yF (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (c : Ix K d → ℝ) :
    ∑ s, c s * yF e0 κ x s = ∑ k, ∑ l, dot (cV true e0 κ x k (blk c k) (dot (blk c k) (uc x))) (cV true e0 κ x l (fv x l) (etaF x l)) := by
  have h1 : ∑ s, c s * yF e0 κ x s = dot (fun i => ∑ q : Fin K × Fin d, c (Sum.inl q) * cV true e0 κ x q.1 (Pi.single q.2 1) (uc x q.2) i) (cF true e0 κ x) := by
    rw [Fintype.sum_sum_type, NetPrice.dot_sum_left univ (fun (q : Fin K × Fin d) i => c (Sum.inl q) * cV true e0 κ x q.1 (Pi.single q.2 1) (uc x q.2) i)]
    simp only [yF, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun q _ => (NetPrice.dot_smul_left _ _ _).symm
  rw [h1]
  simp only [sum_blk]
  exact dot_sum_cV true true e0 κ x (blk c) (fun l => fv x l) (fun k => dot (blk c k) (uc x)) (etaF x)

theorem yF_le (C : Cmp K b d κ t e0 R h x) {v : ℝ} (hv : 1 ≤ v) (c : Ix K d → ℝ) :
    |∑ s, c s * yF e0 κ x s| ≤ K ^ 2 * YK K * h * Nr e0 κ x v c := by
  rw [sum_yF]
  have h1 := abs_sum_le_const univ (fun k => ∑ l, dot (cV true e0 κ x k (blk c k) (dot (blk c k) (uc x))) (cV true e0 κ x l (fv x l) (etaF x l)))
    fun k _ => abs_sum_le_const univ _ fun l _ => cmp_cross C (dir_Nr C hv c) k l
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans (le_of_eq ?_)
  ring

theorem sum_aL (c : Ix K d → ℝ) (k : Fin K) (r : ℝ) (p : Fin d → ℝ) :
    ∑ s, c s * Sum.elim (fun q : Fin K × Fin d => if q.1 = k then r * p q.2 else 0) (fun _ : Unit => (0 : ℝ)) s = r * dot (blk c k) p := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · unfold dot blk
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [ite_true]; ring
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun j _ => by simp only [ite_eq_right hk', mul_zero]
  · intro hk; exact absurd (Finset.mem_univ _) hk

/-- Constant of the comparison. -/
noncomputable def CK (K : ℕ) : ℝ := 2 * (((K : ℝ) * K + 3) + 1) * (K ^ 5 * DK K + 2 * (K ^ 2 * YK K) + 1)

/-- **Comparison for one good set of raw data.** -/
theorem cov_close (C : Cmp K b d κ t e0 R h x) {v : ℝ} (hv : 1 ≤ v) (hV : |dot (cF true e0 κ x) (cF true e0 κ x) - v| ≤ h) :
    TVLe (hatLaw true e0 κ x) ((hatLaw false e0 κ x).fst.prod (gaussianReal 0 v.toNNReal)) (CK K * h) := by
  have S := C.S
  have h1 := S.K2; have h5 := S.dR; have hh := C.hh
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 h5
  have hD : 0 < DK K := by unfold DK; positivity
  have hY : 0 < YK K := by unfold YK; positivity
  set V := dot (cF true e0 κ x) (cF true e0 κ x) - v with hVd
  let w : (Fin K × Fin K) ⊕ Fin 3 → ℝ := Sum.elim (fun _ => K ^ 2 * DK K * h / √d) ![K ^ 2 * YK K * h, 1, h]
  let w' : (Fin K × Fin K) ⊕ Fin 3 → ℝ := Sum.elim (fun _ => K * (√d * h)) ![1, K ^ 2 * YK K * h, 1]
  have hw : ∀ j, 0 < w j := by
    rintro (p | j)
    · simp only [w, Sum.elim_inl]; positivity
    · fin_cases j <;> simp [w] <;> positivity
  have hw' : ∀ j, 0 < w' j := by
    rintro (p | j)
    · simp only [w', Sum.elim_inl]; positivity
    · fin_cases j <;> simp [w']; positivity
  have sqb : ∀ {a r : ℝ} (c : Ix K d → ℝ), |a| ≤ r * Nr e0 κ x v c →
      a ^ 2 ≤ r ^ 2 * dot (fun i => ∑ s, c s * uE e0 κ x v s i) (fun i => ∑ s, c s * uE e0 κ x v s i) := fun {a r} c ha => by
    rw [← Nr_sq, ← mul_pow, ← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have key := tvLe_rankOnes (uH e0 κ x) (uE e0 κ x v) (aL e0 κ x V) (aR e0 κ x) w w' hw hw' ?_ ?_ (diff_rankOnes C (by linarith))
  · rw [hatLaw_true S.hK S.hb S.d1, hatLaw_ref S.hK S.hb S.d1]
    refine (key.map measurable_rd).mono ?_
    have e1 : ∑ j, w j * w' j = K ^ 5 * DK K * h ^ 2 + 2 * (K ^ 2 * YK K * h) + h := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_three]
      simp only [w, w', Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      field_simp
      ring
    have e2 : (Fintype.card ((Fin K × Fin K) ⊕ Fin 3) : ℝ) = K * K + 3 := by simp
    rw [e1, e2]
    have e5 : CK K * h = 2 * (((K : ℝ) * K + 3) + 1) * ((K ^ 5 * DK K + 2 * (K ^ 2 * YK K) + 1) * h) := by unfold CK; ring
    rw [e5]
    have e6 : (0 : ℝ) ≤ 2 * (((K : ℝ) * K + 3) + 1) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ e6
    have e3 : h ^ 2 ≤ h := by have := C.hh1; nlinarith
    have e4 : (K : ℝ) ^ 5 * DK K * h ^ 2 ≤ K ^ 5 * DK K * h := mul_le_mul_of_nonneg_left e3 (by positivity)
    linarith
  · rintro (⟨k, l⟩ | j) c
    · refine sqb c ?_
      simp only [aL, w, Sum.elim_inl]
      rw [sum_aL]
      exact cmp_wt C (dir_Nr C hv c) k l
    · fin_cases j
      · refine sqb c ?_
        simpa [aL, w] using yF_le C hv c
      · refine sqb c ?_
        change |∑ s, c s * oneF K d s| ≤ 1 * Nr e0 κ x v c
        rw [sum_oneF]; exact err_Nr hv c
      · refine sqb c ?_
        have h7 : ∑ s, c s * (V * oneF K d s) = V * c (Sum.inr ()) := by
          rw [← sum_oneF c, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
        have h8 := amul hV (err_Nr (e0 := e0) (κ := κ) (x := x) hv c)
        rw [one_mul] at h8
        simpa [aL, w, h7] using h8
  · rintro (⟨k, l⟩ | j) c
    · refine sqb c ?_
      simp only [aR, w', Sum.elim_inl]
      have h7 := sum_aL c l 1 (avec x k)
      simp only [one_mul] at h7
      rw [h7]
      refine (avec_dir S (fun m => cmp_gv C (dir_Nr C hv c) l m) k).trans (le_of_eq ?_)
      ring
    · fin_cases j
      · refine sqb c ?_
        change |∑ s, c s * oneF K d s| ≤ 1 * Nr e0 κ x v c
        rw [sum_oneF]; exact err_Nr hv c
      · refine sqb c ?_
        simpa [aR, w'] using yF_le C hv c
      · refine sqb c ?_
        change |∑ s, c s * oneF K d s| ≤ 1 * Nr e0 κ x v c
        rw [sum_oneF]; exact err_Nr hv c

end Secret
