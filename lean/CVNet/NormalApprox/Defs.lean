import CVNet.NormalApprox.Orthogonal
import CVNet.StatV
/-! # The statistic, its summands and the Stein factor -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet.NormalApprox
universe u
open CVArray

lemma int_sq_sum_orth {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i, BM (f i))
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ x, f i x * f j x ∂μ = 0) :
    ∫ x, (∑ i ∈ s, f i x) ^ 2 ∂μ = ∑ i ∈ s, ∫ x, f i x ^ 2 ∂μ := by
  have e1 : ∀ x, (∑ i ∈ s, f i x) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, f i x * f j x := by
    intro x; rw [sq, Finset.sum_mul_sum]
  simp_rw [e1]
  rw [integral_finsetSum _ fun i _ => (BM.sum _ fun j _ => (hf i).mul (hf j)).integrable μ]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j _ => ((hf i).mul (hf j)).integrable μ,
    Finset.sum_eq_single i (fun j hj hji => h i hi j hj hji.symm) (fun hn => absurd hi hn)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only; ring

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)

/-- `W = √n (R̂ - R̄)`. -/
noncomputable def W (x : Pt K b → Z) : ℝ := √((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)

/-- `T_i = ∑_{j in another fold} Δ_{ji}`. -/
noncomputable def TT (i : Pt K b) (x : Pt K b → Z) : ℝ :=
  ∑ j ∈ univ.filter (fun j : Pt K b => j.1 ≠ i.1), A.dJ P x j i ∅

/-- `Λ = n⁻¹ ∑ J_i (J_i + T_i)`. -/
noncomputable def Lam (x : Pt K b → Z) : ℝ :=
  (∑ i, A.J P x i ∅ * (A.J P x i ∅ + TT A P i x)) / ((K : ℝ) * b)

lemma npos (hK : 2 ≤ K) (hb : 2 ≤ b) : (0 : ℝ) < (K : ℝ) * b := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h2 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  positivity

lemma card_pt : (Fintype.card (Pt K b) : ℝ) = (K : ℝ) * b := by
  simp [Pt, Fintype.card_prod]

lemma sum_fst (g : Fin K → ℝ) : ∑ p : Pt K b, g p.1 = (b : ℝ) * ∑ k, g k := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

lemma W_eq (hK : 2 ≤ K) (hb : 2 ≤ b) (x : Pt K b → Z) :
    W A P x = (√((K : ℝ) * b))⁻¹ * ∑ p, A.J P x p ∅ := by
  have hn := npos hK hb
  have h1 : (K : ℝ) ≠ 0 := by
    have : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    exact this.ne'
  have h2 : (b : ℝ) ≠ 0 := by
    have : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    exact this.ne'
  have h3 : ∑ p, A.J P x p ∅ = ((K : ℝ) * b) * (A.Rhat x - A.Rbar P x) := by
    unfold CVArray.J CVArray.Rhat CVArray.Rbar
    rw [Finset.sum_sub_distrib, sum_fst (fun k => A.risk P x k ∅)]
    field_simp
  rw [h3, W, ← mul_assoc]
  congr 1
  have h4 : √((K : ℝ) * b) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  field_simp
  exact Real.sq_sqrt hn.le

variable [IsProbabilityMeasure P]

lemma dJ_same (x : Pt K b → Z) (p j : Pt K b) (B : Finset (Pt K b)) (h : j.1 = p.1) :
    A.dJ P x p j B = 0 := by
  rw [CVArray.dJ, A.J_insert_same P x p B j h, sub_self]

lemma dJ_update (x : Pt K b → Z) (p j : Pt K b) (B : Finset (Pt K b)) (q : Pt K b) (z : Z) (hqp : q ≠ p)
    (h : q.1 = p.1 ∨ q ∈ B) : A.dJ P (Function.update x q z) p j B = A.dJ P x p j B := by
  rw [CVArray.dJ, CVArray.dJ, A.J_update P x p B q z hqp h,
    A.J_update P x p (insert j B) q z hqp (h.imp id fun h => mem_insert_of_mem h)]

lemma M_nonneg {M Λ : ℝ} (hK : 2 ≤ K) (hS : A.Stab P M Λ) : 0 ≤ M := by
  have : Nonempty Z := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact (IsProbabilityMeasure.ne_zero P) (Measure.eq_zero_of_isEmpty P)
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  exact (abs_nonneg _).trans (hS.bdd (fun _ => z) ⟨0, by omega⟩ ∅ z)

variable {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
include hM

lemma BM_J (p : Pt K b) (B : Finset (Pt K b)) : BM (fun x => A.J P x p B) :=
  ⟨A.measurable_J P p B, 2 * M, fun x => A.abs_J_le P hM x p B⟩

lemma BM_dJ (p j : Pt K b) (B : Finset (Pt K b)) : BM (fun x => A.dJ P x p j B) :=
  (BM_J A P hM p B).sub (BM_J A P hM p (insert j B))

lemma BM_condVar (k : Fin K) (B : Finset (Pt K b)) : BM (fun x => A.condVar P x k B) :=
  ⟨A.measurable_condVar P k B, M ^ 2, fun x => by
    rw [abs_of_nonneg (A.condVar_le P hM x k B).1]; exact (A.condVar_le P hM x k B).2⟩

lemma BM_TT (i : Pt K b) : BM (TT A P i) := BM.sum _ fun j _ => BM_dJ A P hM j i ∅

lemma BM_Lam : BM (Lam A P) :=
  (BM.sum _ fun i _ => (BM_J A P hM i ∅).mul ((BM_J A P hM i ∅).add (BM_TT A P hM i))).div_const _

lemma BM_W (hK : 2 ≤ K) (hb : 2 ≤ b) : BM (W A P) := by
  have h : BM (fun x => (√((K : ℝ) * b))⁻¹ * ∑ p, A.J P x p ∅) :=
    (BM.const _).mul (BM.sum _ fun p _ => BM_J A P hM p ∅)
  have e : W A P = fun x => (√((K : ℝ) * b))⁻¹ * ∑ p, A.J P x p ∅ := by
    funext x; exact W_eq A P hK hb x
  rw [e]; exact h

lemma J_mean (p : Pt K b) (B : Finset (Pt K b)) {g : (Pt K b → Z) → ℝ} (hg : BM g)
    (hup : ∀ x z, g (Function.update x p z) = g x) :
    ∫ x, A.J P x p B * g x ∂sampleLaw K b P = 0 := by
  obtain ⟨hg, G, hG⟩ := hg
  exact A.integral_J_mul P hM p B hg hG hup

lemma dJ_mean (p j : Pt K b) (B : Finset (Pt K b)) {g : (Pt K b → Z) → ℝ} (hg : BM g)
    (hup : ∀ x z, g (Function.update x p z) = g x) :
    ∫ x, A.dJ P x p j B * g x ∂sampleLaw K b P = 0 := by
  have h1 := BM_J A P hM p B
  have h2 := BM_J A P hM p (insert j B)
  have e : ∀ x, A.dJ P x p j B * g x = A.J P x p B * g x - A.J P x p (insert j B) * g x := by
    intro x; rw [CVArray.dJ, sub_mul]
  simp_rw [e]
  rw [integral_sub ((h1.mul hg).integrable _) ((h2.mul hg).integrable _), J_mean A P hM p B hg hup,
    J_mean A P hM p (insert j B) hg hup, sub_zero]

end

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)
  [IsProbabilityMeasure P] {M Λ : ℝ}

lemma dJ_sq_le (hK : 2 ≤ K) (hb : 2 ≤ b) (hS : A.Stab P M Λ) (p j : Pt K b) (B : Finset (Pt K b))
    (hpj : p.1 ≠ j.1) (hB : B.card ≤ 1) :
    ∫ x, A.dJ P x p j B ^ 2 ∂sampleLaw K b P ≤ Λ / ((K : ℝ) * b) := by
  have hn := npos hK hb
  have h1 := int_sq_le (sampleLaw K b P) (BM_dJ A P hS.bdd p j B) hn
  have h2 := hS.one p j B hpj hB
  have h3 : ((K : ℝ) * b) * ∫ x, A.dJ P x p j B ^ 4 ∂sampleLaw K b P ≤ Λ / ((K : ℝ) * b) := by
    calc ((K : ℝ) * b) * ∫ x, A.dJ P x p j B ^ 4 ∂sampleLaw K b P
        ≤ ((K : ℝ) * b) * (Λ / ((K : ℝ) * b) ^ 2) := mul_le_mul_of_nonneg_left h2 hn.le
      _ = Λ / ((K : ℝ) * b) := by field_simp
  have h4 : 1 / ((K : ℝ) * b) ≤ Λ / ((K : ℝ) * b) := div_le_div_of_nonneg_right hS.one_le hn.le
  linarith

lemma TT_sq_le (hK : 2 ≤ K) (hb : 2 ≤ b) (hS : A.Stab P M Λ) (i : Pt K b) :
    ∫ x, TT A P i x ^ 2 ∂sampleLaw K b P ≤ K * Λ := by
  have hn := npos hK hb
  have hΛ : 0 ≤ Λ := zero_le_one.trans hS.one_le
  let S : Fin K → (Pt K b → Z) → ℝ := fun k x => ∑ v : Fin b, A.dJ P x (k, v) i ∅
  have hSB : ∀ k, BM (S k) := fun k => BM.sum _ fun v _ => BM_dJ A P hS.bdd (k, v) i ∅
  have e1 : ∀ x, TT A P i x = ∑ k, S k x := by
    intro x
    have h1 : TT A P i x = ∑ j : Pt K b, A.dJ P x j i ∅ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      simp only [mem_filter, mem_univ, true_and, not_not] at hj
      exact dJ_same A P x j i ∅ hj.symm
    rw [h1, Fintype.sum_prod_type]
  have e2 : ∀ x, TT A P i x ^ 2 ≤ K * ∑ k, S k x ^ 2 := by
    intro x
    rw [e1]
    have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin K))) (f := fun k => S k x)
    simpa using h1
  have e3 : ∀ k, ∫ x, S k x ^ 2 ∂sampleLaw K b P ≤ Λ / K := by
    intro k
    have h1 : ∫ x, S k x ^ 2 ∂sampleLaw K b P
        = ∑ v : Fin b, ∫ x, A.dJ P x (k, v) i ∅ ^ 2 ∂sampleLaw K b P := by
      refine int_sq_sum_orth _ _ (f := fun v x => A.dJ P x (k, v) i ∅)
        (fun v => BM_dJ A P hS.bdd (k, v) i ∅) fun v _ v' _ hvv => ?_
      refine dJ_mean A P hS.bdd (k, v) i ∅ (BM_dJ A P hS.bdd (k, v') i ∅) fun x z => ?_
      refine dJ_update A P x (k, v') i ∅ (k, v) z ?_ (Or.inl rfl)
      intro h; exact hvv (Prod.ext_iff.mp h).2
    rw [h1]
    have h2 : ∀ v : Fin b, ∫ x, A.dJ P x (k, v) i ∅ ^ 2 ∂sampleLaw K b P ≤ Λ / ((K : ℝ) * b) := by
      intro v
      by_cases hk : k = i.1
      · have h3 : ∀ x, A.dJ P x (k, v) i ∅ = 0 := fun x => dJ_same A P x (k, v) i ∅ hk.symm
        simp_rw [h3]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
        positivity
      · exact dJ_sq_le A P hK hb hS (k, v) i ∅ hk (by simp)
    calc ∑ v : Fin b, ∫ x, A.dJ P x (k, v) i ∅ ^ 2 ∂sampleLaw K b P
        ≤ ∑ _v : Fin b, Λ / ((K : ℝ) * b) := Finset.sum_le_sum fun v _ => h2 v
      _ = Λ / K := by
          have h2b : (b : ℝ) ≠ 0 := by
            have : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
            exact this.ne'
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  calc ∫ x, TT A P i x ^ 2 ∂sampleLaw K b P
      ≤ ∫ x, (K : ℝ) * ∑ k, S k x ^ 2 ∂sampleLaw K b P :=
        integral_mono (((BM_TT A P hS.bdd i).pow 2).integrable _)
          (((BM.const _).mul (BM.sum _ fun k _ => (hSB k).pow 2)).integrable _) e2
    _ = K * ∑ k, ∫ x, S k x ^ 2 ∂sampleLaw K b P := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ => ((hSB k).pow 2).integrable _]
    _ ≤ K * ∑ _k : Fin K, Λ / K := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => e3 k) hK0.le
    _ = K * Λ := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end

end CVNet.NormalApprox
