import PolyPrice.Mo
/-! # Expectations of polynomials in the slots -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

lemma prod_upd {S : Type*} [Fintype S] [DecidableEq S] (s : S) (x : ℝ) (f : S → ℝ) :
    x * ∏ s' ∈ univ.erase s, f s' = ∏ s', if s' = s then x else f s' := by
  rw [← Finset.mul_prod_erase univ (fun s' => if s' = s then x else f s') (Finset.mem_univ s)]
  simp only [ite_true]
  congr 1
  exact Finset.prod_congr rfl fun s' h => by rw [ite_eq_right (Finset.ne_of_mem_erase h)]

/-- Conditions on the law of one slot. -/
structure SL (K : ℕ) (C : ℝ) (ν : Measure (Fin K → ℝ)) : Prop where
  prob : IsProbabilityMeasure ν
  mo : ∀ l, Mo ν (fun u => u l)
  sec : ∀ l l', ∫ u, u l * u l' ∂ν = if l = l' then ((K : ℝ) - 1)⁻¹ else 0
  four : ∀ l, ∫ u, u l ^ 4 ∂ν ≤ C

/-- `y_k = ∑_{l≠k} u_l`. -/
def ys {K : ℕ} (k : Fin K) (u : Fin K → ℝ) : ℝ := ∑ l ∈ univ.filter (fun l => l ≠ k), u l

@[fun_prop] lemma measurable_ys {K : ℕ} (k : Fin K) : Measurable (ys k) := by unfold ys; fun_prop

section one
variable {K : ℕ} {C : ℝ} {ν : Measure (Fin K → ℝ)}

lemma SL.moy (h : SL K C ν) (k : Fin K) : Mo ν (ys k) := Mo.sum _ h.mo

lemma SL.yu (h : SL K C ν) (k l : Fin K) : ∫ u, ys k u * u l ∂ν = if l = k then 0 else ((K : ℝ) - 1)⁻¹ := by
  have := h.prob
  unfold ys
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => ((h.mo i).mul (h.mo l)).int]
  simp only [h.sec]
  rw [Finset.sum_ite_eq' (univ.filter fun i => i ≠ k) l]
  by_cases hl : l = k <;> simp [hl]

lemma SL.uy (h : SL K C ν) (k l : Fin K) : ∫ u, u l * ys k u ∂ν = if l = k then 0 else ((K : ℝ) - 1)⁻¹ := by
  rw [← h.yu k l]; exact integral_congr_ae (ae_of_all _ fun u => mul_comm _ _)

lemma SL.yy (h : SL K C ν) (hK : 2 ≤ K) (k l : Fin K) :
    ∫ u, ys k u * ys l u ∂ν = if k = l then 1 else ((K : ℝ) - 2) / ((K : ℝ) - 1) := by
  have := h.prob
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  have e : ∀ u : Fin K → ℝ, ys k u * ys l u = ∑ i ∈ univ.filter (fun i => i ≠ l), ys k u * u i := fun u => by
    rw [← Finset.mul_sum]; rfl
  simp only [e]
  rw [integral_finsetSum _ fun i _ => ((h.moy k).mul (h.mo i)).int]
  simp only [h.yu]
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left rfl]
    have : ∀ i ∈ univ.filter (fun i : Fin K => i ≠ k), (if i = k then 0 else ((K : ℝ) - 1)⁻¹) = ((K : ℝ) - 1)⁻¹ := by
      intro i hi
      rw [ite_eq_right (Finset.mem_filter.1 hi).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, card_ne hK k]
    exact mul_inv_cancel₀ hK1
  · rw [ite_eq_right hkl]
    have h1 : ∑ i ∈ univ.filter (fun i : Fin K => i ≠ l), (if i = k then 0 else ((K : ℝ) - 1)⁻¹)
        = ∑ i ∈ univ.filter (fun i : Fin K => i ≠ l), (((K : ℝ) - 1)⁻¹ - if i = k then ((K : ℝ) - 1)⁻¹ else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = k <;> simp [hi]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_ne hK l, Finset.sum_ite_eq']
    rw [ite_eq_left (by simp [hkl])]
    field_simp; ring

lemma SL.four_nonneg (h : SL K C ν) (k : Fin K) : 0 ≤ C := le_trans (integral_nonneg fun u => by positivity) (h.four k)

lemma sum_pow_four {S : Type*} (s : Finset S) (x : S → ℝ) : (∑ i ∈ s, x i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, x i ^ 4 := by
  have h1 : (∑ i ∈ s, x i) ^ 2 ≤ s.card * ∑ i ∈ s, x i ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : (∑ i ∈ s, x i ^ 2) ^ 2 ≤ s.card * ∑ i ∈ s, (x i ^ 2) ^ 2 := sq_sum_le_card_mul_sum_sq
  have h3 : ∀ i ∈ s, (x i ^ 2) ^ 2 = x i ^ 4 := fun i _ => by ring
  rw [Finset.sum_congr rfl h3] at h2
  have hc : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  calc (∑ i ∈ s, x i) ^ 4 = ((∑ i ∈ s, x i) ^ 2) ^ 2 := by ring
    _ ≤ (s.card * ∑ i ∈ s, x i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, x i ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * (s.card * ∑ i ∈ s, x i ^ 4) := by gcongr
    _ = _ := by ring

lemma SL.y4 (h : SL K C ν) (k : Fin K) : ∫ u, ys k u ^ 4 ∂ν ≤ (K : ℝ) ^ 4 * C := by
  have := h.prob
  have hC := h.four_nonneg k
  have hc : ((univ.filter (fun l : Fin K => l ≠ k)).card : ℝ) ≤ K := by
    have := Finset.card_filter_le (univ : Finset (Fin K)) (fun l => l ≠ k)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ (univ.filter (fun l : Fin K => l ≠ k)).card := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  calc ∫ u, ys k u ^ 4 ∂ν
      ≤ ∫ u, ((univ.filter (fun l : Fin K => l ≠ k)).card : ℝ) ^ 3 * ∑ l ∈ univ.filter (fun l => l ≠ k), u l ^ 4 ∂ν :=
        integral_mono ((h.moy k).pow 4).int ((Mo.sum _ fun l => (h.mo l).pow 4).cmul _).int
          fun u => sum_pow_four _ _
    _ = ((univ.filter (fun l : Fin K => l ≠ k)).card : ℝ) ^ 3 * ∑ l ∈ univ.filter (fun l => l ≠ k), ∫ u, u l ^ 4 ∂ν := by
        rw [integral_const_mul, integral_finsetSum _ fun l _ => ((h.mo l).pow 4).int]
    _ ≤ (K : ℝ) ^ 3 * (K * C) := by
        gcongr
        calc _ ≤ ∑ _l ∈ univ.filter (fun l : Fin K => l ≠ k), C := Finset.sum_le_sum fun l _ => h.four l
          _ = ((univ.filter (fun l : Fin K => l ≠ k)).card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ K * C := by gcongr
    _ = _ := by ring

end one

section
variable {K r : ℕ} {C : ℝ} {ν : Measure (Fin K → ℝ)}

/-- `Π = ∏_s y_k^s`. -/
def Pp (k : Fin K) (U : Fin r → Fin K → ℝ) : ℝ := ∏ s, ys k (U s)

/-- `Q_k = ∑_s u_k^s ∏_{s'≠s} y_k^{s'}`. -/
def Qq (k : Fin K) (U : Fin r → Fin K → ℝ) : ℝ := ∑ s, U s k * ∏ s' ∈ univ.erase s, ys k (U s')

/-- The `s'`-th factor of the `s`-th term of `Q_k`. -/
def qf (k : Fin K) (s s' : Fin r) (u : Fin K → ℝ) : ℝ := if s' = s then u k else ys k u

lemma Qq_eq (k : Fin K) (U : Fin r → Fin K → ℝ) : Qq k U = ∑ s, ∏ s', qf k s s' (U s') := by
  unfold Qq qf
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [prod_upd s (U s k) fun s' => ys k (U s')]
  exact Finset.prod_congr rfl fun s' _ => by by_cases h : s' = s <;> simp [h]

@[fun_prop] lemma measurable_Pp (k : Fin K) : Measurable (Pp k : (Fin r → Fin K → ℝ) → ℝ) := by unfold Pp; fun_prop
@[fun_prop] lemma measurable_Qq (k : Fin K) : Measurable (Qq k : (Fin r → Fin K → ℝ) → ℝ) := by unfold Qq; fun_prop

lemma SL.moq (h : SL K C ν) (k : Fin K) (s s' : Fin r) : Mo ν (qf k s s') := by
  unfold qf
  by_cases hs : s' = s
  · simp only [hs, ite_true]; exact h.mo k
  · simp only [hs, ite_false]; exact h.moy k

lemma SL.moP (h : SL K C ν) (k : Fin K) : Mo (Measure.pi fun _ : Fin r => ν) (Pp k) := by
  have := h.prob
  exact Mo.prod _ fun s => (h.moy k).pi s

lemma SL.moQ (h : SL K C ν) (k : Fin K) : Mo (Measure.pi fun _ : Fin r => ν) (Qq k) := by
  have := h.prob
  have e : (Qq k : (Fin r → Fin K → ℝ) → ℝ) = fun U => ∑ s, ∏ s', qf k s s' (U s') := funext (Qq_eq k)
  rw [e]
  exact Mo.sum _ fun s => Mo.prod _ fun s' => (h.moq k s s').pi s'

lemma SL.PP (h : SL K C ν) (hK : 2 ≤ K) (k : Fin K) : ∫ U : Fin r → Fin K → ℝ, Pp k U ^ 2 ∂(Measure.pi fun _ => ν) = 1 := by
  have := h.prob
  have e : ∀ U : Fin r → Fin K → ℝ, Pp k U ^ 2 = ∏ s, ys k (U s) * ys k (U s) := fun U => by
    rw [Finset.prod_mul_distrib, sq]; rfl
  simp only [e]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ u => ys k u * ys k u)]
  simp [h.yy hK]

/-- `q = (K-2)/(K-1)`. -/
noncomputable def qK (K : ℕ) : ℝ := ((K : ℝ) - 2) / ((K : ℝ) - 1)

lemma SL.PQ (h : SL K C ν) (hK : 2 ≤ K) {k l : Fin K} (hl : l ≠ k) :
    ∫ U : Fin r → Fin K → ℝ, Pp k U * Qq l U ∂(Measure.pi fun _ => ν) = r * (((K : ℝ) - 1)⁻¹ * qK K ^ (r - 1)) := by
  have := h.prob
  have e : ∀ U : Fin r → Fin K → ℝ, Pp k U * Qq l U = ∑ s, ∏ s', ys k (U s') * qf l s s' (U s') := fun U => by
    rw [Qq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Finset.prod_mul_distrib]; rfl
  simp only [e]
  rw [integral_finsetSum _ fun s _ => (Mo.prod _ fun s' => ((h.moy k).mul (h.moq l s s')).pi s').int]
  have h1 : ∀ s : Fin r, ∫ U : Fin r → Fin K → ℝ, ∏ s', ys k (U s') * qf l s s' (U s') ∂(Measure.pi fun _ => ν)
      = ((K : ℝ) - 1)⁻¹ * qK K ^ (r - 1) := by
    intro s
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun s' u => ys k u * qf l s s' u)]
    have h2 : ∀ s' : Fin r, ∫ u, ys k u * qf l s s' u ∂ν = if s' = s then ((K : ℝ) - 1)⁻¹ else qK K := by
      intro s'
      unfold qf
      by_cases hs : s' = s
      · simp only [hs, ite_true]; rw [h.yu, ite_eq_right hl]
      · simp only [hs, ite_false]; rw [h.yy hK, ite_eq_right (Ne.symm hl)]; rfl
    simp only [h2]
    rw [← prod_upd s _ fun _ => qK K, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ,
      Fintype.card_fin]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma SL.QQ (h : SL K C ν) (hK : 2 ≤ K) (k : Fin K) :
    ∫ U : Fin r → Fin K → ℝ, Qq k U * Qq k U ∂(Measure.pi fun _ => ν) = r * ((K : ℝ) - 1)⁻¹ := by
  have := h.prob
  have e : ∀ U : Fin r → Fin K → ℝ, Qq k U * Qq k U = ∑ s, ∑ t, ∏ s', qf k s s' (U s') * qf k t s' (U s') := fun U => by
    rw [Qq_eq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [Finset.prod_mul_distrib]
  simp only [e]
  rw [integral_finsetSum _ fun s _ => (Mo.sum _ fun t => Mo.prod _ fun s' => ((h.moq k s s').mul (h.moq k t s')).pi s').int]
  have h1 : ∀ s : Fin r, ∫ U : Fin r → Fin K → ℝ, ∑ t, ∏ s', qf k s s' (U s') * qf k t s' (U s') ∂(Measure.pi fun _ => ν)
      = ((K : ℝ) - 1)⁻¹ := by
    intro s
    rw [integral_finsetSum _ fun t _ => (Mo.prod _ fun s' => ((h.moq k s s').mul (h.moq k t s')).pi s').int,
      Finset.sum_eq_single s]
    · rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun s' u => qf k s s' u * qf k s s' u)]
      have h2 : ∀ s' : Fin r, ∫ u, qf k s s' u * qf k s s' u ∂ν = if s' = s then ((K : ℝ) - 1)⁻¹ else 1 := by
        intro s'
        unfold qf
        by_cases hs : s' = s
        · simp only [hs, ite_true]; rw [h.sec, ite_eq_left rfl]
        · simp only [hs, ite_false]; rw [h.yy hK, ite_eq_left rfl]
      simp only [h2]
      rw [Finset.prod_ite_eq' univ s, ite_eq_left (Finset.mem_univ s)]
    · intro t _ ht
      rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun s' u => qf k s s' u * qf k t s' u)]
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      unfold qf
      simp only [ite_true, Ne.symm ht, ite_false]
      rw [h.uy, ite_eq_left rfl]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma SL.QQ' (h : SL K C ν) (hK : 2 ≤ K) {k l : Fin K} (hkl : k ≠ l) :
    ∫ U : Fin r → Fin K → ℝ, Qq k U * Qq l U ∂(Measure.pi fun _ => ν)
      = r * (((r : ℝ) - 1) * ((((K : ℝ) - 1)⁻¹) ^ 2 * qK K ^ (r - 2))) := by
  have := h.prob
  have e : ∀ U : Fin r → Fin K → ℝ, Qq k U * Qq l U = ∑ s, ∑ t, ∏ s', qf k s s' (U s') * qf l t s' (U s') := fun U => by
    rw [Qq_eq, Qq_eq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [Finset.prod_mul_distrib]
  simp only [e]
  rw [integral_finsetSum _ fun s _ => (Mo.sum _ fun t => Mo.prod _ fun s' => ((h.moq k s s').mul (h.moq l t s')).pi s').int]
  have h1 : ∀ s : Fin r, ∫ U : Fin r → Fin K → ℝ, ∑ t, ∏ s', qf k s s' (U s') * qf l t s' (U s') ∂(Measure.pi fun _ => ν)
      = ((r : ℝ) - 1) * ((((K : ℝ) - 1)⁻¹) ^ 2 * qK K ^ (r - 2)) := by
    intro s
    rw [integral_finsetSum _ fun t _ => (Mo.prod _ fun s' => ((h.moq k s s').mul (h.moq l t s')).pi s').int]
    have h2 : ∀ t : Fin r, ∫ U : Fin r → Fin K → ℝ, ∏ s', qf k s s' (U s') * qf l t s' (U s') ∂(Measure.pi fun _ => ν)
        = if t = s then 0 else (((K : ℝ) - 1)⁻¹) ^ 2 * qK K ^ (r - 2) := by
      intro t
      rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun s' u => qf k s s' u * qf l t s' u)]
      by_cases ht : t = s
      · rw [ite_eq_left ht]
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        unfold qf
        simp only [ite_true, ht]
        rw [h.sec, ite_eq_right hkl]
      · rw [ite_eq_right ht]
        have h3 : ∀ s' : Fin r, ∫ u, qf k s s' u * qf l t s' u ∂ν
            = if s' = s then ((K : ℝ) - 1)⁻¹ else if s' = t then ((K : ℝ) - 1)⁻¹ else qK K := by
          intro s'
          unfold qf
          by_cases hs : s' = s
          · have hst : ¬ s = t := fun e => ht e.symm
            simp only [hs, ite_true, hst, ite_false]
            rw [h.uy, ite_eq_right hkl]
          · by_cases hs' : s' = t
            · simp only [hs', ite_true, ite_false, ht]
              rw [h.yu, ite_eq_right (Ne.symm hkl)]
            · simp only [hs, hs', ite_false]
              rw [h.yy hK, ite_eq_right hkl]; rfl
        simp only [h3]
        rw [← prod_upd s, ← Finset.mul_prod_erase (univ.erase s) _ (Finset.mem_erase.2 ⟨ht, Finset.mem_univ t⟩)]
        simp only [ite_true]
        have h4 : ∀ s' ∈ (univ.erase s).erase t, (if s' = t then ((K : ℝ) - 1)⁻¹ else qK K) = qK K := fun s' h' =>
          ite_eq_right (Finset.ne_of_mem_erase h')
        rw [Finset.prod_congr rfl h4, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ht, Finset.mem_univ t⟩),
          Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
        ring
    simp only [h2]
    have h5 : ∀ t : Fin r, (if t = s then (0 : ℝ) else (((K : ℝ) - 1)⁻¹) ^ 2 * qK K ^ (r - 2))
        = (((K : ℝ) - 1)⁻¹) ^ 2 * qK K ^ (r - 2) - if t = s then (((K : ℝ) - 1)⁻¹) ^ 2 * qK K ^ (r - 2) else 0 := by
      intro t; by_cases ht : t = s <;> simp [ht]
    simp only [h5, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma SL.C1 (h : SL K C ν) (hK : 2 ≤ K) (k : Fin K) :
    (∫ u, ys k u ^ 4 ∂ν ≤ (K : ℝ) ^ 4 * C) ∧ (∫ u, u k ^ 4 ∂ν ≤ (K : ℝ) ^ 4 * C) := by
  refine ⟨h.y4 k, (h.four k).trans ?_⟩
  have hC := h.four_nonneg k
  have hK1 : (1 : ℝ) ≤ (K : ℝ) ^ 4 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    exact one_le_pow₀ this
  nlinarith

lemma SL.P4 (h : SL K C ν) (hK : 2 ≤ K) (k : Fin K) :
    ∫ U : Fin r → Fin K → ℝ, Pp k U ^ 4 ∂(Measure.pi fun _ => ν) ≤ ((K : ℝ) ^ 4 * C) ^ r := by
  have := h.prob
  have e : ∀ U : Fin r → Fin K → ℝ, Pp k U ^ 4 = ∏ s, ys k (U s) ^ 4 := fun U => by rw [Finset.prod_pow]; rfl
  simp only [e]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ u => ys k u ^ 4)]
  refine (Finset.prod_le_prod₀ (fun s _ => integral_nonneg fun u => by positivity) fun s _ => (h.C1 hK k).1).trans ?_
  simp

lemma SL.Q4 (h : SL K C ν) (hK : 2 ≤ K) (k : Fin K) :
    ∫ U : Fin r → Fin K → ℝ, Qq k U ^ 4 ∂(Measure.pi fun _ => ν) ≤ (r : ℝ) ^ 4 * ((K : ℝ) ^ 4 * C) ^ r := by
  have := h.prob
  have h1 : ∀ s : Fin r, ∫ U : Fin r → Fin K → ℝ, (∏ s', qf k s s' (U s')) ^ 4 ∂(Measure.pi fun _ => ν)
      ≤ ((K : ℝ) ^ 4 * C) ^ r := by
    intro s
    simp only [← Finset.prod_pow]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun s' u => qf k s s' u ^ 4)]
    refine (Finset.prod_le_prod₀ (fun s' _ => integral_nonneg fun u => by positivity)
      (g := fun _ => (K : ℝ) ^ 4 * C) fun s' _ => ?_).trans ?_
    · unfold qf
      by_cases hs : s' = s
      · simp only [hs, ite_true]; exact (h.C1 hK k).2
      · simp only [hs, ite_false]; exact (h.C1 hK k).1
    · simp
  have hm : ∀ s : Fin r, Mo (Measure.pi fun _ : Fin r => ν) (fun U : Fin r → Fin K → ℝ => ∏ s', qf k s s' (U s')) := fun s =>
    Mo.prod _ fun s' => (h.moq k s s').pi s'
  calc ∫ U : Fin r → Fin K → ℝ, Qq k U ^ 4 ∂(Measure.pi fun _ => ν)
      ≤ ∫ U : Fin r → Fin K → ℝ, (r : ℝ) ^ 3 * ∑ s, (∏ s', qf k s s' (U s')) ^ 4 ∂(Measure.pi fun _ => ν) := by
        refine integral_mono ((h.moQ k).pow 4).int ((Mo.sum _ fun s => (hm s).pow 4).cmul _).int fun U => ?_
        simp only [Qq_eq]
        have := sum_pow_four (univ : Finset (Fin r)) fun s => ∏ s', qf k s s' (U s')
        rwa [Finset.card_univ, Fintype.card_fin] at this
    _ = (r : ℝ) ^ 3 * ∑ s, ∫ U : Fin r → Fin K → ℝ, (∏ s', qf k s s' (U s')) ^ 4 ∂(Measure.pi fun _ => ν) := by
        rw [integral_const_mul, integral_finsetSum _ fun s _ => ((hm s).pow 4).int]
    _ ≤ (r : ℝ) ^ 3 * ∑ _s : Fin r, ((K : ℝ) ^ 4 * C) ^ r := by
        gcongr with s _; exact h1 s
    _ = _ := by simp; ring

end
end PolyPrice
