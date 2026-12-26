import ZO.DC
import ZO.Params
/-! # `D` and `C` of the classification problem -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

section side
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P]
  {p θ τ ε δ εN : ℝ} {v : ℝ≥0} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {ζ : Ξ → Pt K b → ℝ} {L : Ξ → ℝ}

/-- (table, fold risks) in the ideal world. -/
noncomputable def iOut (δ p : ℝ) (ζ : Ξ → Pt K b → ℝ) (w : Ξ × Smo K b) : TR K b := (eTab δ (ζ w.1) w.2, rTab δ p w.2)

lemma measurable_iOut (h : Base K b p θ τ ε v Q ζ L) (δ : ℝ) : Measurable (iOut δ p ζ) :=
  (measurable_eTab h.meas δ).prodMk ((measurable_rTab δ p).comp measurable_snd)

lemma foldRisk_mem (two : ∀ S z, ℓ S z = 0 ∨ ℓ S z = 1) (x : Pt K b → Z) (k : Fin K) :
    0 ≤ foldRisk ℓ P x k ∧ foldRisk ℓ P x k ≤ 1 := by
  unfold foldRisk
  constructor
  · refine integral_nonneg fun z => ?_
    rcases two (trainSet x k) z with h | h <;> rw [h] <;> simp
  · have h := norm_integral_le_of_norm_le_const (μ := P) (f := fun z => ℓ (trainSet x k) z) (C := 1)
      (Eventually.of_forall fun z => by rcases two (trainSet x k) z with h | h <;> rw [h] <;> simp)
    rw [probReal_univ, mul_one] at h
    exact (le_abs_self _).trans h

lemma jj_real (two : ∀ S z, ℓ S z = 0 ∨ ℓ S z = 1) (mℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (mR : Measurable (foldRisk (K := K) (b := b) ℓ P)) : ∀ᵐ o ∂fullLaw K b ℓ P, ∀ i, |jj o i| ≤ 1 := by
  have mS : MeasurableSet {o : TR K b | ∀ i, |jj o i| ≤ 1} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_jj i).abs measurable_const
  unfold fullLaw
  rw [ae_map_iff (mℓ.prodMk mR).aemeasurable mS]
  refine Eventually.of_forall fun x i => ?_
  obtain ⟨r0, r1⟩ := foldRisk_mem (P := P) two x i.1
  show |ℓ (trainSet x i.1) (x i) - foldRisk ℓ P x i.1| ≤ 1
  rcases two (trainSet x i.1) (x i) with e | e <;> rw [e, abs_le] <;> constructor <;> linarith

theorem pair_near (h : Base K b p θ τ ε v Q ζ L) (p0 : 0 ≤ p) (p1 : p ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1)
    (two : ∀ S z, ℓ S z = 0 ∨ ℓ S z = 1) (mℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (mR : Measurable (foldRisk (K := K) (b := b) ℓ P))
    (tv : TVLe (fullLaw K b ℓ P) ((Q.prod (smoLaw K b)).map (iOut δ p ζ)) εN) (i j : Pt K b) :
    |∫ o, jj o i * jj o j ∂fullLaw K b ℓ P - ∫ w, jI δ p ζ w i * jI δ p ζ w j ∂Q.prod (smoLaw K b)| ≤ 2 * εN := by
  have mO := measurable_iOut h δ
  have pI : IsProbabilityMeasure ((Q.prod (smoLaw K b)).map (iOut δ p ζ)) :=
    (Measure.isProbabilityMeasure_map_iff mO.aemeasurable).2 inferInstance
  have pF : IsProbabilityMeasure (fullLaw K b ℓ P) :=
    (Measure.isProbabilityMeasure_map_iff (mℓ.prodMk mR).aemeasurable).2 inferInstance
  have m : Measurable fun o : TR K b => jj o i * jj o j := (measurable_jj i).mul (measurable_jj j)
  have a1 : ∀ᵐ o ∂fullLaw K b ℓ P, |jj o i * jj o j| ≤ 1 := (jj_real two mℓ mR).mono fun o ho => by
    rw [abs_mul]; exact (mul_le_mul (ho i) (ho j) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have a2 : ∀ᵐ o ∂(Q.prod (smoLaw K b)).map (iOut δ p ζ), |jj o i * jj o j| ≤ 1 := by
    rw [ae_map_iff mO.aemeasurable (measurableSet_le m.abs measurable_const)]
    exact (jI_abs h p0 p1 d0 d1).mono fun w hw => by
      show |jI δ p ζ w i * jI δ p ζ w j| ≤ 1
      rw [abs_mul]; exact (mul_le_mul (hw i) (hw j) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have t := tv_integral tv m a1 a2
  rw [integral_map mO.aemeasurable m.aestronglyMeasurable] at t
  exact t

theorem D_side (h : Base K b p θ τ ε v Q ζ L) (hK : 0 < K) (hb : 0 < b) (p0 : 0 ≤ p) (p1 : p ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1)
    (two : ∀ S z, ℓ S z = 0 ∨ ℓ S z = 1) (mℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (mR : Measurable (foldRisk (K := K) (b := b) ℓ P))
    (tv : TVLe (fullLaw K b ℓ P) ((Q.prod (smoLaw K b)).map (iOut δ p ζ)) εN) :
    |Dn K b ℓ P - p| ≤ δ + 2 * (p + δ) ^ 2 + 2 * εN := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < K * b := by positivity
  rw [Dn_full mℓ mR]
  have each : ∀ i : Pt K b, |∫ o, jj o i ^ 2 ∂fullLaw K b ℓ P - p| ≤ δ + 2 * (p + δ) ^ 2 + 2 * εN := fun i => by
    have a := pair_near h p0 p1 d0 d1 two mℓ mR tv i i
    have c := jI_sq h p0 p1 d0 d1 i
    simp only [← sq] at a
    rw [abs_le] at a c ⊢
    constructor <;> linarith [a.1, a.2, c.1, c.2]
  have e : (∑ i : Pt K b, ∫ o, jj o i ^ 2 ∂fullLaw K b ℓ P) / ((K : ℝ) * b) - p
      = (∑ i : Pt K b, (∫ o, jj o i ^ 2 ∂fullLaw K b ℓ P - p)) / ((K : ℝ) * b) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => each i).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma sum_cross (G : ℝ) :
    ∑ i : Pt K b, ∑ j : Pt K b, (if i.1 = j.1 then 0 else G) = (K * b) * (((K : ℝ) - 1) * b * G) := by
  classical
  have h1 : ∀ i : Pt K b, ∑ j : Pt K b, (if i.1 = j.1 then 0 else G) = ((K : ℝ) - 1) * b * G := fun i => by
    have h2 : ∀ j : Pt K b, (if i.1 = j.1 then 0 else G) = G - (if i.1 = j.1 then G else 0) := fun j => by split_ifs <;> simp
    have h3 : ∑ j : Pt K b, (if i.1 = j.1 then G else 0) = ∑ t : Fin K, ∑ _s : Fin b, (if i.1 = t then G else 0) :=
      Fintype.sum_prod_type (fun j : Pt K b => if i.1 = j.1 then G else 0)
    have h4 : ∑ t : Fin K, ∑ _s : Fin b, (if i.1 = t then G else 0) = b * G := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    simp_rw [h2]
    rw [Finset.sum_sub_distrib, h3, h4, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem C_side (h : Base K b p θ τ ε v Q ζ L) (hK : 0 < K) (hb : 0 < b) (p0 : 0 ≤ p) (p1 : p ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1)
    (two : ∀ S z, ℓ S z = 0 ∨ ℓ S z = 1) (mℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (mR : Measurable (foldRisk (K := K) (b := b) ℓ P))
    (tv : TVLe (fullLaw K b ℓ P) ((Q.prod (smoLaw K b)).map (iOut δ p ζ)) εN) {γ : ℝ}
    (hγ : ∀ i j : Pt K b, i.1 ≠ j.1 → ∫ ξ, (ζ ξ i - p) * (ζ ξ j - p) ∂Q = γ) :
    |Cn K b ℓ P - ((K : ℝ) - 1) * b * ((1 - δ / 2) ^ 2 * γ)| ≤ 2 * (K * b) * εN := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < K * b := by positivity
  rw [Cn_full mℓ mR]
  set G := (1 - δ / 2) ^ 2 * γ with hG
  have each : ∀ i j : Pt K b, |(if i.1 = j.1 then 0 else ∫ o, jj o i * jj o j ∂fullLaw K b ℓ P)
      - (if i.1 = j.1 then 0 else G)| ≤ 2 * εN := fun i j => by
    by_cases c : i.1 = j.1
    · rw [ite_eq_left c, ite_eq_left c]; simpa using tv.nonneg
    · rw [ite_eq_right c, ite_eq_right c]
      have a := pair_near h p0 p1 d0 d1 two mℓ mR tv i j
      rwa [jI_cov h p0 p1 d0 d1 c, hγ i j c] at a
  have e : (∑ i : Pt K b, ∑ j : Pt K b, if i.1 = j.1 then 0 else ∫ o, jj o i * jj o j ∂fullLaw K b ℓ P) / ((K : ℝ) * b)
        - ((K : ℝ) - 1) * b * G
      = (∑ i : Pt K b, ∑ j : Pt K b, ((if i.1 = j.1 then 0 else ∫ o, jj o i * jj o j ∂fullLaw K b ℓ P)
          - (if i.1 = j.1 then 0 else G))) / ((K : ℝ) * b) := by
    simp_rw [Finset.sum_sub_distrib]
    rw [sum_cross]
    field_simp
  rw [e, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => each i j)).trans (le_of_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

end side

lemma zEasy_cov {K b : ℕ} {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (i j : Pt K b) (hij : i.1 ≠ j.1) :
    ∫ y, (zEasy K b p y i - p) * (zEasy K b p y j - p) ∂swLaw (Pt K b) = 0 := by
  classical
  have hne : i ≠ j := fun h => hij (congrArg Prod.fst h)
  have h := cov_any (P := unif) (ι := Pt K b) (measurable_sw p) (sw_01 p) (integral_sw p0 p1) {i} {j}
  have e : ∀ (k : Pt K b) (y : Pt K b → ℝ), any (sw p) {k} y = zEasy K b p y k := fun k y => by
    unfold any non zEasy; simp
  simp only [e, Finset.card_singleton, pow_one, sub_sub_cancel] at h
  rw [Finset.card_union_of_disjoint (by simpa using hne)] at h
  simp only [Finset.card_singleton, sub_self] at h
  exact h

lemma card_union_fam {K b : ℕ} (hK : 2 ≤ K) {i j : Pt K b} (hij : i.1 ≠ j.1) :
    (fam i ∪ fam j).card + cc K b = 2 * mm K b := by
  classical
  have h := card_inter_fam hK i j
  rw [ite_eq_right (fun h => hij (congrArg Prod.fst h)), ite_eq_right hij] at h
  have h' : (fam i ∩ fam j).card = cc K b := by exact_mod_cast h
  have u := Finset.card_union_add_card_inter (fam i) (fam j)
  rw [card_fam, card_fam, h'] at u
  rw [u, two_mul]; rfl

lemma pow_gap {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) {u c m : ℕ} (h : u + c = 2 * m) (hc : c * q ≤ 1) :
    (1 - q) ^ u - (1 - q) ^ (2 * m) ≤ c * q ∧
      c * q - c * q * (c * q) - c * q * (2 * (m * q)) ≤ (1 - q) ^ u - (1 - q) ^ (2 * m) := by
  have ber : ∀ k : ℕ, 1 - k * q ≤ (1 - q) ^ k := fun k => by
    have := one_add_mul_le_pow (a := -q) (by linarith) k
    have e2 : (1 + -q) = 1 - q := by ring
    rw [e2] at this; linarith
  have le1 : ∀ k : ℕ, (1 - q) ^ k ≤ 1 := fun k => pow_le_one₀ (by linarith) (by linarith)
  have nn : ∀ k : ℕ, 0 ≤ (1 - q) ^ k := fun k => pow_nonneg (by linarith) k
  have up : (1 - q) ^ c ≤ 1 - c * q + (c * q) ^ 2 := by
    have h1 : (1 - q) ^ c ≤ Real.exp (-(c * q)) := by
      calc (1 - q) ^ c ≤ Real.exp (-q) ^ c := by
            have := Real.add_one_le_exp (-q)
            exact pow_le_pow_left₀ (by linarith) (by linarith) _
        _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have h2 := (abs_le.1 (exp_one (y := c * q) (by positivity) hc)).2
    linarith
  have low : 1 - 2 * (m * q) ≤ (1 - q) ^ u := by
    have a := ber (2 * m)
    have b := pow_le_pow_of_le_one (a := 1 - q) (by linarith) (by linarith) (show u ≤ 2 * m by omega)
    push_cast at a; linarith
  rw [← h, pow_add]
  set A := (1 - q) ^ u with hA
  set B := (1 - q) ^ c with hB
  have A1 := le1 u; have A0 := nn u; have B1 := le1 c; have Bb := ber c
  rw [← hA] at A1 A0; rw [← hB] at B1 Bb
  have cq0 : 0 ≤ c * q := by positivity
  have mq0 : 0 ≤ m * q := by positivity
  constructor
  · nlinarith
  · have : A - A * B = (1 - B) - (1 - A) * (1 - B) := by ring
    rw [this]
    have h3 : (1 - A) * (1 - B) ≤ 2 * (m * q) * (c * q) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    nlinarith

/-- The collision error when the pool of identifiers has size `N = n⁴`. -/
noncomputable def epsN (K b : ℕ) : ℝ := ((K * b : ℕ) : ℝ) ^ 2 / (((K * b) ^ 4 : ℕ) : ℝ)

lemma rates {K b : ℕ} (hK : 2 ≤ K) (hb : 0 < b) : del b = lam b * (rr b)⁻¹ ∧ lam b ≤ (rr b)⁻¹ ∧
    (K * b) * epsN K b ≤ lam b * (rr b)⁻¹ ∧ epsN K b ≤ lam b * (rr b)⁻¹ ∧ 0 ≤ epsN K b := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have r1 := one_le_rr hb
  have r0 : 0 < rr b := by linarith
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have dl : del b = lam b * (rr b)⁻¹ := by unfold del lam; rw [← mul_inv]; congr 1
  have e0 : 0 ≤ epsN K b := by unfold epsN; positivity
  have eN : (K * b) * epsN K b ≤ lam b * (rr b)⁻¹ := by
    have h1 : (K * b : ℝ) * epsN K b = (K * b : ℝ)⁻¹ := by
      unfold epsN; push_cast; field_simp
    rw [h1, ← dl]
    refine inv_anti₀ (by positivity) ?_
    calc rr b ^ 5 ≤ rr b ^ 8 := pow_le_pow_right₀ r1 (by norm_num)
      _ = b := rr_pow b
      _ ≤ K * b := by nlinarith
  refine ⟨dl, by unfold lam; exact inv_anti₀ r0 (le_self_pow₀ r1 (by norm_num)), eN, le_trans ?_ eN, e0⟩
  have : (1 : ℝ) ≤ K * b := by nlinarith
  nlinarith

lemma D_num {K b : ℕ} (hK : 2 ≤ K) (hb : 0 < b) {x : ℝ}
    (hx : |x - pr K b| ≤ del b + 2 * (pr K b + del b) ^ 2 + 2 * epsN K b) : |x - lam b| ≤ 14 * (lam b * (rr b)⁻¹) := by
  obtain ⟨dl, ll, _, eN, _⟩ := rates hK hb
  have l0 := lam_pos hb
  have ple := pr_le_lam K b
  have pge := pr_ge (K := K) hb
  have p0 := pr_nonneg K b
  have r1 := one_le_rr hb
  have ρ1 : (rr b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ r1
  have ρ0 : 0 < (rr b)⁻¹ := inv_pos.2 (by linarith)
  set ρ := (rr b)⁻¹ with hρ
  have dle : del b ≤ lam b := by rw [dl]; nlinarith
  have d0 := (del_pos hb).le
  have l2 : lam b ^ 2 ≤ lam b * ρ := by rw [sq]; exact mul_le_mul_of_nonneg_left ll l0.le
  have h1 : (pr K b + del b) ^ 2 ≤ 4 * lam b ^ 2 := by
    have h2 : pr K b + del b ≤ 2 * lam b := by linarith
    calc (pr K b + del b) ^ 2 ≤ (2 * lam b) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
      _ = _ := by ring
  rw [abs_le] at hx ⊢
  constructor <;> linarith [hx.1, hx.2]

lemma hard_num {Lb w γ δ l M : ℝ} (hL : 0 ≤ Lb) (w0 : 0 ≤ w) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (g0 : 0 ≤ γ) (gu : γ ≤ w)
    (gl : w - w * w - w * (2 * l) ≤ γ) (hw : w ≤ M) :
    |Lb * ((1 - δ / 2) ^ 2 * γ) - Lb * w| ≤ Lb * w * (δ + M + 2 * l) := by
  have s1 : (1 - δ / 2) ^ 2 ≤ 1 := by nlinarith
  have s2 : 1 - δ ≤ (1 - δ / 2) ^ 2 := by nlinarith [sq_nonneg δ]
  have up : (1 - δ / 2) ^ 2 * γ ≤ w := (mul_le_mul_of_nonneg_right s1 g0).trans (by linarith)
  have lo : w - w * (δ + M + 2 * l) ≤ (1 - δ / 2) ^ 2 * γ := by
    have h2 : (1 - δ) * γ ≤ (1 - δ / 2) ^ 2 * γ := mul_le_mul_of_nonneg_right s2 g0
    have h3 : δ * γ ≤ δ * w := mul_le_mul_of_nonneg_left gu d0
    have h4 : w * w ≤ w * M := mul_le_mul_of_nonneg_left hw w0
    linarith
  have u2 := mul_le_mul_of_nonneg_left up hL
  have l2 := mul_le_mul_of_nonneg_left lo hL
  have e : Lb * (w - w * (δ + M + 2 * l)) = Lb * w - Lb * w * (δ + M + 2 * l) := by ring
  rw [e] at l2
  have h5 : 0 ≤ Lb * w * (δ + M + 2 * l) := by linarith
  rw [abs_le]; constructor <;> linarith

lemma C_hard_num {K b : ℕ} (hK : 2 ≤ K) (hb : 0 < b) :
    |((K : ℝ) - 1) * b * ((1 - del b / 2) ^ 2 * ((1 - qq K b) ^ (2 * mm K b - cc K b) - (1 - qq K b) ^ (2 * mm K b)))
        - mu K b * lam b| ≤ mu K b * lam b * (del b + mu K b * lam b + 2 * lam b) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have q0 := qq_nonneg K b
  have q1 := qq_le_one K b
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j : Pt K b, i.1 ≠ j.1 := ⟨(⟨0, by omega⟩, ⟨0, hb⟩), (⟨1, by omega⟩, ⟨0, hb⟩), by simp⟩
  have h2 := card_union_fam hK hij₀
  have h3 : mm K b ≤ (fam i₀ ∪ fam j₀).card := by
    have := Finset.card_le_card (Finset.subset_union_left (s₁ := fam i₀) (s₂ := fam j₀))
    rwa [card_fam] at this
  have c1 : cc K b ≤ mm K b := by omega
  have huc : (2 * mm K b - cc K b) + cc K b = 2 * mm K b := by omega
  have m0 : (0 : ℝ) < mm K b := by exact_mod_cast mm_pos (K := K) hb
  have hL : ((K : ℝ) - 1) * b * (cc K b * qq K b) = mu K b * lam b := by
    have c1 : (((K - 1) * b : ℕ) : ℝ) = ((K : ℝ) - 1) * b := by push_cast [Nat.cast_sub (show 1 ≤ K by omega)]; ring
    have mueq : mu K b = ((K : ℝ) - 1) * b * cc K b / mm K b := by rw [mu_eq_count hK hb, c1]; rfl
    rw [mueq, ← mm_qq (K := K) hb]; field_simp
  have L1 : (1 : ℝ) ≤ ((K : ℝ) - 1) * b := by nlinarith
  have cq0 : 0 ≤ (cc K b : ℝ) * qq K b := mul_nonneg (Nat.cast_nonneg _) q0
  have cqle : (cc K b : ℝ) * qq K b ≤ mu K b * lam b := by
    rw [← hL]; exact le_mul_of_one_le_left cq0 L1
  have ccm : (cc K b : ℝ) * qq K b ≤ 1 := by
    calc (cc K b : ℝ) * qq K b ≤ mm K b * qq K b := mul_le_mul_of_nonneg_right (by exact_mod_cast c1) q0
      _ = lam b := mm_qq hb
      _ ≤ 1 := lam_le_one b
  obtain ⟨gu, gl⟩ := pow_gap q0 q1 huc ccm
  rw [mm_qq hb] at gl
  have g0 : 0 ≤ (1 - qq K b) ^ (2 * mm K b - cc K b) - (1 - qq K b) ^ (2 * mm K b) :=
    sub_nonneg.2 (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega))
  have h := hard_num (Lb := ((K : ℝ) - 1) * b) (zero_le_one.trans L1) cq0 (del_pos hb).le (del_le_one hb) g0 gu gl cqle
  rw [hL] at h
  exact h

theorem dc_ev {K : ℕ} (hK : 2 ≤ K) {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ b : ℕ in atTop,
    ∀ {Z : Type} [MeasurableSpace Z] (ℓ : Rule Z) (P₀ P₁ : Measure Z) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁],
      Real2 K b (qq K b) (del b) (epsN K b) ℓ P₀ P₁ →
      |Dn K b ℓ P₀ - lam b| ≤ κ * lam b ∧ |Dn K b ℓ P₁ - lam b| ≤ κ * lam b ∧ |Cn K b ℓ P₀| ≤ κ * lam b ∧
        |Cn K b ℓ P₁ - mu K b * lam b| ≤ κ * lam b := by
  set M := muLim K + 1 with hM
  have M0 : 0 < M := by have := muLim_pos hK; positivity
  have hr : Tendsto (fun b => (14 + M * (M + 3)) * (rr b ^ 1)⁻¹) atTop (𝓝 0) := by
    simpa using (rinv_tendsto (k := 1) (by norm_num)).const_mul (14 + M * (M + 3))
  have small := hr.eventually (ge_mem_nhds hκ)
  have hmu := (mu_tendsto hK).eventually (ge_mem_nhds (show muLim K < M by rw [hM]; linarith))
  filter_upwards [small, hmu, base_hard hK one_pos, base_easy hK one_pos, eventually_gt_atTop 0] with b hs hmub bh be hb
  intro Z _ ℓ P₀ P₁ _ _ r
  rw [pow_one] at hs
  obtain ⟨dl, ll, eN, _, _⟩ := rates hK hb
  have l0 := lam_pos hb
  have ρ0 : 0 < (rr b)⁻¹ := inv_pos.2 (by linarith [one_le_rr hb])
  have ρ1 : (rr b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_rr hb)
  have lρ : 0 ≤ lam b * (rr b)⁻¹ := by positivity
  have hMM : 0 ≤ M * (M + 3) * (lam b * (rr b)⁻¹) := by positivity
  have hsl : (14 + M * (M + 3)) * (lam b * (rr b)⁻¹) ≤ κ * lam b := by
    calc _ = ((14 + M * (M + 3)) * (rr b)⁻¹) * lam b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs l0.le
  have p0 := pr_nonneg K b
  have p1 := pr_le_one K b
  have d0 := (del_pos hb).le
  have d1 := del_le_one hb
  have K0 : 0 < K := by omega
  have tv0 : TVLe (fullLaw K b ℓ P₀) (((swLaw (Pt K b)).prod (smoLaw K b)).map (iOut (del b) (pp K b (qq K b))
      (zEasy K b (pp K b (qq K b))))) (epsN K b) := by have := r.tv0; rw [idLaw_false] at this; exact this
  have tv1 : TVLe (fullLaw K b ℓ P₁) (((swLaw (Tup K b)).prod (smoLaw K b)).map (iOut (del b) (pp K b (qq K b))
      (zHard K b (qq K b)))) (epsN K b) := by have := r.tv1; rw [idLaw_true] at this; exact this
  have D0 := D_num hK hb (D_side be K0 hb p0 p1 d0 d1 r.two r.meas r.risk0 tv0)
  have D1 := D_num hK hb (D_side bh K0 hb p0 p1 d0 d1 r.two r.meas r.risk1 tv1)
  have C0 := C_side be K0 hb p0 p1 d0 d1 r.two r.meas r.risk0 tv0 (γ := 0) fun i j hij => zEasy_cov p0 p1 i j hij
  rw [mul_zero, mul_zero, sub_zero] at C0
  have hun : ∀ i j : Pt K b, i.1 ≠ j.1 → (fam i ∪ fam j).card = 2 * mm K b - cc K b := fun i j hij => by
    have := card_union_fam hK hij; omega
  have C1 := C_side bh K0 hb p0 p1 d0 d1 r.two r.meas r.risk1 tv1
    (γ := (1 - qq K b) ^ (2 * mm K b - cc K b) - (1 - qq K b) ^ (2 * mm K b)) fun i j hij => by
      have := zHard_cov (K := K) (b := b) (qq_nonneg K b) (qq_le_one K b) i j
      rw [hun i j hij] at this; exact this
  have C2 := C_hard_num hK hb
  have mu0 := (mu_pos hK hb).le
  have err : mu K b * lam b * (del b + mu K b * lam b + 2 * lam b) ≤ M * (M + 3) * (lam b * (rr b)⁻¹) := by
    have h1 : del b + mu K b * lam b + 2 * lam b ≤ (M + 3) * (rr b)⁻¹ := by
      have a1 : del b ≤ (rr b)⁻¹ := by rw [dl]; exact mul_le_of_le_one_left ρ0.le (lam_le_one b)
      have a2 : mu K b * lam b ≤ M * (rr b)⁻¹ := mul_le_mul hmub ll l0.le M0.le
      linarith
    calc mu K b * lam b * (del b + mu K b * lam b + 2 * lam b) ≤ (M * lam b) * ((M + 3) * (rr b)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hmub l0.le) h1 (by positivity) (by positivity)
      _ = _ := by ring
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have tri := abs_sub_le (Cn K b ℓ P₁) (((K : ℝ) - 1) * b * ((1 - del b / 2) ^ 2
    * ((1 - qq K b) ^ (2 * mm K b - cc K b) - (1 - qq K b) ^ (2 * mm K b)))) (mu K b * lam b)
  linarith

end PriceOfTable.ZO
