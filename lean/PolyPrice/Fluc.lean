import PolyPrice.Len
/-! # The covariance block on the hard side: mean and fluctuations -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

lemma Mo.of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {φ : α → β} (hφ : Measurable φ)
    {f : β → ℝ} (hf : Measurable f) (h : Mo μ fun x => f (φ x)) : Mo (μ.map φ) f := fun p =>
  (memLp_map_measure_iff hf.aestronglyMeasurable hφ.aemeasurable).2 (h p)

section
variable {S X Y : Type*} [Fintype S] [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma mp_zip : MeasurePreserving (fun (q : (S → X) × (S → Y)) s => (q.1 s, q.2 s))
    ((Measure.pi fun _ : S => μ).prod (Measure.pi fun _ : S => ν)) (Measure.pi fun _ : S => μ.prod ν) :=
  (measurePreserving_arrowProdEquivProdArrow X Y S (fun _ => μ) (fun _ => ν)).symm

variable {m r : ℕ}

/-- Extracts the `h`-th group from two blocks of coordinates. -/
def gr2 (x : (Sl m r → X) × (Sl m r → Y)) (h : Fin m) : (Fin r → X) × (Fin r → Y) :=
  ((fun s => x.1 (h, s)), fun s => x.2 (h, s))

lemma mp_gr2 (h : Fin m) : MeasurePreserving (fun x : (Sl m r → X) × (Sl m r → Y) => gr2 x h)
    ((Measure.pi fun _ : Sl m r => μ).prod (Measure.pi fun _ : Sl m r => ν))
    ((Measure.pi fun _ : Fin r => μ).prod (Measure.pi fun _ : Fin r => ν)) :=
  ((measurePreserving_eval (fun _ : Fin m => Measure.pi fun _ : Fin r => μ) h).comp (mp_curry (ι := Fin m) (κ := Fin r) μ)).prod
    ((measurePreserving_eval (fun _ : Fin m => Measure.pi fun _ : Fin r => ν) h).comp (mp_curry (ι := Fin m) (κ := Fin r) ν))

lemma avg_sq_gr2 (hm : 1 ≤ m) {R : (Fin r → X) × (Fin r → Y) → ℝ}
    (hR : Mo ((Measure.pi fun _ : Fin r => μ).prod (Measure.pi fun _ : Fin r => ν)) R)
    (h0 : ∫ ω, R ω ∂((Measure.pi fun _ : Fin r => μ).prod (Measure.pi fun _ : Fin r => ν)) = 0) {C : ℝ}
    (hC : ∫ ω, R ω ^ 2 ∂((Measure.pi fun _ : Fin r => μ).prod (Measure.pi fun _ : Fin r => ν)) ≤ C) :
    Mo ((Measure.pi fun _ : Sl m r => μ).prod (Measure.pi fun _ : Sl m r => ν)) (fun x => (m : ℝ)⁻¹ * ∑ h, R (gr2 x h)) ∧
      ∫ x, ((m : ℝ)⁻¹ * ∑ h, R (gr2 x h)) ^ 2 ∂((Measure.pi fun _ : Sl m r => μ).prod (Measure.pi fun _ : Sl m r => ν))
        ≤ C / m := by
  have h1 : Mo ((Measure.pi fun _ : Sl m r => μ).prod (Measure.pi fun _ : Sl m r => ν))
      (fun x => (m : ℝ)⁻¹ * ∑ h, R (gr2 x h)) := (Mo.sum _ fun h => hR.comp (mp_gr2 μ ν h)).cmul _
  refine ⟨h1, ?_⟩
  have h2 := (avg_sq_gr μ ν (gaussianReal 0 1) hm (R := fun ω => R ω.1) (hR.fst (ν := gaussianReal 0 1))
    ((mp_int (measurePreserving_fst (ν := gaussianReal 0 1)) hR.aes).trans h0)
    ((mp_int (measurePreserving_fst (ν := gaussianReal 0 1)) (hR.pow 2).aes).trans_le hC)).2
  refine le_trans (le_of_eq ?_) h2
  exact (mp_int (measurePreserving_fst (ν := Measure.pi fun _ : Fin m => gaussianReal 0 1)) (h1.pow 2).aes).symm

end

section
variable {K b d r : ℕ}

/-- Law of one slot in fold-sum coordinates: `(u_l)_l` at the point `a`. -/
noncomputable def nuU (K b d : ℕ) (a : Pt K b) : Measure (Fin K → ℝ) := (slU K b d).map (uB a)

lemma sl_nuU (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (a : Pt K b) : SL K (m4 * (1 + c4)) (nuU K b d a) where
  prob := (Measure.isProbabilityMeasure_map_iff (measurable_uB a).aemeasurable).2 inferInstance
  mo := fun l => Mo.of_map (measurable_uB a) (measurable_pi_apply l) (mo_uB a l)
  sec := fun l l' => by
    rw [nuU, integral_map (measurable_uB a).aemeasurable (by fun_prop)]
    exact uB_sec hK hb hd a l l'
  four := fun l => by
    rw [nuU, integral_map (measurable_uB a).aemeasurable ((measurable_pi_apply l).pow_const 4).aestronglyMeasurable]
    exact uB_four hK hb hd a l

/-- Coordinates `(A, β)` of one group. -/
abbrev GU (K b d r : ℕ) := (Fin r → Pt K b → Fin d → ℝ) × (Fin r → Fin K → Fin d → ℝ)

/-- Law of the coordinates `(A, β)` of one group. -/
noncomputable def gpU (K b d r : ℕ) : Measure (GU K b d r) :=
  (Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)).prod (Measure.pi fun _ : Fin r => gaussCoord (Fin K) (Fin d))

instance : IsProbabilityMeasure (gpU K b d r) := by unfold gpU; infer_instance

/-- `(u_l^s)` at the point `a`. -/
noncomputable def gU (ω : GU K b d r) (a : Pt K b) : Fin r → Fin K → ℝ := fun s => uB a (ω.1 s, ω.2 s)

lemma mp_gU (a : Pt K b) : MeasurePreserving (fun ω : GU K b d r => gU ω a) (gpU K b d r)
    (Measure.pi fun _ : Fin r => nuU K b d a) := by
  have hp : IsProbabilityMeasure (nuU K b d a) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_uB a).aemeasurable).2 inferInstance
  have h1 : MeasurePreserving (fun (G : Fin r → (Pt K b → Fin d → ℝ) × (Fin K → Fin d → ℝ)) s => uB a (G s))
      (Measure.pi fun _ : Fin r => slU K b d) (Measure.pi fun _ : Fin r => nuU K b d a) :=
    measurePreserving_pi (fun _ : Fin r => slU K b d) (fun _ => nuU K b d a) fun _ => ⟨measurable_uB a, rfl⟩
  exact h1.comp (mp_zip (S := Fin r) (gaussCoord (Pt K b) (Fin d)) (gaussCoord (Fin K) (Fin d)))

/-- `Π_a`. -/
noncomputable def gP (ω : GU K b d r) (a : Pt K b) : ℝ := Pp a.1 (gU ω a)

/-- `Q_{a,k}`. -/
noncomputable def gQ (ω : GU K b d r) (a : Pt K b) (k : Fin K) : ℝ := Qq k (gU ω a)

/-- Common constant for the fourth moments. -/
noncomputable def c1 (K r : ℕ) : ℝ := ((K : ℝ) ^ 4 * (m4 * (1 + c4))) ^ r

lemma c1_nonneg (K r : ℕ) : 0 ≤ c1 K r := by
  have := c4_nonneg; have := one_le_m4
  unfold c1; positivity

lemma mo_gP (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (a : Pt K b) : Mo (gpU K b d r) (fun ω => gP ω a) :=
  ((sl_nuU hK hb hd a).moP a.1).comp (mp_gU a)

lemma mo_gQ (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (a : Pt K b) (k : Fin K) : Mo (gpU K b d r) (fun ω => gQ ω a k) :=
  ((sl_nuU hK hb hd a).moQ k).comp (mp_gU a)

lemma E_PP (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (a : Pt K b) : ∫ ω, gP ω a ^ 2 ∂gpU K b d r = 1 := by
  have h := sl_nuU hK hb hd a
  have := h.prob
  exact (mp_int (mp_gU a) ((h.moP a.1).pow 2).aes).trans (h.PP hK a.1)

lemma E_PQ (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (a : Pt K b) {l : Fin K} (hl : l ≠ a.1) :
    ∫ ω, gP ω a * gQ ω a l ∂gpU K b d r = ((K : ℝ) - 1)⁻¹ * cr K r := by
  have h := sl_nuU hK hb hd a
  have := h.prob
  refine (mp_int (mp_gU a) ((h.moP a.1).mul (h.moQ l)).aes).trans ((h.PQ hK hl).trans ?_)
  unfold cr qK; ring

lemma E_QQ (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (a : Pt K b) (k : Fin K) :
    ∫ ω, gQ ω a k * gQ ω a k ∂gpU K b d r = r * ((K : ℝ) - 1)⁻¹ := by
  have h := sl_nuU hK hb hd a
  have := h.prob
  exact (mp_int (mp_gU a) ((h.moQ k).mul (h.moQ k)).aes).trans (h.QQ hK k)

lemma E_QQ' (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (a : Pt K b) {k l : Fin K} (hkl : k ≠ l) :
    ∫ ω, gQ ω a k * gQ ω a l ∂gpU K b d r = r * (((r : ℝ) - 1) * ((((K : ℝ) - 1)⁻¹) ^ 2 * qK K ^ (r - 2))) := by
  have h := sl_nuU hK hb hd a
  have := h.prob
  exact (mp_int (mp_gU a) ((h.moQ k).mul (h.moQ l)).aes).trans (h.QQ' hK hkl)

lemma E_P4 (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (a : Pt K b) : ∫ ω, gP ω a ^ 4 ∂gpU K b d r ≤ c1 K r := by
  have h := sl_nuU hK hb hd a
  have := h.prob
  exact (mp_int (mp_gU a) ((h.moP a.1).pow 4).aes).trans_le (h.P4 hK a.1)

lemma E_Q4 (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (a : Pt K b) (k : Fin K) :
    ∫ ω, gQ ω a k ^ 4 ∂gpU K b d r ≤ (r : ℝ) ^ 4 * c1 K r := by
  have h := sl_nuU hK hb hd a
  have := h.prob
  exact (mp_int (mp_gU a) ((h.moQ k).pow 4).aes).trans_le (h.Q4 hK k)

/-- Covariance block of one group. -/
noncomputable def gZ (ω : GU K b d r) (p q : Pt K b) : ℝ :=
  ((r : ℝ) + 1)⁻¹ * (dif p q * (gP ω p * gQ ω p q.1 + gP ω q * gQ ω q p.1)
    + (b : ℝ)⁻¹ * ∑ a, dif a p * dif a q * (gQ ω a p.1 * gQ ω a q.1))

/-- Expectation of `gZ`. -/
noncomputable def z0 (r : ℕ) (p q : Pt K b) : ℝ :=
  (r : ℝ) / ((r : ℝ) + 1) * (1 - dif p q) + ((K : ℝ) - 1)⁻¹ * cr K r * dif p q

lemma mo_gZ (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (p q : Pt K b) : Mo (gpU K b d r) (fun ω => gZ ω p q) := by
  unfold gZ
  exact ((((mo_gP hK hb hd p).mul (mo_gQ hK hb hd p q.1)).add ((mo_gP hK hb hd q).mul (mo_gQ hK hb hd q p.1))).cmul _
    |>.add ((Mo.sum _ fun a => ((mo_gQ hK hb hd a p.1).mul (mo_gQ hK hb hd a q.1)).cmul _).cmul _)).cmul _

lemma cnt_same (hK : 2 ≤ K) {p q : Pt K b} (h : p.1 = q.1) : cnt p q = Lr K b := by
  unfold cnt
  rw [← sum_dif hK p]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold dif; rw [← h]
  by_cases h1 : a.1 = p.1 <;> simp [h1]

lemma cnt_ne (hK : 2 ≤ K) {p q : Pt K b} (h : p.1 ≠ q.1) : cnt p q = ((K : ℝ) - 2) * b := by
  have e : ∀ a : Pt K b, dif a p * dif a q = dif a p + dif a q - 1 := by
    intro a; unfold dif
    by_cases h1 : a.1 = p.1
    · have h2 : a.1 ≠ q.1 := fun e => h (h1.symm.trans e)
      simp [h1, h]
    · by_cases h2 : a.1 = q.1
      · have h3 : q.1 ≠ p.1 := fun e => h e.symm
        simp [h2, h3]
      · simp [h1, h2]
  unfold cnt
  simp only [e]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_dif hK, sum_dif hK]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_one]
  unfold Lr; ring

lemma E_gZ (hK : 2 ≤ K) (hr : 1 ≤ r) (hb : 1 ≤ b) (hd : 0 < d) (p q : Pt K b) : ∫ ω, gZ ω p q ∂gpU K b d r = z0 r p q := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have hP := fun a => mo_gP (r := r) hK hb hd a
  have hQ := fun a k => mo_gQ (r := r) hK hb hd a k
  unfold gZ
  rw [integral_const_mul, integral_add ((((hP p).mul (hQ p q.1)).add ((hP q).mul (hQ q p.1))).cmul _).int
    ((Mo.sum _ fun a => ((hQ a p.1).mul (hQ a q.1)).cmul _).cmul _).int, integral_const_mul, integral_const_mul,
    integral_add ((hP p).mul (hQ p q.1)).int ((hP q).mul (hQ q p.1)).int,
    integral_finsetSum _ fun a _ => (((hQ a p.1).mul (hQ a q.1)).cmul _).int]
  simp only [integral_const_mul]
  by_cases h : p.1 = q.1
  · have hd0 : dif p q = 0 := by simp [dif, h]
    have h1 : ∀ a : Pt K b, ∫ ω, gQ ω a p.1 * gQ ω a q.1 ∂gpU K b d r = r * ((K : ℝ) - 1)⁻¹ := by
      intro a; rw [h]; exact E_QQ hK hb hd a q.1
    simp only [h1]
    rw [← Finset.sum_mul, show ∑ a, dif a p * dif a q = Lr K b from cnt_same hK h, hd0, z0, hd0, Lr]
    field_simp; ring
  · have hd1 : dif p q = 1 := by simp [dif, h]
    have h1 : ∀ a : Pt K b, ∫ ω, gQ ω a p.1 * gQ ω a q.1 ∂gpU K b d r
        = r * (((r : ℝ) - 1) * ((((K : ℝ) - 1)⁻¹) ^ 2 * qK K ^ (r - 2))) := fun a => E_QQ' hK hb hd a h
    simp only [h1]
    rw [← Finset.sum_mul, show ∑ a, dif a p * dif a q = ((K : ℝ) - 2) * b from cnt_ne hK h, hd1, z0, hd1,
      E_PQ hK hb hd p (Ne.symm h), E_PQ hK hb hd q h]
    -- `(r-1) q^{r-2} (K-2)/(K-1) = (r-1) q^{r-1}`
    have h2 : ((r : ℝ) - 1) * (((K : ℝ) - 2) * (((K : ℝ) - 1)⁻¹ * qK K ^ (r - 2))) = ((r : ℝ) - 1) * qK K ^ (r - 1) := by
      rcases Nat.lt_or_ge r 2 with h3 | h3
      · have : r = 1 := by omega
        subst this; simp
      · obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
        congr 1
        simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega, pow_succ]
        unfold qK; field_simp
    have h3 : cr K r = r * qK K ^ (r - 1) := rfl
    rw [h3]
    have h4 : (b : ℝ)⁻¹ * (((K : ℝ) - 2) * b * (r * (((r : ℝ) - 1) * ((((K : ℝ) - 1)⁻¹) ^ 2 * qK K ^ (r - 2)))))
        = r * ((K : ℝ) - 1)⁻¹ * (((r : ℝ) - 1) * (((K : ℝ) - 2) * (((K : ℝ) - 1)⁻¹ * qK K ^ (r - 2)))) := by
      field_simp
    rw [h4, h2]
    field_simp; ring

/-- Constant in the second moment of `gZ`. -/
noncomputable def cZ (K r : ℕ) : ℝ := 3 * ((2 + 2 * (r : ℝ) ^ 4) + 2 * (K : ℝ) ^ 2 * (r : ℝ) ^ 4) * c1 K r

lemma cZ_nonneg (K r : ℕ) : 0 ≤ cZ K r := by have := c1_nonneg K r; unfold cZ; positivity

lemma E_gZ2 (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (p q : Pt K b) : ∫ ω, gZ ω p q ^ 2 ∂gpU K b d r ≤ cZ K r := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hc := c1_nonneg K r
  have hP := fun a => mo_gP (r := r) hK hb hd a
  have hQ := fun a k => mo_gQ (r := r) hK hb hd a k
  have hdif : ∀ a c : Pt K b, 0 ≤ dif a c ∧ dif a c ≤ 1 := by
    intro a c; unfold dif; by_cases h : a.1 = c.1 <;> simp [h]
  have hpt : ∀ ω : GU K b d r, gZ ω p q ^ 2 ≤ 3 * (gP ω p ^ 4 + gQ ω p q.1 ^ 4 + (gP ω q ^ 4 + gQ ω q p.1 ^ 4)
      + (b : ℝ)⁻¹ ^ 2 * ((K : ℝ) * b * ∑ a, (gQ ω a p.1 ^ 4 + gQ ω a q.1 ^ 4))) := by
    intro ω
    unfold gZ
    set x := gP ω p * gQ ω p q.1
    set y := gP ω q * gQ ω q p.1
    set w := (b : ℝ)⁻¹ * ∑ a, dif a p * dif a q * (gQ ω a p.1 * gQ ω a q.1) with hw
    have hab : ∀ s t : ℝ, (s * t) ^ 2 ≤ s ^ 4 + t ^ 4 := fun s t => by nlinarith [sq_nonneg (s ^ 2 - t ^ 2), sq_nonneg (s ^ 2), sq_nonneg (t ^ 2)]
    have hx : x ^ 2 ≤ gP ω p ^ 4 + gQ ω p q.1 ^ 4 := hab _ _
    have hy : y ^ 2 ≤ gP ω q ^ 4 + gQ ω q p.1 ^ 4 := hab _ _
    have hw2 : w ^ 2 ≤ (b : ℝ)⁻¹ ^ 2 * ((K : ℝ) * b * ∑ a, (gQ ω a p.1 ^ 4 + gQ ω a q.1 ^ 4)) := by
      rw [hw, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Pt K b))) (f := fun a => dif a p * dif a q * (gQ ω a p.1 * gQ ω a q.1))
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity))
      rw [mul_pow]
      have h2 : (dif a p * dif a q) ^ 2 ≤ 1 := by
        have h3 := hdif a p; have h4 := hdif a q
        have h5 : 0 ≤ dif a p * dif a q := mul_nonneg h3.1 h4.1
        have h6 : dif a p * dif a q ≤ 1 := by nlinarith
        nlinarith
      calc _ ≤ 1 * (gQ ω a p.1 * gQ ω a q.1) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hab _ _
    have hi : (((r : ℝ) + 1)⁻¹) ^ 2 ≤ 1 := by
      have h1 : ((r : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
                                                                 linarith)
      have h0 : 0 ≤ ((r : ℝ) + 1)⁻¹ := by positivity
      nlinarith
    have hdd := hdif p q
    have h3 : (dif p q * (x + y) + w) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + w ^ 2) := by
      have h4 : (dif p q * (x + y) + w) ^ 2 ≤ 3 * ((dif p q * x) ^ 2 + (dif p q * y) ^ 2 + w ^ 2) := by
        nlinarith [sq_nonneg (dif p q * x - dif p q * y), sq_nonneg (dif p q * x - w), sq_nonneg (dif p q * y - w)]
      have h5 : dif p q ^ 2 ≤ 1 := by nlinarith
      have h6 : (dif p q * x) ^ 2 ≤ x ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg x]
      have h7 : (dif p q * y) ^ 2 ≤ y ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg y]
      linarith
    calc _ = (((r : ℝ) + 1)⁻¹) ^ 2 * (dif p q * (x + y) + w) ^ 2 := by rw [mul_pow]
      _ ≤ 1 * (dif p q * (x + y) + w) ^ 2 := mul_le_mul_of_nonneg_right hi (sq_nonneg _)
      _ ≤ _ := by rw [one_mul]; linarith
  have m1 : ∀ a k, Mo (gpU K b d r) (fun ω => gQ ω a k ^ 4) := fun a k => (hQ a k).pow 4
  have m2 : ∀ a, Mo (gpU K b d r) (fun ω => gP ω a ^ 4) := fun a => (hP a).pow 4
  have m3 : Mo (gpU K b d r) (fun ω => (b : ℝ)⁻¹ ^ 2 * ((K : ℝ) * b * ∑ a, (gQ ω a p.1 ^ 4 + gQ ω a q.1 ^ 4))) :=
    ((Mo.sum _ fun a => (m1 a p.1).add (m1 a q.1)).cmul _).cmul _
  have m4' := ((m2 p).add (m1 p q.1)).add ((m2 q).add (m1 q p.1))
  refine (integral_mono ((mo_gZ hK hb hd p q).pow 2).int ((m4'.add m3).cmul 3).int hpt).trans ?_
  rw [integral_const_mul, integral_add m4'.int m3.int, integral_add ((m2 p).add (m1 p q.1)).int ((m2 q).add (m1 q p.1)).int,
    integral_add (m2 p).int (m1 p q.1).int, integral_add (m2 q).int (m1 q p.1).int, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun a _ => ((m1 a p.1).add (m1 a q.1)).int]
  have h1 : ∑ a : Pt K b, ∫ ω, (gQ ω a p.1 ^ 4 + gQ ω a q.1 ^ 4) ∂gpU K b d r ≤ (K : ℝ) * b * (2 * ((r : ℝ) ^ 4 * c1 K r)) := by
    calc _ ≤ ∑ _a : Pt K b, 2 * ((r : ℝ) ^ 4 * c1 K r) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [integral_add (m1 a p.1).int (m1 a q.1).int]
          linarith [E_Q4 (r := r) hK hb hd a p.1, E_Q4 (r := r) hK hb hd a q.1]
      _ = _ := by simp [Pt]
  have h2 : (b : ℝ)⁻¹ ^ 2 * ((K : ℝ) * b * ∑ a : Pt K b, ∫ ω, (gQ ω a p.1 ^ 4 + gQ ω a q.1 ^ 4) ∂gpU K b d r)
      ≤ 2 * (K : ℝ) ^ 2 * (r : ℝ) ^ 4 * c1 K r := by
    calc _ ≤ (b : ℝ)⁻¹ ^ 2 * ((K : ℝ) * b * ((K : ℝ) * b * (2 * ((r : ℝ) ^ 4 * c1 K r)))) := by gcongr
      _ = _ := by field_simp
  have h3 := E_P4 (r := r) hK hb hd p
  have h4 := E_P4 (r := r) hK hb hd q
  have h5 := E_Q4 (r := r) hK hb hd p q.1
  have h6 := E_Q4 (r := r) hK hb hd q p.1
  unfold cZ
  linarith

lemma E_gZc (hK : 2 ≤ K) (hr : 1 ≤ r) (hb : 1 ≤ b) (hd : 0 < d) (p q : Pt K b) :
    (∫ ω, (gZ ω p q - z0 r p q) ∂gpU K b d r = 0) ∧ ∫ ω, (gZ ω p q - z0 r p q) ^ 2 ∂gpU K b d r ≤ cZ K r := by
  have hZ := mo_gZ (r := r) hK hb hd p q
  have h1 := E_gZ hK hr hb hd p q
  constructor
  · rw [integral_sub hZ.int (integrable_const _), h1]; simp
  · have e : ∀ ω : GU K b d r, (gZ ω p q - z0 r p q) ^ 2 = gZ ω p q ^ 2 - (2 * z0 r p q * gZ ω p q - z0 r p q ^ 2) :=
      fun ω => by ring
    simp only [e]
    rw [integral_sub (hZ.pow 2).int ((hZ.cmul _).sub (Mo.const _)).int, integral_sub (hZ.cmul _).int (integrable_const _),
      integral_const_mul, h1]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    nlinarith [E_gZ2 (r := r) hK hb hd p q, sq_nonneg (z0 r p q)]

lemma E_gPc (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (p : Pt K b) :
    (∫ ω, (gP ω p ^ 2 - 1) ∂gpU K b d r = 0) ∧ ∫ ω, (gP ω p ^ 2 - 1) ^ 2 ∂gpU K b d r ≤ c1 K r := by
  have hP := mo_gP (r := r) hK hb hd p
  have h1 := E_PP (r := r) hK hb hd p
  constructor
  · rw [integral_sub (hP.pow 2).int (integrable_const _), h1]; simp
  · have e : ∀ ω : GU K b d r, (gP ω p ^ 2 - 1) ^ 2 = gP ω p ^ 4 - (2 * gP ω p ^ 2 - 1) := fun ω => by ring
    simp only [e]
    rw [integral_sub (hP.pow 4).int (((hP.pow 2).cmul 2).sub (Mo.const 1)).int,
      integral_sub ((hP.pow 2).cmul 2).int (integrable_const _), integral_const_mul, h1]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    linarith [E_P4 (r := r) hK hb hd p]

end

section
variable {K b m r d : ℕ}

/-- Fold-sum coordinates `(A, β)`. -/
abbrev UU (K b m r d : ℕ) := Ft K b m r d × (Sl m r → Fin K → Fin d → ℝ)

/-- Law of the fold-sum coordinates. -/
noncomputable def uuM (K b m r d : ℕ) : Measure (UU K b m r d) :=
  (Measure.pi fun _ : Sl m r => gaussCoord (Pt K b) (Fin d)).prod (Measure.pi fun _ : Sl m r => gaussCoord (Fin K) (Fin d))

instance : IsProbabilityMeasure (uuM K b m r d) := by unfold uuM; infer_instance

/-- `V_p = ((r+1) m)⁻¹ ∑_h Π_p²`. -/
noncomputable def tV (x : UU K b m r d) (p : Pt K b) : ℝ :=
  ((r : ℝ) + 1)⁻¹ * ((m : ℝ)⁻¹ * ∑ h, gP (gr2 x h) p ^ 2)

/-- Average of the covariance blocks over the `m` groups. -/
noncomputable def tZ (x : UU K b m r d) (p q : Pt K b) : ℝ := (m : ℝ)⁻¹ * ∑ h, gZ (gr2 x h) p q

lemma tV_nonneg (x : UU K b m r d) (p : Pt K b) : 0 ≤ tV x p := by
  unfold tV
  have : 0 ≤ ∑ h, gP (gr2 x h) p ^ 2 := Finset.sum_nonneg fun h _ => sq_nonneg _
  positivity

lemma mo_tV (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (p : Pt K b) : Mo (uuM K b m r d) (fun x => tV x p) :=
  ((Mo.sum _ fun h => ((mo_gP (r := r) hK hb hd p).pow 2).comp (mp_gr2 _ _ h)).cmul _).cmul _

lemma mo_tZ (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (p q : Pt K b) : Mo (uuM K b m r d) (fun x => tZ x p q) :=
  (Mo.sum _ fun h => (mo_gZ (r := r) hK hb hd p q).comp (mp_gr2 _ _ h)).cmul _

lemma tV_fluc (hK : 2 ≤ K) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : 0 < d) (p : Pt K b) :
    (∫ x, tV x p ∂uuM K b m r d = ((r : ℝ) + 1)⁻¹) ∧
      ∫ x, (tV x p - ((r : ℝ) + 1)⁻¹) ^ 2 ∂uuM K b m r d ≤ c1 K r / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨h1, h2⟩ := E_gPc (r := r) hK hb hd p
  have hR : Mo (gpU K b d r) (fun ω => gP ω p ^ 2 - 1) := ((mo_gP hK hb hd p).pow 2).sub (Mo.const 1)
  obtain ⟨h3, h4⟩ := avg_sq_gr2 _ _ hm hR h1 h2
  constructor
  · unfold tV
    have hs : ∫ x : UU K b m r d, ∑ h, gP (gr2 x h) p ^ 2 ∂uuM K b m r d
        = ∑ h, ∫ x : UU K b m r d, gP (gr2 x h) p ^ 2 ∂uuM K b m r d :=
      integral_finsetSum _ fun h _ => (((mo_gP (r := r) hK hb hd p).pow 2).comp (mp_gr2 _ _ h)).int
    rw [integral_const_mul, integral_const_mul, hs]
    have h5 : ∀ h : Fin m, ∫ x : UU K b m r d, gP (gr2 x h) p ^ 2 ∂uuM K b m r d = 1 := fun h =>
      (mp_int (mp_gr2 _ _ h) ((mo_gP (r := r) hK hb hd p).pow 2).aes).trans (E_PP hK hb hd p)
    simp only [h5]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel₀ hm'.ne', mul_one]
  · have e : ∀ x : UU K b m r d, (tV x p - ((r : ℝ) + 1)⁻¹) ^ 2
        = (((r : ℝ) + 1)⁻¹) ^ 2 * ((m : ℝ)⁻¹ * ∑ h, (gP (gr2 x h) p ^ 2 - 1)) ^ 2 := by
      intro x
      unfold tV
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
    simp only [e]
    rw [integral_const_mul]
    have hi : (((r : ℝ) + 1)⁻¹) ^ 2 ≤ 1 := by
      have h1 : ((r : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
                                                                 linarith)
      have h0 : 0 ≤ ((r : ℝ) + 1)⁻¹ := by positivity
      nlinarith
    have h6 : 0 ≤ ∫ x : UU K b m r d, ((m : ℝ)⁻¹ * ∑ h, (gP (gr2 x h) p ^ 2 - 1)) ^ 2 ∂uuM K b m r d :=
      integral_nonneg fun x => sq_nonneg _
    calc _ ≤ 1 * ∫ x : UU K b m r d, ((m : ℝ)⁻¹ * ∑ h, (gP (gr2 x h) p ^ 2 - 1)) ^ 2 ∂uuM K b m r d :=
          mul_le_mul_of_nonneg_right hi h6
      _ ≤ _ := by rw [one_mul]; exact h4

lemma tZ_fluc (hK : 2 ≤ K) (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : 0 < d) (p q : Pt K b) :
    (∫ x, tZ x p q ∂uuM K b m r d = z0 r p q) ∧
      ∫ x, (tZ x p q - z0 r p q) ^ 2 ∂uuM K b m r d ≤ cZ K r / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨h1, h2⟩ := E_gZc hK hr hb hd p q
  have hR : Mo (gpU K b d r) (fun ω => gZ ω p q - z0 r p q) := (mo_gZ hK hb hd p q).sub (Mo.const _)
  obtain ⟨h3, h4⟩ := avg_sq_gr2 _ _ hm hR h1 h2
  constructor
  · unfold tZ
    have hs : ∫ x : UU K b m r d, ∑ h, gZ (gr2 x h) p q ∂uuM K b m r d
        = ∑ h, ∫ x : UU K b m r d, gZ (gr2 x h) p q ∂uuM K b m r d :=
      integral_finsetSum _ fun h _ => ((mo_gZ (r := r) hK hb hd p q).comp (mp_gr2 _ _ h)).int
    rw [integral_const_mul, hs]
    have h5 : ∀ h : Fin m, ∫ x : UU K b m r d, gZ (gr2 x h) p q ∂uuM K b m r d = z0 r p q := fun h =>
      (mp_int (mp_gr2 _ _ h) (mo_gZ (r := r) hK hb hd p q).aes).trans (E_gZ hK hr hb hd p q)
    simp only [h5]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hm'.ne', one_mul]
  · refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_))) h4
    simp only
    congr 1
    unfold tZ
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

end
end PolyPrice
