import OneFit.FPin
import OneFit.APair
import OneFit.CTables
import OneFit.DNoise
/-! # The error of the control group, averaged over the random group

For one random group the error of the control group is of the order `h^{-1/2}`. Its average over the random group, for fixed data, is
much smaller: it is of the order `ℓ b^{-1/2}`. Readings with independent random numbers therefore improve when they are averaged. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 d2 cross emb DeletionTablesUpTo)
open OneFit.BlkB (Rule Unseen excess gap new wavg)
open OneFit.BlkC (fresh fresh_first fresh_second bm_d1_fresh bm_d2_fresh d1_fresh_sq_le)

namespace OneFit.BlkF

universe u

section NewPoint
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P]
  {A₀ c₀ Cω ℓ : ℝ} {m : ℕ}

/-- Mean square change of the loss at a new point when `j` is removed, after the points of `G` and the point `i` have been removed. -/
theorem fresh_insert (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ m) (hb : 0 < b) {k q : Fin K} (hqk : q ≠ k) {G : Finset (Fin b)}
    (hG : G.card ≤ m) (i j : Fin b) (x : CVNet.Pt K b → Z) :
    b * ∫ ζ, d1 (fresh A x q k) (insert i G) j ζ ^ 2 ∂P ≤ 4 * ℓ ^ 2 + 40 * A₀ ^ 2 * b ^ 3 * CVNet.foldProb P T.goodᶜ q x := by
  have hf := CVNet.foldProb_nonneg P T.goodᶜ q x
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  by_cases hij : i = j
  · subst hij
    have e : ∀ ζ, d1 (fresh A x q k) (insert i G) i ζ ^ 2 = 0 := fun ζ => by unfold d1; rw [Finset.insert_idem, sub_self]; ring
    simp only [e, integral_zero, mul_zero]
    positivity
  · have h1 := fresh_first T hb hqk hG (fun r => if r = j then 1 else 0) x
    have h2 := fresh_second T hb hqk hG (fun r => if r = i then 1 else 0) x
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_pow, one_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one] at h1 h2
    have b1 : CVNet.BM fun ζ => d1 (fresh A x q k) G j ζ := BlkB.bm_section (F := fun x ζ => d1 (fresh A x q k) G j ζ) (bm_d1_fresh T.bdd q k G j) x
    have b2 : ∀ j' r, CVNet.BM fun ζ => d2 (fresh A x q k) G j' r ζ := fun j' r =>
      BlkB.bm_section (F := fun x ζ => d2 (fresh A x q k) G j' r ζ) (bm_d2_fresh T.bdd q k G j' r) x
    have b3 : CVNet.BM fun ζ => d1 (fresh A x q k) (insert i G) j ζ :=
      BlkB.bm_section (F := fun x ζ => d1 (fresh A x q k) (insert i G) j ζ) (bm_d1_fresh T.bdd q k (insert i G) j) x
    have b4 : CVNet.BM fun ζ => ∑ j', (if i ∈ univ.filter (fun r => ¬r = j') then d2 (fresh A x q k) G j' i ζ ^ 2 else 0) :=
      CVNet.BM.sum _ fun j' _ => by
        by_cases h : i ∈ univ.filter (fun r => ¬r = j')
        · simpa only [h, ite_true] using (b2 j' i).pow 2
        · simpa only [h, ite_false] using CVNet.BM.const 0
    have h3 : ∫ ζ, d2 (fresh A x q k) G j i ζ ^ 2 ∂P
        ≤ ∫ ζ, ∑ j', (if i ∈ univ.filter (fun r => ¬r = j') then d2 (fresh A x q k) G j' i ζ ^ 2 else 0) ∂P := by
      refine integral_mono ((b2 j i).pow 2).integrable b4.integrable fun ζ => ?_
      have h4 := Finset.single_le_sum (f := fun j' => if i ∈ univ.filter (fun r => ¬r = j') then d2 (fresh A x q k) G j' i ζ ^ 2 else 0)
        (fun j' _ => by split_ifs; exacts [sq_nonneg _, le_rfl]) (Finset.mem_univ j)
      have h5 : i ∈ univ.filter (fun r => ¬r = j) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩
      simp only [h5, ite_true] at h4
      exact h4
    have h6 : ∫ ζ, d1 (fresh A x q k) (insert i G) j ζ ^ 2 ∂P
        ≤ 2 * ∫ ζ, d1 (fresh A x q k) G j ζ ^ 2 ∂P + 2 * ∫ ζ, d2 (fresh A x q k) G j i ζ ^ 2 ∂P := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((b1.pow 2).const_mul 2).integrable (((b2 j i).pow 2).const_mul 2).integrable]
      refine integral_mono (b3.pow 2).integrable (((b1.pow 2).const_mul 2).add (((b2 j i).pow 2).const_mul 2)).integrable fun ζ => ?_
      have e : d1 (fresh A x q k) (insert i G) j ζ = d1 (fresh A x q k) G j ζ - d2 (fresh A x q k) G j i ζ := by unfold d2; ring
      show d1 (fresh A x q k) (insert i G) j ζ ^ 2 ≤ 2 * d1 (fresh A x q k) G j ζ ^ 2 + 2 * d2 (fresh A x q k) G j i ζ ^ 2
      rw [e]
      nlinarith [sq_nonneg (d1 (fresh A x q k) G j ζ + d2 (fresh A x q k) G j i ζ)]
    have h7 := mul_le_mul_of_nonneg_left h6 hb0.le
    have h8 := (mul_le_mul_of_nonneg_left h3 hb0.le).trans h2
    have h9 : A₀ ^ 2 * (b : ℝ) ^ 2 * CVNet.foldProb P T.goodᶜ q x ≤ A₀ ^ 2 * (b : ℝ) ^ 3 * CVNet.foldProb P T.goodᶜ q x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by norm_num)) (sq_nonneg _)) hf
    linarith

end NewPoint

/-! ### The average of the error of the control group -/

section Split
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {k : Fin K} {c : ℝ} (r : Rule Z K b k c)
variable (A : CVNet.CVArray Z K b) (P : Measure Z)

/-- The average consists of the averages of the single points and of a covariance of the risk with the total weight. -/
theorem Ex_gap_sq_le (hb : 0 < b) (old : (CVNet.Pt K b → Z) → Fin b → ℝ) (q : Fin K) (x : CVNet.Pt K b → Z) :
    Ex (r.p x) (fun D => gap r A P old q x D) ^ 2 ≤ 2 * ((∑ i, pmean r P (new A q k) {i} i x) / b) ^ 2
      + 2 * (Ex (r.p x) (fun D => (A.risk P x q (D.map (emb k)) - Ex (r.p x) (fun D => A.risk P x q (D.map (emb k)))) ^ 2)
          * (1 / (b * c))) := by
  have hc := r.pos
  have p0 : ∀ i, 0 ≤ r.p x i := fun i => (r.p_pos x i).le
  have p1 : ∀ i, r.p x i ≤ 1 := r.le_one x
  set R : Finset (Fin b) → ℝ := fun D => A.risk P x q (D.map (emb k)) with hR
  set w : Finset (Fin b) → ℝ := fun D => wavg (r.p x) (fun _ => 1) D - (∑ _i : Fin b, (1 : ℝ)) / b with hw
  have ew : Ex (r.p x) w = 0 := by
    rw [hw, EchoFit.Ex_sub, BlkB.Ex_wavg (r.p_pos x), EchoFit.Ex_const, sub_self]
  have e1 : Ex (r.p x) (fun D => (∑ i ∈ D, excess P (new A q k D) (k, i) x * (r.p x i)⁻¹) / b)
      = (∑ i, pmean r P (new A q k) {i} i x) / b := by
    rw [EchoFit.Ex_div_const]
    congr 1
    have e : ∀ D : Finset (Fin b), ∑ i ∈ D, excess P (new A q k D) (k, i) x * (r.p x i)⁻¹
        = ∑ i, (if i ∈ D then excess P (new A q k D) (k, i) x * (r.p x i)⁻¹ else 0) := fun D => by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [EchoFit.Ex_congr e, EchoFit.Ex_sum]
    exact Finset.sum_congr rfl fun i _ => Ex_ite_inv (r.p x) (r.p_pos x i).ne' fun D => excess P (new A q k D) (k, i) x
  have e3 : Ex (r.p x) (fun D => wavg (r.p x) (old x) D - (∑ i, old x i) / b) = 0 := by
    rw [EchoFit.Ex_sub, BlkB.Ex_wavg (r.p_pos x), EchoFit.Ex_const, sub_self]
  have e2 : Ex (r.p x) (fun D => R D * w D) = Ex (r.p x) (fun D => (R D - Ex (r.p x) R) * w D) := by
    have e : ∀ D, (R D - Ex (r.p x) R) * w D = R D * w D - Ex (r.p x) R * w D := fun D => by ring
    rw [EchoFit.Ex_congr e, EchoFit.Ex_sub, EchoFit.Ex_const_mul, ew, mul_zero, sub_zero]
  have e4 : Ex (r.p x) (fun D => gap r A P old q x D)
      = (∑ i, pmean r P (new A q k) {i} i x) / b + Ex (r.p x) (fun D => (R D - Ex (r.p x) R) * w D) := by
    rw [EchoFit.Ex_congr fun D => BlkB.gap_eq r A P hb old q x D, EchoFit.Ex_sub, EchoFit.Ex_add, e1, e3, sub_zero, ← e2]
  have h1 := EchoFit.Ex_mul_sq_le p0 p1 (fun D => R D - Ex (r.p x) R) w
  have h2 := BlkB.Ex_wavg_sq_le (p := r.p x) (a := fun _ => 1) (M := 1) hb hc (r.ge x) p1 (fun _ => by simp)
  rw [one_pow] at h2
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (EchoFit.Ex_nonneg p0 p1 fun D => sq_nonneg (R D - Ex (r.p x) R)))
  rw [e4]
  nlinarith [sq_nonneg ((∑ i, pmean r P (new A q k) {i} i x) / b - Ex (r.p x) (fun D => (R D - Ex (r.p x) R) * w D))]

end Split

section Risk
variable {Z : Type u} [MeasurableSpace Z] {K b h : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P] {A₀ ℓ : ℝ}

omit [IsProbabilityMeasure P] in
/-- The risk of the additional model varies little with the random group when both tables are bounded. -/
theorem Ex_risk_sq_le {CN : ℝ}
    (hN : ∀ (b h : ℕ) (ℓ : ℝ), Wide b h ℓ → ∀ Φ : Finset (Fin b) → Fin b → ℝ, Tame Φ (2 * A₀) ℓ (2 * h) →
      ∀ p : Fin b → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ (h : ℝ) / b) →
      Ex p (fun D => ((∑ j, Φ D j) / b - Ex p (fun D' => (∑ j, Φ D' j) / b)) ^ 2) ≤ CN * ℓ ^ 2 * h / (b : ℝ) ^ 2)
    (hA : 0 ≤ A₀) (hℓ : 0 ≤ ℓ) (W : Wide b h (3 * ℓ)) {k q : Fin K} {x : CVNet.Pt K b → Z} (Tχ : Tame (cross A x q k) A₀ ℓ (2 * h))
    (TΨ : Tame (crossJ A P x q k) (2 * A₀) (3 * ℓ) (2 * h)) {p : Fin b → ℝ} (p0 : ∀ i, 0 ≤ p i) (p1 : ∀ i, p i ≤ (h : ℝ) / b) :
    Ex p (fun D => (A.risk P x q (D.map (emb k)) - Ex p (fun D => A.risk P x q (D.map (emb k)))) ^ 2)
      ≤ 36 * CN * ℓ ^ 2 * h / (b : ℝ) ^ 2 := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast W.pos.ne'
  have T1 : Tame (cross A x q k) (2 * A₀) (3 * ℓ) (2 * h) :=
    { BlkA.tame_mono Tχ hℓ (by linarith) with bdd := fun B i => (Tχ.bdd B i).trans (by linarith) }
  have h1 := hN b h (3 * ℓ) W _ T1 p p0 p1
  have h2 := hN b h (3 * ℓ) W _ TΨ p p0 p1
  have ple := BlkD.le_one W p1
  have e : ∀ D : Finset (Fin b), A.risk P x q (D.map (emb k)) = (∑ j, cross A x q k D j) / b - (∑ j, crossJ A P x q k D j) / b := fun D => by
    have : ∀ j, crossJ A P x q k D j = cross A x q k D j - A.risk P x q (D.map (emb k)) := fun _ => rfl
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  simp only [e]
  rw [EchoFit.Ex_sub]
  generalize Ex p (fun D => (∑ j, cross A x q k D j) / (b : ℝ)) = m₁ at h1 ⊢
  generalize Ex p (fun D => (∑ j, crossJ A P x q k D j) / (b : ℝ)) = m₂ at h2 ⊢
  have h3 : ∀ D : Finset (Fin b), ((∑ j, cross A x q k D j) / b - (∑ j, crossJ A P x q k D j) / b - (m₁ - m₂)) ^ 2
      ≤ 2 * ((∑ j, cross A x q k D j) / b - m₁) ^ 2 + 2 * ((∑ j, crossJ A P x q k D j) / b - m₂) ^ 2 := fun D => by
    nlinarith [sq_nonneg (((∑ j, cross A x q k D j) / (b : ℝ) - m₁) + ((∑ j, crossJ A P x q k D j) / b - m₂))]
  refine (EchoFit.Ex_mono p0 ple h3).trans ?_
  rw [EchoFit.Ex_add, EchoFit.Ex_const_mul, EchoFit.Ex_const_mul]
  have e5 : 36 * CN * ℓ ^ 2 * h / (b : ℝ) ^ 2 = 2 * (CN * (3 * ℓ) ^ 2 * h / (b : ℝ) ^ 2) + 2 * (CN * (3 * ℓ) ^ 2 * h / (b : ℝ) ^ 2) := by ring
  rw [e5]
  linarith

/-- Without any condition it is bounded by the square of the bound for the losses. -/
theorem Ex_risk_sq_crude (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀) (k q : Fin K) (x : CVNet.Pt K b → Z) {p : Fin b → ℝ} (p0 : ∀ i, 0 ≤ p i)
    (p1 : ∀ i, p i ≤ 1) :
    Ex p (fun D => (A.risk P x q (D.map (emb k)) - Ex p (fun D => A.risk P x q (D.map (emb k)))) ^ 2) ≤ A₀ ^ 2 := by
  have h1 := EchoFit.Ex_sq_eq p (fun D => A.risk P x q (D.map (emb k))) 0
  have h2 : Ex p (fun D => (A.risk P x q (D.map (emb k)) - 0) ^ 2) ≤ A₀ ^ 2 := by
    refine (EchoFit.Ex_mono p0 p1 fun D => ?_).trans (le_of_eq (EchoFit.Ex_const p (A₀ ^ 2)))
    rw [sub_zero]
    have h5 := abs_le.mp (A.abs_risk_le P hM x q (D.map (emb k)))
    exact sq_le_sq' h5.1 h5.2
  have h3 := sq_nonneg (Ex p (fun D => A.risk P x q (D.map (emb k))) - 0)
  linarith

end Risk

/-! ### The rule of the algorithm -/

section Linear
variable {Z : Type u} [MeasurableSpace Z] {K b h : ℕ}

/-- Average of the error of the control group over the random group, for fixed data. -/
noncomputable def controlMean (A : CVNet.CVArray Z K b) (P : Measure Z) (s M : ℝ) (h : ℕ) (k q : Fin K) (x : CVNet.Pt K b → Z) : ℝ :=
  Ex (incls A s M h k x) fun D => control A P s M h k q x D

variable {A : CVNet.CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P] {s A₀ c₀ Cω ℓ : ℝ}

/-- The averages of the single points, for the rule of the algorithm. -/
theorem integral_points_sq_le (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h)) (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (hK : 1 ≤ K)
    (W : Wide b h (3 * ℓ)) (hh : 0 < h) (hhb : h ≤ b) {k q : Fin K} (hkq : k ≠ q) :
    ∫ x, ((∑ i, pmean (BlkB.linRule A hs0 hs1 hA T.bdd hh hhb k) P (new A q k) {i} i x) / b) ^ 2 ∂CVNet.sampleLaw K b P
      ≤ (4 + (40 * |Cω| + 8) * A₀ ^ 2) * ℓ ^ 2 / b := by
  have hb : 0 < b := W.pos
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hℓ2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ T.one_le
  set r := BlkB.linRule A hs0 hs1 hA T.bdd hh hhb k with hr
  have hF := BlkB.unseen_new A T.bdd q k
  have hfb := CVNet.bm_foldProb P T.measurable_good.compl q
  have p0 : ∀ x i, 0 ≤ r.p x i := fun x i => (r.p_pos x i).le
  have p1 : ∀ x i, r.p x i ≤ (h : ℝ) / b := fun x i => (incl_mem hs0 hA hb (T.bdd x k ∅ (x (k, i)))).2
  set g : ℝ := (CVNet.sampleLaw K b P).real T.goodᶜ with hg
  have hR : ∀ i j, ∫ x, Ex (pin (r.p x) {i}) (fun D => ∫ ζ, (new A q k D x ζ - new A q k (insert j D) x ζ) ^ 2 ∂P) ∂CVNet.sampleLaw K b P
      ≤ (4 * ℓ ^ 2 + 40 * A₀ ^ 2 * b ^ 3 * g) / b + 4 * A₀ ^ 2 / (b : ℝ) ^ 9 := by
    intro i j
    have h1 : ∀ x, Ex (pin (r.p x) {i}) (fun D => ∫ ζ, (new A q k D x ζ - new A q k (insert j D) x ζ) ^ 2 ∂P)
        ≤ (4 * ℓ ^ 2 + 40 * A₀ ^ 2 * b ^ 3 * CVNet.foldProb P T.goodᶜ q x) / b + 4 * A₀ ^ 2 / (b : ℝ) ^ 9 := by
      intro x
      have hf := CVNet.foldProb_nonneg P T.goodᶜ q x
      rw [← insert_empty_eq i, Ex_pin_insert, pin_empty]
      refine BlkD.Ex_le_of_small W (p0 x) (p1 x) (by positivity) (by positivity) (fun G hG => ?_) fun G => ?_
      · rw [le_div_iff₀' hb0]
        exact fresh_insert T hb hkq.symm hG i j x
      · rw [div_mul_cancel₀ _ (by positivity : (b : ℝ) ^ 9 ≠ 0)]
        have h2 : ∫ ζ, d1 (fresh A x q k) (insert i G) j ζ ^ 2 ∂P ≤ ∫ _ζ, 4 * A₀ ^ 2 ∂P :=
          integral_mono ((BlkB.bm_section (F := fun x ζ => d1 (fresh A x q k) (insert i G) j ζ) (bm_d1_fresh T.bdd q k (insert i G) j) x).pow 2).integrable
            (integrable_const _) fun ζ => d1_fresh_sq_le T.bdd x q k (insert i G) j ζ
        have h3 : ∫ ζ, d1 (fresh A x q k) (insert i G) j ζ ^ 2 ∂P ≤ 4 * A₀ ^ 2 := by simpa using h2
        exact h3
    have b1 : CVNet.BM fun x => Ex (pin (r.p x) {i}) (fun D => ∫ ζ, (new A q k D x ζ - new A q k (insert j D) x ζ) ^ 2 ∂P) :=
      BlkC.bm_Ex (measurable_pin r {i}) (fun x => pin_rule_nonneg r {i} x) (fun x => pin_rule_le_one r {i} x)
        fun D => (((hF.bm D).sub (hF.bm (insert j D))).pow 2).integral_right P
    have b2 : CVNet.BM fun x => 4 * ℓ ^ 2 + 40 * A₀ ^ 2 * b ^ 3 * CVNet.foldProb P T.goodᶜ q x := (CVNet.BM.const _).add (hfb.const_mul _)
    have e1 : ∫ x, 40 * A₀ ^ 2 * b ^ 3 * CVNet.foldProb P T.goodᶜ q x ∂CVNet.sampleLaw K b P = 40 * A₀ ^ 2 * b ^ 3 * g := by
      rw [integral_const_mul, CVNet.integral_foldProb P T.measurable_good.compl]
    refine (integral_mono b1.integrable ((b2.div_const b).add (CVNet.BM.const _)).integrable h1).trans (le_of_eq ?_)
    rw [integral_add (b2.div_const b).integrable (CVNet.BM.const _).integrable, integral_div,
      integral_add (CVNet.BM.const _).integrable (hfb.const_mul _).integrable, e1]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine (integral_sum_pmean_sq_le r P hF (M := A₀) (fun D x ζ => T.bdd x q _ ζ) hR hb).trans ?_
  have hn : (b : ℝ) ≤ (K : ℝ) * b := le_mul_of_one_le_left hb0.le hK1
  have hn1 : 1 ≤ (K : ℝ) * b := hb1.trans hn
  have h3 : (b : ℝ) ^ 3 * g ≤ |Cω| := by
    have h4 : g ≤ |Cω| / ((K : ℝ) * b) ^ 8 := T.prob.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
    have h5 : (b : ℝ) ^ 3 ≤ ((K : ℝ) * b) ^ 8 := (pow_le_pow_left₀ hb0.le hn 3).trans (pow_le_pow_right₀ hn1 (by norm_num))
    calc _ ≤ ((K : ℝ) * b) ^ 8 * (|Cω| / ((K : ℝ) * b) ^ 8) := mul_le_mul h5 h4 measureReal_nonneg (by positivity)
      _ = _ := by field_simp
  have h6 : 4 * A₀ ^ 2 / (b : ℝ) ^ 9 ≤ 4 * A₀ ^ 2 / b :=
    div_le_div_of_nonneg_left (by positivity) hb0 (le_self_pow₀ hb1 (by norm_num))
  have h7 : 4 * A₀ ^ 2 / b + ((4 * ℓ ^ 2 + 40 * A₀ ^ 2 * b ^ 3 * g) / b + 4 * A₀ ^ 2 / b)
      = (4 * ℓ ^ 2 + 40 * A₀ ^ 2 * (b ^ 3 * g) + 8 * A₀ ^ 2) / b := by ring
  refine (add_le_add_right (add_le_add_right h6 _) _).trans ?_
  rw [h7]
  refine div_le_div_of_nonneg_right ?_ hb0.le
  have h8 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 40 * A₀ ^ 2)
  have h9 : (40 * |Cω| + 8) * A₀ ^ 2 ≤ (40 * |Cω| + 8) * A₀ ^ 2 * ℓ ^ 2 := le_mul_of_one_le_right (by positivity) hℓ2
  linarith

/-- The constant of the next statement. -/
noncomputable def meanC (s A₀ Cω CT CN : ℝ) : ℝ :=
  2 * (4 + (40 * |Cω| + 8) * A₀ ^ 2) + 2 * ((1 + s) / (1 - s)) * (36 * CN + A₀ ^ 2 * CT)

/-- **The average of the error of the control group is of the order `ℓ b^{-1/2}`.** -/
theorem controlMean_sq_le (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h)) (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (hK : 1 ≤ K)
    (W : Wide b h (3 * ℓ)) (hh : 0 < h) (hhb : h ≤ b) {k q : Fin K} (hkq : k ≠ q) {CN CT : ℝ} (hCN : 0 ≤ CN) (hCT : 0 ≤ CT)
    (hN : ∀ (b h : ℕ) (ℓ : ℝ), Wide b h ℓ → ∀ Φ : Finset (Fin b) → Fin b → ℝ, Tame Φ (2 * A₀) ℓ (2 * h) →
      ∀ p : Fin b → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ (h : ℝ) / b) →
      Ex p (fun D => ((∑ j, Φ D j) / b - Ex p (fun D' => (∑ j, Φ D' j) / b)) ^ 2) ≤ CN * ℓ ^ 2 * h / (b : ℝ) ^ 2)
    {Ω₁ : Set (CVNet.Pt K b → Z)} (mΩ : MeasurableSet Ω₁) (hΩ : Ω₁ ⊆ T.good)
    (hP : (CVNet.sampleLaw K b P).real Ω₁ᶜ ≤ CT / ((K : ℝ) * b) ^ 4)
    (hT : ∀ x ∈ Ω₁, Tame (crossJ A P x q k) (2 * A₀) (3 * ℓ) (2 * h)) :
    CVNet.BM (controlMean A P s A₀ h k q) ∧
      ∫ x, controlMean A P s A₀ h k q x ^ 2 ∂CVNet.sampleLaw K b P ≤ meanC s A₀ Cω CT CN * ℓ ^ 2 / b := by
  have hb : 0 < b := W.pos
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hs : 0 < 1 - s := by linarith
  have hℓ2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ T.one_le
  have hℓ0 : 0 ≤ ℓ := by linarith [T.one_le]
  have h1 := integral_points_sq_le T hs0 hs1 hA hK W hh hhb hkq
  set r := BlkB.linRule A hs0 hs1 hA T.bdd hh hhb k with hr
  have hF := BlkB.unseen_new A T.bdd q k
  have p0 : ∀ x i, 0 ≤ r.p x i := fun x i => (r.p_pos x i).le
  have p1 : ∀ x i, r.p x i ≤ (h : ℝ) / b := fun x i => (incl_mem hs0 hA hb (T.bdd x k ∅ (x (k, i)))).2
  have bc : CVNet.BM (controlMean A P s A₀ h k q) :=
    r.bm_Ex fun D => BlkB.bm_gap r A P T.bdd (fun i => A.bm_loss T.bdd (k, i) ∅) q D
  refine ⟨bc, ?_⟩
  set I : (CVNet.Pt K b → Z) → ℝ := Ω₁ᶜ.indicator fun _ => (1 : ℝ) with hI
  have bI : CVNet.BM I := CVNet.bm_indicator_one mΩ.compl
  set v : ℝ := 36 * CN * ℓ ^ 2 * h / (b : ℝ) ^ 2 with hv
  have hv0 : 0 ≤ v := by positivity
  set κ : ℝ := (1 + s) / (1 - s) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have ec : 1 / ((b : ℝ) * ((1 - s) * base s b h)) = κ / h := by
    have h3 : (1 - s) ≠ 0 := hs.ne'
    have h4 : (1 + s) ≠ 0 := by linarith
    rw [hκ]; unfold base; field_simp
  have bS : CVNet.BM fun x => ((∑ i, pmean r P (new A q k) {i} i x) / (b : ℝ)) ^ 2 :=
    ((CVNet.BM.sum _ fun i _ => bm_pmean r P hF {i} i).div_const _).pow 2
  have h2 : ∀ x, controlMean A P s A₀ h k q x ^ 2 ≤ 2 * ((∑ i, pmean r P (new A q k) {i} i x) / b) ^ 2
      + 2 * ((v + A₀ ^ 2 * I x) * (κ / h)) := by
    intro x
    have h3 := Ex_gap_sq_le r A P hb (fun x i => A.loss x (k, i) ∅) q x
    rw [ec] at h3
    refine h3.trans (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) zero_le_two) _)
    by_cases hx : x ∈ Ω₁
    · have e : I x = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx) _
      rw [e, mul_zero, add_zero]
      exact Ex_risk_sq_le hN hA.le hℓ0 W (T.tame hb (hΩ hx) hkq.symm) (hT x hx) (p0 x) (p1 x)
    · have e : I x = 1 := Set.indicator_of_mem hx _
      rw [e, mul_one]
      exact (Ex_risk_sq_crude T.bdd k q x (p0 x) (r.le_one x)).trans (by linarith)
  have b3 : CVNet.BM fun x => 2 * ((v + A₀ ^ 2 * I x) * (κ / h)) :=
    (((CVNet.BM.const v).add (bI.const_mul _)).mul (CVNet.BM.const _)).const_mul 2
  refine (integral_mono (bc.pow 2).integrable ((bS.const_mul 2).add b3).integrable h2).trans ?_
  rw [integral_add (bS.const_mul 2).integrable b3.integrable, integral_const_mul, integral_const_mul, integral_mul_const,
    integral_add (CVNet.BM.const v).integrable (bI.const_mul _).integrable, integral_const_mul]
  have eI : ∫ x, I x ∂CVNet.sampleLaw K b P = (CVNet.sampleLaw K b P).real Ω₁ᶜ := integral_indicator_one mΩ.compl
  rw [eI]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hn : (b : ℝ) ≤ (K : ℝ) * b := le_mul_of_one_le_left hb0.le hK1
  have hn1 : 1 ≤ (K : ℝ) * b := hb1.trans hn
  have h4 : (CVNet.sampleLaw K b P).real Ω₁ᶜ ≤ CT / b :=
    hP.trans (div_le_div_of_nonneg_left hCT hb0 (hn.trans (le_self_pow₀ hn1 (by norm_num))))
  have h5 : (v + A₀ ^ 2 * (CVNet.sampleLaw K b P).real Ω₁ᶜ) * (κ / h) ≤ κ * (36 * CN + A₀ ^ 2 * CT) * ℓ ^ 2 / b := by
    have h6 : v * (κ / h) ≤ κ * (36 * CN) * ℓ ^ 2 / b := by
      have e : v * (κ / h) = κ * (36 * CN) * ℓ ^ 2 / (b : ℝ) ^ 2 := by rw [hv]; field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (by positivity) hb0 (le_self_pow₀ hb1 (by norm_num))
    have h7 : A₀ ^ 2 * (CVNet.sampleLaw K b P).real Ω₁ᶜ * (κ / h) ≤ κ * (A₀ ^ 2 * CT) * ℓ ^ 2 / b := by
      have h8 : κ / h ≤ κ := div_le_self hκ0 hh1
      calc _ ≤ A₀ ^ 2 * (CT / b) * κ := mul_le_mul (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)) h8 (by positivity) (by positivity)
        _ = κ * (A₀ ^ 2 * CT) * 1 / b := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ2 (by positivity)) hb0.le
    calc _ = v * (κ / h) + A₀ ^ 2 * (CVNet.sampleLaw K b P).real Ω₁ᶜ * (κ / h) := by ring
      _ ≤ κ * (36 * CN) * ℓ ^ 2 / b + κ * (A₀ ^ 2 * CT) * ℓ ^ 2 / b := add_le_add h6 h7
      _ = _ := by ring
  have e9 : meanC s A₀ Cω CT CN * ℓ ^ 2 / b = 2 * ((4 + (40 * |Cω| + 8) * A₀ ^ 2) * ℓ ^ 2 / b)
      + 2 * (κ * (36 * CN + A₀ ^ 2 * CT) * ℓ ^ 2 / b) := by unfold meanC; rw [← hκ]; ring
  rw [e9]
  linarith

end Linear

end OneFit.BlkF
