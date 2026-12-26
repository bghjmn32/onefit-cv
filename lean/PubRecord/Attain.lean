import PubRecord.CapPub
import PriceLean.AttainUp
import Mathlib.Analysis.InnerProductSpace.Positive
/-! # Every pair of matrices in the inequality is attained -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable CVNet
universe u

/-- The `K`-fold procedure comes from a symmetric rule: the fold model depends only on the
multiset of training points. -/
def SymArr {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) : Prop :=
  ∃ ℓ : PriceOfTable.Rule Z, ∀ x k ζ, A.φ x k ∅ ζ = ℓ (PriceOfTable.trainSet x k) ζ

/-- The procedure is bounded. -/
def Bdd {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) : Prop := ∃ M, ∀ x k B ζ, |A.φ x k B ζ| ≤ M

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- The deleted set `B` contains no point outside fold `k`. -/
def Clean (k : Fin K) (B : Finset (CVNet.Pt K b)) : Prop := ∀ p : CVNet.Pt K b, p.1 ≠ k → p ∉ B

omit [MeasurableSpace Z] in
lemma trainSet_congr {x x' : CVNet.Pt K b → Z} {k : Fin K} (h : ∀ p : CVNet.Pt K b, p.1 ≠ k → x p = x' p) :
    PriceOfTable.trainSet x k = PriceOfTable.trainSet x' k :=
  Multiset.map_congr rfl fun p hp => h p (Finset.mem_filter.1 hp).2

open Classical in
/-- A symmetric rule with measurable loss table is a `K`-fold procedure. Deletion retraining is
not used here: the value after deleting a point outside the fold is set to 0. -/
noncomputable def ofRule (hb : 1 ≤ b) (ℓ : PriceOfTable.Rule Z)
    (hm : Measurable (PriceOfTable.lossTable (K := K) (b := b) ℓ)) : CVArray Z K b where
  φ x k B ζ := if Clean k B then ℓ (PriceOfTable.trainSet x k) ζ else 0
  reads k B B' x x' h h' := by
    have e : Clean k B ↔ Clean k B' := forall₂_congr fun p hp => not_congr (h p hp)
    funext ζ
    by_cases hB : Clean k B
    · rw [ite_eq_left hB, ite_eq_left (e.1 hB), trainSet_congr fun p hp => h' p hp (hB p hp)]
    · rw [ite_eq_right hB, ite_eq_right fun h2 => hB (e.2 h2)]
  meas k B := by
    by_cases hB : Clean k B
    · have e : (fun q : (CVNet.Pt K b → Z) × Z => if Clean k B then ℓ (PriceOfTable.trainSet q.1 k) q.2 else 0)
          = fun q => PriceOfTable.lossTable ℓ (Function.update q.1 (k, ⟨0, hb⟩) q.2) (k, ⟨0, hb⟩) := by
        funext q
        rw [ite_eq_left hB]
        unfold PriceOfTable.lossTable
        rw [Function.update_self, trainSet_congr (x' := Function.update q.1 (k, ⟨0, hb⟩) q.2)]
        intro p hp
        rw [Function.update_of_ne]
        rintro rfl; exact hp rfl
      rw [e]
      exact (measurable_pi_apply _).comp (hm.comp measurable_update')
    · have e : (fun q : (CVNet.Pt K b → Z) × Z => if Clean k B then ℓ (PriceOfTable.trainSet q.1 k) q.2 else 0) = fun _ => 0 :=
        funext fun q => ite_eq_right hB
      rw [e]; exact measurable_const

lemma symArr_scale {A : CVArray Z K b} (h : SymArr A) (c : ℝ) : SymArr (scale c A) := by
  obtain ⟨ℓ, hℓ⟩ := h
  exact ⟨fun M z => c * ℓ M z, fun x k ζ => congrArg (c * ·) (hℓ x k ζ)⟩

lemma symArr_mix2 {Z' : Type u} [MeasurableSpace Z'] {A : CVArray Z K b} {A' : CVArray Z' K b} (h : SymArr A) (h' : SymArr A')
    (c d : ℝ) : SymArr (mix2 A A' c d) := by
  obtain ⟨ℓ, hℓ⟩ := h
  obtain ⟨ℓ', hℓ'⟩ := h'
  refine ⟨fun M z => c * ℓ (M.map Prod.fst) z.1 + d * ℓ' (M.map Prod.snd) z.2, fun x k ζ => ?_⟩
  have e1 : (PriceOfTable.trainSet x k).map Prod.fst = PriceOfTable.trainSet (fsB x) k := by
    unfold PriceOfTable.trainSet; rw [Multiset.map_map]; rfl
  have e2 : (PriceOfTable.trainSet x k).map Prod.snd = PriceOfTable.trainSet (snB x) k := by
    unfold PriceOfTable.trainSet; rw [Multiset.map_map]; rfl
  show c * A.φ (fsB x) k ∅ ζ.1 + d * A'.φ (snB x) k ∅ ζ.2
    = c * ℓ ((PriceOfTable.trainSet x k).map Prod.fst) ζ.1 + d * ℓ' ((PriceOfTable.trainSet x k).map Prod.snd) ζ.2
  rw [e1, e2, hℓ, hℓ']

lemma bdd_scale {A : CVArray Z K b} (h : Bdd A) (c : ℝ) : Bdd (scale c A) := by
  obtain ⟨M, hM⟩ := h
  exact ⟨_, scale_bdd A hM c⟩

lemma bdd_mix2 {Z' : Type u} [MeasurableSpace Z'] {A : CVArray Z K b} {A' : CVArray Z' K b} (h : Bdd A) (h' : Bdd A')
    (c d : ℝ) : Bdd (mix2 A A' c d) := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨M', hM'⟩ := h'
  refine ⟨|c| * M + |d| * M', fun x k B ζ => ?_⟩
  show |c * A.φ (fsB x) k B ζ.1 + d * A'.φ (snB x) k B ζ.2| ≤ _
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM _ _ _ _) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM' _ _ _ _) (abs_nonneg _)

lemma mix2_both {Z' : Type u} [MeasurableSpace Z'] {A : CVArray Z K b} {A' : CVArray Z' K b} (h : Bdd A) (h' : Bdd A')
    (c d : ℝ) (P₁ : Measure Z) (P₂ : Measure Z') [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (hK : 2 ≤ K) (hb : 2 ≤ b) :
    (mix2 A A' c d).Dn (P₁.prod P₂) = c ^ 2 * A.Dn P₁ + d ^ 2 * A'.Dn P₂ ∧
      (mix2 A A' c d).s2 (P₁.prod P₂) = c ^ 2 * A.s2 P₁ + d ^ 2 * A'.s2 P₂ := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨M', hM'⟩ := h'
  have h1 : ∀ x k B ζ, |A.φ x k B ζ| ≤ max M M' := fun x k B ζ => (hM x k B ζ).trans (le_max_left _ _)
  have h2 : ∀ x k B ζ, |A'.φ x k B ζ| ≤ max M M' := fun x k B ζ => (hM' x k B ζ).trans (le_max_right _ _)
  exact ⟨mix2_Dn A A' c d h1 h2 P₁ P₂, mix2_s2 A A' c d h1 h2 P₁ P₂ hK hb⟩

lemma mode_of (hK : 2 ≤ K) (hb : 1 ≤ b) {P : Measure Z} [IsProbabilityMeasure P] {c : ℝ} {ℓ : PriceOfTable.Rule Z}
    (h01 : ∀ S z, ℓ S z ∈ Set.Icc (0 : ℝ) 1) (hm : Measurable (PriceOfTable.lossTable (K := K) (b := b) ℓ))
    (hD : 0 < PriceOfTable.Dn K b ℓ P) (hC : PriceOfTable.Cn K b ℓ P = c * PriceOfTable.Dn K b ℓ P) :
    ∃ A : CVArray Z K b, SymArr A ∧ Bdd A ∧ A.Dn P = 1 ∧ A.s2 P = 1 + c := by
  classical
  set A := ofRule hb ℓ hm with hA
  have hℓ : ∀ x k ζ, A.φ x k ∅ ζ = ℓ (PriceOfTable.trainSet x k) ζ := fun x k ζ => ite_eq_left fun p _ => Finset.notMem_empty p
  have hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ 1 := fun x k B ζ => by
    show |(if Clean k B then ℓ (PriceOfTable.trainSet x k) ζ else 0)| ≤ 1
    split_ifs
    · rw [abs_of_nonneg (h01 _ _).1]; exact (h01 _ _).2
    · simp
  have e1 := NetPrice.Dn_transfer A P hM hℓ hb
  have e2 := NetPrice.Cn_transfer A P hM hℓ
  have e3 := (s2_decomp hK hb P A hM).1
  rw [e1] at hD
  rw [e1, e2] at hC
  have hs : (√(A.Dn P))⁻¹ ^ 2 * A.Dn P = 1 := by rw [inv_pow, Real.sq_sqrt hD.le, inv_mul_cancel₀ hD.ne']
  refine ⟨scale (√(A.Dn P))⁻¹ A, symArr_scale ⟨ℓ, hℓ⟩ _, bdd_scale ⟨1, hM⟩ _, by rw [scale_Dn, hs], ?_⟩
  rw [scale_s2, e3, hC, show A.Dn P + c * A.Dn P = (1 + c) * A.Dn P by ring, mul_left_comm, hs, mul_one]
end

/-- Uniform law on three points. -/
noncomputable def P3 : Measure (Fin 3) := uniformOn Set.univ
instance : IsProbabilityMeasure P3 := by unfold P3; infer_instance

lemma P3_real (i : Fin 3) : P3.real {i} = 1 / 3 := by
  unfold P3
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
  simp

section
variable {K b : ℕ}

theorem pos_mode (hK : 2 ≤ K) (hb : 1 ≤ b) :
    ∃ A : CVArray (Fin 3) K b, SymArr A ∧ Bdd A ∧ A.Dn P3 = 1 ∧ A.s2 P3 = 1 + mu K b := by
  obtain ⟨ℓ, h1, h2, h3, h4⟩ := upper_attained (K := K) (b := b) (P := P3) hK hb (measurableSet_singleton 0)
    (by rw [P3_real]; norm_num) (by rw [P3_real]; norm_num)
  exact mode_of hK hb h1 h2 h3 h4

theorem neg_mode (hK : 2 ≤ K) (hb : 1 ≤ b) :
    ∃ A : CVArray (Fin 3) K b, SymArr A ∧ Bdd A ∧ A.Dn P3 = 1 ∧ A.s2 P3 = 0 := by
  obtain ⟨ℓ, h1, h2, -, h3, h4⟩ := lower_attained (K := K) (b := b) (P := P3) hK hb (measurableSet_singleton 0)
    (measurableSet_singleton 1) (by simp) (by rw [P3_real]; norm_num) (by rw [P3_real]; norm_num)
    (by rw [P3_real, P3_real]; norm_num)
  obtain ⟨A, a1, a2, a3, a4⟩ := mode_of (c := -1) hK hb h1 h2 h3 (by rw [h4]; ring)
  exact ⟨A, a1, a2, a3, by rw [a4]; ring⟩

theorem copies (hK : 2 ≤ K) (hb : 2 ≤ b) {Z₀ : Type} [MeasurableSpace Z₀] (P₀ : Measure Z₀) [IsProbabilityMeasure P₀]
    {A₀ : CVArray Z₀ K b} (hs : SymArr A₀) (hB : Bdd A₀) (n : ℕ) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (P : Measure Z) (_ : IsProbabilityMeasure P) (F : (Fin n → ℝ) → CVArray Z K b),
      (∀ w, SymArr (F w)) ∧ (∀ w, Bdd (F w)) ∧
      (∀ w w' x k B ζ, (F w).φ x k B ζ + (F w').φ x k B ζ = (F fun i => w i + w' i).φ x k B ζ) ∧
      ∀ w, (F w).Dn P = (∑ i, w i ^ 2) * A₀.Dn P₀ ∧ (F w).s2 P = (∑ i, w i ^ 2) * A₀.s2 P₀ := by
  induction n with
  | zero =>
    refine ⟨Z₀, inferInstance, P₀, inferInstance, fun _ => scale 0 A₀, fun _ => symArr_scale hs 0, fun _ => bdd_scale hB 0,
      fun w w' x k B ζ => ?_, fun w => ⟨by rw [scale_Dn]; simp, by rw [scale_s2]; simp⟩⟩
    show 0 * A₀.φ x k B ζ + 0 * A₀.φ x k B ζ = 0 * A₀.φ x k B ζ
    ring
  | succ n ih =>
    obtain ⟨Z, _, P, _, F, h1, h2, h3, h4⟩ := ih
    refine ⟨Z₀ × Z, inferInstance, P₀.prod P, inferInstance, fun w => mix2 A₀ (F fun i => w i.succ) (w 0) 1,
      fun w => symArr_mix2 hs (h1 _) _ _, fun w => bdd_mix2 hB (h2 _) _ _, fun w w' x k B ζ => ?_, fun w => ?_⟩
    · have h := h3 (fun i => w i.succ) (fun i => w' i.succ) (snB x) k B ζ.2
      show (w 0 * A₀.φ (fsB x) k B ζ.1 + 1 * (F fun i => w i.succ).φ (snB x) k B ζ.2)
          + (w' 0 * A₀.φ (fsB x) k B ζ.1 + 1 * (F fun i => w' i.succ).φ (snB x) k B ζ.2)
        = (w 0 + w' 0) * A₀.φ (fsB x) k B ζ.1 + 1 * (F fun i => w i.succ + w' i.succ).φ (snB x) k B ζ.2
      rw [← h]; ring
    · obtain ⟨e1, e2⟩ := mix2_both hB (h2 fun i => w i.succ) (w 0) 1 P₀ P hK hb
      obtain ⟨e3, e4⟩ := h4 fun i => w i.succ
      rw [e1, e2, e3, e4, Fin.sum_univ_succ]
      constructor <;> ring

lemma polar {Z : Type u} [MeasurableSpace Z] (hK : 2 ≤ K) (hb : 2 ≤ b) (P : Measure Z) [IsProbabilityMeasure P]
    {A A' A'' : CVArray Z K b} (h : Bdd A) (h' : Bdd A') (e : ∀ x k B ζ, A.φ x k B ζ + A'.φ x k B ζ = A''.φ x k B ζ) :
    Dxy A A' P = (A''.Dn P - A.Dn P - A'.Dn P) / 2 ∧ Sxy A A' P = (A''.s2 P - A.s2 P - A'.s2 P) / 2 := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨M', hM'⟩ := h'
  have e1 : lin 1 1 A A' = A'' := CVArray.ext_phi fun x k B ζ => by
    show 1 * A.φ x k B ζ - -1 * A'.φ x k B ζ = _
    rw [← e]; ring
  have h1 := lin_Dn A A' P hM hM' 1 1
  have h2 := lin_s2 A A' P hM hM' hK hb 1 1
  rw [e1] at h1 h2
  constructor <;> linarith

theorem both_modes (hK : 2 ≤ K) (hb : 2 ≤ b) (n n' : ℕ) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (P : Measure Z) (_ : IsProbabilityMeasure P)
      (G : (Fin n → ℝ) → (Fin n' → ℝ) → CVArray Z K b), (∀ v w, SymArr (G v w)) ∧ (∀ v w, Bdd (G v w)) ∧
      ∀ v w v' w', Dxy (G v w) (G v' w') P = ∑ i, v i * v' i + ∑ i, w i * w' i ∧
        Sxy (G v w) (G v' w') P = (1 + mu K b) * ∑ i, v i * v' i := by
  have hb1 : 1 ≤ b := by omega
  obtain ⟨A₁, a1, a2, a3, a4⟩ := pos_mode hK hb1
  obtain ⟨A₂, b1, b2, b3, b4⟩ := neg_mode hK hb1
  obtain ⟨Z₁, _, P₁, _, F₁, f1, f2, f3, f4⟩ := copies hK hb P3 a1 a2 n
  obtain ⟨Z₂, _, P₂, _, F₂, g1, g2, g3, g4⟩ := copies hK hb P3 b1 b2 n'
  refine ⟨Z₁ × Z₂, inferInstance, P₁.prod P₂, inferInstance, fun v w => mix2 (F₁ v) (F₂ w) 1 1,
    fun v w => symArr_mix2 (f1 v) (g1 w) _ _, fun v w => bdd_mix2 (f2 v) (g2 w) _ _, fun v w v' w' => ?_⟩
  have q : ∀ v w, (mix2 (F₁ v) (F₂ w) 1 1).Dn (P₁.prod P₂) = ∑ i, v i ^ 2 + ∑ i, w i ^ 2 ∧
      (mix2 (F₁ v) (F₂ w) 1 1).s2 (P₁.prod P₂) = (1 + mu K b) * ∑ i, v i ^ 2 := fun v w => by
    obtain ⟨e1, e2⟩ := mix2_both (f2 v) (g2 w) 1 1 P₁ P₂ hK hb
    rw [e1, e2, (f4 v).1, (f4 v).2, (g4 w).1, (g4 w).2, a3, a4, b3, b4]
    constructor <;> ring
  have e : ∀ x k B ζ, (mix2 (F₁ v) (F₂ w) 1 1).φ x k B ζ + (mix2 (F₁ v') (F₂ w') 1 1).φ x k B ζ
      = (mix2 (F₁ fun i => v i + v' i) (F₂ fun i => w i + w' i) 1 1).φ x k B ζ := fun x k B ζ => by
    show (1 * (F₁ v).φ (fsB x) k B ζ.1 + 1 * (F₂ w).φ (snB x) k B ζ.2)
        + (1 * (F₁ v').φ (fsB x) k B ζ.1 + 1 * (F₂ w').φ (snB x) k B ζ.2)
      = 1 * (F₁ fun i => v i + v' i).φ (fsB x) k B ζ.1 + 1 * (F₂ fun i => w i + w' i).φ (snB x) k B ζ.2
    rw [← f3, ← g3]; ring
  obtain ⟨p1, p2⟩ := polar hK hb (P₁.prod P₂) (bdd_mix2 (f2 v) (g2 w) 1 1) (bdd_mix2 (f2 v') (g2 w') 1 1) e
  have s1 : ∀ {j : ℕ} (y y' : Fin j → ℝ), ∑ i, (y i + y' i) ^ 2 = ∑ i, y i ^ 2 + ∑ i, y' i ^ 2 + 2 * ∑ i, y i * y' i :=
    fun y y' => by rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [p1, p2, (q _ _).1, (q _ _).1, (q _ _).1, (q _ _).2, (q _ _).2, (q _ _).2, s1, s1]
  constructor <;> ring

theorem matrix_attained (hK : 2 ≤ K) (hb : 2 ≤ b) {m : ℕ} {D C : Matrix (Fin m) (Fin m) ℝ} (h1 : (D + C).PosSemidef)
    (h2 : (mu K b • D - C).PosSemidef) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (P : Measure Z) (_ : IsProbabilityMeasure P) (A : Fin m → CVArray Z K b),
      (∀ a, SymArr (A a)) ∧ (∀ a, Bdd (A a)) ∧ ∀ a c, Dxy (A a) (A c) P = D a c ∧ Sxy (A a) (A c) P = D a c + C a c := by
  have hμ : 0 < 1 + mu K b := by have := mu_pos hK (by omega : 1 ≤ b); linarith
  obtain ⟨n, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 h1
  obtain ⟨n', w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 h2
  obtain ⟨Z, _, P, _, G, g1, g2, g3⟩ := both_modes hK hb n n'
  refine ⟨Z, inferInstance, P, inferInstance, fun a => G (fun i => (√(1 + mu K b))⁻¹ * v i a) (fun i => (√(1 + mu K b))⁻¹ * w i a),
    fun a => g1 _ _, fun a => g2 _ _, fun a c => ?_⟩
  have e1 : ∑ i, v i a * v i c = D a c + C a c := by
    have := congrFun (congrFun hv a) c
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial] at this
    exact this.symm
  have e2 : ∑ i, w i a * w i c = mu K b * D a c - C a c := by
    have := congrFun (congrFun hw a) c
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.vecMulVec_apply,
      star_trivial] at this
    exact this.symm
  have hs : (√(1 + mu K b))⁻¹ * (√(1 + mu K b))⁻¹ = (1 + mu K b)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hμ.le]
  have s1 : ∀ {j : ℕ} (y : Fin j → Fin m → ℝ), ∑ i, (√(1 + mu K b))⁻¹ * y i a * ((√(1 + mu K b))⁻¹ * y i c)
      = (1 + mu K b)⁻¹ * ∑ i, y i a * y i c := fun y => by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← hs]; ring
  obtain ⟨p1, p2⟩ := g3 (fun i => (√(1 + mu K b))⁻¹ * v i a) (fun i => (√(1 + mu K b))⁻¹ * w i a)
    (fun i => (√(1 + mu K b))⁻¹ * v i c) (fun i => (√(1 + mu K b))⁻¹ * w i c)
  rw [p1, p2, s1, s1, e1, e2]
  constructor
  · field_simp; ring
  · field_simp
end

lemma psd_two {a c p : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : p ^ 2 ≤ a * c) : (!![a, p; p, c] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have e : star x ⬝ᵥ (!![a, p; p, c] : Matrix (Fin 2) (Fin 2) ℝ).mulVec x = a * x 0 ^ 2 + 2 * p * x 0 * x 1 + c * x 1 ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [e]
    rcases ha.eq_or_lt with h0 | h0
    · subst h0
      have hp : p = 0 := by nlinarith [sq_nonneg p]
      subst hp
      have := mul_nonneg hc (sq_nonneg (x 1))
      simpa using this
    · have h1 : 0 ≤ a * (a * x 0 ^ 2 + 2 * p * x 0 * x 1 + c * x 1 ^ 2) := by
        have h2 := mul_nonneg (sub_nonneg.2 h) (sq_nonneg (x 1))
        nlinarith [sq_nonneg (a * x 0 + p * x 1)]
      exact (mul_nonneg_iff_of_pos_left h0).1 h1

section
variable {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂)

theorem cap_attained (h : Symm J) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (P : Measure Z) (_ : IsProbabilityMeasure P) (A A' : CVArray Z κ₁.K J.b),
      SymArr A ∧ SymArr A' ∧ Bdd A ∧ Bdd A' ∧ A.s2 P = J.cvA.s2 J.P ∧ A'.s2 P = J.cvB.s2 J.P ∧ A.Dn P = J.cvA.Dn J.P ∧
      A'.Dn P = J.cvB.Dn J.P ∧ Dxy A A' P = Dxy J.cvA J.cvB J.P ∧ (A.sub A').s2 P = capOf J := by
  obtain ⟨a1, a2, a3⟩ := quad_det fun t u => (pair_matrix J h t u).1
  obtain ⟨b1, b2, b3⟩ := quad_det (a := (1 + mu κ₁.K J.b) * J.cvA.Dn J.P - J.cvA.s2 J.P)
    (c := (1 + mu κ₁.K J.b) * J.cvB.Dn J.P - J.cvB.s2 J.P)
    (p := (1 + mu κ₁.K J.b) * Dxy J.cvA J.cvB J.P - Sxy J.cvA J.cvB J.P) fun t u => by
      have := (pair_matrix J h t u).2; nlinarith
  have e2 : J.diff.Dn J.P = J.cvA.Dn J.P + J.cvB.Dn J.P - 2 * Dxy J.cvA J.cvB J.P := Dn_sub J.cvA J.cvB J.bdd_A J.bdd_B J.P
  have c1 := abs_le.1 (abs_le_sqrt_mul a1 a3)
  have c2 := abs_le.1 (abs_le_sqrt_mul b1 b3)
  unfold capOf cap
  rw [e2]
  set m := 1 + mu κ₁.K J.b with hm
  set s₁ := J.cvA.s2 J.P
  set s₂ := J.cvB.s2 J.P
  set d₁ := J.cvA.Dn J.P
  set d₂ := J.cvB.Dn J.P
  set q := Dxy J.cvA J.cvB J.P
  set T := Sxy J.cvA J.cvB J.P
  have hp2 : (√s₁ * √s₂) ^ 2 = s₁ * s₂ := by rw [mul_pow, Real.sq_sqrt a1, Real.sq_sqrt a2]
  have hr2 : (√(m * d₁ - s₁) * √(m * d₂ - s₂)) ^ 2 = (m * d₁ - s₁) * (m * d₂ - s₂) := by
    rw [mul_pow, Real.sq_sqrt b1, Real.sq_sqrt b2]
  have hp0 : 0 ≤ √s₁ * √s₂ := by positivity
  have hr0 : 0 ≤ √(m * d₁ - s₁) * √(m * d₂ - s₂) := by positivity
  set p := √s₁ * √s₂ with hp
  set r := √(m * d₁ - s₁) * √(m * d₂ - s₂) with hr
  set y := max (-p) (m * q - r) with hy
  have y1 : -p ≤ y := le_max_left _ _
  have y2 : m * q - r ≤ y := le_max_right _ _
  have y3 : y ≤ T := max_le c1.1 (by linarith [c2.2])
  have y4 : y ^ 2 ≤ s₁ * s₂ := by rw [← hp2]; exact sq_le_sq' y1 (y3.trans c1.2)
  have y5 : (m * q - y) ^ 2 ≤ (m * d₁ - s₁) * (m * d₂ - s₂) := by
    rw [← hr2]; exact sq_le_sq' (by linarith [c2.1]) (by linarith)
  have m1 : (!![d₁, q; q, d₂] + !![s₁ - d₁, y - q; y - q, s₂ - d₂] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    have e : (!![d₁, q; q, d₂] + !![s₁ - d₁, y - q; y - q, s₂ - d₂] : Matrix (Fin 2) (Fin 2) ℝ) = !![s₁, y; y, s₂] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [e]; exact psd_two a1 a2 y4
  have m2 : (mu κ₁.K J.b • !![d₁, q; q, d₂] - !![s₁ - d₁, y - q; y - q, s₂ - d₂] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    have e : (mu κ₁.K J.b • !![d₁, q; q, d₂] - !![s₁ - d₁, y - q; y - q, s₂ - d₂] : Matrix (Fin 2) (Fin 2) ℝ)
        = !![m * d₁ - s₁, m * q - y; m * q - y, m * d₂ - s₂] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hm] <;> ring
    rw [e]; exact psd_two b1 b2 y5
  obtain ⟨Z, _, P, _, A, g1, g2, g3⟩ := matrix_attained κ₁.two_le_K J.two_le_b m1 m2
  have h00 := g3 0 0
  have h11 := g3 1 1
  have h01 := g3 0 1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Dxy_self, Sxy_self] at h00 h11 h01
  have k1 : (A 0).s2 P = s₁ := by rw [h00.2]; ring
  have k2 : (A 1).s2 P = s₂ := by rw [h11.2]; ring
  have k3 : Sxy (A 0) (A 1) P = y := by rw [h01.2]; ring
  obtain ⟨M, hM⟩ := g2 0
  obtain ⟨M', hM'⟩ := g2 1
  refine ⟨Z, inferInstance, P, inferInstance, A 0, A 1, g1 0, g1 1, g2 0, g2 1, k1, k2, h00.1, h11.1, h01.1, ?_⟩
  rw [s2_sub (A 0) (A 1) P hM hM' κ₁.two_le_K J.two_le_b, k1, k2, k3]
  have t1 : (√s₁ + √s₂) ^ 2 = s₁ + s₂ + 2 * p := by rw [add_sq, Real.sq_sqrt a1, Real.sq_sqrt a2, hp]; ring
  have t2 : s₁ + s₂ - m * (d₁ + d₂ - (d₁ + d₂ - 2 * q)) + 2 * r ≤ m * (d₁ + d₂ - 2 * q) := by
    have := sq_nonneg (√(m * d₁ - s₁) - √(m * d₂ - s₂))
    rw [sub_sq, Real.sq_sqrt b1, Real.sq_sqrt b2] at this
    rw [hr]; nlinarith
  rw [min_eq_right t2, t1]
  rcases le_total (-p) (m * q - r) with hle | hle
  · rw [hy, max_eq_right hle, min_eq_right (by nlinarith)]; ring
  · rw [hy, max_eq_left hle, min_eq_left (by nlinarith)]; ring
end
end PubRecord
