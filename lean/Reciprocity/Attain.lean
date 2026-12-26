import Reciprocity.Envelope
import Reciprocity.Folds
import PriceLean.AttainUp
/-! # Every vector of order shares is attained by a learner with losses in `[0,1]`

`ψ` is a bounded function of a row with mean zero. The learner predicts a constant, a combination `∑ β r e_r` of the elementary symmetric
polynomials of the values of `ψ` on its training rows, and the loss at `z` is `1/2 + ψ z` times this constant. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

section Sign
variable {Z : Type*} {ψ : Z → ℝ} {β : ℕ → ℝ} {L : ℕ}

/-- The combination of elementary symmetric polynomials. -/
noncomputable def esp (ψ : Z → ℝ) (β : ℕ → ℝ) (S : Multiset Z) : ℝ :=
  ∑ r ∈ range (Multiset.card S + 1), β r * (S.map ψ).esymm r

/-- The monomials of a set of rows with their weights. -/
noncomputable def mono {ι : Type*} (ψ : Z → ℝ) (β : ℕ → ℝ) (A : Finset ι) (x : ι → Z) : ℝ :=
  ∑ E ∈ A.powerset, β E.card * ∏ i ∈ E, ψ (x i)

lemma esp_map {ι : Type*} (A : Finset ι) (x : ι → Z) : esp ψ β (A.val.map x) = mono ψ β A x := by
  unfold esp mono
  rw [Finset.sum_powerset, Multiset.card_map, Finset.card_val]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Multiset.map_map, show ((A.val.map (ψ ∘ x)).esymm r) = _ from Finset.esymm_map_val (fun i => ψ (x i)) A r, Finset.mul_sum]
  exact Finset.sum_congr rfl fun E hE => by rw [(Finset.mem_powersetCard.1 hE).2]

lemma abs_esp_le (bψ : ∀ z, |ψ z| ≤ 1) (hβ : ∑ r ∈ range (L + 1), |β r| * L.choose r ≤ 1 / 2) {S : Multiset Z}
    (hS : Multiset.card S = L) : |esp ψ β S| ≤ 1 / 2 := by
  unfold esp
  rw [hS]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ => ?_).trans hβ)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := PriceOfTable.abs_esymm_le (S := S.map ψ) (fun t ht => by obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 ht; exact bψ y) r
  rwa [Multiset.card_map, hS] at this

/-- The rule: at training size `L` the loss `1/2 + ψ z · esp`, at every other size the constant `1/2`. -/
noncomputable def signRule (ψ : Z → ℝ) (β : ℕ → ℝ) (L : ℕ) (S : Multiset Z) (z : Z) : ℝ :=
  if Multiset.card S = L then 1 / 2 + ψ z * esp ψ β S else 1 / 2

lemma signRule_mem (bψ : ∀ z, |ψ z| ≤ 1) (hβ : ∑ r ∈ range (L + 1), |β r| * L.choose r ≤ 1 / 2) (S : Multiset Z) (z : Z) :
    signRule ψ β L S z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold signRule
  split_ifs with hS
  · have h1 : |ψ z * esp ψ β S| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |ψ z| * |esp ψ β S| ≤ 1 * (1 / 2) := mul_le_mul (bψ z) (abs_esp_le bψ hβ hS) (abs_nonneg _) zero_le_one
        _ = 1 / 2 := one_mul _
    have := abs_le.1 h1
    constructor <;> linarith [this.1, this.2]
  · norm_num

variable [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {𝒰 : Type*} [MeasurableSpace 𝒰] {ν : Measure 𝒰}
  [IsProbabilityMeasure ν] {ι : Type*} [Fintype ι] [DecidableEq ι] {A A' : Finset ι} {i j : ι} {v : ℝ}

omit [MeasurableSpace 𝒰] in
lemma gl_sign (iψ : Integrable ψ P) (h0 : ∫ z, ψ z ∂P = 0) {S : Multiset Z} (hS : Multiset.card S = L) (u : 𝒰) (z : Z) :
    gl (fun _ : 𝒰 => signRule ψ β L) P u S z = ψ z * esp ψ β S := by
  have e : ∀ ζ, signRule ψ β L S ζ = 1 / 2 + ψ ζ * esp ψ β S := fun ζ => ite_eq_left hS
  unfold gl
  simp only [e]
  rw [integral_add (integrable_const _) (iψ.mul_const _), integral_mul_const, h0, integral_const, probReal_univ]
  simp

lemma measurable_mono {κ : Type*} [Fintype κ] (mψ : Measurable ψ) (A : Finset κ) : Measurable (mono ψ β A : (κ → Z) → ℝ) := by
  unfold mono; fun_prop

lemma sqAt_sign (mψ : Measurable ψ) (bψ : ∀ z, |ψ z| ≤ 1) (hβ : ∑ r ∈ range (L + 1), |β r| * L.choose r ≤ 1 / 2) :
    SqAt (fun _ : 𝒰 => signRule ψ β L) P ν L := by
  have e : (fun q : 𝒰 × (Fin L → Z) × Z => signRule ψ β L (rows q.2.1) q.2.2)
      = fun q => 1 / 2 + ψ q.2.2 * mono ψ β (univ : Finset (Fin L)) q.2.1 := by
    funext q
    unfold signRule
    rw [ite_eq_left (by simp [rows]), show rows q.2.1 = (univ : Finset (Fin L)).val.map q.2.1 from rfl, esp_map]
  have m : Measurable fun q : 𝒰 × (Fin L → Z) × Z => signRule ψ β L (rows q.2.1) q.2.2 := by
    have m1 : Measurable fun q : 𝒰 × (Fin L → Z) × Z => mono ψ β (univ : Finset (Fin L)) q.2.1 :=
      (measurable_mono mψ univ).comp (measurable_fst.comp measurable_snd)
    have m2 : Measurable fun q : 𝒰 × (Fin L → Z) × Z => ψ q.2.2 := mψ.comp (measurable_snd.comp measurable_snd)
    rw [e]
    exact measurable_const.add (m2.mul m1)
  refine ⟨m, MemLp.of_bound m.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q => ?_)⟩
  have := signRule_mem bψ hβ (rows q.2.1) q.2.2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [this.1, this.2]

/-- Second moments of combinations of monomials. -/
lemma mono_mul (mψ : Measurable ψ) (bψ : ∀ z, |ψ z| ≤ 1) (h0 : ∫ z, ψ z ∂P = 0) (hv : ∫ z, ψ z ^ 2 ∂P = v) (A A' : Finset ι) :
    ∫ x, mono ψ β A x * mono ψ β A' x ∂(Measure.pi fun _ : ι => P)
      = ∑ r ∈ range ((A ∩ A').card + 1), ((A ∩ A').card.choose r : ℝ) * (β r ^ 2 * v ^ r) := by
  have i2 : ∀ E E' : Finset ι, Integrable (fun x : ι → Z => (β E.card * ∏ i ∈ E, ψ (x i)) * (β E'.card * ∏ i ∈ E', ψ (x i)))
      (Measure.pi fun _ : ι => P) := fun E E' =>
    ((PriceOfTable.integrable_prod_psi mψ bψ E E').const_mul (β E.card * β E'.card)).congr
      (Filter.Eventually.of_forall fun x => by ring)
  have e2 : ∀ E E' : Finset ι, ∫ x : ι → Z, (β E.card * ∏ i ∈ E, ψ (x i)) * (β E'.card * ∏ i ∈ E', ψ (x i)) ∂(Measure.pi fun _ => P)
      = if E = E' then β E.card ^ 2 * v ^ E.card else 0 := fun E E' => by
    have : ∀ x : ι → Z, (β E.card * ∏ i ∈ E, ψ (x i)) * (β E'.card * ∏ i ∈ E', ψ (x i))
        = (β E.card * β E'.card) * ((∏ i ∈ E, ψ (x i)) * ∏ i ∈ E', ψ (x i)) := fun x => by ring
    simp only [this]
    rw [integral_const_mul, PriceOfTable.int_prod_psi h0, hv]
    split_ifs with h
    · subst h; ring
    · ring
  have hp : A.powerset ∩ A'.powerset = (A ∩ A').powerset := by
    ext E; simp only [Finset.mem_inter, Finset.mem_powerset, Finset.subset_inter_iff]
  unfold mono
  simp only [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun E _ => integrable_finsetSum _ fun E' _ => i2 E E',
    Finset.sum_congr rfl fun E _ => (integral_finsetSum _ fun E' _ => i2 E E').trans
      ((Finset.sum_congr rfl fun E' _ => e2 E E').trans (Finset.sum_ite_eq _ _ _)),
    Finset.sum_ite_mem, hp, Finset.sum_powerset_apply_card (fun r => β r ^ 2 * v ^ r)]
  simp only [nsmul_eq_mul]

end Sign

end Reciprocity
