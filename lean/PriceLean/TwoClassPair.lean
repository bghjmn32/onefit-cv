import PriceLean.GradDesc
import PriceLean.TwoClass
import PriceLean.RidgeExact
/-! # Ridge regression and gradient descent on two-class data -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

/-- The label almost takes only the two values `±A`: there is `A > 0` such that `|y|/A` is
further than `η` from `1` with probability at most `η`. -/
def LabelPM {ι : Type*} (η : ℝ) (Q : Measure (ℝ × (ι → ℝ))) : Prop :=
  ∃ A : ℝ, 0 < A ∧ Q.real {z | η < |(|z.1| / A) - 1|} ≤ η

section Inv
variable {ι : Type*} [Fintype ι]

lemma twoClass_apply (P : Measure (ℝ × (ι → ℝ))) {S : Set (ℝ × (ι → ℝ))} (hS : MeasurableSet S)
    (h : (fun z => -z) ⁻¹' S = S) : (twoClass P).real S = P.real S := by
  unfold twoClass Measure.real
  rw [add_apply, smul_apply, smul_apply, Measure.map_apply measurable_negz hS, h, smul_eq_mul,
    ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

lemma LabelNear.twoClass {η : ℝ} {P : Measure (ℝ × (ι → ℝ))} [IsProbabilityMeasure P] (h : LabelNear η P) :
    LabelPM η (PriceOfTable.twoClass P) := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨A, hA, ?_⟩
  have mS : MeasurableSet {z : ℝ × (ι → ℝ) | η < |(|z.1| / A) - 1|} := measurableSet_lt measurable_const (by fun_prop)
  rw [twoClass_apply P mS (by ext z; simp)]
  refine (measureReal_mono fun z hz => ?_).trans h
  have hz' : η < |(|z.1| / A) - 1| := hz
  have e : |z.1| / A = |z.1 / A| := by rw [abs_div, abs_of_pos hA]
  rw [e] at hz'
  have k := abs_abs_sub_abs_le (z.1 / A) 1
  rw [abs_one] at k
  exact hz'.trans_le k

theorem mix_mean_zero {ι : Type} [Fintype ι] {P : Measure (ℝ × (ι → ℝ))} (h : IsGaussian P) :
    ∫ z, z.1 ∂twoClass P = 0 ∧ ∀ i, ∫ z, z.2 i ∂twoClass P = 0 := by
  have hs := ridgeSq_of_gaussian h
  refine ⟨twoClass_mean_zero (g := fun z : ℝ × (ι → ℝ) => z.1) measurable_fst (hs.y.integrable one_le_two) fun z => rfl, fun i => ?_⟩
  exact twoClass_mean_zero (g := fun z : ℝ × (ι → ℝ) => z.2 i) (by fun_prop) ((hs.x i).integrable one_le_two) fun z => rfl

lemma sqLoss_neg (w : ι → ℝ) (z : ℝ × (ι → ℝ)) : sqLoss w (-z) = sqLoss w z := by
  unfold sqLoss
  have : ∑ i, (-z).2 i * w i = -∑ i, z.2 i * w i := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
  rw [this, Prod.fst_neg]; ring

omit [Fintype ι] in
lemma sum_flip {f : ℝ × (ι → ℝ) → ℝ} (hf : ∀ z, f (-z) = f z) (M : Multiset (Bool × (ℝ × (ι → ℝ)))) :
    ((M.map fun q => csg q.1 • q.2).map f).sum = ((M.map Prod.snd).map f).sum := by
  rw [Multiset.map_map, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => ?_)
  obtain ⟨u, z⟩ := q
  cases u
  · simp [csg, hf]
  · simp [csg]

theorem signInv_ridge [DecidableEq ι] (lam : ℝ) : SignInv (sqRidge ι lam) where
  train M z := by
    have g : gramS (M.map fun q => csg q.1 • q.2) = gramS (M.map Prod.snd) := by
      ext i j
      simp only [gramS, Matrix.of_apply, Multiset.card_map]
      rw [sum_flip (f := fun z : ℝ × (ι → ℝ) => z.2 i * z.2 j) (fun z => by simp)]
    have c : xyS (M.map fun q => csg q.1 • q.2) = xyS (M.map Prod.snd) := by
      funext i
      simp only [xyS, Multiset.card_map]
      rw [sum_flip (f := fun z : ℝ × (ι → ℝ) => z.1 * z.2 i) (fun z => by simp)]
    unfold sqRidge sqFit
    rw [g, c]
  test S z := sqLoss_neg _ z

lemma gdFit_flip (h lam : ℝ) (M : Multiset (Bool × (ℝ × (ι → ℝ)))) (t : ℕ) :
    gdFit h lam (M.map fun q => csg q.1 • q.2) t = gdFit h lam (M.map Prod.snd) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    simp only [gdFit, gdGrad, ih, Multiset.card_map]
    rw [sum_flip (f := fun z : ℝ × (ι → ℝ) => (∑ j, z.2 j * gdFit h lam (M.map Prod.snd) t j - z.1) * z.2 i) (fun z => by
      have : ∑ j, (-z).2 j * gdFit h lam (M.map Prod.snd) t j = -∑ j, z.2 j * gdFit h lam (M.map Prod.snd) t j := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
      rw [this, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]
      ring)]

theorem signInv_gd (h lam : ℝ) (t : ℕ) : SignInv (gdRule ι h lam t) where
  train M z := by unfold gdRule; rw [gdFit_flip]
  test S z := sqLoss_neg _ z

end Inv

variable {K b : ℕ}

theorem twoClass_pair (hK : 2 ≤ K) (hb : 1 ≤ b) {l : ℝ} {ℓ : ∀ m : ℕ, Rule (ℝ × (Option (Fin m) → ℝ))}
    {V : ∀ m : ℕ, ℝ → Multiset (ℝ × (Option (Fin m) → ℝ)) → Option (Fin m) → ℝ} (h : LinLimit K b l ℓ V)
    (hs : ∀ m, SignInv (ℓ m)) {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), (IsGaussian P₀ ∧ IsGaussian P₁) ∧
      (LabelPM η (twoClass P₀) ∧ LabelPM η (twoClass P₁)) ∧ LearnerPair K b (ℓ m) η (twoClass P₀) (twoClass P₁) := by
  obtain ⟨m, P₀, P₁, G, ⟨L0, L1⟩, H⟩ := linear_pair_label hK hb h hη
  have := H.prob₀
  have := H.prob₁
  exact ⟨m, P₀, P₁, G, ⟨L0.twoClass, L1.twoClass⟩, H.twoClass (hs m) (h.measz m) hb⟩

theorem ridge_twoClass_pair (hK : 2 ≤ K) (hb : 1 ≤ b) {lam : ℝ} (hl : 0 < lam) {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), (IsGaussian P₀ ∧ IsGaussian P₁) ∧
      (LabelPM η (twoClass P₀) ∧ LabelPM η (twoClass P₁)) ∧
      LearnerPair K b (sqRidge (Option (Fin m)) lam) η (twoClass P₀) (twoClass P₁) :=
  twoClass_pair hK hb (ridge_limit hl) (fun _ => signInv_ridge lam) hη

theorem gd_twoClass_pair (hK : 2 ≤ K) (hb : 1 ≤ b) {h lam : ℝ} (hh : 0 < h) (h2 : h * lam < 2) {t : ℕ} (ht : 1 ≤ t) {η : ℝ}
    (hη : 0 < η) : ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), (IsGaussian P₀ ∧ IsGaussian P₁) ∧
      (LabelPM η (twoClass P₀) ∧ LabelPM η (twoClass P₁)) ∧
      LearnerPair K b (gdRule (Option (Fin m)) h lam t) η (twoClass P₀) (twoClass P₁) :=
  twoClass_pair hK hb (gd_limit (gdGain_pos hh h2 ht)) (fun _ => signInv_gd h lam t) hη

end PriceOfTable
