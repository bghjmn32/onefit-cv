import Mathlib
import SLT.EfronStein
import ProbabilityApproximation.Stein.IndicatorSolution

/-! # Replacing one coordinate: symmetry of the difference terms -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace Chatterjee
variable {n : ℕ} {E : Type*} [MeasurableSpace E]
abbrev I (n : ℕ) := Fin n
abbrev Pair (n : ℕ) (E : Type*) := (I n ⊕ I n) → E
variable (μ : I n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
def both (i : I n ⊕ I n) := μ (i.elim id id)
instance (i : I n ⊕ I n) : IsProbabilityMeasure (both μ i) := by unfold both; infer_instance
abbrev P := Measure.pi (both μ)
def mix (s : Finset (I n)) (z : Pair n E) (i : I n) : E :=
  if i ∈ s then z (.inr i) else z (.inl i)
def flipAt (s : Finset (I n)) : (I n ⊕ I n) → I n ⊕ I n
  | .inl i => if i ∈ s then .inr i else .inl i
  | .inr i => if i ∈ s then .inl i else .inr i
def perm (s : Finset (I n)) : Equiv.Perm (I n ⊕ I n) :=
  Function.Involutive.toPerm (flipAt s) (by
    rintro (i|i) <;> by_cases hi : i ∈ s <;> simp [flipAt, hi])
def swap (s : Finset (I n)) : Pair n E ≃ᵐ Pair n E :=
  (MeasurableEquiv.piCongrLeft (fun _ => E) (perm s)).symm

lemma swap_pres (s : Finset (I n)) : MeasurePreserving (swap s) (P μ) (P μ) := by
  have he : (fun i => both μ (perm s i)) = both μ := by
    funext j
    change both μ (flipAt s j) = _
    cases j with
    | inl i | inr i => by_cases hi : i ∈ s <;> simp [flipAt, hi, both]
  have h := (measurePreserving_piCongrLeft (α := fun _ => E) (both μ) (perm s)).symm
  rw [he] at h
  exact h

lemma swap_val (s : Finset (I n)) (z : Pair n E) (i : I n ⊕ I n) :
    swap s z i = z (flipAt s i) := by
  exact Equiv.piCongrLeft_symm_apply (fun _ => E) (perm s) z i

lemma mix_swap (s : Finset (I n)) (z : Pair n E) :
    mix ∅ (swap s z) = mix s z := by
  funext i
  by_cases hi : i ∈ s <;> simp [mix, swap_val, flipAt, hi]

lemma mix_insert {s : Finset (I n)} {i : I n} (hi : i ∉ s) (z : Pair n E) :
    mix s (swap {i} z) = mix (insert i s) z ∧
    mix (insert i s) (swap {i} z) = mix s z ∧
    mix {i} (swap s z) = mix (insert i s) z := by
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> by_cases hj : j = i
  all_goals first | subst j; simp [mix, swap_val, flipAt, hi] |
    by_cases h : j ∈ s <;> simp [mix, swap_val, flipAt, hj, h]

lemma pair_pres : MeasurePreserving (fun z : Pair n E => (mix ∅ z, mix univ z))
    (P μ) ((Measure.pi μ).prod (Measure.pi μ)) := by
  have he : (fun z : Pair n E => (mix ∅ z, mix univ z)) =
      MeasurableEquiv.sumPiEquivProdPi (fun _ : I n ⊕ I n => E) := by
    funext z
    change _ = (fun i => z (.inl i), fun i => z (.inr i))
    ext i <;> simp [mix]
  rw [he]
  exact measurePreserving_sumPiEquivProdPi (X := fun _ => E) (both μ)

lemma mix_pres (s : Finset (I n)) : MeasurePreserving (mix s) (P μ) (Measure.pi μ) := by
  have h : MeasurePreserving (mix ∅) (P μ) (Measure.pi μ) :=
    measurePreserving_fst.comp (pair_pres μ)
  have he : (mix ∅ : Pair n E → I n → E) ∘ swap s = mix s := funext (mix_swap s)
  exact he ▸ h.comp (swap_pres μ s)

def D (f : (I n → E) → ℝ) (s : Finset (I n)) (i : I n) (z : Pair n E) :=
  f (mix s z) - f (mix (insert i s) z)
lemma D_swap (f : (I n → E) → ℝ) {s : Finset (I n)} {i : I n} (hi : i ∉ s) (z : Pair n E) :
    D f s i (swap {i} z) = - D f s i z ∧ D f ∅ i (swap s z) = D f s i z := by
  obtain ⟨ha,hb,hc⟩ := mix_insert hi z
  simp [D, ha, hb, hc, mix_swap, neg_sub]

variable {μ} {f g : (I n → E) → ℝ}
lemma D_lp {p : ENNReal} (hf : MemLp f p (Measure.pi μ)) (s : Finset (I n)) (i : I n) :
    MemLp (D f s i) p (P μ) :=
  (hf.comp_measurePreserving (mix_pres μ s)).sub
    (hf.comp_measurePreserving (mix_pres μ (insert i s)))

lemma symm_step (hf : MemLp f 2 (Measure.pi μ)) (hg : MemLp g 2 (Measure.pi μ))
    {s : Finset (I n)} {i : I n} (hi : i ∉ s) :
    (∫ z, D g ∅ i z * D f s i z ∂P μ) =
    2 * ∫ z, g (mix ∅ z) * D f s i z ∂P μ := by
  have h := (swap_pres μ {i}).integral_comp' (fun z => g (mix ∅ z) * D f s i z)
  simp only [mix_swap, (fun z => (D_swap f hi z).1), mul_neg, integral_neg] at h
  simp only [show D g ∅ i = fun z => g (mix ∅ z) - g (mix {i} z) from rfl, sub_mul]
  erw [integral_sub ((hg.comp_measurePreserving (mix_pres μ ∅)).integrable_mul (D_lp hf s i))
    ((hg.comp_measurePreserving (mix_pres μ {i})).integrable_mul (D_lp hf s i))]
  simp only [Pi.mul_apply, Function.comp_apply]
  linarith
end Chatterjee
