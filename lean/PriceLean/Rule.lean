import PriceLean.CV
import PriceLean.Gauss
/-! # The extremal rule: definition -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

/-- A key: a set of identifiers. -/
abbrev Key (N : ℕ) := Finset (Fin N)

/-- The discrete part: an identifier and signs indexed by keys. -/
abbrev Disc (N : ℕ) := Fin N × (Key N → Bool)

/-- Normal coordinates: `inl false` is `ξ`, `inl true` is `ζ`, `inr κ` is the normal number with
key `κ`. -/
abbrev Coord (N : ℕ) := Bool ⊕ Key N

/-- A data point: `((y, η, amplitude₊, amplitude₋), (identifier, signs), normal numbers)`. -/
abbrev Pnt (N : ℕ) := (ℝ × ℝ × ℝ × ℝ) × Disc N × (Key N → ℝ)

section Rule
variable {N : ℕ}

/-- The sign `±1`. -/
def sg (t : Bool) : ℝ := if t then 1 else -1

def yOf (z : Pnt N) : ℝ := z.1.1
def etaOf (z : Pnt N) : ℝ := z.1.2.1
def apOf (z : Pnt N) : ℝ := z.1.2.2.1
def amOf (z : Pnt N) : ℝ := z.1.2.2.2
def idOf (z : Pnt N) : Fin N := z.2.1.1
def sOf (κ : Key N) (z : Pnt N) : ℝ := sg (z.2.1.2 κ)
def gOf (κ : Key N) (z : Pnt N) : ℝ := z.2.2 κ

/-- The number formed by `K` points: with the set of their identifiers as key, the product of
their signs times the sum of their normal numbers, divided by `√K`. -/
noncomputable def gK (K : ℕ) (E : Multiset (Pnt N)) : ℝ :=
  (E.map (sOf (E.map idOf).toFinset)).prod * ((√K)⁻¹ * (E.map (gOf (E.map idOf).toFinset)).sum)

/-- Symmetric kernel (the extremal order `K-1` of the overlap bound): the test point is combined
with every `K-1` training points into one number; the numbers are summed and normalised. -/
noncomputable def hPlus (K : ℕ) (S : Multiset (Pnt N)) (z : Pnt N) : ℝ :=
  (√((Multiset.card S).choose (K - 1)))⁻¹ * ((S.powersetCard (K - 1)).map fun G => gK K (z ::ₘ G)).sum

/-- Antisymmetric combination of two points: exchanging them changes the sign. -/
noncomputable def pairK (z a : Pnt N) : ℝ :=
  sOf {idOf z, idOf a} z * sOf {idOf z, idOf a} a
    * ((√2)⁻¹ * (gOf {idOf z, idOf a} z - gOf {idOf z, idOf a} a))

/-- Antisymmetric kernel, which produces a negative cross-fold covariance. -/
noncomputable def hMinus (S : Multiset (Pnt N)) (z : Pnt N) : ℝ :=
  (√(Multiset.card S))⁻¹ * (S.map (pairK z)).sum

/-- The learning rule: loss = `y` + amplitude₊ · symmetric kernel + amplitude₋ · antisymmetric
kernel + average of `η` over the training set. It contains only the public integers `K` and `N`
and no population parameter. -/
noncomputable def hashRule (K N : ℕ) : Rule (Pnt N) := fun S z =>
  yOf z + apOf z * hPlus K S z + amOf z * hMinus S z + (S.map etaOf).sum / Multiset.card S

end Rule

section Expand
variable {K b N : ℕ}

/-- Key of the point set `E`. -/
def key (δ : Pt K b → Disc N) (E : Finset (Pt K b)) : Key N := E.image fun a => (δ a).1

/-- Product of the signs of the point set `E` at its own key. -/
def sgn (δ : Pt K b → Disc N) (E : Finset (Pt K b)) : ℝ := ∏ a ∈ E, sg ((δ a).2 (key δ E))

/-- Discrete part of a sample. -/
def disc (x : Pt K b → Pnt N) : Pt K b → Disc N := fun a => (x a).2.1

lemma sg_mul_self (t : Bool) : sg t * sg t = 1 := by cases t <;> simp [sg]
lemma sg_not (t : Bool) : sg (!t) = -sg t := by cases t <;> simp [sg]

lemma sgn_mul_self (δ : Pt K b → Disc N) (E : Finset (Pt K b)) : sgn δ E * sgn δ E = 1 := by
  unfold sgn; rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun a _ => sg_mul_self _

lemma notMem_outFold (p : Pt K b) : p ∉ outFold K b p.1 := by simp [outFold]

lemma card_outFold (k : Fin K) : (outFold K b k).card = (K - 1) * b := by
  have : outFold K b k = (Finset.univ.erase k) ×ˢ (Finset.univ : Finset (Fin b)) := by
    ext p; simp [outFold]
  rw [this, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp

lemma card_trainSet (x : Pt K b → Pnt N) (k : Fin K) :
    Multiset.card (trainSet x k) = (K - 1) * b := by
  unfold trainSet; rw [Multiset.card_map]; exact card_outFold k

lemma gK_map (x : Pt K b → Pnt N) (E : Finset (Pt K b)) :
    gK K (E.val.map x) = sgn (disc x) E
      * ((√K)⁻¹ * ∑ a ∈ E, gOf (key (disc x) E) (x a)) := by
  have hk : ((E.val.map x).map idOf).toFinset = key (disc x) E := by
    rw [Multiset.map_map]; rfl
  unfold gK
  rw [hk, Multiset.map_map, Multiset.map_map]
  rfl

lemma hPlus_expand (x : Pt K b → Pnt N) (p : Pt K b) :
    hPlus K (trainSet x p.1) (x p) = (√(((K - 1) * b).choose (K - 1)))⁻¹ *
      ∑ G ∈ (outFold K b p.1).powersetCard (K - 1), sgn (disc x) (insert p G)
        * ((√K)⁻¹ * ∑ a ∈ insert p G, gOf (key (disc x) (insert p G)) (x a)) := by
  unfold hPlus
  rw [card_trainSet]
  congr 1
  unfold trainSet
  rw [Multiset.powersetCard_map, ← Finset.map_val_val_powersetCard, Multiset.map_map,
    Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun G hG => ?_)
  have hp : p ∉ G := fun h => notMem_outFold p ((Finset.mem_powersetCard.1 hG).1 h)
  rw [← gK_map, Finset.insert_val_of_notMem hp, Multiset.map_cons]
  rfl

lemma hMinus_expand (x : Pt K b → Pnt N) (p : Pt K b) :
    hMinus (trainSet x p.1) (x p) = (√(((K - 1) * b : ℕ) : ℝ))⁻¹ *
      ∑ a ∈ outFold K b p.1, sgn (disc x) {p, a}
        * ((√2)⁻¹ * (gOf (key (disc x) {p, a}) (x p) - gOf (key (disc x) {p, a}) (x a))) := by
  unfold hMinus
  rw [card_trainSet]
  congr 1
  unfold trainSet
  rw [Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a ha => ?_)
  have hp : p ≠ a := fun h => notMem_outFold p (h ▸ ha)
  have hk : key (disc x) {p, a} = {idOf (x p), idOf (x a)} := by
    unfold key; rw [Finset.image_insert, Finset.image_singleton]; rfl
  simp only [Function.comp, pairK, sgn, hk, Finset.prod_pair hp]
  rfl

lemma lossTable_expand (x : Pt K b → Pnt N) (p : Pt K b) :
    lossTable (hashRule K N) x p = yOf (x p)
      + apOf (x p) * hPlus K (trainSet x p.1) (x p) + amOf (x p) * hMinus (trainSet x p.1) (x p)
      + (∑ a ∈ outFold K b p.1, etaOf (x a)) / (((K - 1) * b : ℕ) : ℝ) := by
  unfold lossTable hashRule
  rw [card_trainSet]
  unfold trainSet
  rw [Multiset.map_map]
  rfl

end Expand
end PriceOfTable
