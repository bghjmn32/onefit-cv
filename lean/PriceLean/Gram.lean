import PriceLean.Rule
/-! # The extremal rule: inner products of coefficient vectors -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

/-- A linear, normalised way of averaging over `δ`. -/
structure Avg (𝒟 : Type*) where
  E : (𝒟 → ℝ) → ℝ
  add : ∀ f g : 𝒟 → ℝ, E (fun δ => f δ + g δ) = E f + E g
  mul : ∀ (a : ℝ) (f : 𝒟 → ℝ), E (fun δ => a * f δ) = a * E f
  one : E (fun _ => 1) = 1

namespace Avg
variable {𝒟 : Type*} (𝔼 : Avg 𝒟)

lemma zero : 𝔼.E (fun _ => 0) = 0 := by simpa using 𝔼.mul 0 (fun _ => 0)
lemma const (a : ℝ) : 𝔼.E (fun _ => a) = a := by simpa [𝔼.one] using 𝔼.mul a (fun _ => 1)
lemma sum {τ : Type*} (s : Finset τ) (f : τ → 𝒟 → ℝ) :
    𝔼.E (fun δ => ∑ t ∈ s, f t δ) = ∑ t ∈ s, 𝔼.E (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using 𝔼.zero
  | insert a s ha ih => simp only [Finset.sum_insert ha, 𝔼.add, ih]

/-- Evaluation at a point. -/
def at' (δ : 𝒟) : Avg 𝒟 := ⟨fun f => f δ, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
end Avg

variable {K b N : ℕ}

/-- After averaging, different point sets cancel. -/
def Cancel (𝔼 : Avg (Pt K b → Disc N)) : Prop :=
  ∀ E₁ E₂ : Finset (Pt K b), E₁.card = E₂.card →
    𝔼.E (fun δ => sgn δ E₁ * sgn δ E₂ * if key δ E₁ = key δ E₂ then 1 else 0)
      = if E₁ = E₂ then 1 else 0

lemma ip_unitVec (a a' : Pt K b) (c c' : Coord N) :
    ip (unitVec a c) (unitVec a' c') = if a = a' ∧ c = c' then 1 else 0 := by
  rw [ip_unitVec_left]; rfl

/-- Coefficient vector of the number formed by the point set `E`. -/
noncomputable def hv (δ : Pt K b → Disc N) (E : Finset (Pt K b)) : Pt K b → Coord N → ℝ :=
  (sgn δ E * (√K)⁻¹) • ∑ a ∈ E, unitVec a (Sum.inr (key δ E))

/-- Coefficient vector of the antisymmetric combination of two points. -/
noncomputable def qv (δ : Pt K b → Disc N) (p a : Pt K b) : Pt K b → Coord N → ℝ :=
  (sgn δ {p, a} * (√2)⁻¹) •
    (unitVec p (Sum.inr (key δ {p, a})) + (-1 : ℝ) • unitVec a (Sum.inr (key δ {p, a})))

/-- Coefficient vector of the symmetric kernel. -/
noncomputable def hPlusV (δ : Pt K b → Disc N) (p : Pt K b) : Pt K b → Coord N → ℝ :=
  (√(((K - 1) * b).choose (K - 1)))⁻¹ •
    ∑ G ∈ (outFold K b p.1).powersetCard (K - 1), hv δ (insert p G)

/-- Coefficient vector of the antisymmetric kernel. -/
noncomputable def hMinusV (δ : Pt K b → Disc N) (p : Pt K b) : Pt K b → Coord N → ℝ :=
  (√(((K - 1) * b : ℕ) : ℝ))⁻¹ • ∑ a ∈ outFold K b p.1, qv δ p a

lemma ip_hv (δ : Pt K b → Disc N) (E₁ E₂ : Finset (Pt K b)) :
    ip (hv δ E₁) (hv δ E₂) = ((K : ℝ)⁻¹ * (E₁ ∩ E₂).card)
      * (sgn δ E₁ * sgn δ E₂ * if key δ E₁ = key δ E₂ then 1 else 0) := by
  have hs : (√(K : ℝ))⁻¹ * (√(K : ℝ))⁻¹ = (K : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hc : ∑ a ∈ E₁, ∑ a' ∈ E₂,
      (if a = a' ∧ (Sum.inr (key δ E₁) : Coord N) = Sum.inr (key δ E₂) then (1 : ℝ) else 0)
      = (E₁ ∩ E₂).card * if key δ E₁ = key δ E₂ then 1 else 0 := by
    by_cases h : key δ E₁ = key δ E₂
    · simp [h, Finset.sum_ite_eq, Finset.sum_ite_mem]
    · simp [h]
  unfold hv
  rw [ip_smul_left, ip_smul_right, ip_sum_left]
  simp only [ip_sum_right, ip_unitVec, hc]
  rw [← hs]; ring

lemma E_hv {𝔼 : Avg (Pt K b → Disc N)} (h : Cancel 𝔼) (hK : 0 < K) {E₁ E₂ : Finset (Pt K b)}
    (h1 : E₁.card = K) (h2 : E₂.card = K) :
    𝔼.E (fun δ => ip (hv δ E₁) (hv δ E₂)) = if E₁ = E₂ then 1 else 0 := by
  simp only [ip_hv, 𝔼.mul, h E₁ E₂ (h1.trans h2.symm)]
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  by_cases e : E₁ = E₂
  · subst e; simp [h1, hK']
  · simp [e]

lemma ip_qv (δ : Pt K b → Disc N) (p a q c : Pt K b) :
    ip (qv δ p a) (qv δ q c) = (2 : ℝ)⁻¹ * ((if p = q then 1 else 0) - (if p = c then 1 else 0)
        - (if a = q then 1 else 0) + (if a = c then 1 else 0))
      * (sgn δ {p, a} * sgn δ {q, c} * if key δ {p, a} = key δ {q, c} then 1 else 0) := by
  have hs : (√(2 : ℝ))⁻¹ * (√(2 : ℝ))⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  unfold qv
  simp only [ip_smul_left, ip_smul_right, ip_add_left, ip_add_right, ip_unitVec, Sum.inr.injEq]
  rw [← hs]
  by_cases h : key δ {p, a} = key δ {q, c}
  · simp only [h, and_true, ite_true]; ring
  · simp only [h, and_false, ite_false]; ring

lemma E_qv {𝔼 : Avg (Pt K b → Disc N)} (h : Cancel 𝔼) {p a q c : Pt K b} (hpa : p ≠ a) (hqc : q ≠ c) :
    𝔼.E (fun δ => ip (qv δ p a) (qv δ q c))
      = (if p = q ∧ a = c then 1 else 0) - (if p = c ∧ a = q then 1 else 0) := by
  have card2 : ({p, a} : Finset (Pt K b)).card = ({q, c} : Finset (Pt K b)).card := by
    rw [Finset.card_pair hpa, Finset.card_pair hqc]
  simp only [ip_qv, 𝔼.mul, h _ _ card2]
  by_cases h1 : p = q
  · subst h1
    by_cases h2 : a = c
    · subst h2; simp [hpa, hpa.symm]; norm_num
    · have hne : ({p, a} : Finset (Pt K b)) ≠ {p, c} := by
        intro e
        have : a ∈ ({p, c} : Finset (Pt K b)) := e ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with t | t
        · exact hpa t.symm
        · exact h2 t
      simp [hne, h2, hqc]
  · by_cases h2 : p = c
    · subst h2
      by_cases h3 : a = q
      · subst h3
        simp [h1, Finset.pair_comm p a, Ne.symm h1]; norm_num
      · have hne : ({p, a} : Finset (Pt K b)) ≠ {q, p} := by
          intro e
          have : a ∈ ({q, p} : Finset (Pt K b)) := e ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with t | t
          · exact h3 t
          · exact hpa t.symm
        simp [hne, h1, h3]
    · have hne : ({p, a} : Finset (Pt K b)) ≠ {q, c} := by
        intro e
        have : p ∈ ({q, c} : Finset (Pt K b)) := e ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with t | t
        · exact h1 t
        · exact h2 t
      simp [hne, h1, h2]

lemma mem_outFold {p : Pt K b} {k : Fin K} : p ∈ outFold K b k ↔ p.1 ≠ k := by simp [outFold]

lemma card_out_inter {k l : Fin K} (h : k ≠ l) :
    (outFold K b k ∩ outFold K b l).card = (K - 2) * b := by
  have : outFold K b k ∩ outFold K b l
      = ((Finset.univ.erase k).erase l) ×ˢ (Finset.univ : Finset (Fin b)) := by
    ext p; simp [outFold, and_comm]
  rw [this, Finset.card_product, Finset.card_erase_of_mem (by simp [h.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp; left; omega

lemma count_shared (hK : 2 ≤ K) (p q : Pt K b) :
    ∑ G ∈ (outFold K b p.1).powersetCard (K - 1), ∑ G' ∈ (outFold K b q.1).powersetCard (K - 1),
      (if insert p G = insert q G' then (1 : ℝ) else 0)
      = if p = q then (((K - 1) * b).choose (K - 1) : ℝ)
        else if p.1 = q.1 then 0 else (((K - 2) * b).choose (K - 2) : ℝ) := by
  by_cases hpq : p = q
  · subst hpq
    rw [ite_eq_left rfl]
    have inner : ∀ G ∈ (outFold K b p.1).powersetCard (K - 1),
        ∑ G' ∈ (outFold K b p.1).powersetCard (K - 1), (if insert p G = insert p G' then (1 : ℝ) else 0)
          = 1 := by
      intro G hG
      rw [Finset.sum_eq_single_of_mem G hG]
      · simp
      · intro G' hG' hne
        rw [ite_eq_right]
        intro e
        have h1 : p ∉ G := fun h => notMem_outFold p ((Finset.mem_powersetCard.1 hG).1 h)
        have h2 : p ∉ G' := fun h => notMem_outFold p ((Finset.mem_powersetCard.1 hG').1 h)
        apply hne
        rw [← Finset.erase_insert h2, ← e, Finset.erase_insert h1]
    rw [Finset.sum_congr rfl inner, Finset.sum_const, Finset.card_powersetCard, card_outFold]
    simp
  rw [ite_eq_right hpq]
  by_cases hf : p.1 = q.1
  · rw [ite_eq_left hf]
    refine Finset.sum_eq_zero fun G hG => Finset.sum_eq_zero fun G' _ => ite_eq_right fun e => ?_
    have : q ∈ insert p G := e ▸ Finset.mem_insert_self q G'
    rcases Finset.mem_insert.1 this with t | t
    · exact hpq t.symm
    · exact mem_outFold.1 ((Finset.mem_powersetCard.1 hG).1 t) hf.symm
  rw [ite_eq_right hf, ← Finset.sum_product', Finset.sum_boole]
  norm_cast
  rw [← card_out_inter (b := b) hf, ← Finset.card_powersetCard]
  have hq : q ∈ outFold K b p.1 := mem_outFold.2 (Ne.symm hf)
  have hp : p ∈ outFold K b q.1 := mem_outFold.2 hf
  symm
  refine Finset.card_nbij' (fun H => (insert q H, insert p H)) (fun x => x.1.erase q) ?_ ?_ ?_ ?_
  · intro H hH
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.1 hH
    have qH : q ∉ H := fun h => notMem_outFold q (Finset.mem_inter.1 (hs h)).2
    have pH : p ∉ H := fun h => notMem_outFold p (Finset.mem_inter.1 (hs h)).1
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_powersetCard, mem_ofPred_eq]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, Finset.insert_comm p q H⟩
    · exact Finset.insert_subset hq fun x hx => (Finset.mem_inter.1 (hs hx)).1
    · rw [Finset.card_insert_of_notMem qH, hc]; omega
    · exact Finset.insert_subset hp fun x hx => (Finset.mem_inter.1 (hs hx)).2
    · rw [Finset.card_insert_of_notMem pH, hc]; omega
  · rintro ⟨G, G'⟩ hx
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_powersetCard, mem_ofPred_eq] at hx
    obtain ⟨⟨⟨hG, cG⟩, ⟨hG', cG'⟩⟩, e⟩ := hx
    have qG : q ∈ G := by
      have : q ∈ insert p G := e ▸ Finset.mem_insert_self q G'
      rcases Finset.mem_insert.1 this with t | t
      · exact absurd t.symm hpq
      · exact t
    refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩)
    · obtain ⟨hxq, hxG⟩ := Finset.mem_erase.1 hx
      refine Finset.mem_inter.2 ⟨hG hxG, ?_⟩
      have : x ∈ insert q G' := e ▸ Finset.mem_insert_of_mem hxG
      rcases Finset.mem_insert.1 this with t | t
      · exact absurd t hxq
      · exact hG' t
    · show (G.erase q).card = K - 2
      rw [Finset.card_erase_of_mem qG, cG]; omega
  · intro H hH
    obtain ⟨hs, _⟩ := Finset.mem_powersetCard.1 hH
    have qH : q ∉ H := fun h => notMem_outFold q (Finset.mem_inter.1 (hs h)).2
    exact Finset.erase_insert qH
  · rintro ⟨G, G'⟩ hx
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_powersetCard, mem_ofPred_eq] at hx
    obtain ⟨⟨⟨hG, cG⟩, ⟨hG', cG'⟩⟩, e⟩ := hx
    have qG : q ∈ G := by
      have : q ∈ insert p G := e ▸ Finset.mem_insert_self q G'
      rcases Finset.mem_insert.1 this with t | t
      · exact absurd t.symm hpq
      · exact t
    have qG' : q ∉ G' := fun h => notMem_outFold q (hG' h)
    have e1 : insert q (G.erase q) = G := Finset.insert_erase qG
    refine Prod.ext e1 ?_
    show insert p (G.erase q) = G'
    rw [← Finset.erase_insert_of_ne hpq, e, Finset.erase_insert qG']

lemma card_insert_of_powersetCard (hK : 2 ≤ K) {p : Pt K b} {G : Finset (Pt K b)}
    (hG : G ∈ (outFold K b p.1).powersetCard (K - 1)) : (insert p G).card = K := by
  obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.1 hG
  rw [Finset.card_insert_of_notMem fun h => notMem_outFold p (hs h), hc]; omega

theorem E_hPlusV {𝔼 : Avg (Pt K b → Disc N)} (h : Cancel 𝔼) (hK : 2 ≤ K) (hb : 1 ≤ b) (p q : Pt K b) :
    𝔼.E (fun δ => ip (hPlusV δ p) (hPlusV δ q))
      = if p = q then 1 else if p.1 = q.1 then 0 else mu K b / (((K - 1) * b : ℕ) : ℝ) := by
  have cpos : (0 : ℝ) < ((K - 1) * b).choose (K - 1) := by
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right _ hb)
  have hs : (√(((K - 1) * b).choose (K - 1) : ℝ))⁻¹ * (√(((K - 1) * b).choose (K - 1) : ℝ))⁻¹
      = (((K - 1) * b).choose (K - 1) : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt cpos.le]
  have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (K - 1) * b := Nat.mul_pos (by omega) hb
    exact_mod_cast this.ne'
  have e : ∀ δ : Pt K b → Disc N, ip (hPlusV δ p) (hPlusV δ q)
      = (((K - 1) * b).choose (K - 1) : ℝ)⁻¹ *
        ∑ G ∈ (outFold K b p.1).powersetCard (K - 1), ∑ G' ∈ (outFold K b q.1).powersetCard (K - 1),
          ip (hv δ (insert p G)) (hv δ (insert q G')) := fun δ => by
    unfold hPlusV
    rw [ip_smul_left, ip_smul_right, ip_sum_left, ← mul_assoc, hs]
    simp only [ip_sum_right]
  simp only [e, 𝔼.mul, 𝔼.sum]
  rw [Finset.sum_congr rfl fun G hG => Finset.sum_congr rfl fun G' hG' =>
    E_hv h (by omega) (card_insert_of_powersetCard hK hG) (card_insert_of_powersetCard hK hG'),
    count_shared hK p q, mu_eq_count hK hb]
  split_ifs
  · exact inv_mul_cancel₀ cpos.ne'
  · simp
  · field_simp

theorem E_hMinusV {𝔼 : Avg (Pt K b → Disc N)} (h : Cancel 𝔼) (hK : 2 ≤ K) (hb : 1 ≤ b) (p q : Pt K b) :
    𝔼.E (fun δ => ip (hMinusV δ p) (hMinusV δ q))
      = if p = q then 1 else if p.1 = q.1 then 0 else -1 / (((K - 1) * b : ℕ) : ℝ) := by
  have hL : (0 : ℝ) < (((K - 1) * b : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < K - 1) hb
  have hs : (√(((K - 1) * b : ℕ) : ℝ))⁻¹ * (√(((K - 1) * b : ℕ) : ℝ))⁻¹
      = (((K - 1) * b : ℕ) : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hL.le]
  have e : ∀ δ : Pt K b → Disc N, ip (hMinusV δ p) (hMinusV δ q)
      = (((K - 1) * b : ℕ) : ℝ)⁻¹ *
        ∑ a ∈ outFold K b p.1, ∑ c ∈ outFold K b q.1, ip (qv δ p a) (qv δ q c) := fun δ => by
    unfold hMinusV
    rw [ip_smul_left, ip_smul_right, ip_sum_left, ← mul_assoc, hs]
    simp only [ip_sum_right]
  simp only [e, 𝔼.mul, 𝔼.sum]
  have ne : ∀ {r a : Pt K b}, a ∈ outFold K b r.1 → r ≠ a := fun ha t => notMem_outFold _ (t ▸ ha)
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => E_qv h (ne ha) (ne hc)]
  simp only [Finset.sum_sub_distrib]
  by_cases hpq : p = q
  · subst hpq
    have s1 : ∑ a ∈ outFold K b p.1, ∑ c ∈ outFold K b p.1, (if p = p ∧ a = c then (1 : ℝ) else 0)
        = (((K - 1) * b : ℕ) : ℝ) := by
      simp only [true_and]
      rw [Finset.sum_congr rfl fun a ha => by rw [Finset.sum_ite_eq, ite_eq_left ha], Finset.sum_const,
        card_outFold]; simp
    have s2 : ∑ a ∈ outFold K b p.1, ∑ c ∈ outFold K b p.1, (if p = c ∧ a = p then (1 : ℝ) else 0)
        = 0 := Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c hc => ite_eq_right fun t => ne hc t.1
    rw [s1, s2, ite_eq_left rfl, sub_zero, inv_mul_cancel₀ hL.ne']
  · have s1 : ∑ a ∈ outFold K b p.1, ∑ c ∈ outFold K b q.1, (if p = q ∧ a = c then (1 : ℝ) else 0)
        = 0 := Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ite_eq_right fun t => hpq t.1
    rw [s1, ite_eq_right hpq]
    by_cases hf : p.1 = q.1
    · have s2 : ∑ a ∈ outFold K b p.1, ∑ c ∈ outFold K b q.1, (if p = c ∧ a = q then (1 : ℝ) else 0)
          = 0 := Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c hc =>
            ite_eq_right fun t : p = c ∧ a = q => mem_outFold.1 hc (t.1 ▸ hf)
      rw [s2, ite_eq_left hf]; simp
    · have s2 : ∑ a ∈ outFold K b p.1, ∑ c ∈ outFold K b q.1, (if p = c ∧ a = q then (1 : ℝ) else 0)
          = 1 := by
        have hp : p ∈ outFold K b q.1 := mem_outFold.2 hf
        have hq : q ∈ outFold K b p.1 := mem_outFold.2 (Ne.symm hf)
        rw [Finset.sum_eq_single_of_mem q hq fun a _ ha => Finset.sum_eq_zero fun c _ =>
          ite_eq_right fun t => ha t.2, Finset.sum_eq_single_of_mem p hp fun c _ hc =>
          ite_eq_right fun t : p = c ∧ q = q => hc t.1.symm]
        simp
      rw [s2, ite_eq_right hf]; field_simp; simp

end PriceOfTable
