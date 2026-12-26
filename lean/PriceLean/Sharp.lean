import PriceLean.Upper
import PriceLean.Final
/-! # The price is exactly `√(1+μ_{K,b})` -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

section Lower
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P]

theorem Gam0_sum_le {r : Fin K → Rule Z} (h : ∀ k, SqInt (r k) P ((K - 1) * b)) :
    ∑ p : Pt K b, Gam (r p.1) P ((K - 1) * b) 0
      ≤ ∑ p : Pt K b, ∑ q : Pt K b, ∫ x, resid (r p.1) P x p * resid (r q.1) P x q ∂sampleLaw K b P := by
  classical
  set L := (K - 1) * b with hLdef
  let i1 : Pt K b ↪ Pt K b ⊕ Fin L := ⟨Sum.inl, Sum.inl_injective⟩
  let i2 : Fin L ↪ Pt K b ⊕ Fin L := ⟨Sum.inr, Sum.inr_injective⟩
  let j1 : Pt K b ↪ Pt K b ⊕ (Fin L ⊕ Fin L) := ⟨Sum.inl, Sum.inl_injective⟩
  let v1 : Finset (Pt K b ⊕ (Fin L ⊕ Fin L)) := Finset.univ.map ⟨fun i => .inr (.inl i), fun i j h => by simpa using h⟩
  let v2 : Finset (Pt K b ⊕ (Fin L ⊕ Fin L)) := Finset.univ.map ⟨fun i => .inr (.inr i), fun i j h => by simpa using h⟩
  let A : Pt K b × Bool → Finset (Pt K b ⊕ Fin L) := fun u =>
    if u.2 then (outFold K b u.1.1).map i1 else Finset.univ.map i2
  have h0 := comb_nonneg₂ (U := Pt K b × Bool) (r := fun u => r u.1.1) (fun u => h u.1.1)
    (fun u => sgB u.2) (fun u => .inl u.1) A
    (fun u => by
      rcases u with ⟨p, c⟩
      cases c
      · simp [A, i2]
      · simpa [A, i1] using notMem_outFold p)
    (fun u => by
      rcases u with ⟨p, c⟩
      cases c
      · simp [A]
      · simp only [A, ite_true]; rw [Finset.card_map, card_outFold])
  let W : Pt K b → Bool → Finset (Pt K b ⊕ (Fin L ⊕ Fin L)) → Finset (Pt K b ⊕ (Fin L ⊕ Fin L)) :=
    fun p c v => if c then (outFold K b p.1).map j1 else v
  have W1 : ∀ u : Pt K b × Bool, (A u).map (cp1 _ _) = W u.1 u.2 v1 := fun u => by
    rcases u with ⟨p, c⟩
    cases c
    · show (Finset.univ.map i2).map (cp1 _ _) = v1
      rw [Finset.map_map]; rfl
    · show ((outFold K b p.1).map i1).map (cp1 _ _) = (outFold K b p.1).map j1
      rw [Finset.map_map]; rfl
  have W2 : ∀ u : Pt K b × Bool, (A u).map (cp2 _ _) = W u.1 u.2 v2 := fun u => by
    rcases u with ⟨p, c⟩
    cases c
    · show (Finset.univ.map i2).map (cp2 _ _) = v2
      rw [Finset.map_map]; rfl
    · show ((outFold K b p.1).map i1).map (cp2 _ _) = (outFold K b p.1).map j1
      rw [Finset.map_map]; rfl
  let V : Pt K b → Bool → Pt K b → Bool → ℝ := fun p c q c' =>
    ∫ x, jk (r p.1) P (.inl p) (W p c v1) x * jk (r q.1) P (.inl q) (W q c' v2) x
      ∂(Measure.pi fun _ : Pt K b ⊕ (Fin L ⊕ Fin L) => P)
  have h1 : 0 ≤ ∑ u : Pt K b × Bool, ∑ u' : Pt K b × Bool, sgB u.2 * sgB u'.2 * V u.1 u.2 u'.1 u'.2 := by
    simp only [W1, W2] at h0; exact h0
  have nO : ∀ p : Pt K b, (.inl p : Pt K b ⊕ (Fin L ⊕ Fin L)) ∉ (outFold K b p.1).map j1 := fun p hh => by
    obtain ⟨a, ha, haa⟩ := Finset.mem_map.1 hh
    have : a = p := Sum.inl_injective haa
    subst this; exact notMem_outFold _ ha
  have n1 : ∀ p : Pt K b, (.inl p : Pt K b ⊕ (Fin L ⊕ Fin L)) ∉ v1 := fun p => by simp [v1]
  have n2 : ∀ p : Pt K b, (.inl p : Pt K b ⊕ (Fin L ⊕ Fin L)) ∉ v2 := fun p => by simp [v2]
  have cO : ∀ p : Pt K b, ((outFold K b p.1).map j1).card = L := fun p => by
    rw [Finset.card_map, card_outFold]
  have c1 : v1.card = L := by simp [v1]
  have c2 : v2.card = L := by simp [v2]
  have d1 : ∀ p : Pt K b, ((outFold K b p.1).map j1 ∩ v2).card = 0 := fun p => by
    rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 ha
    simp [v2, j1] at ha'
  have d2 : ∀ p : Pt K b, (v1 ∩ (outFold K b p.1).map j1).card = 0 := fun p => by
    rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
    intro a ha' ha
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 ha
    simp [v1, j1] at ha'
  have d3 : (v1 ∩ v2).card = 0 := by
    rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨c, -, hc⟩ := Finset.mem_map.1 ha'
    have hc' : (Sum.inr (Sum.inr c) : Pt K b ⊕ (Fin L ⊕ Fin L)) = Sum.inr (Sum.inl a) := hc
    simp at hc'
  have ne : ∀ {p q : Pt K b}, p ≠ q → (.inl p : Pt K b ⊕ (Fin L ⊕ Fin L)) ≠ .inl q := fun hpq hh =>
    hpq (Sum.inl_injective hh)
  have VTT : ∀ p q, V p true q true = ∫ x, resid (r p.1) P x p * resid (r q.1) P x q ∂sampleLaw K b P :=
    fun p q => (h p.1).transport₂ (h q.1) j1 (notMem_outFold p) (card_outFold _) (notMem_outFold q) (card_outFold _)
  have VTF : ∀ p q, V p true q false = if p = q then Gam (r p.1) P L 0 else 0 := fun p q => by
    by_cases hpq : p = q
    · subst hpq; rw [ite_eq_left rfl]; exact overlap_eq (h p.1) (nO p) (n2 p) (cO p) c2 (d1 p)
    · rw [ite_eq_right hpq]; exact (h p.1).zero₂ (h q.1) (nO p) (cO p) (n2 q) c2 (ne hpq) (n2 p)
  have VFT : ∀ p q, V p false q true = if p = q then Gam (r p.1) P L 0 else 0 := fun p q => by
    by_cases hpq : p = q
    · subst hpq; rw [ite_eq_left rfl]; exact overlap_eq (h p.1) (n1 p) (nO p) c1 (cO p) (d2 p)
    · rw [ite_eq_right hpq]
      have := (h q.1).zero₂ (h p.1) (nO q) (cO q) (n1 p) c1 (ne (Ne.symm hpq)) (n1 q)
      rw [← this]
      exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have VFF : ∀ p q, V p false q false = if p = q then Gam (r p.1) P L 0 else 0 := fun p q => by
    by_cases hpq : p = q
    · subst hpq; rw [ite_eq_left rfl]; exact overlap_eq (h p.1) (n1 p) (n2 p) c1 c2 d3
    · rw [ite_eq_right hpq]; exact (h p.1).zero₂ (h q.1) (n1 p) c1 (n2 q) c2 (ne hpq) (n2 p)
  have sp : ∀ f : Pt K b × Bool → ℝ, ∑ u, f u = ∑ p : Pt K b, (f (p, true) + f (p, false)) := fun f => by
    rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
  have h2 : ∑ u : Pt K b × Bool, ∑ u' : Pt K b × Bool, sgB u.2 * sgB u'.2 * V u.1 u.2 u'.1 u'.2
      = ∑ p : Pt K b, ∑ q : Pt K b, ((∫ x, resid (r p.1) P x p * resid (r q.1) P x q ∂sampleLaw K b P)
        - if p = q then Gam (r p.1) P L 0 else 0) := by
    simp only [sp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [VTT, VTF, VFT, VFF, sgB, ite_true, Bool.false_eq_true, ite_false]
    ring
  rw [h2] at h1
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
  linarith

theorem Gam0_le (hK : 1 ≤ K) (hb : 1 ≤ b) (h : SqInt ℓ P ((K - 1) * b)) :
    Gam ℓ P ((K - 1) * b) 0 ≤ Dn K b ℓ P + Cn K b ℓ P := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 := Gam0_sum_le (b := b) (r := fun _ => ℓ) (P := P) fun _ => h
  have h2 := sum_Mpq hK hb h
  unfold Mpq at h2
  rw [h2] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  exact le_of_mul_le_mul_left h1 (by positivity : (0 : ℝ) < (K : ℝ) * b)

/-- The two-sided bound for an arbitrary rule (deterministic, invariant under permutations of the
training sample), an arbitrary square integrable loss and an arbitrary population: `-(D - D⁰) ≤ C
≤ μ_{K,b}(D - D⁰)` with `0 ≤ D⁰ ≤ D`. -/
theorem fold_cov_bounds (hK : 2 ≤ K) (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) :
    0 ≤ D0 K b ℓ P ∧ D0 K b ℓ P ≤ Dn K b ℓ P ∧
      -(Dn K b ℓ P - D0 K b ℓ P) ≤ Cn K b ℓ P ∧
      Cn K b ℓ P ≤ mu K b * (Dn K b ℓ P - D0 K b ℓ P) := by
  have hK1 : 1 ≤ K := by omega
  have h := sqInt_of_table hK1 hb hℓ h2
  have h0 : 0 ≤ D0 K b ℓ P := by
    unfold D0
    exact div_nonneg (Finset.sum_nonneg fun p _ => integral_nonneg fun z => sq_nonneg _) (by positivity)
  have lo := Gam0_le hK1 hb h
  rw [← D0_eq hK1 hb h] at lo
  have up := (Cn_le_slope hK hb h).trans (slope_le_mu hK hb (Gam ℓ P ((K - 1) * b)) fun k hk => by
    rw [fwdDiff_zero_eq]; exact diff_nonneg h hk)
  rw [← D0_eq hK1 hb h, ← Dn_eq_Gam hK1 hb h] at up
  have hμ := mu_pos hK hb
  refine ⟨h0, ?_, by linarith, up⟩
  by_contra hlt
  have : Dn K b ℓ P - D0 K b ℓ P < 0 := by linarith [not_le.1 hlt]
  nlinarith

theorem Cn_le_mu (hK : 2 ≤ K) (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) :
    -Dn K b ℓ P ≤ Cn K b ℓ P ∧ Cn K b ℓ P ≤ mu K b * Dn K b ℓ P := by
  obtain ⟨a, b', c, d⟩ := fold_cov_bounds hK hb hℓ h2
  have hμ := mu_pos hK hb
  exact ⟨by linarith, d.trans (mul_le_mul_of_nonneg_left (by linarith) hμ.le)⟩

theorem mse_le (hK : 2 ≤ K) (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) :
    ∫ x : Pt K b → Z, (Rhat (lossTable ℓ x) - Rbar ℓ P x) ^ 2 ∂sampleLaw K b P
      ≤ (1 + mu K b) * Dn K b ℓ P / ((K : ℝ) * b) := by
  rw [mse_eq (by omega) hb hℓ h2]
  have := (Cn_le_mu hK hb hℓ h2).2
  gcongr
  linarith

theorem widening_suffices (hK : 2 ≤ K) (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) {α ε : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hs : 0 < Dn K b ℓ P + Cn K b ℓ P)
    (h : TVLe ((sampleLaw K b P).map fun x => Rhat (lossTable ℓ x) - Rbar ℓ P x)
      (gaussianReal 0 (Real.toNNReal ((Dn K b ℓ P + Cn K b ℓ P) / ((K : ℝ) * b)))) ε) :
    1 - α - ε ≤ (sampleLaw K b P).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P x|
      ≤ √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dn K b ℓ P) / 2)} := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hv : 0 < (Dn K b ℓ P + Cn K b ℓ P) / ((K : ℝ) * b) := by positivity
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hμ := mu_pos hK hb
  refine cover_of_err_near hℓ (measurable_Rbar_gen hb hℓ) (by simpa using hv) hα hα1 ?_ h
  rw [Real.coe_toNNReal _ hv.le]
  have e : √(1 + mu K b) * (plainWidth ((K : ℝ) * b) α (Dn K b ℓ P) / 2)
      = √((1 + mu K b) * (Dn K b ℓ P / ((K : ℝ) * b))) * zq (α / 2) := by
    rw [Real.sqrt_mul (by linarith)]; unfold plainWidth; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hz.le
  rw [← mul_div_assoc]
  have := (Cn_le_mu hK hb hℓ h2).2
  gcongr
  linarith

end Lower

end PriceOfTable
