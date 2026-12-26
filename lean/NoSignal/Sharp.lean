import NoSignal.Esp

/-! The upper bound of the selection theorem is attained. -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory Filter Topology
open PolyPrice (Mo mp_int mp_update)
open scoped NNReal ENNReal

section one
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {fold : ι → κ}

/-- training set of fold `l` -/
def trS (fold : ι → κ) (l : κ) : Finset ι := univ.filter fun j => fold j ≠ l

lemma mem_trS {l : κ} {j : ι} : j ∈ trS fold l ↔ fold j ≠ l := by simp [trS]

lemma trivial_rule : SelRule fold ν (fun _ _ => (1:ℝ)) :=
  ⟨fun _ => measurable_const, fun _ => by simp, fun _ => by simp, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl⟩

lemma card_trS (hν : SymLaw ν) {k b : ℕ} (hK : Fintype.card κ = k + 2)
    (hcard : ∀ l, #{i | fold i = l} = b) [Nontrivial κ] (l : κ) : #(trS fold l) = (k + 1) * b := by
  obtain ⟨l', hl'⟩ := exists_ne l
  exact (card_training hν (trivial_rule (ν := ν) (fold := fold)) hK hcard hl'.symm).1

lemma card_trS_inter (hν : SymLaw ν) {k b : ℕ} (hK : Fintype.card κ = k + 2)
    (hcard : ∀ l, #{i | fold i = l} = b) {l l' : κ} (hl : l ≠ l') :
    #(trS fold l ∩ trS fold l') = k * b := by
  rw [← (card_training hν (trivial_rule (ν := ν) (fold := fold)) hK hcard hl).2]
  congr 1
  ext j
  rw [mem_inter, mem_trS, mem_trS]
  constructor
  · rintro ⟨h1, h2⟩
    refine mem_sdiff.2 ⟨mem_univ _, fun h => ?_⟩
    rcases mem_union.1 h with h | h
    · exact h1 (mem_filter.1 h).2
    · exact h2 (mem_filter.1 h).2
  · intro h
    have h0 := (mem_sdiff.1 h).2
    exact ⟨fun h1 => h0 (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1⟩)),
      fun h1 => h0 (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1⟩))⟩

/-- the rule with the elementary symmetric polynomial of degree `k + 1 = K - 1` -/
noncomputable def espRule (fold : ι → κ) (k : ℕ) (l : κ) (w : ι → ℝ) : ℝ := esp (k + 1) (trS fold l) w

lemma espRule_sq (hν : SymLaw ν) (hM : Mo ν fun x => x) {k b : ℕ} (hK : Fintype.card κ = k + 2)
    (hcard : ∀ l, #{i | fold i = l} = b) [Nontrivial κ] (l : κ) :
    ∫ w, espRule fold k l w ^ 2 ∂colLaw ι ν = (((k + 1) * b).choose (k + 1) : ℝ) := by
  unfold espRule
  rw [two_esp hν hM, card_trS hν hK hcard]

lemma espRule_raw (hν : SymLaw ν) (hM : Mo ν fun x => x) {k b : ℕ} (hb : 1 ≤ b)
    (hK : Fintype.card κ = k + 2) (hcard : ∀ l, #{i | fold i = l} = b) [Nontrivial κ] :
    RawRule fold ν (espRule fold k) := by
  refine ⟨fun l => ?_, fun l => ((mo_esp hM (k + 1) (trS fold l)).pow 2).int, fun l => ?_,
    fun l w w' h => esp_congr fun j hj => h j (mem_trS.1 hj),
    fun l w x y hx hy => esp_swap (mem_trS.2 hx) (mem_trS.2 hy) w⟩
  · unfold espRule esp; fun_prop
  · rw [espRule_sq hν hM hK hcard]
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right _ hb)

/-- uniform integrability of the squares, from the fourth moments -/
lemma espRule_tail (hν : SymLaw ν) (hM : Mo ν fun x => x) {k b : ℕ} (hb : 1 ≤ b)
    (hK : Fintype.card κ = k + 2) (hcard : ∀ l, #{i | fold i = l} = b) [Nontrivial κ] {r : ℝ}
    (hr : 3 ≤ r) (hr4 : ∫ x, x ^ 4 ∂ν ≤ r ^ 2) (l : κ) {B : ℝ} (hB : 0 < B) :
    ∫ w, (if B < espRule fold k l w ^ 2 / (((k + 1) * b).choose (k + 1) : ℝ) then
      espRule fold k l w ^ 2 / (((k + 1) * b).choose (k + 1) : ℝ) else 0) ∂colLaw ι ν ≤
        (r ^ (k + 1)) ^ 2 / B := by
  have hC : (0:ℝ) < (((k + 1) * b).choose (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right _ hb)
  set C : ℝ := (((k + 1) * b).choose (k + 1) : ℝ) with hCdef
  have h4 := four_esp hν hM hr hr4 (trS fold l) (k + 1)
  rw [card_trS hν hK hcard, ← hCdef] at h4
  have hi := ((mo_esp hM (k + 1) (trS fold l)).pow 4).int
  calc _ ≤ ∫ w, 1 / (C ^ 2 * B) * esp (k + 1) (trS fold l) w ^ 4 ∂colLaw ι ν := by
        refine integral_mono_of_nonneg (ae_of_all _ fun w => ?_) (hi.const_mul _)
          (ae_of_all _ fun w => ?_)
        · show 0 ≤ (if B < espRule fold k l w ^ 2 / C then espRule fold k l w ^ 2 / C else 0)
          split_ifs
          · positivity
          · exact le_rfl
        · show (if B < espRule fold k l w ^ 2 / C then espRule fold k l w ^ 2 / C else 0) ≤
            1 / (C ^ 2 * B) * esp (k + 1) (trS fold l) w ^ 4
          unfold espRule
          set e := esp (k + 1) (trS fold l) w
          split_ifs with h
          · have h1 : 1 / (C ^ 2 * B) * e ^ 4 = (e ^ 2 / C) * (e ^ 2 / C) / B := by
              field_simp
            rw [h1, le_div_iff₀ hB]
            exact mul_le_mul_of_nonneg_left h.le (by positivity)
          · positivity
    _ ≤ 1 / (C ^ 2 * B) * (r ^ (k + 1) * C) ^ 2 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by field_simp

/-- lower bound for the averaged correlation of the rule -/
lemma espRule_q (hν : SymLaw ν) (hM : Mo ν fun x => x) {k b : ℕ} (hb : 1 ≤ b)
    (hK : Fintype.card κ = k + 2) (hcard : ∀ l, #{i | fold i = l} = b) [Nontrivial κ] :
    muB k b ≤ (∑ i, ∑ j, if fold i = fold j then 0 else
      (∫ w, w i * w j * (espRule fold k (fold i) w * espRule fold k (fold j) w) ∂colLaw ι ν) /
        (√(((k + 1) * b).choose (k + 1) : ℝ) * √(((k + 1) * b).choose (k + 1) : ℝ))) /
          Fintype.card ι := by
  have hC : (0:ℝ) < (((k + 1) * b).choose (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right _ hb)
  rw [Real.mul_self_sqrt hC.le]
  set C : ℝ := (((k + 1) * b).choose (k + 1) : ℝ) with hCdef
  have hne : Nonempty ι := by
    obtain ⟨l⟩ : Nonempty κ := inferInstance
    have : 0 < #{i | fold i = l} := by rw [hcard]; omega
    obtain ⟨j, _⟩ := card_pos.1 this
    exact ⟨j⟩
  have hn0 : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hn0]
  calc muB k b * Fintype.card ι = ∑ i : ι, muB k b := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        have hc := card_trS hν hK hcard (fold := fold) (fold i)
        calc muB k b = #(trS fold (fold i)) * (((k * b).choose k : ℝ) / C) := by
              rw [hc]; unfold muB; rw [← hCdef]; ring
          _ = ∑ j, if fold i = fold j then 0 else ((k * b).choose k : ℝ) / C := by
              rw [← nsmul_eq_mul, ← sum_const, trS, sum_filter]
              refine sum_congr rfl fun j _ => ?_
              by_cases hf : fold i = fold j
              · rw [ite_eq_left hf, ite_eq_right fun h => h hf.symm]
              · rw [ite_eq_right hf, ite_eq_left fun h => hf h.symm]
          _ ≤ _ := by
              refine sum_le_sum fun j _ => ?_
              split_ifs with hf
              · exact le_rfl
              · refine div_le_div_of_nonneg_right ?_ hC.le
                have h1 := cov_esp_ge hν hM k (S := trS fold (fold i)) (S' := trS fold (fold j))
                  (i := i) (j := j) (fun h => mem_trS.1 h rfl) (fun h => mem_trS.1 h rfl)
                  (mem_trS.2 hf) (mem_trS.2 (Ne.symm hf))
                rw [card_trS_inter hν hK hcard hf] at h1
                refine h1.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun w => ?_)))
                show w i * esp (k + 1) (trS fold (fold i)) w * (w j * esp (k + 1) (trS fold (fold j)) w) =
                  w i * w j * (esp (k + 1) (trS fold (fold i)) w * esp (k + 1) (trS fold (fold j)) w)
                ring

end one

lemma mo_of_moments {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ r : ℕ, MemLp (fun x : ℝ => x) r ν) : Mo ν fun x => x := by
  intro p
  refine (h ⌈p⌉₊).mono_exponent ?_
  have h1 : p ≤ (⌈p⌉₊ : ℝ≥0) := Nat.le_ceil p
  calc (p : ℝ≥0∞) ≤ ((⌈p⌉₊ : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 h1
    _ = _ := by simp

/-- **The upper bound is attained, every definition unfolded.**

Same setting as `selection_spelled`; the law `ν` has all moments (finite moments of all orders).  The weight of a
feature for fold `l` is the elementary symmetric polynomial of degree `K - 1` of its label-signed
training entries.  Then the true standard deviation of the error rate over the conventional standard
error tends to `√(1 + (2/π) μ_K)`, the bound of `selection_spelled`. -/
theorem selection_sharp (K : ℕ) (hK : 2 ≤ K) (b p n : ℕ → ℕ)
    (hb1 : ∀ t, 1 ≤ b t) (hb : Tendsto b atTop atTop) (hp : Tendsto p atTop atTop)
    (fold : ∀ t, Fin (n t) → Fin K) (hfold : ∀ t l, #{i | fold t i = l} = b t)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsymm : ν.map (fun x => -x) = ν)
    (hvar : ∫ x, x ^ 2 ∂ν = 1) (hmom : ∀ r : ℕ, MemLp (fun x : ℝ => x) r ν)
    (T : ∀ t, Fin K → (Fin (n t) → ℝ) → ℝ)
    (hT : ∀ t l w, T t l w = ∑ B ∈ powersetCard (K - 1) {j | fold t j ≠ l}, ∏ j ∈ B, w j)
    (Ω : ℕ → Type*) [∀ t, MeasurableSpace (Ω t)] (P : ∀ t, Measure (Ω t))
    [∀ t, IsProbabilityMeasure (P t)] (y : ∀ t, Fin (n t) → Ω t → ℝ)
    (hym : ∀ t i, Measurable (y t i)) (hyi : ∀ t, iIndepFun (y t) (P t))
    (hyp : ∀ t i, P t {ω | y t i ω = 1} = 1 / 2) (hyn : ∀ t i, P t {ω | y t i ω = -1} = 1 / 2)
    (f : ∀ t, (Fin (p t) → Fin (n t) → ℝ) → Ω t → Fin (n t) → ℝ)
    (hf : ∀ t X ω i, f t X ω i = ∑ a, X a i * T t (fold t i) (fun j => y t j ω * X a j))
    (R : ∀ t, (Fin (p t) → Fin (n t) → ℝ) × Ω t → ℝ)
    (hR : ∀ t x, R t x = (∑ i, if 0 < y t i x.2 * f t x.1 x.2 i then (0:ℝ)
      else if y t i x.2 * f t x.1 x.2 i < 0 then 1 else 1 / 2) / n t)
    (μ : ∀ t, Measure ((Fin (p t) → Fin (n t) → ℝ) × Ω t))
    (hμ : ∀ t, μ t = (Measure.pi fun _ => Measure.pi fun _ => ν).prod (P t))
    (V : ℕ → ℝ) (hV : ∀ t, V t = ∫ x, (R t x - 1 / 2) ^ 2 ∂μ t) :
    Tendsto (fun t => √(V t) / √(1 / 4 / n t)) atTop
      (𝓝 √(1 + 2 / Real.pi * ((K - 1 : ℝ) * ((K - 2 : ℝ) / (K - 1)) ^ (K - 2)))) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
  have hM := mo_of_moments hmom
  have hν : SymLaw ν := ⟨hsymm, hvar, (hM.pow 4).int⟩
  have hKc : Fintype.card (Fin (k + 2)) = k + 2 := Fintype.card_fin _
  have : Nontrivial (Fin (k + 2)) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hTe : ∀ t, T t = espRule (fold t) k := by
    intro t; funext l w; rw [hT]; rfl
  have hraw : ∀ t, RawRule (fold t) ν (T t) := fun t => by
    rw [hTe]; exact espRule_raw hν hM (hb1 t) hKc (hfold t)
  have hsq : ∀ t l, ∫ w, T t l w ^ 2 ∂(Measure.pi fun _ => ν) =
      (((k + 1) * b t).choose (k + 1) : ℝ) := fun t l => by
    rw [hTe]; exact espRule_sq hν hM hKc (hfold t) l
  set r : ℝ := max 3 (∫ x, x ^ 4 ∂ν) with hr
  have hr3 : 3 ≤ r := le_max_left _ _
  have hr4 : ∫ x, x ^ 4 ∂ν ≤ r ^ 2 := (le_max_right 3 _).trans (by nlinarith)
  obtain ⟨-, h2, h3, h4, -⟩ := selection_spelled (k + 2) hK b p n hb hp fold hfold ν hsymm hvar hν.fourth T
    (fun t => (hraw t).meas) (fun t => (hraw t).train) (fun t => (hraw t).symm) (fun t => (hraw t).sq)
    (fun t _ => (((k + 1) * b t).choose (k + 1) : ℝ)) (fun t l => (hsq t l).symm)
    (fun t l => by have := (hraw t).pos l; rwa [hsq t l] at this)
    (fun ε hε => ⟨(r ^ (k + 1)) ^ 2 / ε, fun t l => by
      have h0 : 0 < (r ^ (k + 1)) ^ 2 := by positivity
      have h1 := espRule_tail hν hM (hb1 t) hKc (hfold t) hr3 hr4 l (B := (r ^ (k + 1)) ^ 2 / ε)
        (by positivity)
      rw [hTe]
      refine h1.trans (le_of_eq ?_)
      field_simp⟩)
    Ω P y hym hyi hyp hyn f hf R hR μ hμ V hV _ (fun t => rfl)
  have hk1 : ((k + 2 : ℕ) : ℝ) - 1 = k + 1 := by push_cast; ring
  have hk2 : ((k + 2 : ℕ) : ℝ) - 2 = k := by push_cast; ring
  have hk3 : k + 2 - 2 = k := by omega
  have hk4 : k + 2 - 1 = k + 1 := by omega
  rw [hk1, hk2, hk3] at h4 ⊢
  rw [hk1, hk3] at h3
  rw [hk4] at h3 h4
  set q : ℕ → ℝ := fun t => (∑ i, ∑ j, if fold t i = fold t j then 0 else
      (∫ w, w i * w j * (T t (fold t i) w * T t (fold t j) w) ∂(Measure.pi fun _ => ν)) /
        (√(((k + 1) * b t).choose (k + 1) : ℝ) * √(((k + 1) * b t).choose (k + 1) : ℝ))) / n t with hq
  have hlow : ∀ t, muB k (b t) ≤ q t := by
    intro t
    have := espRule_q hν hM (hb1 t) hKc (hfold t)
    rw [Fintype.card_fin] at this
    simp only [hq]
    rw [hTe]; exact this
  have hqlim : Tendsto q atTop (𝓝 ((k + 1 : ℝ) * ((k:ℝ) / (k + 1)) ^ k)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' ((tendsto_muB k).comp hb) h4
      (Eventually.of_forall hlow) h3
  have hfin : Tendsto (fun t => 4 * n t * V t) atTop
      (𝓝 (1 + 2 / Real.pi * ((k + 1 : ℝ) * ((k:ℝ) / (k + 1)) ^ k))) := by
    have h5 := h2.add ((hqlim.const_mul (2 / Real.pi)).const_add 1)
    rw [zero_add] at h5
    refine h5.congr fun t => ?_
    ring
  refine ((Real.continuous_sqrt.tendsto _).comp hfin).congr fun t => ?_
  exact (sqrt_ratio _ _ (Nat.cast_nonneg _)).symm

end NoSignal
