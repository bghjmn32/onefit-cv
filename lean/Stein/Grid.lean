import Stein.Consequences

/-! # Total variation between table laws as a sum over the grid of error counts -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
lemma finite_tv {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvN00 P Q = (∑ e, |P.real {e} - Q.real {e}|) / 2 := by
  classical
  let f := fun e => P.real {e} - Q.real {e}
  have he (s : Finset Ω) : ∑ e ∈ s, f e = P.real s - Q.real s := by
    unfold f; rw [sum_sub_distrib,sum_measureReal_singleton,sum_measureReal_singleton]
  have hz : ∑ e, f e = 0 := by simp [he]
  apply le_antisymm
  · apply tvN00_le_of_forall
    intro A _
    let s := A.toFinset
    have hh : (s : Set Ω) = A := Set.coe_toFinset _
    rw [← hh, ← he, ← sum_add_sum_compl s (fun e => |P.real {e} - Q.real {e}|)]
    have hc : ∑ e ∈ sᶜ, f e = -(∑ e ∈ s, f e) := by
      linarith [sum_add_sum_compl s f]
    have h₀ := abs_sum_le_sum_abs f s
    have h₁ := abs_sum_le_sum_abs f sᶜ
    rw [hc, abs_neg] at h₁
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by
      rw [mul_two]; exact add_le_add h₀ h₁)
  · let s := univ.filter fun e => 0 ≤ f e
    have h₀ : ∑ e ∈ s, |f e| = ∑ e ∈ s, f e :=
      sum_congr rfl fun e h => abs_of_nonneg (mem_filter.mp h).2
    have h₁ : ∑ e ∈ sᶜ, |f e| = -(∑ e ∈ sᶜ, f e) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun e h => abs_of_neg (not_le.mp
        (fun hh => mem_compl.mp h (mem_filter.mpr ⟨mem_univ _,hh⟩)))
    have hh := abs_sub_le_tvN00 P Q (Finset.finite_toSet s).measurableSet
    rw [← he] at hh
    change (∑ e, |f e|) / 2 ≤ _
    rw [← sum_add_sum_compl s (fun e => |f e|),h₀,h₁]
    linarith [sum_add_sum_compl s f, le_abs_self (∑ e ∈ s, f e)]

abbrev Binary (K b : ℕ) := Fin K → Fin b → Bool
abbrev Grid (K b : ℕ) := Fin K → Fin (b+1)
def asNat (s : Grid K b) (t : Fin K) := (s t).val
def indexOf (e : Binary K b) : Grid K b :=
  fun i => ⟨Table.tableCount e i, Nat.lt_succ_of_le (by
    unfold Table.tableCount; exact (card_filter_le _ _).trans (by simp))⟩

lemma tv_encode (P Q : Measure (Binary K b)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvN00 (P.map encode) (Q.map encode) = tvN00 P Q := by
  have hd : Measurable (decode (K := K) (b := b)) := by
    refine measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr fun i => measurable_to_bool ?_
    simp only [decode]
    rw [show (fun E : Slot K b → ℝ => decide (E (t,i) = 1)) ⁻¹' {true} =
      {E | E (t,i) = 1} by ext; simp]
    exact measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have he : decode ∘ (encode (K := K) (b := b)) = id := by
    funext e i j; cases h : e i j <;> simp [encode, decode,h]
  have h := tvN00_map_le (P.map encode) (Q.map encode) hd
  rw [Measure.map_map hd encode_meas, Measure.map_map hd encode_meas, he,
      Measure.map_id, Measure.map_id] at h
  exact le_antisymm (tvN00_map_le _ _ encode_meas) h

lemma tv_fibers (P Q : Measure (Binary K b)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (p q : (Fin K → ℕ) → ℝ)
    (hp : ∀ e, P.real {e} = p (Table.tableCount e) / Table.compatCount K b (Table.tableCount e))
    (hq : ∀ e, Q.real {e} = q (Table.tableCount e) / Table.compatCount K b (Table.tableCount e)) :
    tvN00 P Q = (∑ s : Grid K b, |p (asNat s) - q (asNat s)|) / 2 := by
  rw [finite_tv, ← sum_fiberwise univ indexOf]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  have he (e : Binary K b) : indexOf e = s ↔ Table.tableCount e = asNat s := by
    simp [funext_iff, Fin.ext_iff, asNat,indexOf]
  have hm : 0 < (Table.compatCount K b (asNat s) : ℝ) := by
    rw [Table.compatCount_eq]
    exact_mod_cast prod_pos fun i _ => Nat.choose_pos (Nat.le_of_lt_succ (s i).isLt)
  have hc : (univ.filter fun e : Binary K b => indexOf e = s).card =
      Table.compatCount K b (asNat s) := by simp_rw [he]; rfl
  calc
    _ = ∑ _e ∈ univ.filter (fun e : Binary K b => indexOf e = s),
        |p (asNat s) - q (asNat s)| / Table.compatCount K b (asNat s) := by
      refine sum_congr rfl fun e h => ?_
      rw [hp,hq,(he e).mp (mem_filter.mp h).2, ← sub_div,abs_div,abs_of_pos hm]
    _ = _ := by rw [sum_const,hc,nsmul_eq_mul,mul_div_cancel₀ _ hm.ne']

theorem grid_tv {d' : ℕ} {Ξ' : Type} [MeasurableSpace Ξ']
    (r : MomentRule d Ξ) (r' : MomentRule d' Ξ') (ν : Measure Ξ) (ν' : Measure Ξ')
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    let P := (r.cv (K := K) (b := b) (stdRow d) ν).tableLaw
    let Q := (r'.cv (K := K) (b := b) (stdRow d') ν').tableLaw
    tvN00 P Q = (∑ s : Grid K b, |P.real (countIs (asNat s)) - Q.real (countIs (asNat s))|) / 2 := by
  dsimp only
  simp_rw [count_transport]
  rw [table_transport, table_transport, tv_encode]
  exact tv_fibers (Table.tableLaw K b d ν (liftRule r)) (Table.tableLaw K b d' ν' (liftRule r'))
    (fun s => (Lattice.fullLaw K b d ν).real {ω | Lattice.counts (liftRule r) ω = s})
    (fun s => (Lattice.fullLaw K b d' ν').real {ω | Lattice.counts (liftRule r') ω = s})
    (Table.table_prob ν (liftRule r)) (Table.table_prob ν' (liftRule r'))
end CVBasics.Statements.Section02
