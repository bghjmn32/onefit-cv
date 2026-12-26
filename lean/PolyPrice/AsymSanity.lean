import PolyPrice.AsymOrder
/-! # Checks on the definition of batches fixed by index -/
open Finset

namespace PolyPrice
open CVNet
universe u
variable {K b : ℕ} {γ γ' : ℝ} {wt wt' : Fin K → ℕ → Pt K b → ℝ}

lemma turn_range {turn : Fin K → ℕ → Fin K} (h1 : ∀ k t, turn k t ≠ k)
    (h3 : ∀ k t t', t < t' → t' < K - 1 → turn k t' < turn k t) (k : Fin K) :
    StrictAnti (fun t : Fin (K - 1) => turn k t) ∧ Set.range (fun t : Fin (K - 1) => turn k t) = {j | j ≠ k} := by
  have hs : StrictAnti (fun t : Fin (K - 1) => turn k t) := fun t t' h => h3 k t t' h t'.2
  refine ⟨hs, ?_⟩
  have h4 : (univ.image fun t : Fin (K - 1) => turn k t) = univ.erase k := by
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_erase.2 ⟨h1 k t, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injective _ hs.injective, Finset.card_erase_of_mem (Finset.mem_univ k)]
      simp
  ext j
  have h5 : j ∈ (univ.image fun t : Fin (K - 1) => turn k t) ↔ j ∈ univ.erase k := by rw [h4]
  simpa using h5

lemma turn_period {turn : Fin K → ℕ → Fin K} (h2 : ∀ k t, turn k (t + (K - 1)) = turn k t) (k : Fin K) (i t : ℕ) :
    turn k (i * (K - 1) + t) = turn k t := by
  induction i with
  | zero => rw [Nat.zero_mul, Nat.zero_add]
  | succ i ih =>
    have e : (i + 1) * (K - 1) + t = (i * (K - 1) + t) + (K - 1) := by ring
    rw [e, h2, ih]

theorem ByIndex.own (h : ByIndex γ wt) (k : Fin K) (t : ℕ) (a : Fin b) : wt k t (k, a) = 0 := by
  obtain ⟨ω, turn, -, h1, -, -, h4⟩ := h
  rw [h4]; exact ite_eq_right (h1 k t).symm

lemma byIndex_ne_zero {ω : Fin K → ℝ} {turn : Fin K → ℕ → Fin K} (h0 : ∀ j, 1 ≤ ω j ∧ ω j ≤ 1 + γ)
    (h4 : ∀ k t (s : Pt K b), wt k t s = if s.1 = turn k t then ω s.1 else 0) (k : Fin K) (t : ℕ) (s : Pt K b) :
    wt k t s ≠ 0 ↔ s.1 = turn k t := by
  rw [h4]
  by_cases h : s.1 = turn k t
  · rw [ite_eq_left h]
    have := (h0 s.1).1
    exact ⟨fun _ => h, fun _ => by linarith⟩
  · rw [ite_eq_right h]
    exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

theorem ByIndex.once (h : ByIndex γ wt) (hb : 1 ≤ b) {k j : Fin K} (hj : j ≠ k) (i : ℕ) :
    ∃! t : Fin (K - 1), ∀ a : Fin b, wt k (i * (K - 1) + t) (j, a) ≠ 0 := by
  obtain ⟨ω, turn, h0, h1, h2, h3, h4⟩ := h
  obtain ⟨hs, hr⟩ := turn_range h1 h3 k
  obtain ⟨t, ht⟩ : j ∈ Set.range (fun t : Fin (K - 1) => turn k t) := by rw [hr]; exact hj
  have key : ∀ t : Fin (K - 1), (∀ a : Fin b, wt k (i * (K - 1) + t) (j, a) ≠ 0) ↔ j = turn k t := fun t => by
    simp only [byIndex_ne_zero h0 h4, turn_period h2]
    exact ⟨fun h => h ⟨0, hb⟩, fun h _ => h⟩
  refine ⟨t, (key t).2 ht.symm, fun t' ht' => hs.injective ?_⟩
  show turn k t' = turn k t
  rw [← (key t').1 ht']; exact ht.symm

theorem ByIndex.same_batch (h : ByIndex γ wt) (h' : ByIndex γ' wt') (k : Fin K) (t : ℕ) (s : Pt K b) :
    wt k t s ≠ 0 ↔ wt' k t s ≠ 0 := by
  obtain ⟨ω, turn, h0, h1, h2, h3, h4⟩ := h
  obtain ⟨ω', turn', h0', h1', h2', h3', h4'⟩ := h'
  rw [byIndex_ne_zero h0 h4, byIndex_ne_zero h0' h4']
  obtain ⟨hs, hr⟩ := turn_range h1 h3 k
  obtain ⟨hs', hr'⟩ := turn_range h1' h3' k
  have e := (hs.range_inj_of_wellFoundedGT hs').1 (hr.trans hr'.symm)
  have hK : 0 < K - 1 := by
    by_contra h5
    have hK1 : K ≤ 1 := by omega
    have : turn k 0 = k := by
      apply Fin.ext
      have a1 := (turn k 0).2
      have a2 := k.2
      omega
    exact h1 k 0 this
  have e2 : turn k t = turn' k t := by
    have a := turn_period h2 k (t / (K - 1)) (t % (K - 1))
    have a' := turn_period h2' k (t / (K - 1)) (t % (K - 1))
    have b1 : t / (K - 1) * (K - 1) + t % (K - 1) = t := Nat.div_add_mod' t (K - 1)
    rw [b1] at a a'
    rw [a, a']
    exact congrFun e ⟨t % (K - 1), Nat.mod_lt _ hK⟩
  rw [e2]

theorem ByIndex.same_weight (h : ByIndex γ wt) {k k' : Fin K} {t t' : ℕ} {s s' : Pt K b} (hs : wt k t s ≠ 0)
    (hs' : wt k' t' s' ≠ 0) (hf : s.1 = s'.1) : wt k t s = wt k' t' s' ∧ 1 ≤ wt k t s ∧ wt k t s ≤ 1 + γ := by
  obtain ⟨ω, turn, h0, -, -, -, h4⟩ := h
  have a := (byIndex_ne_zero h0 h4 k t s).1 hs
  have a' := (byIndex_ne_zero h0 h4 k' t' s').1 hs'
  have e : wt k t s = ω s.1 := (h4 k t s).trans (ite_eq_left a)
  have e' : wt k' t' s' = ω s'.1 := (h4 k' t' s').trans (ite_eq_left a')
  rw [e, e', hf]
  exact ⟨rfl, h0 s'.1⟩

theorem ByIndex.skips (hK : 3 ≤ K) (h : ByIndex γ wt) (hb : 1 ≤ b) (k : Fin K) (t : ℕ) : ∃ s : Pt K b, s.1 ≠ k ∧ wt k t s = 0 := by
  obtain ⟨ω, turn, h0, h1, h2, h3, h4⟩ := h
  obtain ⟨j, hj⟩ : ∃ j : Fin K, j ∉ ({k, turn k t} : Finset (Fin K)) := by
    by_contra hc
    push Not at hc
    have h5 : (univ : Finset (Fin K)) ⊆ {k, turn k t} := fun j _ => hc j
    have h6 := Finset.card_le_card h5
    rw [Finset.card_univ, Fintype.card_fin] at h6
    have h7 := Finset.card_le_two (a := k) (b := turn k t)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  refine ⟨(j, ⟨0, hb⟩), hj.1, ?_⟩
  rw [h4]; exact ite_eq_right hj.2

theorem SteadyByIndex.not_sym {κ : Const} (hK : 3 ≤ κ.K) {I : Inst.{u} κ} (h : SteadyByIndex γ I) : ¬ NetPrice.Sym I := by
  intro hs
  obtain ⟨s, -, h0⟩ := h.1.2.skips hK (Nat.le_of_succ_le I.two_le_b) ⟨0, by omega⟩ 0
  rw [hs.2] at h0
  exact one_ne_zero h0

end PolyPrice
