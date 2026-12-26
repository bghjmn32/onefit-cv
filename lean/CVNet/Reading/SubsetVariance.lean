import CVNet.Design.Averages
/-! # A variance inequality for uniform subsets -/

open Finset

namespace CVNet
namespace Reading
variable {α : Type*} [DecidableEq α]

theorem sum_mem_powersetCard (G : Finset α) (r : ℕ) (F : α → Finset α → ℝ) :
    ∑ B ∈ G.powersetCard (r + 1), ∑ x ∈ B, F x B = ∑ x ∈ G, ∑ C ∈ (G.erase x).powersetCard r, F x (insert x C) := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨p.2, p.1.erase p.2⟩) (fun p => ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨B, x⟩ hp
    simp only [mem_sigma, mem_powersetCard] at hp ⊢
    obtain ⟨⟨hB, hc⟩, hx⟩ := hp
    exact ⟨hB hx, erase_subset_erase x hB, by rw [card_erase_of_mem hx, hc]; rfl⟩
  · rintro ⟨x, C⟩ hp
    simp only [mem_sigma, mem_powersetCard] at hp ⊢
    obtain ⟨hx, hC, hc⟩ := hp
    have hxC : x ∉ C := fun h => (mem_erase.1 (hC h)).1 rfl
    exact ⟨⟨insert_subset hx (hC.trans (erase_subset _ _)), by rw [card_insert_of_notMem hxC, hc]⟩, mem_insert_self _ _⟩
  · rintro ⟨B, x⟩ hp
    simp only [mem_sigma, mem_powersetCard] at hp
    simp only [insert_erase hp.2]
  · rintro ⟨x, C⟩ hp
    simp only [mem_sigma, mem_powersetCard] at hp
    have hxC : x ∉ C := fun h => (mem_erase.1 (hp.2.1 h)).1 rfl
    simp only [erase_insert hxC]
  · rintro ⟨B, x⟩ hp
    simp only [mem_sigma, mem_powersetCard] at hp
    simp only [insert_erase hp.2]

theorem sum_notMem_powersetCard (G : Finset α) (r : ℕ) (F : α → Finset α → ℝ) :
    ∑ C ∈ G.powersetCard r, ∑ s ∈ G \ C, F s C = ∑ s ∈ G, ∑ C ∈ (G.erase s).powersetCard r, F s C := by
  refine sum_comm' fun C s => ?_
  simp only [mem_powersetCard, mem_sdiff]
  constructor
  · rintro ⟨⟨hC, hc⟩, hs, hsC⟩
    exact ⟨⟨fun y hy => mem_erase.2 ⟨fun h => hsC (h ▸ hy), hC hy⟩, hc⟩, hs⟩
  · rintro ⟨⟨hC, hc⟩, hs⟩
    exact ⟨⟨hC.trans (erase_subset _ _), hc⟩, hs, fun h => (mem_erase.1 (hC h)).1 rfl⟩

/-- Average. -/
local notation "av" => dsg_avg

theorem av_eq {β : Type*} (S : Finset β) (f : β → ℝ) : av S f = (∑ a ∈ S, f a) / S.card := rfl

variable {G : Finset α} {r : ℕ}

omit [DecidableEq α] in
theorem card_succ_choose (hr : r + 1 ≤ G.card) :
    ((r : ℝ) + 1) * ((G.powersetCard (r + 1)).card : ℝ) = G.card * ((G.card - 1).choose r : ℝ) := by
  obtain ⟨N, hN⟩ : ∃ N, G.card = N + 1 := ⟨G.card - 1, by omega⟩
  rw [card_powersetCard, hN, Nat.add_sub_cancel]
  have h := Nat.add_one_mul_choose_eq N r
  have h' : ((N + 1 : ℕ) : ℝ) * (N.choose r : ℝ) = ((N + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h' ⊢
  linarith

theorem av_first (hr : r + 1 ≤ G.card) (f : Finset α → ℝ) :
    av (G.powersetCard (r + 1)) f = av G fun x => av ((G.erase x).powersetCard r) fun C => f (insert x C) := by
  have h1 := sum_mem_powersetCard G r (fun _ B => f B)
  have h2 : ∑ B ∈ G.powersetCard (r + 1), ∑ _x ∈ B, f B = ((r : ℝ) + 1) * ∑ B ∈ G.powersetCard (r + 1), f B := by
    rw [mul_sum]
    refine sum_congr rfl fun B hB => ?_
    rw [sum_const, (mem_powersetCard.1 hB).2, nsmul_eq_mul]
    push_cast; ring
  have hG : (0 : ℝ) < G.card := by exact_mod_cast (by omega : 0 < G.card)
  have hch : (0 : ℝ) < ((G.card - 1).choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hS : (0 : ℝ) < ((G.powersetCard (r + 1)).card : ℝ) := by
    rw [card_powersetCard]; exact_mod_cast Nat.choose_pos hr
  have hc := card_succ_choose hr
  have h3 : av G (fun x => av ((G.erase x).powersetCard r) fun C => f (insert x C))
      = (∑ x ∈ G, ∑ C ∈ (G.erase x).powersetCard r, f (insert x C)) / (G.card * ((G.card - 1).choose r : ℝ)) := by
    rw [av_eq, ← div_div, div_right_comm]
    congr 1
    rw [sum_div]
    refine sum_congr rfl fun x hx => ?_
    rw [av_eq, card_powersetCard, card_erase_of_mem hx]
  rw [h3, ← h1, h2, av_eq, ← hc]
  have hr0 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  field_simp

theorem av_mem (hr : r + 1 ≤ G.card) (F : α → Finset α → ℝ) :
    av (G.powersetCard (r + 1)) (fun C => ∑ s ∈ C, F s C)
      = ((r : ℝ) + 1) * av G fun s => av ((G.erase s).powersetCard r) fun C => F s (insert s C) := by
  have h1 := sum_mem_powersetCard G r F
  have hG : (0 : ℝ) < G.card := by exact_mod_cast (by omega : 0 < G.card)
  have hch : (0 : ℝ) < ((G.card - 1).choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hS : (0 : ℝ) < ((G.powersetCard (r + 1)).card : ℝ) := by
    rw [card_powersetCard]; exact_mod_cast Nat.choose_pos hr
  have hc := card_succ_choose hr
  have h3 : av G (fun x => av ((G.erase x).powersetCard r) fun C => F x (insert x C))
      = (∑ x ∈ G, ∑ C ∈ (G.erase x).powersetCard r, F x (insert x C)) / (G.card * ((G.card - 1).choose r : ℝ)) := by
    rw [av_eq, ← div_div, div_right_comm]
    congr 1
    rw [sum_div]
    refine sum_congr rfl fun x hx => ?_
    rw [av_eq, card_powersetCard, card_erase_of_mem hx]
  rw [h3, av_eq, h1, ← hc]
  have hr0 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  field_simp

omit [DecidableEq α] in
theorem card_choose_mul (hr : r + 1 ≤ G.card) :
    ((G.powersetCard r).card : ℝ) * ((G.card : ℝ) - r) = G.card * ((G.card - 1).choose r : ℝ) := by
  obtain ⟨N, hN⟩ : ∃ N, G.card = N + 1 := ⟨G.card - 1, by omega⟩
  rw [card_powersetCard, hN, Nat.add_sub_cancel]
  have h1 := Nat.add_one_mul_choose_eq N r
  have h2 := Nat.choose_succ_right_eq (N + 1) r
  have h3 : (N + 1).choose r * (N + 1 - r) = (N + 1) * N.choose r := by rw [← h2, ← h1]
  have h4 : ((N + 1 - r : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) - r := Nat.cast_sub (by omega)
  have h5 : (((N + 1).choose r : ℕ) : ℝ) * ((N + 1 - r : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) * (N.choose r : ℝ) := by
    exact_mod_cast h3
  rw [h4] at h5
  exact h5

theorem av_swap (hr : r + 1 ≤ G.card) (F : α → Finset α → ℝ) :
    av (G.powersetCard r) (fun C => av (G \ C) fun s => F s C)
      = av G fun s => av ((G.erase s).powersetCard r) fun C => F s C := by
  have h1 := sum_notMem_powersetCard G r F
  have hG : (0 : ℝ) < G.card := by exact_mod_cast (by omega : 0 < G.card)
  have hch : (0 : ℝ) < ((G.card - 1).choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hS : (0 : ℝ) < ((G.powersetCard r).card : ℝ) := by
    rw [card_powersetCard]; exact_mod_cast Nat.choose_pos (by omega)
  have hm : (0 : ℝ) < (G.card : ℝ) - r := by
    have : (r : ℝ) + 1 ≤ G.card := by exact_mod_cast hr
    linarith
  have hc := card_choose_mul hr
  have h3 : av G (fun x => av ((G.erase x).powersetCard r) fun C => F x C)
      = (∑ x ∈ G, ∑ C ∈ (G.erase x).powersetCard r, F x C) / (G.card * ((G.card - 1).choose r : ℝ)) := by
    rw [av_eq, ← div_div, div_right_comm]
    congr 1
    rw [sum_div]
    refine sum_congr rfl fun x hx => ?_
    rw [av_eq, card_powersetCard, card_erase_of_mem hx]
  have h4 : av (G.powersetCard r) (fun C => av (G \ C) fun s => F s C)
      = (∑ C ∈ G.powersetCard r, ∑ s ∈ G \ C, F s C) / (((G.powersetCard r).card : ℝ) * ((G.card : ℝ) - r)) := by
    rw [av_eq, ← div_div, div_right_comm]
    congr 1
    rw [sum_div]
    refine sum_congr rfl fun C hC => ?_
    obtain ⟨hCG, hCc⟩ := mem_powersetCard.1 hC
    rw [av_eq, card_sdiff_of_subset hCG, hCc, Nat.cast_sub (by omega)]
  rw [h3, h4, h1, hc]

theorem av_last (hr : r + 1 ≤ G.card) (f : Finset α → ℝ) :
    av (G.powersetCard (r + 1)) f = av (G.powersetCard r) fun C => av (G \ C) fun s => f (insert s C) := by
  rw [av_first hr f, av_swap hr fun s C => f (insert s C)]

theorem av_sq_expand {β : Type*} (S : Finset β) (u v : β → ℝ) :
    av S (fun a => (u a - v a) ^ 2) = av S (fun a => u a ^ 2) - 2 * av S (fun a => u a * v a) + av S fun a => v a ^ 2 := by
  have e : ∀ a, (u a - v a) ^ 2 = (u a ^ 2 - 2 * (u a * v a)) + v a ^ 2 := fun a => by ring
  simp only [e]
  rw [dsg_avg_add, dsg_avg_sub, dsg_avg_const_mul]

theorem first_var_core (hr : r + 1 + 1 ≤ G.card) (f : Finset α → ℝ) (φ : α → ℝ) (ψ : Finset α → ℝ) (μ : ℝ)
    (hφ : ∀ s, av ((G.erase s).powersetCard (r + 1)) (fun C => f (insert s C)) = φ s)
    (hψ : ∀ C, av (G \ C) (fun s => f (insert s C)) = ψ C) (hμφ : μ = av G φ)
    (hψφ : ∀ s ∈ G, av ((G.erase s).powersetCard r) (fun C => ψ (insert s C)) = φ s) :
    av G (fun x => φ x ^ 2) - μ ^ 2
      ≤ av (G.powersetCard (r + 1 + 1)) (fun B => f B ^ 2) - av (G.powersetCard (r + 1)) (fun C => ψ C ^ 2) := by
  have hGne : G.Nonempty := card_pos.1 (by omega)
  -- `Var φ`
  have hV : av G (fun x => (φ x - μ) ^ 2) = av G (fun x => φ x ^ 2) - μ ^ 2 := by
    rw [av_sq_expand G φ fun _ => μ, dsg_avg_mul_const, dsg_avg_const hGne]
    rw [← hμφ]; ring
  have hV0 : 0 ≤ av G (fun x => (φ x - μ) ^ 2) := dsg_avg_nonneg fun x _ => sq_nonneg _
  have hm0 : av G (fun x => φ x - μ) = 0 := by
    rw [dsg_avg_sub G φ fun _ => μ, dsg_avg_const hGne]
    rw [← hμφ, sub_self]
  have hV' : av G (fun x => (φ x - μ) * φ x) = av G (fun x => (φ x - μ) ^ 2) := by
    have e : ∀ x, (φ x - μ) * φ x = (φ x - μ) ^ 2 + (φ x - μ) * μ := fun x => by ring
    simp only [e]
    rw [dsg_avg_add, dsg_avg_mul_const, hm0]; ring
  have hsum0 : ∑ x ∈ G, (φ x - μ) = 0 := by
    have hG : (G.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hGne).ne'
    rw [av_eq, div_eq_zero_iff] at hm0
    exact hm0.resolve_right hG
  have t1 : av (G.powersetCard (r + 1)) (fun C => av (G \ C) fun s => (φ s - μ) * f (insert s C))
      = av G (fun x => (φ x - μ) ^ 2) := by
    rw [av_swap hr fun s C => (φ s - μ) * f (insert s C), ← hV']
    refine dsg_avg_congr fun s _ => ?_
    rw [dsg_avg_const_mul, hφ]
  have t0 : av (G.powersetCard (r + 1)) (fun C => av (G \ C) fun s => (φ s - μ) ^ 2)
      = av G (fun x => (φ x - μ) ^ 2) := by
    rw [av_swap hr fun s _ => (φ s - μ) ^ 2]
    refine dsg_avg_congr fun s hs => dsg_avg_const ?_ _
    rw [← card_pos, card_powersetCard, card_erase_of_mem hs]
    exact Nat.choose_pos (by omega)
  have t2 : av (G.powersetCard (r + 1)) (fun C => av (G \ C) fun s => (φ s - μ) * ψ C) ≤ 0 := by
    have h1 : ∀ C ∈ G.powersetCard (r + 1), av (G \ C) (fun s => (φ s - μ) * ψ C)
        = (-((G.card : ℝ) - ((r + 1 : ℕ) : ℝ))⁻¹) * ∑ s ∈ C, (φ s - μ) * ψ C := by
      intro C hC
      obtain ⟨hCG, hCc⟩ := mem_powersetCard.1 hC
      have h2 : ∑ s ∈ G \ C, (φ s - μ) = -∑ s ∈ C, (φ s - μ) := by
        have := sum_sdiff (f := fun s => φ s - μ) hCG
        rw [hsum0] at this
        linarith
      rw [av_eq, ← sum_mul, h2, card_sdiff_of_subset hCG, hCc, Nat.cast_sub (by omega), ← sum_mul]
      ring
    rw [dsg_avg_congr h1, dsg_avg_const_mul]
    have h3 := av_mem (G := G) (r := r) (by omega) (fun s C => (φ s - μ) * ψ C)
    have h4 : av G (fun s => av ((G.erase s).powersetCard r) fun C => (φ s - μ) * ψ (insert s C))
        = av G (fun x => (φ x - μ) ^ 2) := by
      rw [← hV']
      refine dsg_avg_congr fun s hs => ?_
      rw [dsg_avg_const_mul, hψφ s hs]
    rw [h3, h4]
    have hm : (0 : ℝ) < (G.card : ℝ) - ((r + 1 : ℕ) : ℝ) := by
      have : ((r + 1 : ℕ) : ℝ) + 1 ≤ G.card := by exact_mod_cast hr
      linarith
    have : 0 ≤ ((G.card : ℝ) - ((r + 1 : ℕ) : ℝ))⁻¹ * (((r : ℝ) + 1) * av G (fun x => (φ x - μ) ^ 2)) := by
      positivity
    linarith
  have hψ2 : ∀ C ∈ G.powersetCard (r + 1), av (G \ C) (fun s => (f (insert s C) - ψ C) ^ 2)
      = av (G \ C) (fun s => f (insert s C) ^ 2) - ψ C ^ 2 := by
    intro C hC
    obtain ⟨hCG, hCc⟩ := mem_powersetCard.1 hC
    have hne : (G \ C).Nonempty := card_pos.1 (by rw [card_sdiff_of_subset hCG, hCc]; omega)
    rw [av_sq_expand (G \ C) (fun s => f (insert s C)) fun _ => ψ C, dsg_avg_mul_const, dsg_avg_const hne, hψ]
    ring
  have hE : av (G.powersetCard (r + 1)) (fun C => av (G \ C) fun s => (f (insert s C) - ψ C) ^ 2)
      = av (G.powersetCard (r + 1 + 1)) (fun B => f B ^ 2) - av (G.powersetCard (r + 1)) (fun C => ψ C ^ 2) := by
    rw [dsg_avg_congr hψ2, dsg_avg_sub, av_last hr fun B => f B ^ 2]
  have hpos : 0 ≤ av (G.powersetCard (r + 1)) (fun C => av (G \ C) fun s =>
      ((φ s - μ) - (f (insert s C) - ψ C)) ^ 2) := dsg_avg_nonneg fun C _ => dsg_avg_nonneg fun s _ => sq_nonneg _
  have hexp : av (G.powersetCard (r + 1)) (fun C => av (G \ C) fun s => ((φ s - μ) - (f (insert s C) - ψ C)) ^ 2)
      = av (G.powersetCard (r + 1)) (fun C => av (G \ C) fun s => (φ s - μ) ^ 2)
        - 2 * (av (G.powersetCard (r + 1)) (fun C => av (G \ C) fun s => (φ s - μ) * f (insert s C))
          - av (G.powersetCard (r + 1)) (fun C => av (G \ C) fun s => (φ s - μ) * ψ C))
        + av (G.powersetCard (r + 1)) (fun C => av (G \ C) fun s => (f (insert s C) - ψ C) ^ 2) := by
    rw [← dsg_avg_sub, ← dsg_avg_const_mul, ← dsg_avg_sub, ← dsg_avg_add]
    refine dsg_avg_congr fun C _ => ?_
    rw [← dsg_avg_sub, ← dsg_avg_const_mul, ← dsg_avg_sub, ← dsg_avg_add]
    refine dsg_avg_congr fun s _ => ?_
    ring
  rw [hexp, t0, t1, hE] at hpos
  linarith

theorem first_var (hr : r + 1 ≤ G.card) (hr1 : 1 ≤ r) (f : Finset α → ℝ) :
    av G (fun x => (av ((G.erase x).powersetCard r) fun C => f (insert x C)) ^ 2)
        - (av (G.powersetCard (r + 1)) f) ^ 2
      ≤ av (G.powersetCard (r + 1)) (fun B => f B ^ 2)
        - av (G.powersetCard r) fun C => (av (G \ C) fun s => f (insert s C)) ^ 2 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  refine first_var_core hr f (fun x => av ((G.erase x).powersetCard (r' + 1)) fun C => f (insert x C))
    (fun C => av (G \ C) fun s => f (insert s C)) _ (fun _ => rfl) (fun _ => rfl) (av_first hr f) fun s hs => ?_
  have hc : (G.erase s).card = G.card - 1 := card_erase_of_mem hs
  have h1 := av_last (G := G.erase s) (r := r') (by rw [hc]; omega) (fun B => f (insert s B))
  refine Eq.trans ?_ h1.symm
  refine dsg_avg_congr fun C hC => ?_
  have e : G \ insert s C = G.erase s \ C := by
    ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
  rw [e]
  refine dsg_avg_congr fun y _ => ?_
  rw [insert_comm]

theorem subset_var_aux (r : ℕ) : ∀ (G : Finset α), r + 1 ≤ G.card → ∀ f : Finset α → ℝ,
    av (G.powersetCard (r + 1)) (fun B => f B ^ 2) - (av (G.powersetCard (r + 1)) f) ^ 2
      ≤ ((r : ℝ) + 1) * (av (G.powersetCard (r + 1)) (fun B => f B ^ 2)
        - av (G.powersetCard r) fun C => (av (G \ C) fun s => f (insert s C)) ^ 2) := by
  induction r with
  | zero =>
    intro G hr f
    have h1 : av (G.powersetCard (0 + 1)) f = av (G \ ∅) fun s => f (insert s ∅) := by
      rw [av_last hr f]
      simp [dsg_avg, powersetCard_zero]
    have h2 : av (G.powersetCard 0) (fun C => (av (G \ C) fun s => f (insert s C)) ^ 2)
        = (av (G \ ∅) fun s => f (insert s ∅)) ^ 2 := by
      simp [dsg_avg, powersetCard_zero]
    rw [h1, h2]
    push_cast
    linarith
  | succ r ih =>
    intro G hr f
    have hIH : ∀ x ∈ G,
        av ((G.erase x).powersetCard (r + 1)) (fun B => f (insert x B) ^ 2)
            - (av ((G.erase x).powersetCard (r + 1)) fun B => f (insert x B)) ^ 2
          ≤ ((r : ℝ) + 1) * (av ((G.erase x).powersetCard (r + 1)) (fun B => f (insert x B) ^ 2)
            - av ((G.erase x).powersetCard r) fun C => (av (G \ insert x C) fun s => f (insert s (insert x C))) ^ 2) := by
      intro x hx
      have h1 := ih (G.erase x) (by rw [card_erase_of_mem hx]; omega) (fun B => f (insert x B))
      refine h1.trans (le_of_eq ?_)
      congr 2
      refine dsg_avg_congr fun C _ => ?_
      have e : G \ insert x C = G.erase x \ C := by
        ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      rw [e]
      congr 1
      refine dsg_avg_congr fun y _ => ?_
      rw [insert_comm]
    have h1 := dsg_avg_mono hIH
    rw [dsg_avg_sub, dsg_avg_const_mul, dsg_avg_sub] at h1
    have e1 := av_first hr fun B => f B ^ 2
    have e2 := av_first (G := G) (r := r) (by omega) fun C => (av (G \ C) fun s => f (insert s C)) ^ 2
    have h2 : av (G.powersetCard (r + 1 + 1)) (fun B => f B ^ 2)
          - av G (fun x => (av ((G.erase x).powersetCard (r + 1)) fun B => f (insert x B)) ^ 2)
        ≤ ((r : ℝ) + 1) * (av (G.powersetCard (r + 1 + 1)) (fun B => f B ^ 2)
          - av (G.powersetCard (r + 1)) fun C => (av (G \ C) fun s => f (insert s C)) ^ 2) := by
      rw [e1, e2]; exact h1
    have h3 := first_var hr (by omega) f
    push_cast
    linarith

theorem subset_var (G : Finset α) {r : ℕ} (hr : r + 1 ≤ G.card) (f g : Finset α → ℝ) :
    av (G.powersetCard (r + 1)) (fun B => (f B - av (G.powersetCard (r + 1)) f) ^ 2)
      ≤ ((r : ℝ) + 1) * av (G.powersetCard r) fun C => av (G \ C) fun s => (f (insert s C) - g C) ^ 2 := by
  have hne : (G.powersetCard (r + 1)).Nonempty := powersetCard_nonempty.2 hr
  have h1 : av (G.powersetCard (r + 1)) (fun B => (f B - av (G.powersetCard (r + 1)) f) ^ 2)
      = av (G.powersetCard (r + 1)) (fun B => f B ^ 2) - (av (G.powersetCard (r + 1)) f) ^ 2 := by
    rw [av_sq_expand _ f fun _ => av (G.powersetCard (r + 1)) f, dsg_avg_mul_const, dsg_avg_const hne]; ring
  rw [h1]
  refine (subset_var_aux r G hr f).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [av_last hr fun B => f B ^ 2, ← dsg_avg_sub]
  refine dsg_avg_mono fun C hC => ?_
  obtain ⟨hCG, hCc⟩ := mem_powersetCard.1 hC
  have hne' : (G \ C).Nonempty := card_pos.1 (by rw [card_sdiff_of_subset hCG, hCc]; omega)
  rw [av_sq_expand (G \ C) (fun s => f (insert s C)) fun _ => g C, dsg_avg_mul_const, dsg_avg_const hne']
  nlinarith [sq_nonneg (av (G \ C) (fun s => f (insert s C)) - g C)]

end Reading
end CVNet
