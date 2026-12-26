import Reciprocity.Envelope
import PriceLean.Mu
/-! # The level envelope of `K`-fold cross-validation with a balanced second split

The points are `(x j, Γ j)`, `j = 0, …, L`, with `x j = (c.choose j) / (L.choose j)` and `Γ j = L ((m+1).choose j - m.choose j) / (L.choose j)`.
`A` is their least concave majorant on `[0,1]`, and `Abar u` is the largest value of `A` on `[u,1]`. -/

open Finset

namespace Reciprocity

namespace Level

/-- One increment of `i ↦ i.choose j` at `m` is at most the mean increment over any later stretch. -/
lemma choose_chord (j : ℕ) {m a : ℕ} (hma : m ≤ a) (k : ℕ) :
    (k : ℝ) * (((m + 1).choose j : ℝ) - m.choose j) ≤ ((a + k).choose j : ℝ) - a.choose j := by
  have step : ∀ i, m ≤ i → ((m + 1).choose j : ℝ) - m.choose j ≤ ((i + 1).choose j : ℝ) - i.choose j := fun i hi => by
    rcases j with _ | j
    · simp
    · rw [Nat.choose_succ_succ, Nat.choose_succ_succ]
      push_cast
      have : (m.choose j : ℝ) ≤ i.choose j := by exact_mod_cast Nat.choose_le_choose j hi
      linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have := step (a + k) (by omega)
    rw [← add_assoc]; push_cast; linarith

section Points
variable {K b L m c : ℕ} {x Γ : ℕ → ℝ}

/-- `Γ j ≤ K (1 - x j)`: the points lie below the line through `(1, 0)` with slope `-K`. -/
lemma point_le_line (hK : 2 ≤ K) (hKb : K ∣ b) (hb : 2 ≤ b / K) (hL : L = (K - 1) * b) (hm : m = (K - 2) * b)
    (hc : c = m + b / K) (hx : ∀ j, x j = (c.choose j : ℝ) / L.choose j)
    (hΓ : ∀ j, Γ j = L * (((m + 1).choose j : ℝ) / L.choose j - (m.choose j : ℝ) / L.choose j)) {j : ℕ} (hj : j ≤ L) :
    Γ j ≤ K * (1 - x j) := by
  obtain ⟨a, rfl⟩ := hKb
  have hK0 : 0 < K := by omega
  rw [Nat.mul_div_cancel_left a hK0] at hb hc
  have e1 : (K - 2) * (K * a) + K * a = (K - 1) * (K * a) := by
    have : K - 1 = (K - 2) + 1 := by omega
    rw [this, add_mul, one_mul]
  have e2 : a ≤ K * a := Nat.le_mul_of_pos_left a hK0
  have hcL : c + (K * a - a) = L := by omega
  have p : (0 : ℝ) < L.choose j := by exact_mod_cast Nat.choose_pos hj
  have q := choose_chord j (show m ≤ c by omega) (K * a - a)
  rw [hcL, Nat.cast_sub e2] at q
  have hLr : (L : ℝ) = K * ((K * a : ℕ) - (a : ℝ)) := by
    rw [hL, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ K)]; push_cast; ring
  rw [hΓ, hx, ← sub_div, hLr, ← mul_div_assoc, div_le_iff₀ p]
  have e3 : (K : ℝ) * (1 - (c.choose j : ℝ) / L.choose j) * L.choose j = K * ((L.choose j : ℝ) - c.choose j) := by
    field_simp
  rw [e3, mul_assoc]
  exact mul_le_mul_of_nonneg_left q (Nat.cast_nonneg K)

/-- The points are the weights of the overlap bound. -/
lemma point_eq_wt (hL : L = (K - 1) * b) (hm : m = (K - 2) * b)
    (hΓ : ∀ j, Γ j = L * (((m + 1).choose j : ℝ) / L.choose j - (m.choose j : ℝ) / L.choose j)) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ L) :
    Γ j = PriceOfTable.wt K b j := by
  have hL1 : 1 ≤ L := hj1.trans hj
  rw [hΓ, ← sub_div, ← mul_div_assoc, ordWt_eq hL1 hj]
  unfold ordWt PriceOfTable.wt
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, ← hL, ← hm]
  have p1 : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  have p2 : (0 : ℝ) < (L - 1).choose i := by exact_mod_cast Nat.choose_pos (by omega)
  push_cast
  field_simp

end Points

end Level

/-- **The level envelope.** Take `K ≥ 2` folds of `b` rows, `K ∣ b` and `b / K ≥ 2`, `L = (K - 1) b`, `m = (K - 2) b`, and let `c = m + b / K` be
the number of training rows that the new model of a balanced second split shares with each old model. Let `A` be the least concave majorant on
`[0,1]` of the points `(x j, Γ j)`, `j = 0, …, L`, and `Abar u` the supremum of `A` over `[u,1]`. Then `Abar` is concave on `[0,1]`, does not
increase, vanishes at `1`, and its top value `Abar 0` is `mu = (K - 1) ((K-2)b).choose (K-2) / ((K-1)b - 1).choose (K-2)`. The supremum is
attained, `Abar` lies above all the points, and `Abar u ≤ K (1 - u)`. So the hypotheses of `envelope_reading_ratio` on `A` hold for `Abar`. In the
library: `Level.point_le_line`, `Level.point_eq_wt`, `PriceOfTable.wt_le_top`. -/
theorem level_envelope (K b L m c : ℕ) (hK : 2 ≤ K) (hKb : K ∣ b) (hb : 2 ≤ b / K) (hL : L = (K - 1) * b) (hm : m = (K - 2) * b)
    (hc : c = m + b / K) (x Γ : ℕ → ℝ) (hx : ∀ j, x j = (c.choose j : ℝ) / L.choose j)
    (hΓ : ∀ j, Γ j = L * (((m + 1).choose j : ℝ) / L.choose j - (m.choose j : ℝ) / L.choose j))
    (A : ℝ → ℝ) (hA : ConcaveOn ℝ (Set.Icc 0 1) A) (hA1 : ∀ j ≤ L, Γ j ≤ A (x j))
    (hA2 : ∀ A' : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) A' → (∀ j ≤ L, Γ j ≤ A' (x j)) → ∀ u ∈ Set.Icc (0 : ℝ) 1, A u ≤ A' u)
    (Abar : ℝ → ℝ) (hAbar : ∀ u ∈ Set.Icc (0 : ℝ) 1, Abar u = sSup (A '' Set.Icc u 1))
    (mu : ℝ) (hmu : mu = (K - 1) * (((K - 2) * b).choose (K - 2) : ℝ) / (((K - 1) * b - 1).choose (K - 2) : ℝ)) :
    ConcaveOn ℝ (Set.Icc 0 1) Abar ∧ AntitoneOn Abar (Set.Icc 0 1) ∧ Abar 1 = 0 ∧ Abar 0 = mu ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, IsGreatest (A '' Set.Icc u 1) (Abar u)) ∧ (∀ j ≤ L, Γ j ≤ Abar (x j)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, Abar u ≤ K * (1 - u)) := by
  have hb2 : 2 ≤ b := hb.trans (Nat.div_le_self b K)
  have hb1 : 1 ≤ b := by omega
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hKL : K - 1 ≤ L := by rw [hL]; exact Nat.le_mul_of_pos_right _ hb1
  have hcL : c ≤ L := by
    have h1 : (K - 2) * b + b = (K - 1) * b := by
      have : K - 1 = (K - 2) + 1 := by omega
      rw [this, add_mul, one_mul]
    have h2 := Nat.div_le_self b K
    omega
  have x01 : ∀ j ≤ L, x j ∈ Set.Icc (0 : ℝ) 1 := fun j hj => by rw [hx]; exact ratio_mem hcL hj
  -- the top value
  have emu : mu = PriceOfTable.wt K b (K - 1) := by
    rw [hmu]; unfold PriceOfTable.wt
    rw [show K - 1 - 1 = K - 2 by omega, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  have mu0 : 0 ≤ mu := by rw [emu]; exact PriceOfTable.wt_nonneg _ _ _
  have g0 : Γ 0 = 0 := by rw [hΓ]; simp
  have x0 : x 0 = 1 := by rw [hx]; simp
  have gmu : ∀ j ≤ L, Γ j ≤ mu := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [g0]; exact mu0
    · rw [Level.point_eq_wt hL hm hΓ h hj, emu]; exact PriceOfTable.wt_le_top hK hb1 h (hL ▸ hj)
  have Amu : ∀ u ∈ Set.Icc (0 : ℝ) 1, A u ≤ mu := hA2 (fun _ => mu) (concaveOn_const mu (convex_Icc 0 1)) gmu
  have Aline : ∀ u ∈ Set.Icc (0 : ℝ) 1, A u ≤ K * (1 - u) := by
    refine hA2 (fun u => K * (1 - u)) ⟨convex_Icc 0 1, fun u _ v _ s t _ _ hst => le_of_eq ?_⟩ fun j hj =>
      Level.point_le_line hK hKb hb hL hm hc hx hΓ hj
    simp only [smul_eq_mul]
    linear_combination (K : ℝ) * hst
  -- where the top value is attained
  obtain ⟨w, hw, hwA⟩ : ∃ w ∈ Set.Icc (0 : ℝ) 1, A w = mu := by
    refine ⟨x (K - 1), x01 _ hKL, le_antisymm (Amu _ (x01 _ hKL)) ?_⟩
    rw [emu, ← Level.point_eq_wt hL hm hΓ (by omega) hKL]
    exact hA1 _ hKL
  have sub : ∀ u ∈ Set.Icc (0 : ℝ) 1, Set.Icc u 1 ⊆ Set.Icc 0 1 := fun u hu v hv => ⟨hu.1.trans hv.1, hv.2⟩
  have G : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsGreatest (A '' Set.Icc u 1) (Abar u) := fun u hu => by
    have : ∃ t, IsGreatest (A '' Set.Icc u 1) t := by
      rcases le_total u w with h | h
      · exact ⟨mu, ⟨w, ⟨h, hw.2⟩, hwA⟩, by rintro _ ⟨v, hv, rfl⟩; exact Amu v (sub u hu hv)⟩
      · refine ⟨A u, ⟨u, ⟨le_rfl, hu.2⟩, rfl⟩, ?_⟩
        rintro _ ⟨v, hv, rfl⟩
        have hv' := sub u hu hv
        have := hA.ge_on_segment hw hv' (z := u) (by rw [segment_eq_Icc (h.trans hv.1)]; exact ⟨h, hv.1⟩)
        rwa [min_eq_right (by rw [hwA]; exact Amu v hv')] at this
    obtain ⟨t, ht⟩ := this
    rw [hAbar u hu, ht.csSup_eq]; exact ht
  have ge : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc u 1, A v ≤ Abar u := fun u hu v hv => (G u hu).2 ⟨v, hv, rfl⟩
  refine ⟨⟨convex_Icc 0 1, fun u hu v hv s t hs ht hst => ?_⟩, fun u hu v hv huv => ?_, ?_, ?_, G, fun j hj => ?_, fun u hu => ?_⟩
  · obtain ⟨u', hu', eu⟩ := (G u hu).1
    obtain ⟨v', hv', ev⟩ := (G v hv).1
    have hz : s • u + t • v ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hu hv hs ht hst
    have hz' : s • u' + t • v' ∈ Set.Icc (s • u + t • v) 1 := by
      have := convex_Icc (0 : ℝ) 1 (sub u hu hu') (sub v hv hv') hs ht hst
      refine ⟨?_, this.2⟩
      simp only [smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hu'.1 hs) (mul_le_mul_of_nonneg_left hv'.1 ht)
    rw [← eu, ← ev]
    exact (hA.2 (sub u hu hu') (sub v hv hv') hs ht hst).trans (ge _ hz _ hz')
  · obtain ⟨v', hv', ev⟩ := (G v hv).1
    rw [← ev]; exact ge u hu v' ⟨huv.trans hv'.1, hv'.2⟩
  · obtain ⟨v, hv, ev⟩ := (G 1 m1).1
    have : v = 1 := le_antisymm hv.2 hv.1
    subst this
    rw [← ev]
    refine le_antisymm ?_ ?_
    · have := Aline 1 m1; rwa [sub_self, mul_zero] at this
    · have := hA1 0 (Nat.zero_le L); rwa [g0, x0] at this
  · obtain ⟨v, hv, ev⟩ := (G 0 m0).1
    refine le_antisymm (ev ▸ Amu v hv) ?_
    rw [← hwA]; exact ge 0 m0 w hw
  · exact (hA1 j hj).trans (ge _ (x01 j hj) _ ⟨le_rfl, (x01 j hj).2⟩)
  · obtain ⟨v, hv, ev⟩ := (G u hu).1
    rw [← ev]
    exact (Aline v (sub u hu hv)).trans (mul_le_mul_of_nonneg_left (by linarith [hv.1]) (Nat.cast_nonneg K))

/-- **The level envelope of two folds.** For `K = 2` the level envelope of `level_envelope` is `min (1, 2 (1 - u))`, for every fold size. In the
library: `level_envelope`. -/
theorem level_envelope_two_folds (b c : ℕ) (hKb : 2 ∣ b) (hb : 2 ≤ b / 2) (hc : c = b / 2) (x Γ : ℕ → ℝ)
    (hx : ∀ j, x j = (c.choose j : ℝ) / b.choose j)
    (hΓ : ∀ j, Γ j = b * (((0 + 1).choose j : ℝ) / b.choose j - (Nat.choose 0 j : ℝ) / b.choose j))
    (A : ℝ → ℝ) (hA : ConcaveOn ℝ (Set.Icc 0 1) A) (hA1 : ∀ j ≤ b, Γ j ≤ A (x j))
    (hA2 : ∀ A' : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) A' → (∀ j ≤ b, Γ j ≤ A' (x j)) → ∀ u ∈ Set.Icc (0 : ℝ) 1, A u ≤ A' u)
    (Abar : ℝ → ℝ) (hAbar : ∀ u ∈ Set.Icc (0 : ℝ) 1, Abar u = sSup (A '' Set.Icc u 1)) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Abar u = min 1 (2 * (1 - u)) := by
  obtain ⟨h1, h2, h3, h4, -, h6, h7⟩ := level_envelope 2 b b 0 c le_rfl hKb hb (by omega) (by omega) (by omega) x Γ hx hΓ A hA hA1 hA2
    Abar hAbar 1 (by norm_num)
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have b0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have ex : x 1 = 1 / 2 := by
    have : (b : ℝ) = 2 * c := by exact_mod_cast (show b = 2 * c by omega)
    have c0 : (0 : ℝ) < c := by linarith
    rw [hx, Nat.choose_one_right, Nat.choose_one_right, this]; field_simp
  have eg : Γ 1 = 1 := by
    rw [hΓ, Nat.choose_one_right]; norm_num; field_simp
  have top : 1 ≤ Abar (1 / 2) := by have := h6 1 (by omega); rwa [ex, eg] at this
  have mh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine le_antisymm (le_min (h4 ▸ h2 m0 hu hu.1) (h7 u hu)) ?_
  rcases le_total u (1 / 2) with h | h
  · exact (min_le_left _ _).trans (top.trans (h2 hu mh h))
  · refine (min_le_right _ _).trans ?_
    have c := h1.2 mh m1 (show (0 : ℝ) ≤ 2 * (1 - u) by linarith [hu.2]) (show (0 : ℝ) ≤ 2 * u - 1 by linarith) (by ring)
    simp only [smul_eq_mul, h3, mul_zero, add_zero] at c
    rw [show 2 * (1 - u) * (1 / 2) + (2 * u - 1) * 1 = u by ring] at c
    exact le_trans (le_mul_of_one_le_right (by linarith [hu.2]) top) c

end Reciprocity
