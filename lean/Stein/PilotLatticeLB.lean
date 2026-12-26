import Mathlib
import Stein.PilotTable

/-! # Lower bound for the lattice kernel -/

open MeasureTheory ProbabilityTheory Finset Matrix

namespace CVBasics.LatticeLB
open CVBasics.Lattice CVBasics.Kernel CVBasics.Table

lemma cb_rec (m : ℕ) : ((m + 1).centralBinom : ℝ) / 4 ^ (m + 1) =
    ((m.centralBinom : ℝ) / 4 ^ m) * ((2 * m + 1) / (2 * (m + 1))) := by
  have h' : ((m : ℝ) + 1) * ((m + 1).centralBinom : ℝ) = 2 * (2 * m + 1) * m.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hc : ((m + 1).centralBinom : ℝ) = 2 * (2 * m + 1) * m.centralBinom / (m + 1) := by
    rw [eq_div_iff hm.ne']; linarith
  rw [hc, pow_succ]
  field_simp
  ring

lemma cb_sq_ge (m : ℕ) (hm : 1 ≤ m) : 1 ≤ 4 * (m : ℝ) * ((m.centralBinom : ℝ) / 4 ^ m) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have : Nat.centralBinom 1 = 2 := by decide
    rw [this]; norm_num
  | succ m hm ih =>
    rw [cb_rec]
    set a := (m.centralBinom : ℝ) / 4 ^ m
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have key : 4 * ((m + 1 : ℕ) : ℝ) * (a * ((2 * m + 1) / (2 * (m + 1)))) ^ 2 =
        a ^ 2 * (2 * m + 1) ^ 2 / (m + 1) := by
      push_cast; field_simp; ring
    rw [key, le_div_iff₀ hm1]
    nlinarith [ih, sq_nonneg a, mul_nonneg (sub_nonneg.mpr ih) hm1.le]

lemma le_of_sq_le_sq' {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  nlinarith

lemma central_ge (n : ℕ) (hn : 1 ≤ n) : 1 / (4 * √n) ≤ (n.choose (n / 2) : ℝ) / 2 ^ n := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hm : 1 ≤ m := by omega
    have h2 : 2 * m / 2 = m := by omega
    rw [h2, ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
    have ha := cb_sq_ge m hm
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4]
    set a := (m.centralBinom : ℝ) / 4 ^ m
    apply le_of_sq_le_sq' (by positivity)
    rw [div_pow, mul_pow, hsq, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  · have h2 : (2 * m + 1) / 2 = m := by omega
    rw [h2]
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0; norm_num
    · have hm : 1 ≤ m := hm0
      have hle : ((2 * m).choose m : ℝ) ≤ (2 * m + 1).choose m := by
        exact_mod_cast Nat.choose_le_choose m (by omega)
      have ha := cb_sq_ge m hm
      have hcb : ((2 * m).choose m : ℝ) = m.centralBinom := by
        rw [Nat.centralBinom_eq_two_mul_choose]
      have h4 : (2 : ℝ) ^ (2 * m + 1) = 2 * 4 ^ m := by
        rw [pow_succ, pow_mul]; norm_num; ring
      set a := (m.centralBinom : ℝ) / 4 ^ m with ha_def
      have hstep : a / 2 ≤ ((2 * m + 1).choose m : ℝ) / 2 ^ (2 * m + 1) := by
        rw [h4, ha_def, div_div, mul_comm ((4 : ℝ) ^ m) 2]
        exact div_le_div_of_nonneg_right (by rw [← hcb]; exact hle) (by positivity)
      refine le_trans ?_ hstep
      apply le_of_sq_le_sq' (by positivity)
      rw [div_pow, div_pow, mul_pow, hsq, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith

lemma one_sub_ge_exp {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 2) : Real.exp (-2 * v) ≤ 1 - v := by
  have h := Real.add_one_le_exp (2 * v)
  have hpos : 0 < 1 + 2 * v := by linarith
  rw [show -2 * v = -(2 * v) by ring, Real.exp_neg]
  calc (Real.exp (2 * v))⁻¹ ≤ (1 + 2 * v)⁻¹ := by
        apply inv_anti₀ hpos; linarith
    _ ≤ 1 - v := by
        rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith

lemma choose_mul_pow_le (n x : ℕ) (hxn : x < n) : ∀ j : ℕ, x + j ≤ n / 2 →
    (n.choose (x + j) : ℝ) * (((x : ℝ) + 1) / ((n : ℝ) - x)) ^ j ≤ n.choose x := by
  have hnx : (0 : ℝ) < (n : ℝ) - x := by
    have : (x : ℝ) + 1 ≤ n := by exact_mod_cast hxn
    linarith
  have hr0 : 0 ≤ ((x : ℝ) + 1) / ((n : ℝ) - x) := div_nonneg (by positivity) hnx.le
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hj' : x + j ≤ n / 2 := by omega
    have hlt : x + j < n := by omega
    have hcast : ((n - (x + j) : ℕ) : ℝ) = (n : ℝ) - (x + j : ℕ) := Nat.cast_sub hlt.le
    have hrec' : (n.choose (x + j + 1) : ℝ) * ((x + j : ℕ) + 1 : ℝ) =
        n.choose (x + j) * ((n : ℝ) - (x + j : ℕ)) := by
      rw [← hcast]; exact_mod_cast Nat.choose_succ_right_eq n (x + j)
    have key : (n.choose (x + j + 1) : ℝ) * (((x : ℝ) + 1) / ((n : ℝ) - x)) ≤ n.choose (x + j) := by
      rw [mul_div_assoc', div_le_iff₀ hnx]
      have hc0 : (0 : ℝ) ≤ n.choose (x + j + 1) := by positivity
      have hj0 : (0 : ℝ) ≤ j := by positivity
      calc (n.choose (x + j + 1) : ℝ) * ((x : ℝ) + 1)
          ≤ n.choose (x + j + 1) * ((x + j : ℕ) + 1 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ hc0; push_cast; linarith
        _ = n.choose (x + j) * ((n : ℝ) - (x + j : ℕ)) := hrec'
        _ ≤ n.choose (x + j) * ((n : ℝ) - x) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); push_cast; linarith
    calc (n.choose (x + (j + 1)) : ℝ) * (((x : ℝ) + 1) / ((n : ℝ) - x)) ^ (j + 1)
        = ((n.choose (x + j + 1) : ℝ) * (((x : ℝ) + 1) / ((n : ℝ) - x))) *
            (((x : ℝ) + 1) / ((n : ℝ) - x)) ^ j := by rw [← add_assoc, pow_succ]; ring
      _ ≤ n.choose (x + j) * (((x : ℝ) + 1) / ((n : ℝ) - x)) ^ j :=
          mul_le_mul_of_nonneg_right key (pow_nonneg hr0 j)
      _ ≤ n.choose x := ih hj'

lemma choose_low (A : ℝ) (hA : 0 ≤ A) (n x : ℕ) (hn : 1 ≤ n) (hxh : x ≤ n / 2)
    (hx : (n : ℝ) / 2 - A * √n ≤ x) (hs8 : 8 * A ≤ √n) :
    Real.exp (-8 * A ^ 2) / (4 * √n) ≤ (n.choose x : ℝ) / 2 ^ n := by
  set s := √(n : ℝ) with hs_def
  have hspos : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hss : s ^ 2 = n := Real.sq_sqrt (by positivity)
  have hxn : x < n := by omega
  have hhR : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast Nat.div_mul_le_self n 2
  have hnx : (0 : ℝ) < (n : ℝ) - x := by
    have : (x : ℝ) + 1 ≤ n := by exact_mod_cast hxn
    linarith
  have hxR : (x : ℝ) ≤ n / 2 := le_trans (by exact_mod_cast hxh) hhR
  have hx' : s ^ 2 / 2 - A * s ≤ x := by rw [hss]; exact hx
  have hv0 : 0 ≤ 4 * A / s := by positivity
  have hv1 : 4 * A / s ≤ 1 / 2 := by
    rw [div_le_iff₀ hspos]; linarith
  set r := ((x : ℝ) + 1) / ((n : ℝ) - x) with hr
  have hr1 : 1 - 4 * A / s ≤ r := by
    rw [hr, le_div_iff₀ hnx]
    have key : (s - 4 * A) * (s ^ 2 - x) ≤ ((x : ℝ) + 1) * s := by
      have h2s : 0 ≤ 2 * s - 4 * A := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hx' h2s, sq_nonneg A, hspos]
    have : (1 - 4 * A / s) * ((n : ℝ) - x) = (s - 4 * A) * (s ^ 2 - x) / s := by
      rw [hss]; field_simp
    rw [this, div_le_iff₀ hspos]
    linarith
  set j := n / 2 - x with hj
  have hjR : (j : ℝ) ≤ A * s := by
    rw [hj, Nat.cast_sub hxh]
    linarith
  have hpow : Real.exp (-8 * A ^ 2) ≤ r ^ j := by
    calc Real.exp (-8 * A ^ 2) ≤ Real.exp (-2 * (4 * A / s) * j) := by
          apply Real.exp_le_exp.mpr
          have : 2 * (4 * A / s) * j ≤ 2 * (4 * A / s) * (A * s) :=
            mul_le_mul_of_nonneg_left hjR (by positivity)
          have h2 : 2 * (4 * A / s) * (A * s) = 8 * A ^ 2 := by field_simp; ring
          linarith
      _ = Real.exp (-2 * (4 * A / s)) ^ j := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ (1 - 4 * A / s) ^ j :=
          pow_le_pow_left₀ (Real.exp_pos _).le (one_sub_ge_exp hv0 hv1) j
      _ ≤ r ^ j := pow_le_pow_left₀ (by linarith) hr1 j
  have hmain := choose_mul_pow_le n x hxn j (by omega)
  rw [show x + j = n / 2 by omega] at hmain
  have hcen := central_ge n hn
  have hc0 : (0 : ℝ) ≤ (n.choose (n / 2) : ℝ) / 2 ^ n := by positivity
  calc Real.exp (-8 * A ^ 2) / (4 * s) = 1 / (4 * s) * Real.exp (-8 * A ^ 2) := by ring
    _ ≤ (n.choose (n / 2) : ℝ) / 2 ^ n * r ^ j :=
        mul_le_mul hcen hpow (Real.exp_pos _).le hc0
    _ = (n.choose (n / 2) * r ^ j : ℝ) / 2 ^ n := by ring
    _ ≤ (n.choose x : ℝ) / 2 ^ n :=
        div_le_div_of_nonneg_right hmain (by positivity)

theorem binom_window (A : ℝ) (hA : 0 ≤ A) : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : ℕ,
    |(x : ℝ) - n / 2| ≤ A * √n → c / √n ≤ (n.choose x : ℝ) / 2 ^ n := by
  refine ⟨Real.exp (-8 * A ^ 2) / 4, by positivity, ⌈64 * A ^ 2⌉₊ + 1, fun n hn x hx => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hspos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  have hss : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
  have hs8 : 8 * A ≤ √(n : ℝ) := by
    have h1 : (64 * A ^ 2 : ℝ) ≤ n := by
      have := Nat.le_ceil (64 * A ^ 2)
      have h2 : ((⌈64 * A ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈64 * A ^ 2⌉₊ ≤ n)
      linarith
    calc 8 * A = √((8 * A) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by nlinarith)
  rw [div_div]
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  by_cases hxh : x ≤ n / 2
  · exact choose_low A hA n x hn1 hxh (by linarith) hs8
  · have hAn : A * √(n : ℝ) ≤ n / 8 := by
      nlinarith [mul_le_mul_of_nonneg_right hs8 hspos.le]
    have hxn : x ≤ n := by
      have : (x : ℝ) ≤ n := by linarith
      exact_mod_cast this
    rw [← Nat.choose_symm hxn]
    have hcast : ((n - x : ℕ) : ℝ) = n - x := Nat.cast_sub hxn
    exact choose_low A hA n (n - x) hn1 (by omega) (by rw [hcast]; linarith) hs8

lemma sum_coin_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    ∑ ε : ι → Bool, (∑ i, (if ε i then w i else -w i)) ^ 2 =
      2 ^ Fintype.card ι * ∑ i, w i ^ 2 := by
  set f : ι → (ι → Bool) → ℝ := fun i ε => if ε i then w i else -w i with hf
  have hoff : ∀ i j, i ≠ j → ∑ ε : ι → Bool, f i ε * f j ε = 0 := by
    intro i j hij
    let F : (ι → Bool) ≃ (ι → Bool) :=
      { toFun := fun ε => Function.update ε i (!ε i)
        invFun := fun ε => Function.update ε i (!ε i)
        left_inv := fun ε => by
          funext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [Function.update_of_ne hk]
        right_inv := fun ε => by
          funext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [Function.update_of_ne hk] }
    have h1 : ∑ ε : ι → Bool, f i (F ε) * f j (F ε) = ∑ ε : ι → Bool, f i ε * f j ε :=
      Equiv.sum_comp F (fun ε => f i ε * f j ε)
    have h2 : ∀ ε, f i (F ε) * f j (F ε) = -(f i ε * f j ε) := by
      intro ε
      have hi : F ε i = !ε i := by simp [F]
      have hj : F ε j = ε j := by simp [F, Function.update_of_ne (Ne.symm hij)]
      simp only [hf, hi, hj]
      cases h : ε i <;> cases h' : ε j <;> simp
    rw [Finset.sum_congr rfl fun ε _ => h2 ε, Finset.sum_neg_distrib] at h1
    linarith
  have hdiag : ∀ i, ∑ ε : ι → Bool, f i ε * f i ε = 2 ^ Fintype.card ι * w i ^ 2 := by
    intro i
    have : ∀ ε : ι → Bool, f i ε * f i ε = w i ^ 2 := by
      intro ε; simp only [hf]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun ε _ => this ε, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast; ring
  calc ∑ ε : ι → Bool, (∑ i, (if ε i then w i else -w i)) ^ 2
      = ∑ ε : ι → Bool, ∑ i, ∑ j, f i ε * f j ε := by
        refine Finset.sum_congr rfl fun ε _ => ?_
        rw [sq, Finset.sum_mul_sum]
    _ = ∑ i, ∑ j, ∑ ε : ι → Bool, f i ε * f j ε := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ ε : ι → Bool, f i ε * f i ε := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i (fun j _ hj => hoff i j (Ne.symm hj)) (by simp)]
    _ = 2 ^ Fintype.card ι * ∑ i, w i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hdiag i

lemma card_bool_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℕ) :
    (univ.filter fun ε : ι → Bool => (univ.filter fun i => ε i = true).card = x).card =
      (Fintype.card ι).choose x := by
  rw [← Finset.card_univ (α := ι), ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun ε => univ.filter fun i => ε i = true) (fun t i => decide (i ∈ t))
    ?_ ?_ ?_ ?_
  · intro ε hε
    rw [Finset.mem_coe, Finset.mem_filter] at hε
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hε.2⟩
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_powersetCard] at ht
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [show (univ.filter fun i => decide (i ∈ t) = true) = t by ext; simp]
    exact ht.2
  · intro ε _; funext i; simp
  · intro t _; ext i; simp

theorem coin_core {A : ℝ} (hA : 0 ≤ A) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₁ : ℕ, 1 ≤ n₁ ∧
    ∀ (m : ℕ) (Δ : Fin m → ℤ) (G : Finset (Fin m)) (N₀ s : ℤ),
    (∀ k ∈ G, Δ k = -1) → (∀ k, |Δ k| ≤ 4) → n₁ ≤ G.card →
    |(N₀ : ℝ) + (∑ k, (Δ k : ℝ)) / 2 - s| + 4 * √(m : ℝ) ≤ A * √(G.card : ℝ) →
    3 / 4 * (c₁ / √(G.card : ℝ)) * 2 ^ m ≤
      ((univ.filter fun ε : Fin m → Bool =>
        N₀ + ∑ k, (if ε k = true then Δ k else 0) = s).card : ℝ) := by
  obtain ⟨c₁, hc₁, n₀, hn₀⟩ := binom_window A hA
  refine ⟨c₁, hc₁, n₀ + ⌈4 * A ^ 2⌉₊ + 1, by omega, ?_⟩
  intro m Δ G N₀ s hG hΔ hn hmean
  set g := G.card with hg
  have hg1 : 1 ≤ g := by omega
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg1
  have hsg : 0 < √(g : ℝ) := Real.sqrt_pos.mpr hgR
  have hsgsq : √(g : ℝ) ^ 2 = g := Real.sq_sqrt hgR.le
  have hgA : 2 * A ≤ √(g : ℝ) := by
    have h1 : (4 * A ^ 2 : ℝ) ≤ g := by
      have := Nat.le_ceil (4 * A ^ 2)
      have h2 : ((⌈4 * A ^ 2⌉₊ : ℕ) : ℝ) ≤ g := by
        exact_mod_cast (by omega : ⌈4 * A ^ 2⌉₊ ≤ g)
      linarith
    calc 2 * A = √((2 * A) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(g : ℝ) := Real.sqrt_le_sqrt (by nlinarith)
  have hgm : g ≤ m := by
    calc g = G.card := rfl
      _ ≤ (univ : Finset (Fin m)).card := Finset.card_le_univ G
      _ = m := by simp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans hg1 hgm
  have hcardO : Fintype.card {k // k ∉ G} + g = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    omega
  set e := Equiv.piEquivPiSubtypeProd (fun k : Fin m => k ∈ G) (fun _ => Bool) with he
  set X : ({k // k ∉ G} → Bool) → ℤ :=
    fun εO => ∑ k : {k // k ∉ G}, (if εO k = true then Δ k else 0) with hX
  have hsplit : ∀ (εG : {k // k ∈ G} → Bool) (εO : {k // k ∉ G} → Bool),
      ∑ k, (if e.symm (εG, εO) k = true then Δ k else 0) =
        -((univ.filter fun k => εG k = true).card : ℤ) + X εO := by
    intro εG εO
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k => k ∈ G)]
    congr 1
    · rw [Finset.natCast_card_filter, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr (by ext; simp) fun k _ => ?_
      have hk : e.symm (εG, εO) k = εG k := by simp [he, k.2]
      rw [hk, hG k k.2]
      split_ifs <;> simp
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk : e.symm (εG, εO) k = εO k := by simp [he, k.2]
      rw [hk]
  have hSum : (∑ k, (Δ k : ℝ)) = -(g : ℝ) + ∑ k : {k // k ∉ G}, (Δ k : ℝ) := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k => k ∈ G)]
    congr 1
    have h1 : ∀ k : {k // k ∈ G}, (Δ k : ℝ) = -1 := fun k => by rw [hG k k.2]; simp
    simp [h1, hg]
  have hcount : ((univ.filter fun ε : Fin m → Bool =>
        N₀ + ∑ k, (if ε k = true then Δ k else 0) = s).card : ℝ) =
      ∑ εO : {k // k ∉ G} → Bool, ∑ εG : {k // k ∈ G} → Bool,
        (if ((univ.filter fun k => εG k = true).card : ℤ) = N₀ + X εO - s then (1 : ℝ) else 0) := by
    rw [Finset.natCast_card_filter, ← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun εO _ => Finset.sum_congr rfl fun εG _ => ?_
    rw [hsplit]
    refine if_congr ?_ rfl rfl
    constructor <;> intro h <;> linarith
  set β := c₁ / √(g : ℝ) * 2 ^ g with hβ
  have hβ0 : 0 ≤ β := by positivity
  set Y : ({k // k ∉ G} → Bool) → ℝ := fun εO => ∑ k : {k // k ∉ G},
    (if εO k = true then (Δ k : ℝ) / 2 else -((Δ k : ℝ) / 2)) with hY
  have hXY : ∀ εO, (X εO : ℝ) = Y εO + (∑ k : {k // k ∉ G}, (Δ k : ℝ)) / 2 := by
    intro εO
    simp only [hX, hY]
    push_cast
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have hpt : ∀ εO, β * (1 - Y εO ^ 2 / (16 * m)) ≤ ∑ εG : {k // k ∈ G} → Bool,
      (if ((univ.filter fun k => εG k = true).card : ℤ) = N₀ + X εO - s then (1 : ℝ) else 0) := by
    intro εO
    have hF0 : 0 ≤ ∑ εG : {k // k ∈ G} → Bool,
        (if ((univ.filter fun k => εG k = true).card : ℤ) = N₀ + X εO - s then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    by_cases hgood : |Y εO| < 4 * √(m : ℝ)
    · set T : ℤ := N₀ + X εO - s with hT
      have hTw : |(T : ℝ) - g / 2| ≤ A * √(g : ℝ) := by
        have h1 : (T : ℝ) - g / 2 = ((N₀ : ℝ) + (∑ k, (Δ k : ℝ)) / 2 - s) + Y εO := by
          rw [hT]; push_cast; rw [hXY, hSum]; ring
        rw [h1]
        calc |((N₀ : ℝ) + (∑ k, (Δ k : ℝ)) / 2 - s) + Y εO|
            ≤ |(N₀ : ℝ) + (∑ k, (Δ k : ℝ)) / 2 - s| + |Y εO| := abs_add_le _ _
          _ ≤ A * √(g : ℝ) := by linarith
      have hT0 : 0 ≤ T := by
        have h1 : (0 : ℝ) ≤ T := by
          have h2 := (abs_le.mp hTw).1
          have h3 : A * √(g : ℝ) ≤ g / 2 := by nlinarith
          linarith
        exact_mod_cast h1
      obtain ⟨x, hx⟩ : ∃ x : ℕ, (x : ℤ) = T := ⟨T.toNat, Int.toNat_of_nonneg hT0⟩
      have hxw : |(x : ℝ) - g / 2| ≤ A * √(g : ℝ) := by
        have : (x : ℝ) = (T : ℝ) := by rw [← hx]; push_cast; rfl
        rw [this]; exact hTw
      have hsum : ∑ εG : {k // k ∈ G} → Bool,
          (if ((univ.filter fun k => εG k = true).card : ℤ) = T then (1 : ℝ) else 0) =
            (g.choose x : ℝ) := by
        rw [← Finset.natCast_card_filter]
        have hf : (univ.filter fun εG : {k // k ∈ G} → Bool =>
            ((univ.filter fun k => εG k = true).card : ℤ) = T) =
              univ.filter fun εG => (univ.filter fun k => εG k = true).card = x := by
          ext εG
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hx, Nat.cast_inj]
        rw [hf, card_bool_eq x, Fintype.card_coe]
      have hb := hn₀ g (by omega) x hxw
      have hβle : β ≤ (g.choose x : ℝ) := by
        rw [hβ]
        have h2 : (0 : ℝ) < 2 ^ g := by positivity
        rw [le_div_iff₀ h2] at hb
        exact hb
      rw [hsum]
      have : β * (1 - Y εO ^ 2 / (16 * m)) ≤ β := by
        have : 0 ≤ Y εO ^ 2 / (16 * m) := by positivity
        nlinarith
      linarith
    · rw [not_lt] at hgood
      have h16 : 16 * (m : ℝ) ≤ Y εO ^ 2 := by
        have h1 : (4 * √(m : ℝ)) ^ 2 ≤ |Y εO| ^ 2 := pow_le_pow_left₀ (by positivity) hgood 2
        rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h1
        linarith
      have h2 : 1 - Y εO ^ 2 / (16 * m) ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ (by positivity)]; linarith
      nlinarith
  have hY2 : ∑ εO, Y εO ^ 2 ≤ 2 ^ Fintype.card {k // k ∉ G} * (4 * m) := by
    have heq : ∑ εO, Y εO ^ 2 =
        2 ^ Fintype.card {k // k ∉ G} * ∑ k : {k // k ∉ G}, ((Δ k : ℝ) / 2) ^ 2 :=
      sum_coin_sq (fun k : {k // k ∉ G} => (Δ k : ℝ) / 2)
    rw [heq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ k : {k // k ∉ G}, ((Δ k : ℝ) / 2) ^ 2 ≤ ∑ _k : {k // k ∉ G}, (4 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h' : |(Δ k : ℝ)| ≤ 4 := by exact_mod_cast hΔ k
          have h2 : (Δ k : ℝ) ^ 2 ≤ 16 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (Δ k : ℝ)]
          nlinarith
      _ = 4 * Fintype.card {k // k ∉ G} := by simp [mul_comm]
      _ ≤ 4 * m := by
          have : (Fintype.card {k // k ∉ G} : ℝ) ≤ m := by exact_mod_cast (by omega)
          linarith
  rw [hcount]
  have hsumpt := Finset.sum_le_sum fun εO (_ : εO ∈ (univ : Finset ({k // k ∉ G} → Bool))) => hpt εO
  have hL : ∑ εO : {k // k ∉ G} → Bool, β * (1 - Y εO ^ 2 / (16 * m)) =
      β * (2 ^ Fintype.card {k // k ∉ G} - (∑ εO, Y εO ^ 2) / (16 * m)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div]
    simp [Finset.card_univ, Fintype.card_bool]
  rw [hL] at hsumpt
  have h2m : (2 : ℝ) ^ m = 2 ^ g * 2 ^ Fintype.card {k // k ∉ G} := by
    rw [← pow_add, add_comm, hcardO]
  have hfin : 3 / 4 * (c₁ / √(g : ℝ)) * 2 ^ m ≤
      β * (2 ^ Fintype.card {k // k ∉ G} - (∑ εO, Y εO ^ 2) / (16 * m)) := by
    rw [h2m, hβ]
    have h3 : (∑ εO, Y εO ^ 2) / (16 * m) ≤ 2 ^ Fintype.card {k // k ∉ G} / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : (2 : ℝ) ^ Fintype.card {k // k ∉ G} / 4 * (16 * m) =
          2 ^ Fintype.card {k // k ∉ G} * (4 * m) := by ring
      rw [this]; exact hY2
    have h4 : (0 : ℝ) ≤ c₁ / √(g : ℝ) * 2 ^ g := by positivity
    nlinarith
  linarith

section Blocks
variable {b : ℕ}

/-- The direction `(1,1,−1,−1)` of block `k` (coordinates `4k, …, 4k+3`), with all other
coordinates zero. -/
def blk (b k : ℕ) : Fin b → ℝ :=
  fun i => if (i : ℕ) / 4 = k then (if (i : ℕ) % 4 < 2 then 1 else -1) else 0

lemma sum_block {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : 4 * k + 4 ≤ b) (g : Fin b → M) :
    ∑ i : Fin b, (if (i : ℕ) / 4 = k then g i else 0) =
      g ⟨4 * k, by omega⟩ + (g ⟨4 * k + 1, by omega⟩ +
        (g ⟨4 * k + 2, by omega⟩ + g ⟨4 * k + 3, by omega⟩)) := by
  rw [← Finset.sum_filter]
  have h : (univ.filter fun i : Fin b => (i : ℕ) / 4 = k) =
      {⟨4 * k, by omega⟩, ⟨4 * k + 1, by omega⟩, ⟨4 * k + 2, by omega⟩, ⟨4 * k + 3, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [h, Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]

lemma prod_block {M : Type*} [CommMonoid M] {k : ℕ} (hk : 4 * k + 4 ≤ b) (g : Fin b → M) :
    ∏ i : Fin b, (if (i : ℕ) / 4 = k then g i else 1) =
      g ⟨4 * k, by omega⟩ * (g ⟨4 * k + 1, by omega⟩ *
        (g ⟨4 * k + 2, by omega⟩ * g ⟨4 * k + 3, by omega⟩)) := by
  rw [← Finset.prod_filter]
  have h : (univ.filter fun i : Fin b => (i : ℕ) / 4 = k) =
      {⟨4 * k, by omega⟩, ⟨4 * k + 1, by omega⟩, ⟨4 * k + 2, by omega⟩, ⟨4 * k + 3, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [h, Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_insert (by simp [Fin.ext_iff]),
    Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_singleton]

lemma blk_of_val {k c : ℕ} (i : Fin b) (hi : (i : ℕ) = 4 * k + c) (hc : c < 4) :
    blk b k i = if c < 2 then 1 else -1 := by
  have h1 : (i : ℕ) / 4 = k := by omega
  have h2 : (i : ℕ) % 4 = c := by omega
  simp only [blk]
  rw [ite_eq_left h1, h2]

lemma blk_four {k : ℕ} (hk : 4 * k + 4 ≤ b) :
    blk b k ⟨4 * k, by omega⟩ = 1 ∧ blk b k ⟨4 * k + 1, by omega⟩ = 1 ∧
      blk b k ⟨4 * k + 2, by omega⟩ = -1 ∧ blk b k ⟨4 * k + 3, by omega⟩ = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [blk_of_val (k := k) (c := 0) ⟨4 * k, by omega⟩ rfl (by norm_num)]; norm_num
  · rw [blk_of_val (k := k) (c := 1) ⟨4 * k + 1, by omega⟩ rfl (by norm_num)]; norm_num
  · rw [blk_of_val (k := k) (c := 2) ⟨4 * k + 2, by omega⟩ rfl (by norm_num)]; norm_num
  · rw [blk_of_val (k := k) (c := 3) ⟨4 * k + 3, by omega⟩ rfl (by norm_num)]; norm_num

lemma blk_zero_of {k : ℕ} {i : Fin b} (h : (i : ℕ) / 4 ≠ k) : blk b k i = 0 := by
  simp only [blk]; rw [ite_eq_right h]

lemma blk_dot_eq {k : ℕ} (hk : 4 * k + 4 ≤ b) (x : Fin b → ℝ) :
    blk b k ⬝ᵥ x = x ⟨4 * k, by omega⟩ + x ⟨4 * k + 1, by omega⟩ - x ⟨4 * k + 2, by omega⟩ -
      x ⟨4 * k + 3, by omega⟩ := by
  have h : blk b k ⬝ᵥ x = ∑ i : Fin b, (if (i : ℕ) / 4 = k then blk b k i * x i else 0) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · rw [blk_zero_of hi, zero_mul]
  obtain ⟨e0, e1, e2, e3⟩ := blk_four hk
  rw [h, sum_block hk (fun i => blk b k i * x i)]
  simp only [e0, e1, e2, e3]
  ring

lemma blk_dot_ones {k : ℕ} (hk : 4 * k + 4 ≤ b) : blk b k ⬝ᵥ ones b = 0 := by
  rw [blk_dot_eq hk]; simp [ones]

lemma blk_dot_self {k : ℕ} (hk : 4 * k + 4 ≤ b) : blk b k ⬝ᵥ blk b k = 4 := by
  obtain ⟨e0, e1, e2, e3⟩ := blk_four hk
  rw [blk_dot_eq hk, e0, e1, e2, e3]; norm_num

lemma blk_dot_ne {k k' : ℕ} (h : k ≠ k') : blk b k ⬝ᵥ blk b k' = 0 := by
  simp only [dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : (i : ℕ) / 4 = k
  · rw [blk_zero_of (k := k') (by omega), mul_zero]
  · rw [blk_zero_of hi, zero_mul]

lemma hk4 (k : Fin (b / 4)) : 4 * (k : ℕ) + 4 ≤ b := by have := k.2; omega

/-- `Σ_{k∈F} (v_k·x) v_k`. -/
noncomputable def bsum (F : Finset (Fin (b / 4))) (x : Fin b → ℝ) : Fin b → ℝ :=
  ∑ k ∈ F, (blk b k ⬝ᵥ x) • blk b k

lemma blk_dot_bsum (F : Finset (Fin (b / 4))) {k : Fin (b / 4)} (hk : k ∈ F) (x : Fin b → ℝ) :
    blk b k ⬝ᵥ bsum F x = 4 * (blk b k ⬝ᵥ x) := by
  rw [bsum, dotProduct_sum, Finset.sum_eq_single_of_mem k hk]
  · rw [dotProduct_smul, blk_dot_self (hk4 k), smul_eq_mul, mul_comm]
  · intro k' _ hne
    rw [dotProduct_smul, blk_dot_ne (fun h => hne (Fin.ext h.symm)), smul_zero]

lemma bsum_bsum (F : Finset (Fin (b / 4))) (x : Fin b → ℝ) :
    bsum F (bsum F x) = (4 : ℝ) • bsum F x := by
  have h : ∀ k ∈ F, (blk b k ⬝ᵥ bsum F x) • blk b k = (4 : ℝ) • ((blk b k ⬝ᵥ x) • blk b k) := by
    intro k hk; rw [blk_dot_bsum F hk, smul_smul]
  calc bsum F (bsum F x) = ∑ k ∈ F, (blk b k ⬝ᵥ bsum F x) • blk b k := rfl
    _ = ∑ k ∈ F, (4 : ℝ) • ((blk b k ⬝ᵥ x) • blk b k) := Finset.sum_congr rfl h
    _ = (4 : ℝ) • bsum F x := by rw [← Finset.smul_sum]; rfl

lemma bsum_sub_smul (F : Finset (Fin (b / 4))) (x y : Fin b → ℝ) (c : ℝ) :
    bsum F (x - c • y) = bsum F x - c • bsum F y := by
  simp only [bsum, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_smul, Finset.sum_sub_distrib,
    Finset.smul_sum, mul_smul]

/-- The reflection on the blocks in `F`: `M_F = 1 − ½ Σ_{k∈F} v_k v_kᵀ`. -/
noncomputable def flipMat (F : Finset (Fin (b / 4))) : Matrix (Fin b) (Fin b) ℝ :=
  1 - (1 / 2 : ℝ) • ∑ k ∈ F, vecMulVec (blk b k) (blk b k)

lemma flipMat_mulVec (F : Finset (Fin (b / 4))) (x : Fin b → ℝ) :
    flipMat F *ᵥ x = x - (1 / 2 : ℝ) • bsum F x := by
  rw [flipMat, sub_mulVec, one_mulVec, smul_mulVec, sum_mulVec]
  simp only [CVBasics.Ridge.vecMulVec_self_mulVec]
  rfl

lemma flipMat_invol (F : Finset (Fin (b / 4))) (x : Fin b → ℝ) :
    flipMat F *ᵥ (flipMat F *ᵥ x) = x := by
  rw [flipMat_mulVec, flipMat_mulVec, bsum_sub_smul, bsum_bsum]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma flipMat_transpose (F : Finset (Fin (b / 4))) : (flipMat F)ᵀ = flipMat (b := b) F := by
  rw [flipMat, transpose_sub, transpose_one, transpose_smul, transpose_sum]
  simp only [transpose_vecMulVec]

lemma flipMat_mem (F : Finset (Fin (b / 4))) : flipMat (b := b) F ∈ unitaryGroup (Fin b) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_transpose', flipMat_transpose]
  apply eq_one_of_mulVec
  intro x
  rw [← mulVec_mulVec, flipMat_invol]

lemma flipMat_ones (F : Finset (Fin (b / 4))) : flipMat (b := b) F *ᵥ ones b = ones b := by
  rw [flipMat_mulVec]
  have : bsum F (ones b) = 0 := by
    simp only [bsum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [blk_dot_ones (hk4 k), zero_smul]
  rw [this, smul_zero, sub_zero]

/-- The reflection as an element of `G1`. -/
noncomputable def flipG (F : Finset (Fin (b / 4))) : G1 b :=
  ⟨⟨flipMat F, flipMat_mem F⟩, flipMat_ones F⟩

/-- The number of negative signs. -/
noncomputable def negCount (q : Fin b → ℝ) : ℕ := (univ.filter fun i => q i < 0).card

/-- The indicator of a negative sign. -/
noncomputable def ind (t : ℝ) : ℤ := if t < 0 then 1 else 0

/-- The change in the number of negative signs when only block `k` is reflected. -/
noncomputable def dlt (x : Fin b → ℝ) (k : ℕ) : ℤ :=
  ∑ i : Fin b, (if (i : ℕ) / 4 = k then
    ind (x i - 1 / 2 * (blk b k ⬝ᵥ x) * blk b k i) - ind (x i) else 0)

lemma negCount_eq (q : Fin b → ℝ) : (negCount q : ℤ) = ∑ i, ind (q i) := by
  rw [negCount, Finset.natCast_card_filter]; rfl

lemma negCount_flip (F : Finset (Fin (b / 4))) (x : Fin b → ℝ) :
    (negCount (flipMat F *ᵥ x) : ℤ) = negCount x + ∑ k ∈ F, dlt x k := by
  rw [negCount_eq, negCount_eq]
  simp only [dlt]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hMx : (flipMat F *ᵥ x) i = x i - 1 / 2 * ∑ k ∈ F, (blk b k ⬝ᵥ x) * blk b k i := by
    rw [flipMat_mulVec]; simp [bsum, Finset.sum_apply]
  rw [hMx]
  by_cases hex : ∃ k ∈ F, ((k : Fin (b / 4)) : ℕ) = (i : ℕ) / 4
  · obtain ⟨k₀, hk₀, hk₀i⟩ := hex
    have h1 : ∑ k ∈ F, (blk b k ⬝ᵥ x) * blk b k i = (blk b k₀ ⬝ᵥ x) * blk b k₀ i := by
      rw [Finset.sum_eq_single_of_mem k₀ hk₀]
      intro k _ hne
      rw [blk_zero_of (fun h => hne (Fin.ext (by omega))), mul_zero]
    have h2 : ∑ k ∈ F, (if (i : ℕ) / 4 = k then
        ind (x i - 1 / 2 * (blk b k ⬝ᵥ x) * blk b k i) - ind (x i) else 0) =
          ind (x i - 1 / 2 * (blk b k₀ ⬝ᵥ x) * blk b k₀ i) - ind (x i) := by
      rw [Finset.sum_eq_single_of_mem k₀ hk₀, ite_eq_left hk₀i.symm]
      intro k _ hne
      rw [ite_eq_right (fun h => hne (Fin.ext (by omega)))]
    rw [h1, h2, ← mul_assoc]
    ring
  · simp only [not_exists, not_and] at hex
    have h1 : ∑ k ∈ F, (blk b k ⬝ᵥ x) * blk b k i = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [blk_zero_of (fun h => hex k hk h.symm), mul_zero]
    have h2 : ∑ k ∈ F, (if (i : ℕ) / 4 = k then
        ind (x i - 1 / 2 * (blk b k ⬝ᵥ x) * blk b k i) - ind (x i) else 0) = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [ite_eq_right (fun h => hex k hk h.symm)]
    rw [h1, h2]
    simp

lemma abs_ind_sub (a c : ℝ) : |ind a - ind c| ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma abs_dlt_le {k : ℕ} (hk : 4 * k + 4 ≤ b) (x : Fin b → ℝ) : |dlt x k| ≤ 4 := by
  rw [dlt]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ i : Fin b, |(if (i : ℕ) / 4 = k then
        ind (x i - 1 / 2 * (blk b k ⬝ᵥ x) * blk b k i) - ind (x i) else 0)|
      ≤ ∑ i : Fin b, (if (i : ℕ) / 4 = k then (1 : ℤ) else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · exact abs_ind_sub _ _
        · simp
    _ = 4 := by rw [sum_block hk (fun _ => (1 : ℤ))]; norm_num

lemma dlt_robust {k : ℕ} (hk : 4 * k + 4 ≤ b) (x : Fin b → ℝ)
    (h0 : |x ⟨4 * k, by omega⟩ - 2| ≤ 1 / 8) (h1 : |x ⟨4 * k + 1, by omega⟩ - 2| ≤ 1 / 8)
    (h2 : |x ⟨4 * k + 2, by omega⟩ - 2| ≤ 1 / 8) (h3 : |x ⟨4 * k + 3, by omega⟩ + 1| ≤ 1 / 8) :
    dlt x k = -1 := by
  obtain ⟨e0, e1, e2, e3⟩ := blk_four hk
  rw [dlt, sum_block hk, e0, e1, e2, e3, blk_dot_eq hk]
  set x0 := x ⟨4 * k, by omega⟩
  set x1 := x ⟨4 * k + 1, by omega⟩
  set x2 := x ⟨4 * k + 2, by omega⟩
  set x3 := x ⟨4 * k + 3, by omega⟩
  rw [abs_le] at h0 h1 h2 h3
  obtain ⟨h0a, h0b⟩ := h0
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  obtain ⟨h3a, h3b⟩ := h3
  have i0 : ind x0 = 0 := ite_eq_right (not_lt.mpr (by linarith))
  have i1 : ind x1 = 0 := ite_eq_right (not_lt.mpr (by linarith))
  have i2 : ind x2 = 0 := ite_eq_right (not_lt.mpr (by linarith))
  have i3 : ind x3 = 1 := ite_eq_left (by linarith)
  have j0 : ind (x0 - 1 / 2 * (x0 + x1 - x2 - x3) * 1) = 0 := ite_eq_right (not_lt.mpr (by linarith))
  have j1 : ind (x1 - 1 / 2 * (x0 + x1 - x2 - x3) * 1) = 0 := ite_eq_right (not_lt.mpr (by linarith))
  have j2 : ind (x2 - 1 / 2 * (x0 + x1 - x2 - x3) * -1) = 0 := ite_eq_right (not_lt.mpr (by linarith))
  have j3 : ind (x3 - 1 / 2 * (x0 + x1 - x2 - x3) * -1) = 0 := ite_eq_right (not_lt.mpr (by linarith))
  rw [i0, i1, i2, i3, j0, j1, j2, j3]
  norm_num

/-- The vector `(l/b)·1 + r·V(y)` of the kernel. -/
noncomputable def pvec (b : ℕ) (l j : ℝ) (y : Fin b → ℝ) : Fin b → ℝ :=
  fun i => l / b + √(b + j - l ^ 2 / b) * sphereVec b y i

lemma pvec_eq (l j : ℝ) (y : Fin b → ℝ) :
    pvec b l j y = (l / b) • ones b + √(b + j - l ^ 2 / b) • sphereVec b y := by
  funext i; simp [pvec, ones]

lemma pvec_mat (l j : ℝ) (A : G1 b) (y : Fin b → ℝ) :
    pvec b l j (mat A *ᵥ y) = mat A *ᵥ pvec b l j y := by
  rw [pvec_eq, pvec_eq, sphereVec_mat, mulVec_add, mulVec_smul, mulVec_smul, mat_ones]

lemma measurable_pvec (l j : ℝ) : Measurable (pvec b l j) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact measurable_const.add (measurable_const.mul ((measurable_pi_apply i).comp measurable_sphereVec))

lemma measurableSet_negCount {α : Type*} [MeasurableSpace α] {f : α → Fin b → ℝ}
    (hf : Measurable f) (s : ℕ) : MeasurableSet {x | negCount (f x) = s} :=
  (measurable_card_filter fun i => (measurable_pi_apply i).comp hf) (measurableSet_singleton s)

lemma measure_E_flip (F : Finset (Fin (b / 4))) (s : ℕ) (l j : ℝ) :
    gaussVec b {y | negCount (flipMat F *ᵥ pvec b l j y) = s} =
      gaussVec b {y | negCount (pvec b l j y) = s} := by
  have hE : MeasurableSet {y : Fin b → ℝ | negCount (pvec b l j y) = s} :=
    measurableSet_negCount (measurable_pvec l j) s
  have h1 := Measure.map_apply (μ := gaussVec b) (measurable_mulVec_left (flipG F)) hE
  rw [gauss_invariant] at h1
  rw [h1]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [show mat (flipG F) *ᵥ y = flipMat F *ᵥ y from rfl]
  rw [show flipMat F *ᵥ pvec b l j y = mat (flipG F) *ᵥ pvec b l j y from rfl, ← pvec_mat]
  rfl

end Blocks

lemma gauss_le_volume (S : Set ℝ) : gaussianReal 0 1 S ≤ volume S := by
  rw [gaussianReal_apply 0 one_ne_zero S]
  calc ∫⁻ x in S, gaussianPDF 0 1 x ≤ ∫⁻ _x in S, 1 := by
        refine lintegral_mono fun x => ?_
        simp only [gaussianPDF]
        apply ENNReal.ofReal_le_one.mpr
        rw [gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        have h1 : (√(2 * Real.pi))⁻¹ ≤ 1 := by
          apply inv_le_one_of_one_le₀
          rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
          exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
        have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have := sq_nonneg x
          linarith
        calc (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ 1 * 1 :=
              mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1
    _ = volume S := by rw [setLIntegral_const, one_mul]

lemma gauss_singleton (a : ℝ) : gaussianReal 0 1 {a} = 0 :=
  le_antisymm (le_trans (gauss_le_volume _) (by simp)) (by simp)

lemma Phi_zero : (gaussianReal 0 1).real (Set.Iio 0) = 1 / 2 := by
  have hsym : gaussianReal 0 1 (Set.Ioi 0) = gaussianReal 0 1 (Set.Iio 0) := by
    have h := gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext x
    simp
  have hIci : gaussianReal 0 1 (Set.Ici 0) = gaussianReal 0 1 (Set.Ioi 0) := by
    apply le_antisymm
    · rw [← Set.insert_Ioi]
      calc gaussianReal 0 1 (insert 0 (Set.Ioi 0)) = gaussianReal 0 1 ({0} ∪ Set.Ioi 0) := by
            rw [Set.singleton_union]
        _ ≤ gaussianReal 0 1 {0} + gaussianReal 0 1 (Set.Ioi 0) := measure_union_le _ _
        _ = gaussianReal 0 1 (Set.Ioi 0) := by rw [gauss_singleton, zero_add]
    · exact measure_mono Set.Ioi_subset_Ici_self
  have h1 := measureReal_add_measureReal_compl (μ := gaussianReal 0 1)
    (measurableSet_Iio (a := (0 : ℝ)))
  rw [Set.compl_Iio, probReal_univ] at h1
  have h2 : (gaussianReal 0 1).real (Set.Ici 0) = (gaussianReal 0 1).real (Set.Iio 0) := by
    simp only [Measure.real, hIci, hsym]
  linarith

lemma gaussReal_Ico_le {a c : ℝ} (h : a ≤ c) : (gaussianReal 0 1).real (Set.Ico a c) ≤ c - a := by
  have h2 := gauss_le_volume (Set.Ico a c)
  rw [Real.volume_Ico] at h2
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rw [ENNReal.toReal_ofReal (by linarith)] at h3
  exact h3

lemma Phi_le {θ : ℝ} (hθ : 0 ≤ θ) : (gaussianReal 0 1).real (Set.Iio θ) ≤ 1 / 2 + θ := by
  rw [← Set.Iio_union_Ico_eq_Iio hθ]
  have h1 := measureReal_union_le (μ := gaussianReal 0 1) (Set.Iio 0) (Set.Ico 0 θ)
  have h2 := gaussReal_Ico_le hθ
  rw [Phi_zero] at h1
  linarith

lemma Phi_ge {θ : ℝ} (hθ : 0 ≤ θ) : 1 / 2 - θ ≤ (gaussianReal 0 1).real (Set.Iio (-θ)) := by
  have h1 := measureReal_union_le (μ := gaussianReal 0 1) (Set.Iio (-θ)) (Set.Ico (-θ) 0)
  rw [Set.Iio_union_Ico_eq_Iio (by linarith), Phi_zero] at h1
  have h2 := gaussReal_Ico_le (show -θ ≤ 0 by linarith)
  linarith

lemma gauss_Icc_pos {a c : ℝ} (h : a < c) : 0 < gaussianReal 0 1 (Set.Icc a c) := by
  have hac := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := NNReal))
  apply pos_iff_ne_zero.mpr
  intro h0
  have h1 := hac h0
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h1
  linarith

variable {b : ℕ}

lemma cheb_half (θ : ℝ) {K : ℝ} (hK : 0 < K) (hb : 0 < b) :
    gaussVec b {y | K * √b ≤ |∑ i, ((Set.Iio θ).indicator (1 : ℝ → ℝ) (y i) -
      (gaussianReal 0 1).real (Set.Iio θ))|} ≤ ENNReal.ofReal (1 / K ^ 2) := by
  set q := (gaussianReal 0 1).real (Set.Iio θ) with hq
  set f : ℝ → ℝ := fun x => (Set.Iio θ).indicator (1 : ℝ → ℝ) x - q with hf
  have hfm : Measurable f := (measurable_const.indicator measurableSet_Iio).sub measurable_const
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1 : q ≤ 1 := by
    rw [hq, ← probReal_univ (μ := gaussianReal 0 1)]
    exact measureReal_mono (Set.subset_univ _)
  have hbd : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro x
    simp only [hf, Set.indicator_apply, Set.mem_Iio, Pi.one_apply, Set.mem_Icc]
    split_ifs <;> constructor <;> linarith
  have hL2 : MemLp f 2 (gaussianReal 0 1) :=
    MemLp.of_bound hfm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      have := hbd x; rw [Real.norm_eq_abs, abs_le]; exact ⟨this.1, this.2⟩)
  have hi1 : Integrable ((Set.Iio θ).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have h0 : ∫ x, f x ∂(gaussianReal 0 1) = 0 := by
    simp only [hf]
    rw [integral_sub hi1 (integrable_const q), integral_indicator_one measurableSet_Iio, integral_const]
    simp [hq]
  have hvar : Var[f; gaussianReal 0 1] ≤ 1 := by
    have := variance_le_sq_of_bounded (μ := gaussianReal 0 1) (Filter.Eventually.of_forall hbd)
      hfm.aemeasurable
    norm_num at this
    linarith
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hc := cheb_coord_sum (b := b) hL2 h0 (c := K * √b) (by positivity)
  refine le_trans hc (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_pow, Real.sq_sqrt hbR.le]
  calc (b : ℝ) * Var[f; gaussianReal 0 1] / (K ^ 2 * b) ≤ b * 1 / (K ^ 2 * b) := by gcongr
    _ = 1 / K ^ 2 := by field_simp

lemma sum_indicator_Iio (y : Fin b → ℝ) (θ : ℝ) :
    ∑ i, (Set.Iio θ).indicator (1 : ℝ → ℝ) (y i) = ((univ.filter fun i => y i < θ).card : ℝ) := by
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Set.indicator_apply]

lemma cheb_S1 {K : ℝ} (hK : 0 < K) (hb : 0 < b) :
    gaussVec b {y | K * √b ≤ |∑ i, y i|} ≤ ENNReal.ofReal (1 / K ^ 2) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h := cheb_coord_sum (b := b) (memLp_id_gaussianReal 2) (by simp) (c := K * √b) (by positivity)
  refine le_trans h (le_of_eq ?_)
  congr 1
  rw [variance_id_gaussianReal, mul_pow, Real.sq_sqrt hbR.le]
  field_simp
  simp

lemma cheb_S2 {K : ℝ} (hK : 0 < K) (hb : 0 < b) :
    gaussVec b {y | K * √b ≤ |∑ i, (y i ^ 2 - 1)|} ≤ ENNReal.ofReal (2 / K ^ 2) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h := cheb_coord_sum (b := b) memLp_sq_sub_one integral_sq_sub_one (c := K * √b) (by positivity)
  refine le_trans h (le_of_eq ?_)
  congr 1
  rw [variance_sq_sub_one, mul_pow, Real.sq_sqrt hbR.le]
  field_simp

/-- The small interval of every coordinate of block `k`. -/
noncomputable def boxS (b k : ℕ) (i : Fin b) : Set ℝ :=
  if (i : ℕ) / 4 = k then
    (if (i : ℕ) % 4 < 3 then Set.Icc (2 - 1 / 16) (2 + 1 / 16) else Set.Icc (-1 - 1 / 16) (-1 + 1 / 16))
  else Set.univ

/-- Block `k` is robust. -/
noncomputable def robSet (b k : ℕ) : Set (Fin b → ℝ) := Set.univ.pi (boxS b k)

/-- The probability that a block is robust (independent of `b` and `k`). -/
noncomputable def P0 : ENNReal :=
  gaussianReal 0 1 (Set.Icc (2 - 1 / 16) (2 + 1 / 16)) *
    (gaussianReal 0 1 (Set.Icc (2 - 1 / 16) (2 + 1 / 16)) *
      (gaussianReal 0 1 (Set.Icc (2 - 1 / 16) (2 + 1 / 16)) *
        gaussianReal 0 1 (Set.Icc (-1 - 1 / 16) (-1 + 1 / 16))))

lemma P0_pos : 0 < P0.toReal := by
  have h1 := gauss_Icc_pos (show (2 : ℝ) - 1 / 16 < 2 + 1 / 16 by norm_num)
  have h2 := gauss_Icc_pos (show (-1 : ℝ) - 1 / 16 < -1 + 1 / 16 by norm_num)
  have f1 : gaussianReal 0 1 (Set.Icc (2 - 1 / 16) (2 + 1 / 16)) ≠ ⊤ := measure_ne_top _ _
  have f2 : gaussianReal 0 1 (Set.Icc (-1 - 1 / 16) (-1 + 1 / 16)) ≠ ⊤ := measure_ne_top _ _
  simp only [P0, ENNReal.toReal_mul]
  have := ENNReal.toReal_pos h1.ne' f1
  have := ENNReal.toReal_pos h2.ne' f2
  positivity

lemma P0_le_one : P0.toReal ≤ 1 := by
  have hle : ∀ S : Set ℝ, (gaussianReal 0 1 S).toReal ≤ 1 := fun S => by
    have := prob_le_one (μ := gaussianReal 0 1) (s := S)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have h0 : ∀ S : Set ℝ, 0 ≤ (gaussianReal 0 1 S).toReal := fun S => ENNReal.toReal_nonneg
  simp only [P0, ENNReal.toReal_mul]
  have a := hle (Set.Icc (2 - 1 / 16) (2 + 1 / 16))
  have c := hle (Set.Icc (-1 - 1 / 16) (-1 + 1 / 16))
  have a0 := h0 (Set.Icc (2 - 1 / 16) (2 + 1 / 16))
  have c0 := h0 (Set.Icc (-1 - 1 / 16) (-1 + 1 / 16))
  have h3 : (gaussianReal 0 1 (Set.Icc (2 - 1 / 16) (2 + 1 / 16))).toReal *
      (gaussianReal 0 1 (Set.Icc (-1 - 1 / 16) (-1 + 1 / 16))).toReal ≤ 1 := by nlinarith
  have h4 : (gaussianReal 0 1 (Set.Icc (2 - 1 / 16) (2 + 1 / 16))).toReal *
      ((gaussianReal 0 1 (Set.Icc (2 - 1 / 16) (2 + 1 / 16))).toReal *
      (gaussianReal 0 1 (Set.Icc (-1 - 1 / 16) (-1 + 1 / 16))).toReal) ≤ 1 := by nlinarith
  nlinarith

lemma boxS_of_val {k c : ℕ} (i : Fin b) (hi : (i : ℕ) = 4 * k + c) (hc : c < 4) :
    boxS b k i = if c < 3 then Set.Icc (2 - 1 / 16) (2 + 1 / 16)
      else Set.Icc (-1 - 1 / 16) (-1 + 1 / 16) := by
  have h1 : (i : ℕ) / 4 = k := by omega
  have h2 : (i : ℕ) % 4 = c := by omega
  simp only [boxS]
  rw [ite_eq_left h1, h2]

lemma measurableSet_robSet (k : ℕ) : MeasurableSet (robSet b k) := by
  refine MeasurableSet.univ_pi fun i => ?_
  unfold boxS
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Icc
  · exact MeasurableSet.univ

lemma measure_robSet {k : ℕ} (hk : 4 * k + 4 ≤ b) : gaussVec b (robSet b k) = P0 := by
  rw [robSet, Measure.pi_pi]
  have h : ∀ i : Fin b, gaussianReal 0 1 (boxS b k i) =
      if (i : ℕ) / 4 = k then gaussianReal 0 1 (boxS b k i) else 1 := by
    intro i
    split_ifs with hi
    · rfl
    · simp only [boxS, ite_eq_right hi, measure_univ]
  rw [Finset.prod_congr rfl fun i _ => h i, prod_block hk (fun i => gaussianReal 0 1 (boxS b k i))]
  rw [boxS_of_val (k := k) (c := 0) ⟨4 * k, by omega⟩ rfl (by norm_num),
    boxS_of_val (k := k) (c := 1) ⟨4 * k + 1, by omega⟩ rfl (by norm_num),
    boxS_of_val (k := k) (c := 2) ⟨4 * k + 2, by omega⟩ rfl (by norm_num),
    boxS_of_val (k := k) (c := 3) ⟨4 * k + 3, by omega⟩ rfl (by norm_num)]
  norm_num [P0]

lemma mem_robSet {k : ℕ} (hk : 4 * k + 4 ≤ b) {y : Fin b → ℝ} (h : y ∈ robSet b k) :
    |y ⟨4 * k, by omega⟩ - 2| ≤ 1 / 16 ∧ |y ⟨4 * k + 1, by omega⟩ - 2| ≤ 1 / 16 ∧
      |y ⟨4 * k + 2, by omega⟩ - 2| ≤ 1 / 16 ∧ |y ⟨4 * k + 3, by omega⟩ + 1| ≤ 1 / 16 := by
  have hm := Set.mem_univ_pi.mp h
  have e0 := hm ⟨4 * k, by omega⟩
  have e1 := hm ⟨4 * k + 1, by omega⟩
  have e2 := hm ⟨4 * k + 2, by omega⟩
  have e3 := hm ⟨4 * k + 3, by omega⟩
  rw [boxS_of_val (k := k) (c := 0) _ rfl (by norm_num)] at e0
  rw [boxS_of_val (k := k) (c := 1) _ rfl (by norm_num)] at e1
  rw [boxS_of_val (k := k) (c := 2) _ rfl (by norm_num)] at e2
  rw [boxS_of_val (k := k) (c := 3) _ rfl (by norm_num)] at e3
  norm_num only [Set.mem_Icc] at e0 e1 e2 e3
  refine ⟨abs_le.mpr ⟨by linarith [e0.1], by linarith [e0.2]⟩,
    abs_le.mpr ⟨by linarith [e1.1], by linarith [e1.2]⟩,
    abs_le.mpr ⟨by linarith [e2.1], by linarith [e2.2]⟩,
    abs_le.mpr ⟨by linarith [e3.1], by linarith [e3.2]⟩⟩

open Classical in
/-- The number of robust blocks. -/
noncomputable def robCount (y : Fin b → ℝ) : ℕ :=
  (univ.filter fun k : Fin (b / 4) => y ∈ robSet b k).card

lemma robCount_eq (y : Fin b → ℝ) :
    (robCount y : ℝ) = ∑ k : Fin (b / 4), (robSet b k).indicator (1 : (Fin b → ℝ) → ℝ) y := by
  classical
  rw [robCount, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Set.indicator_apply]

lemma robCount_large (hb : 4 ≤ b) :
    P0.toReal / 2 ≤ (gaussVec b).real
      {y | P0.toReal * (b / 4 : ℕ) / 2 ≤ (robCount y : ℝ)} := by
  set p := P0.toReal with hp
  set m := b / 4 with hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ b / 4)
  have hp0 : 0 < p := P0_pos
  set E := {y : Fin b → ℝ | p * m / 2 ≤ (robCount y : ℝ)} with hE
  have hXm : ∀ y : Fin b → ℝ, (robCount y : ℝ) ≤ m := by
    intro y
    have : robCount y ≤ m := by
      classical
      unfold robCount
      exact le_trans (Finset.card_filter_le _ _) (by simp [hm])
    exact_mod_cast this
  have hmeasX : Measurable fun y : Fin b → ℝ => (robCount y : ℝ) := by
    have : (fun y : Fin b → ℝ => (robCount y : ℝ)) =
        fun y => ∑ k : Fin (b / 4), (robSet b k).indicator (1 : (Fin b → ℝ) → ℝ) y := by
      funext y; exact robCount_eq y
    rw [this]
    exact Finset.measurable_sum _ fun k _ => measurable_const.indicator (measurableSet_robSet k)
  have hEm : MeasurableSet E := measurableSet_le measurable_const hmeasX
  have hint : ∀ k : Fin (b / 4), Integrable ((robSet b k).indicator (1 : (Fin b → ℝ) → ℝ)) (gaussVec b) :=
    fun k => (integrable_const (1 : ℝ)).indicator (measurableSet_robSet k)
  have hEX : ∫ y, (robCount y : ℝ) ∂(gaussVec b) = m * p := by
    simp_rw [robCount_eq]
    rw [integral_finsetSum _ fun k _ => hint k]
    have : ∀ k : Fin (b / 4), ∫ y, (robSet b k).indicator (1 : (Fin b → ℝ) → ℝ) y ∂(gaussVec b) = p := by
      intro k
      rw [integral_indicator_one (measurableSet_robSet k), Measure.real, measure_robSet (by have := k.2; omega)]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm]
  have hbound : ∀ y, (robCount y : ℝ) ≤ p * m / 2 + m * E.indicator (1 : (Fin b → ℝ) → ℝ) y := by
    intro y
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
      have := hXm y
      have : 0 ≤ p * m / 2 := by positivity
      linarith
    · rw [Set.indicator_of_notMem hy, mul_zero, add_zero]
      simp only [hE, Set.mem_ofPred_eq, not_le] at hy
      linarith
  have hiE : Integrable (E.indicator (1 : (Fin b → ℝ) → ℝ)) (gaussVec b) :=
    (integrable_const (1 : ℝ)).indicator hEm
  have hint2 : Integrable (fun y => p * m / 2 + m * E.indicator (1 : (Fin b → ℝ) → ℝ) y) (gaussVec b) :=
    (integrable_const _).add (hiE.const_mul _)
  have hintX : Integrable (fun y : Fin b → ℝ => (robCount y : ℝ)) (gaussVec b) := by
    refine Integrable.of_bound hmeasX.aestronglyMeasurable m (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hXm y
  have hmono := integral_mono hintX hint2 hbound
  rw [hEX, integral_add (integrable_const _) (hiE.const_mul _),
    integral_const, integral_const_mul, integral_indicator_one hEm, probReal_univ, one_smul] at hmono
  have hmpos : (0 : ℝ) < m := by linarith
  by_contra hcon
  rw [not_le] at hcon
  have : (m : ℝ) * (gaussVec b).real E < m * (p / 2) := mul_lt_mul_of_pos_left hcon hmpos
  nlinarith

lemma sum_sq_centered (y : Fin b → ℝ) (hb : 0 < b) :
    ∑ i, (y i - (∑ i', y i') / b) ^ 2 = ∑ i, y i ^ 2 - (∑ i, y i) ^ 2 / b := by
  have hbR : (b : ℝ) ≠ 0 := by positivity
  have h : ∀ i, (y i - (∑ i', y i') / b) ^ 2 =
      y i ^ 2 - (2 * (∑ i', y i') / b) * y i + ((∑ i', y i') / b) ^ 2 := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => h i]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma det_lemma (hb : 0 < b) {K K₀ l j : ℝ} (hK : 0 < K) (hK₀ : 0 < K₀) (y : Fin b → ℝ)
    (hS1 : |∑ i, y i| < K * √b) (hS2 : |∑ i, (y i ^ 2 - 1)| < K * √b)
    (hl : |l| ≤ K₀ * √b) (hj : |j| ≤ K₀ * √b)
    (hbig1 : K * √b + K ^ 2 ≤ b / 300) (hbig2 : K₀ * √b + K₀ ^ 2 ≤ b / 300)
    (hbig3 : 40 * (K₀ + 2 * K) ≤ √b) :
    (∀ i, |pvec b l j y i - y i| ≤ |y i| / 100 + 1 / 40) ∧
    (∀ i, y i < -(2 * (K₀ + 2 * K) / √b) → pvec b l j y i < 0) ∧
    (∀ i, pvec b l j y i < 0 → y i < 2 * (K₀ + 2 * K) / √b) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  set s := √(b : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hbR
  have hss : s ^ 2 = b := Real.sq_sqrt hbR.le
  set S1 := ∑ i, y i with hS1def
  set R2 := ∑ i', (y i' - S1 / b) ^ 2 with hR2def
  have hR2 : R2 = ∑ i, y i ^ 2 - S1 ^ 2 / b := sum_sq_centered y hb
  have hsq : ∑ i, (y i ^ 2 - 1) = ∑ i, y i ^ 2 - b := by simp [Finset.sum_sub_distrib]
  have hS1sq : S1 ^ 2 / b ≤ K ^ 2 := by
    rw [div_le_iff₀ hbR]
    have h1 : |S1| ^ 2 ≤ (K * s) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hS1.le 2
    rw [sq_abs, mul_pow, hss] at h1
    linarith
  have hS1sq0 : 0 ≤ S1 ^ 2 / b := by positivity
  have hR2b : |R2 - b| ≤ b / 300 := by
    rw [hR2]
    have h1 := abs_lt.mp hS2
    rw [hsq] at h1
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2]
  set ρ2 := (b : ℝ) + j - l ^ 2 / b with hρ2
  have hl2 : l ^ 2 / b ≤ K₀ ^ 2 := by
    rw [div_le_iff₀ hbR]
    have h1 : |l| ^ 2 ≤ (K₀ * s) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs, mul_pow, hss] at h1
    linarith
  have hl20 : 0 ≤ l ^ 2 / b := by positivity
  have hρ2b : |ρ2 - b| ≤ b / 300 := by
    rw [abs_le] at hj ⊢
    constructor <;> nlinarith [hj.1, hj.2]
  have hR2pos : (299 / 300) * (b : ℝ) ≤ R2 := by rw [abs_le] at hR2b; linarith
  have hρ2pos : (299 / 300) * (b : ℝ) ≤ ρ2 := by rw [abs_le] at hρ2b; linarith
  set R := √R2 with hR
  set ρ := √ρ2 with hρ
  have hR0 : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hRR : R ^ 2 = R2 := Real.sq_sqrt (by linarith)
  have hρρ : ρ ^ 2 = ρ2 := Real.sq_sqrt (by linarith)
  -- |ρ − R| ≤ R/100
  have hdiff : |ρ - R| ≤ R / 100 := by
    have h1 : |ρ - R| * (ρ + R) = |ρ ^ 2 - R ^ 2| := by
      rw [← abs_of_pos (by linarith : 0 < ρ + R), ← abs_mul]
      congr 1; ring
    have h2 : |ρ ^ 2 - R ^ 2| ≤ 2 * b / 300 := by
      rw [hRR, hρρ]
      rw [abs_le] at hR2b hρ2b ⊢
      constructor <;> linarith [hR2b.1, hR2b.2, hρ2b.1, hρ2b.2]
    have h3 : |ρ - R| * R ≤ |ρ - R| * (ρ + R) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h4 : |ρ - R| * R ≤ R / 100 * R := by
      have : 2 * (b : ℝ) / 300 ≤ R / 100 * R := by nlinarith
      linarith
    exact le_of_mul_le_mul_right h4 hR0
  set lam := ρ / R with hlam
  have hlam1 : |lam - 1| ≤ 1 / 100 := by
    rw [hlam, show ρ / R - 1 = (ρ - R) / R by field_simp, abs_div, abs_of_pos hR0,
      div_le_iff₀ hR0]
    linarith
  have hlam0 : 99 / 100 ≤ lam := by rw [abs_le] at hlam1; linarith
  have hlam2 : lam ≤ 2 := by rw [abs_le] at hlam1; linarith
  set e := l / b - lam * (S1 / b) with he
  have hpv : ∀ i, pvec b l j y i = lam * y i + e := by
    intro i
    show l / b + ρ * ((y i - S1 / b) / R) = lam * y i + e
    rw [he, hlam]
    ring
  have hKK : 0 < K₀ + 2 * K := by linarith
  set X := (K₀ + 2 * K) / s with hX
  have hX0 : 0 < X := by positivity
  have he1 : |e| ≤ X := by
    have h1 : |l / b| ≤ K₀ / s := by
      rw [abs_div, abs_of_pos hbR, div_le_div_iff₀ hbR hs0, ← hss]
      calc |l| * s ≤ (K₀ * s) * s := mul_le_mul_of_nonneg_right hl hs0.le
        _ = K₀ * s ^ 2 := by ring
    have h3 : |S1| / b ≤ K / s := by
      rw [div_le_div_iff₀ hbR hs0, ← hss]
      calc |S1| * s ≤ (K * s) * s := mul_le_mul_of_nonneg_right hS1.le hs0.le
        _ = K * s ^ 2 := by ring
    have h2 : |lam * (S1 / b)| ≤ 2 * K / s := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < lam), abs_div, abs_of_pos hbR]
      calc lam * (|S1| / b) ≤ 2 * (K / s) := mul_le_mul hlam2 h3 (by positivity) (by norm_num)
        _ = 2 * K / s := by ring
    calc |e| = |l / b - lam * (S1 / b)| := rfl
      _ ≤ |l / b| + |lam * (S1 / b)| := abs_sub _ _
      _ ≤ K₀ / s + 2 * K / s := add_le_add h1 h2
      _ = X := by rw [hX]; ring
  have he40 : |e| ≤ 1 / 40 := by
    refine le_trans he1 ?_
    rw [hX, div_le_div_iff₀ hs0 (by norm_num)]
    linarith
  have hlX : 99 / 100 * (2 * X) ≤ lam * (2 * X) := mul_le_mul_of_nonneg_right hlam0 (by positivity)
  have h2X : 2 * (K₀ + 2 * K) / s = 2 * X := by rw [hX]; ring
  refine ⟨fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hpv]
    have h1 : |lam * y i + e - y i| ≤ |lam - 1| * |y i| + |e| := by
      calc |lam * y i + e - y i| = |(lam - 1) * y i + e| := by ring_nf
        _ ≤ |(lam - 1) * y i| + |e| := abs_add_le _ _
        _ = |lam - 1| * |y i| + |e| := by rw [abs_mul]
    have h2 : |lam - 1| * |y i| ≤ 1 / 100 * |y i| := mul_le_mul_of_nonneg_right hlam1 (abs_nonneg _)
    linarith
  · rw [hpv]
    rw [h2X] at hi
    have h1 : e ≤ X := le_trans (le_abs_self e) he1
    have h2 : lam * y i < lam * (-(2 * X)) := mul_lt_mul_of_pos_left hi (by linarith)
    have h3 : lam * (-(2 * X)) = -(lam * (2 * X)) := by ring
    linarith
  · rw [hpv] at hi
    rw [h2X]
    have h1 : -e ≤ X := le_trans (neg_le_abs e) he1
    by_contra hcon
    rw [not_lt] at hcon
    have h4 : lam * (2 * X) ≤ lam * y i := mul_le_mul_of_nonneg_left hcon (by linarith)
    linarith

section Assemble
variable {b : ℕ}

lemma real_le_of_le_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α} {r : ℝ}
    (hr : 0 ≤ r) (h : μ S ≤ ENNReal.ofReal r) : μ.real S ≤ r := by
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hr] at h1
  exact h1

lemma measurable_robCount : Measurable fun y : Fin b → ℝ => (robCount y : ℝ) := by
  have : (fun y : Fin b → ℝ => (robCount y : ℝ)) =
      fun y => ∑ k : Fin (b / 4), (robSet b k).indicator (1 : (Fin b → ℝ) → ℝ) y := by
    funext y; exact robCount_eq y
  rw [this]
  exact Finset.measurable_sum _ fun k _ => measurable_const.indicator (measurableSet_robSet k)

lemma negCount_near (hb : 0 < b) {K K₀ l j : ℝ} (hK : 0 < K) (hK₀ : 0 < K₀) (y : Fin b → ℝ)
    (h3 : |∑ i, ((Set.Iio (2 * (K₀ + 2 * K) / √b)).indicator (1 : ℝ → ℝ) (y i) -
      (gaussianReal 0 1).real (Set.Iio (2 * (K₀ + 2 * K) / √b)))| < K * √b)
    (h4 : |∑ i, ((Set.Iio (-(2 * (K₀ + 2 * K) / √b))).indicator (1 : ℝ → ℝ) (y i) -
      (gaussianReal 0 1).real (Set.Iio (-(2 * (K₀ + 2 * K) / √b))))| < K * √b)
    (hii : ∀ i, y i < -(2 * (K₀ + 2 * K) / √b) → pvec b l j y i < 0)
    (hiii : ∀ i, pvec b l j y i < 0 → y i < 2 * (K₀ + 2 * K) / √b) :
    |(negCount (pvec b l j y) : ℝ) - b / 2| ≤ (5 * K + 2 * K₀) * √b := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hs0 : 0 < √(b : ℝ) := Real.sqrt_pos.mpr hbR
  have hss : √(b : ℝ) ^ 2 = b := Real.sq_sqrt hbR.le
  set θ := 2 * (K₀ + 2 * K) / √b with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hbθ : (b : ℝ) * θ = 2 * (K₀ + 2 * K) * √b := by
    rw [hθ, mul_div_assoc', mul_comm (b : ℝ), mul_div_assoc, Real.div_sqrt]
  have hup : (negCount (pvec b l j y) : ℝ) ≤ ((univ.filter fun i => y i < θ).card : ℝ) := by
    have : negCount (pvec b l j y) ≤ (univ.filter fun i => y i < θ).card :=
      Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => hiii i hi)
    exact_mod_cast this
  have hlow : ((univ.filter fun i => y i < -θ).card : ℝ) ≤ (negCount (pvec b l j y) : ℝ) := by
    have : (univ.filter fun i => y i < -θ).card ≤ negCount (pvec b l j y) :=
      Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => hii i hi)
    exact_mod_cast this
  rw [Finset.sum_sub_distrib, sum_indicator_Iio, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h3 h4
  have hP1 := mul_le_mul_of_nonneg_left (Phi_le hθ0) hbR.le
  have hP2 := mul_le_mul_of_nonneg_left (Phi_ge hθ0) hbR.le
  rw [abs_lt] at h3 h4
  rw [abs_le]
  constructor
  · nlinarith [h4.1, hP2, hlow, hbθ]
  · nlinarith [h3.2, hP1, hup, hbθ]

lemma near_of_close {pz yz z : ℝ} (hz : |z| ≤ 2) (h1 : |yz - z| ≤ 1 / 16)
    (h2 : |pz - yz| ≤ |yz| / 100 + 1 / 40) : |pz - z| ≤ 1 / 8 := by
  have hy : |yz| ≤ 2 + 1 / 16 := by
    calc |yz| = |(yz - z) + z| := by ring_nf
      _ ≤ |yz - z| + |z| := abs_add_le _ _
      _ ≤ 1 / 16 + 2 := add_le_add h1 hz
      _ = 2 + 1 / 16 := by ring
  calc |pz - z| = |(pz - yz) + (yz - z)| := by ring_nf
    _ ≤ |pz - yz| + |yz - z| := abs_add_le _ _
    _ ≤ (|yz| / 100 + 1 / 40) + 1 / 16 := add_le_add h2 h1
    _ ≤ 1 / 8 := by linarith

lemma dlt_of_rob {k : ℕ} (hk : 4 * k + 4 ≤ b) (y x : Fin b → ℝ) (hy : y ∈ robSet b k)
    (hc : ∀ i, |x i - y i| ≤ |y i| / 100 + 1 / 40) : dlt x k = -1 := by
  obtain ⟨r0, r1, r2, r3⟩ := mem_robSet hk hy
  apply dlt_robust hk x
  · exact near_of_close (by norm_num) r0 (hc _)
  · exact near_of_close (by norm_num) r1 (hc _)
  · exact near_of_close (by norm_num) r2 (hc _)
  · have r3' : |y ⟨4 * k + 3, by omega⟩ - (-1)| ≤ 1 / 16 := by rw [sub_neg_eq_add]; exact r3
    have := near_of_close (by norm_num) r3' (hc _)
    rwa [sub_neg_eq_add] at this

open Classical in
lemma avg_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type*} [Fintype ι]
    (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (Good : Set Ω) (hG : MeasurableSet Good)
    (β : ℝ) (hpt : ∀ ω ∈ Good, β ≤ ((univ.filter fun i => ω ∈ E i).card : ℝ)) :
    ENNReal.ofReal β * μ Good ≤ ∑ i, μ (E i) := by
  rw [← lintegral_indicator_const hG]
  have h1 : ∫⁻ ω, ∑ i, (E i).indicator (1 : Ω → ENNReal) ω ∂μ = ∑ i, μ (E i) := by
    rw [lintegral_finsetSum _ fun i _ => (measurable_one.indicator (hE i))]
    exact Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hE i)
  rw [← h1]
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω ∈ Good
  · rw [Set.indicator_of_mem hω]
    have h2 : ∑ i, (E i).indicator (1 : Ω → ENNReal) ω = ((univ.filter fun i => ω ∈ E i).card : ENNReal) := by
      simp only [Set.indicator_apply, Pi.one_apply]
      rw [Finset.sum_boole]
    rw [h2]
    exact ENNReal.ofReal_le_of_le_toReal (by rw [ENNReal.toReal_natCast]; exact hpt ω hω)
  · rw [Set.indicator_of_notMem hω]
    simp

end Assemble

set_option maxHeartbeats 4000000 in
open Classical in
theorem latticeLowerBound : LatticeLowerBound := by
  intro K₀ C hK₀ hC
  set p := P0.toReal with hp
  have hp0 : 0 < p := P0_pos
  have hp1 : p ≤ 1 := P0_le_one
  set K : ℝ := 40 / p with hKdef
  have hK : 0 < K := by positivity
  set K' : ℝ := 5 * K + 2 * K₀ with hK'
  have hsp : 0 < √p := Real.sqrt_pos.mpr hp0
  set A : ℝ := 4 * (K' + C + 2) / √p with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨c₁, hc₁, n₁, hn₁, hcoin⟩ := coin_core hA0
  set T : ℝ := 600 * (K + K₀ + 1) + 40 * (K₀ + 2 * K) + 16 * n₁ / p + 8 with hT
  have hT1 : 0 ≤ 600 * (K + K₀ + 1) := by positivity
  have hT2 : 0 ≤ 40 * (K₀ + 2 * K) := by positivity
  have hT3 : 0 ≤ 16 * (n₁ : ℝ) / p := by positivity
  have hT0 : 0 ≤ T := by positivity
  refine ⟨3 * p * c₁ / 16, by positivity, ⌈T ^ 2⌉₊ + 8, ?_⟩
  intro b hb s hs l j hl hj
  have hb8 : 8 ≤ b := by omega
  have hb0 : 0 < b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hb8R : (8 : ℝ) ≤ b := by exact_mod_cast hb8
  set t := √(b : ℝ) with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr hbR
  have htt : t ^ 2 = b := Real.sq_sqrt hbR.le
  have hTt : T ≤ t := by
    have h1 : T ^ 2 ≤ (b : ℝ) := by
      have := Nat.le_ceil (T ^ 2)
      have h2 : ((⌈T ^ 2⌉₊ : ℕ) : ℝ) ≤ b := by exact_mod_cast (by omega : ⌈T ^ 2⌉₊ ≤ b)
      linarith
    calc T = √(T ^ 2) := (Real.sqrt_sq hT0).symm
      _ ≤ t := Real.sqrt_le_sqrt h1
  have ht8 : 8 ≤ t := by linarith
  have hbig1 : K * t + K ^ 2 ≤ b / 300 := by
    have h600 : 600 * (K + 1) ≤ t := by nlinarith
    rw [← htt]
    nlinarith [mul_nonneg (sub_nonneg.2 h600) ht0.le, mul_nonneg hK.le (sub_nonneg.2 (show K ≤ t by linarith))]
  have hbig2 : K₀ * t + K₀ ^ 2 ≤ b / 300 := by
    have h600 : 600 * (K₀ + 1) ≤ t := by nlinarith
    rw [← htt]
    nlinarith [mul_nonneg (sub_nonneg.2 h600) ht0.le, mul_nonneg hK₀.le (sub_nonneg.2 (show K₀ ≤ t by linarith))]
  have hbig3 : 40 * (K₀ + 2 * K) ≤ t := by linarith
  have hbn : (n₁ : ℝ) ≤ p * b / 16 := by
    have h1 : 16 * (n₁ : ℝ) / p ≤ t := by linarith
    have h2 : t ≤ (b : ℝ) := by nlinarith
    have h3 : 16 * (n₁ : ℝ) / p ≤ b := le_trans h1 h2
    rw [div_le_iff₀ hp0] at h3
    linarith
  set m := b / 4 with hm
  have hm8 : (b : ℝ) / 8 ≤ m := by
    have h1 : b ≤ 4 * m + 3 := by omega
    have h2 : (b : ℝ) ≤ 4 * m + 3 := by exact_mod_cast h1
    linarith
  have hm4 : (m : ℝ) ≤ b / 4 := by
    have h1 : 4 * m ≤ b := by omega
    have h2 : ((4 * m : ℕ) : ℝ) ≤ b := by exact_mod_cast h1
    push_cast at h2
    linarith
  set θ := 2 * (K₀ + 2 * K) / t with hθ
  set B1 := {y : Fin b → ℝ | K * t ≤ |∑ i, y i|} with hB1
  set B2 := {y : Fin b → ℝ | K * t ≤ |∑ i, (y i ^ 2 - 1)|} with hB2
  set B3 := {y : Fin b → ℝ | K * t ≤ |∑ i, ((Set.Iio θ).indicator (1 : ℝ → ℝ) (y i) -
    (gaussianReal 0 1).real (Set.Iio θ))|} with hB3
  set B4 := {y : Fin b → ℝ | K * t ≤ |∑ i, ((Set.Iio (-θ)).indicator (1 : ℝ → ℝ) (y i) -
    (gaussianReal 0 1).real (Set.Iio (-θ)))|} with hB4
  set Bad := B1 ∪ B2 ∪ B3 ∪ B4 with hBad
  have mB1 : MeasurableSet B1 := measurableSet_le measurable_const
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).abs
  have mB2 : MeasurableSet B2 := measurableSet_le measurable_const
    (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).pow_const 2).sub measurable_const).abs
  have mB3 : MeasurableSet B3 := measurableSet_le measurable_const
    (Finset.measurable_sum _ fun i _ => ((measurable_const.indicator measurableSet_Iio).comp
      (measurable_pi_apply i)).sub measurable_const).abs
  have mB4 : MeasurableSet B4 := measurableSet_le measurable_const
    (Finset.measurable_sum _ fun i _ => ((measurable_const.indicator measurableSet_Iio).comp
      (measurable_pi_apply i)).sub measurable_const).abs
  have mBad : MeasurableSet Bad := ((mB1.union mB2).union mB3).union mB4
  have hP1 : (gaussVec b).real B1 ≤ 1 / K ^ 2 := real_le_of_le_ofReal (by positivity) (cheb_S1 hK hb0)
  have hP2 : (gaussVec b).real B2 ≤ 2 / K ^ 2 := real_le_of_le_ofReal (by positivity) (cheb_S2 hK hb0)
  have hP3 : (gaussVec b).real B3 ≤ 1 / K ^ 2 :=
    real_le_of_le_ofReal (by positivity) (cheb_half θ hK hb0)
  have hP4 : (gaussVec b).real B4 ≤ 1 / K ^ 2 :=
    real_le_of_le_ofReal (by positivity) (cheb_half (-θ) hK hb0)
  have hPBad : (gaussVec b).real Bad ≤ 5 / K ^ 2 := by
    have u1 := measureReal_union_le (μ := gaussVec b) (B1 ∪ B2 ∪ B3) B4
    have u2 := measureReal_union_le (μ := gaussVec b) (B1 ∪ B2) B3
    have u3 := measureReal_union_le (μ := gaussVec b) B1 B2
    have : (5 : ℝ) / K ^ 2 = 1 / K ^ 2 + 2 / K ^ 2 + 1 / K ^ 2 + 1 / K ^ 2 := by ring
    linarith
  set Fall : Finset (Fin (b / 4)) := univ with hFall
  set Bad' := (fun y => flipMat Fall *ᵥ y) ⁻¹' Bad with hBad'
  have mBad' : MeasurableSet Bad' := (measurable_mulVec_left (flipG Fall)) mBad
  have hPBad' : (gaussVec b).real Bad' = (gaussVec b).real Bad := by
    have h1 := Measure.map_apply (μ := gaussVec b) (measurable_mulVec_left (flipG Fall)) mBad
    rw [gauss_invariant] at h1
    simp only [Measure.real]
    rw [h1]
    rfl
  set robC := {y : Fin b → ℝ | p * (b / 4 : ℕ) / 2 ≤ (robCount y : ℝ)} with hrobC
  have mrobC : MeasurableSet robC := measurableSet_le measurable_const measurable_robCount
  have hProb : p / 2 ≤ (gaussVec b).real robC := robCount_large (by omega)
  set Good := robC ∩ Badᶜ ∩ Bad'ᶜ with hGood
  have mGood : MeasurableSet Good := (mrobC.inter mBad.compl).inter mBad'.compl
  have hPGood : p / 4 ≤ (gaussVec b).real Good := by
    have hsub : robC ⊆ Good ∪ Bad ∪ Bad' := by
      intro y hy
      by_cases h1 : y ∈ Bad
      · exact Or.inl (Or.inr h1)
      · by_cases h2 : y ∈ Bad'
        · exact Or.inr h2
        · exact Or.inl (Or.inl ⟨⟨hy, h1⟩, h2⟩)
    have u1 := measureReal_mono (μ := gaussVec b) hsub
    have u2 := measureReal_union_le (μ := gaussVec b) (Good ∪ Bad) Bad'
    have u3 := measureReal_union_le (μ := gaussVec b) Good Bad
    have hK2 : 5 / K ^ 2 = p ^ 2 / 320 := by rw [hKdef]; field_simp; ring
    have hK3 : p ^ 2 / 160 ≤ p / 4 := by nlinarith
    rw [hK2] at hPBad
    linarith
  set β : ℝ := 3 / 4 * (c₁ / t) * 2 ^ m with hβ
  have hβ0 : 0 ≤ β := by positivity
  set E : (Fin m → Bool) → Set (Fin b → ℝ) := fun ε =>
    {y | negCount (flipMat (univ.filter fun k => ε k = true) *ᵥ pvec b l j y) = s} with hE
  have hpt : ∀ y ∈ Good, β ≤ ((univ.filter fun ε => y ∈ E ε).card : ℝ) := by
    intro y hy
    obtain ⟨⟨hyR, hyB⟩, hyB'⟩ := hy
    simp only [hBad, Set.mem_compl_iff, Set.mem_union, not_or] at hyB
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hyB
    simp only [hBad', Set.mem_compl_iff, Set.mem_preimage, hBad, Set.mem_union, not_or] at hyB'
    obtain ⟨⟨⟨n1', n2'⟩, n3'⟩, n4'⟩ := hyB'
    set y' := flipMat Fall *ᵥ y with hy'
    simp only [hB1, hB2, hB3, hB4, Set.mem_ofPred_eq, not_le] at n1 n2 n3 n4 n1' n2' n3' n4'
    obtain ⟨dc, d2, d3⟩ := det_lemma hb0 hK hK₀ y n1 n2 hl hj hbig1 hbig2 hbig3
    obtain ⟨-, d2', d3'⟩ := det_lemma hb0 hK hK₀ y' n1' n2' hl hj hbig1 hbig2 hbig3
    have hN := negCount_near hb0 hK hK₀ y n3 n4 d2 d3
    have hN' := negCount_near hb0 hK hK₀ y' n3' n4' d2' d3'
    have hpy' : pvec b l j y' = flipMat Fall *ᵥ pvec b l j y := pvec_mat l j (flipG Fall) y
    set G := univ.filter fun k : Fin m => y ∈ robSet b k with hGdef
    have hgR : p * m / 2 ≤ (G.card : ℝ) := hyR
    have hΔG : ∀ k ∈ G, dlt (pvec b l j y) k = -1 := fun k hk =>
      dlt_of_rob (hk4 k) y (pvec b l j y) (Finset.mem_filter.mp hk).2 dc
    have hgpos : p * b / 16 ≤ (G.card : ℝ) := by
      have : p * (b / 8) / 2 ≤ p * m / 2 := by
        have := mul_le_mul_of_nonneg_left hm8 hp0.le
        linarith
      linarith
    have hn1g : n₁ ≤ G.card := by
      have : (n₁ : ℝ) ≤ G.card := by linarith
      exact_mod_cast this
    have hg0 : (0 : ℝ) < G.card := by
      have : (0 : ℝ) < p * b / 16 := by positivity
      linarith
    have hgle : (G.card : ℝ) ≤ b := by
      have h1 : G.card ≤ m := by
        calc G.card ≤ (univ : Finset (Fin m)).card := Finset.card_le_univ G
          _ = m := by simp
      have h2 : (G.card : ℝ) ≤ m := by exact_mod_cast h1
      linarith
    have hsumZ : (negCount (pvec b l j y) : ℤ) + ∑ k : Fin m, dlt (pvec b l j y) k =
        negCount (pvec b l j y') := by
      rw [hpy', negCount_flip Fall (pvec b l j y)]
    have hsumR : (negCount (pvec b l j y) : ℝ) + ∑ k : Fin m, (dlt (pvec b l j y) k : ℝ) =
        negCount (pvec b l j y') := by
      exact_mod_cast hsumZ
    have hsm : 4 * √(m : ℝ) ≤ 2 * t := by
      have h1 : √(m : ℝ) ≤ t / 2 := by
        calc √(m : ℝ) ≤ √((t / 2) ^ 2) := Real.sqrt_le_sqrt (by rw [div_pow, htt]; linarith)
          _ = t / 2 := Real.sqrt_sq (by positivity)
      linarith
    have hsg : √p * t / 4 ≤ √(G.card : ℝ) := by
      calc √p * t / 4 = √((√p * t / 4) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √(G.card : ℝ) := Real.sqrt_le_sqrt (by
            rw [div_pow, mul_pow, Real.sq_sqrt hp0.le, htt]; linarith)
    have hAg : (K' + C + 2) * t ≤ A * √(G.card : ℝ) := by
      calc (K' + C + 2) * t = A * (√p * t / 4) := by rw [hA]; field_simp
        _ ≤ A * √(G.card : ℝ) := mul_le_mul_of_nonneg_left hsg hA0
    have hmean : |(negCount (pvec b l j y) : ℝ) + (∑ k : Fin m, (dlt (pvec b l j y) k : ℝ)) / 2 - (s : ℤ)|
        + 4 * √(m : ℝ) ≤ A * √(G.card : ℝ) := by
      have e1 : (negCount (pvec b l j y) : ℝ) + (∑ k : Fin m, (dlt (pvec b l j y) k : ℝ)) / 2 -
          ((s : ℤ) : ℝ) = ((negCount (pvec b l j y) : ℝ) - b / 2) / 2 +
            ((negCount (pvec b l j y') : ℝ) - b / 2) / 2 - ((s : ℝ) - b / 2) := by
        rw [← hsumR]; push_cast; ring
      rw [e1]
      have hs' : |(s : ℝ) - b / 2| ≤ C * t := hs
      have k1 : |((negCount (pvec b l j y) : ℝ) - b / 2) / 2 +
            ((negCount (pvec b l j y') : ℝ) - b / 2) / 2 - ((s : ℝ) - b / 2)| ≤
          |(negCount (pvec b l j y) : ℝ) - b / 2| / 2 + |(negCount (pvec b l j y') : ℝ) - b / 2| / 2 +
            |(s : ℝ) - b / 2| := by
        calc _ ≤ |((negCount (pvec b l j y) : ℝ) - b / 2) / 2 +
              ((negCount (pvec b l j y') : ℝ) - b / 2) / 2| + |(s : ℝ) - b / 2| := abs_sub _ _
          _ ≤ _ := by
            gcongr
            calc _ ≤ |((negCount (pvec b l j y) : ℝ) - b / 2) / 2| +
                |((negCount (pvec b l j y') : ℝ) - b / 2) / 2| := abs_add_le _ _
              _ = _ := by rw [abs_div, abs_div, abs_two]
      have hK'def : K' = 5 * K + 2 * K₀ := hK'
      nlinarith [hN, hN', hs', k1, hsm, hAg]
    have hc := hcoin m (fun k => dlt (pvec b l j y) k) G (negCount (pvec b l j y)) s hΔG
      (fun k => abs_dlt_le (hk4 k) _) hn1g hmean
    have hfilt : (univ.filter fun ε : Fin m → Bool => (negCount (pvec b l j y) : ℤ) +
        ∑ k, (if ε k = true then dlt (pvec b l j y) k else 0) = s) =
          univ.filter fun ε => y ∈ E ε := by
      ext ε
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hE, Set.mem_ofPred_eq]
      rw [← Finset.sum_filter, ← negCount_flip]
      exact Nat.cast_inj
    rw [hfilt] at hc
    have hβc : β ≤ 3 / 4 * (c₁ / √(G.card : ℝ)) * 2 ^ m := by
      have h1 : √(G.card : ℝ) ≤ t := Real.sqrt_le_sqrt hgle
      have h2 : c₁ / t ≤ c₁ / √(G.card : ℝ) :=
        div_le_div_of_nonneg_left hc₁.le (Real.sqrt_pos.mpr hg0) h1
      rw [hβ]
      gcongr
    linarith
  have mE : ∀ ε, MeasurableSet (E ε) := fun ε =>
    measurableSet_negCount ((measurable_mulVec_left (flipG _)).comp (measurable_pvec l j)) s
  have havg := avg_lower (gaussVec b) E mE Good mGood β (by convert hpt)
  have hsum : ∑ ε : Fin m → Bool, gaussVec b (E ε) =
      ((2 ^ m : ℕ) : ENNReal) * gaussVec b {y | negCount (pvec b l j y) = s} := by
    rw [Finset.sum_congr rfl fun ε _ => measure_E_flip _ s l j]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum] at havg
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (measure_ne_top _ _)) havg
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ0, ENNReal.toReal_mul,
    ENNReal.toReal_natCast] at hreal
  have hK0 : sphereKernel b s l j = (gaussVec b).real {y | negCount (pvec b l j y) = s} := rfl
  rw [hK0]
  set PE := (gaussVec b).real {y | negCount (pvec b l j y) = s} with hPE
  have hreal' : β * (gaussVec b).real Good ≤ (2 : ℝ) ^ m * PE := by
    have : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; ring
    rw [this] at hreal
    exact hreal
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hfin : 3 * p * c₁ / 16 / t * 2 ^ m ≤ β * (gaussVec b).real Good := by
    rw [hβ]
    have : 3 * p * c₁ / 16 / t * 2 ^ m = 3 / 4 * (c₁ / t) * 2 ^ m * (p / 4) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hPGood (by positivity)
  have := le_trans hfin hreal'
  rw [mul_comm ((2 : ℝ) ^ m) PE] at this
  exact le_of_mul_le_mul_right this h2m

theorem theorem1_item1_complete {k : ℕ} (hk : 2 ≤ k) {C : ℝ} (hC : 0 < C) :
    Theorem1Item1Full k C :=
  theorem1_item1_full hk hC latticeLowerBound

end CVBasics.LatticeLB
