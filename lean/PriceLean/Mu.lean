import Mathlib
/-! # The constant `μ_{K,b}` -/
open Finset

namespace PriceOfTable

/-- The weights `w_k` of the overlap bound. -/
noncomputable def wt (K b k : ℕ) : ℝ :=
  k * (((K - 2) * b).choose (k - 1) : ℝ) / (((K - 1) * b - 1).choose (k - 1) : ℝ)

/-- The sharp constant `μ_{K,b} = max_{1≤k≤L} w_k` (maximum of finitely many numbers, see
`mu_isGreatest`). -/
noncomputable def mu (K b : ℕ) : ℝ := sSup (wt K b '' Set.Icc 1 ((K - 1) * b))

lemma wt_nonneg (K b k : ℕ) : 0 ≤ wt K b k := by unfold wt; positivity

lemma wt_succ {K b k : ℕ} (hk : 1 ≤ k) (hkL : k + 1 ≤ (K - 1) * b) :
    wt K b (k + 1) * (k * (((K - 1) * b : ℕ) - k : ℝ))
      = wt K b k * ((k + 1) * ((((K - 2) * b : ℕ) : ℝ) + 1 - k)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  set m := (K - 2) * b with hm
  obtain ⟨M, hM⟩ : ∃ M, (K - 1) * b = M + 1 := ⟨(K - 1) * b - 1, by omega⟩
  have c1 : ((m.choose (j + 1) : ℕ) : ℝ) * (j + 1) = m.choose j * ((m : ℝ) - j) := by
    rcases le_or_gt j m with h | h
    · have := Nat.choose_succ_right_eq m j
      rw [← Nat.cast_sub h]; exact_mod_cast this
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hjM : j + 1 ≤ M := by omega
  have c2 : ((M.choose (j + 1) : ℕ) : ℝ) * (j + 1) = M.choose j * ((M : ℝ) - j) := by
    have := Nat.choose_succ_right_eq M j
    rw [← Nat.cast_sub (by omega : j ≤ M)]; exact_mod_cast this
  have p1 : (0 : ℝ) < M.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℝ) < M.choose (j + 1) := by exact_mod_cast Nat.choose_pos hjM
  have p3 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have p4 : (0 : ℝ) < (M : ℝ) - j := by
    have : (j : ℝ) + 1 ≤ M := by exact_mod_cast hjM
    linarith
  unfold wt
  rw [hM, ← hm]
  simp only [Nat.add_sub_cancel]
  push_cast
  have e1 : ((m.choose (j + 1) : ℕ) : ℝ) = m.choose j * ((m : ℝ) - j) / (j + 1) := by
    rw [eq_div_iff p3.ne', c1]
  have e2 : ((M.choose (j + 1) : ℕ) : ℝ) = M.choose j * ((M : ℝ) - j) / (j + 1) := by
    rw [eq_div_iff p3.ne', c2]
  rw [e1, e2]
  field_simp
  ring

lemma wt_eq_zero {K b k : ℕ} (h : (K - 2) * b + 1 < k) : wt K b k = 0 := by
  unfold wt; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma cast_m0 {K b : ℕ} (hK : 2 ≤ K) :
    (((K - 2) * b : ℕ) : ℝ) = ((K - 1) * b : ℕ) - (b : ℝ) := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; push_cast; ring

lemma wt_up {K b k : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hk : 1 ≤ k) (hk' : k + 1 ≤ K - 1) :
    wt K b k ≤ wt K b (k + 1) := by
  have hkL : k + 1 ≤ (K - 1) * b := hk'.trans (Nat.le_mul_of_pos_right _ hb)
  have h := wt_succ hk hkL
  rw [cast_m0 hK] at h
  set L : ℝ := (((K - 1) * b : ℕ) : ℝ) with hL
  have h1 : (k : ℝ) + 1 ≤ L := by rw [hL]; exact_mod_cast hkL
  have h2 : (k : ℝ) * b + b ≤ L := by
    rw [hL]; have := Nat.mul_le_mul_right b hk'; push_cast [add_mul] at this ⊢
    have t : ((k * b + 1 * b : ℕ) : ℝ) ≤ (((K - 1) * b : ℕ) : ℝ) := by exact_mod_cast (by linarith)
    push_cast at t; linarith
  have pk : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have pos : 0 < (k : ℝ) * (L - k) := mul_pos (by linarith) (by linarith)
  have w0 := wt_nonneg K b k
  refine le_of_mul_le_mul_right ?_ pos
  rw [h]
  refine mul_le_mul_of_nonneg_left ?_ w0
  nlinarith

lemma wt_down {K b k : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hk : K - 1 ≤ k) (hkL : k + 1 ≤ (K - 1) * b) :
    wt K b (k + 1) ≤ wt K b k := by
  rcases lt_or_ge ((K - 2) * b + 1) (k + 1) with hbig | hsmall
  · rw [wt_eq_zero hbig]; exact wt_nonneg _ _ _
  have h := wt_succ (K := K) (b := b) (by omega : 1 ≤ k) hkL
  rw [cast_m0 hK] at h
  set L : ℝ := (((K - 1) * b : ℕ) : ℝ) with hL
  have h1 : (k : ℝ) + 1 ≤ L := by rw [hL]; exact_mod_cast hkL
  have h2 : L ≤ (k : ℝ) * b := by
    rw [hL]; exact_mod_cast Nat.mul_le_mul_right b hk
  have pk : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have pb : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have pos : 0 < (k : ℝ) * (L - k) := mul_pos (by linarith) (by linarith)
  have w0 := wt_nonneg K b k
  refine le_of_mul_le_mul_right ?_ pos
  rw [h]
  refine mul_le_mul_of_nonneg_left ?_ w0
  nlinarith

lemma wt_le_top {K b k : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (h1 : 1 ≤ k) (h2 : k ≤ (K - 1) * b) :
    wt K b k ≤ wt K b (K - 1) := by
  rcases le_total k (K - 1) with h | h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have : ∀ d, k + d ≤ K - 1 → wt K b k ≤ wt K b (k + d) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih => intro hd; exact (ih (by omega)).trans (wt_up hK hb (by omega) (by omega))
    rw [hd]; exact this d (by omega)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have : ∀ d, K - 1 + d ≤ (K - 1) * b → wt K b (K - 1 + d) ≤ wt K b (K - 1) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        exact (wt_down (k := K - 1 + d) hK hb (by omega) (by omega)).trans (ih (by omega))
    exact this d h2

theorem mu_eq {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) : mu K b = wt K b (K - 1) := by
  refine IsGreatest.csSup_eq ⟨⟨K - 1, ⟨by omega, Nat.le_mul_of_pos_right _ hb⟩, rfl⟩, ?_⟩
  rintro _ ⟨k, ⟨h1, h2⟩, rfl⟩
  exact wt_le_top hK hb h1 h2

theorem mu_isGreatest {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) :
    IsGreatest (wt K b '' Set.Icc 1 ((K - 1) * b)) (mu K b) := by
  rw [mu_eq hK hb]
  refine ⟨⟨K - 1, ⟨by omega, Nat.le_mul_of_pos_right _ hb⟩, rfl⟩, ?_⟩
  rintro _ ⟨k, ⟨h1, h2⟩, rfl⟩
  exact wt_le_top hK hb h1 h2

theorem mu_eq_count {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) :
    mu K b = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (K - 2) / ((K - 1) * b).choose (K - 1) := by
  rw [mu_eq hK hb]
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
  simp only [wt, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]
  obtain ⟨M, hM⟩ : ∃ M, (j + 1) * b = M + 1 :=
    ⟨(j + 1) * b - 1, by have := Nat.mul_pos (show 0 < j + 1 by omega) hb; omega⟩
  have hjM : j ≤ M := by
    have := Nat.le_mul_of_pos_right (j + 1) hb; omega
  rw [hM, Nat.add_sub_cancel]
  have c := Nat.add_one_mul_choose_eq M j
  have c' : ((M : ℝ) + 1) * M.choose j = (M + 1).choose (j + 1) * ((j : ℝ) + 1) := by exact_mod_cast c
  have p1 : (0 : ℝ) < M.choose j := by exact_mod_cast Nat.choose_pos hjM
  have p2 : (0 : ℝ) < (M + 1).choose (j + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_eq_div_iff p1.ne' p2.ne']
  push_cast
  linear_combination (-(((j * b).choose j : ℕ) : ℝ)) * c'

theorem mu_pos {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) : 0 < mu K b := by
  rw [mu_eq_count hK hb]
  have h1 : 0 < (K - 1) * b := Nat.mul_pos (by omega) hb
  have h2 : 0 < ((K - 2) * b).choose (K - 2) := Nat.choose_pos (Nat.le_mul_of_pos_right _ hb)
  have h3 : 0 < ((K - 1) * b).choose (K - 1) := Nat.choose_pos (Nat.le_mul_of_pos_right _ hb)
  positivity

end PriceOfTable
