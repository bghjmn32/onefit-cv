import Mathlib
/-! # Elementary symmetric polynomials of signs as polynomials in their sum

For `N` signs with sum `T`, `r! · e_r = p_r(T)` with `p_0 = 1`, `p_1 = T` and
`p_{r+2} = T p_{r+1} - (r+1)(N-r) p_r`. For odd `r = 2 h + 1 ≤ N` all roots of `p_r` are real and zero is a
simple root, hence `p_r(T) = T ∏ (T² - u_l)` with `h` positive numbers `u_l`. -/
open Polynomial Finset

namespace TwoStepNetwork

section Rec
variable {R S : Type*} [CommRing R] [CommRing S]

/-- `p_r(t)`, over any commutative ring. -/
def signPoly (N t : R) : ℕ → R
  | 0 => 1
  | 1 => t
  | r + 2 => t * signPoly N t (r + 1) - (r + 1) * (N - r) * signPoly N t r

lemma signPoly_zero (N t : R) : signPoly N t 0 = 1 := by simp [signPoly]
lemma signPoly_one (N t : R) : signPoly N t 1 = t := by simp [signPoly]
lemma signPoly_add_two (N t : R) (r : ℕ) :
    signPoly N t (r + 2) = t * signPoly N t (r + 1) - (r + 1) * (N - r) * signPoly N t r := by
  rw [signPoly]

/-- The even and the odd part: `p_{2m}(t) = E_m(t²)` and `p_{2m+1}(t) = t O_m(t²)`. -/
def evenOdd (N u : R) : ℕ → R × R
  | 0 => (1, 1)
  | m + 1 =>
    (u * (evenOdd N u m).2 - (2 * m + 1) * (N - 2 * m) * (evenOdd N u m).1,
      u * (evenOdd N u m).2 - (2 * m + 1) * (N - 2 * m) * (evenOdd N u m).1
        - (2 * m + 2) * (N - (2 * m + 1)) * (evenOdd N u m).2)

lemma signPoly_evenOdd (N t : R) (m : ℕ) :
    signPoly N t (2 * m) = (evenOdd N (t ^ 2) m).1 ∧ signPoly N t (2 * m + 1) = t * (evenOdd N (t ^ 2) m).2 := by
  induction m with
  | zero => simp [signPoly, evenOdd]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : signPoly N t (2 * m + 2) = (evenOdd N (t ^ 2) (m + 1)).1 := by
      rw [signPoly_add_two, h1, h2]; simp only [evenOdd]; push_cast; ring
    have h4 : signPoly N t (2 * m + 1 + 2) = t * (evenOdd N (t ^ 2) (m + 1)).2 := by
      rw [signPoly_add_two, show 2 * m + 1 + 1 = 2 * m + 2 by ring, h3, h2]; simp only [evenOdd]; push_cast; ring
    exact ⟨h3, h4⟩

lemma map_evenOdd (f : R →+* S) (N u : R) (m : ℕ) :
    f (evenOdd N u m).1 = (evenOdd (f N) (f u) m).1 ∧ f (evenOdd N u m).2 = (evenOdd (f N) (f u) m).2 := by
  induction m with
  | zero => simp [evenOdd]
  | succ m ih => simp only [evenOdd, map_sub, map_mul, map_add, map_one, map_natCast, map_ofNat, ih.1, ih.2, and_self]

end Rec

/-! ## The symmetric polynomials -/

lemma esymm_cons_succ (a : ℝ) (s : Multiset ℝ) (r : ℕ) :
    (a ::ₘ s).esymm (r + 1) = s.esymm (r + 1) + a * s.esymm r := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  congr 1
  simp only [Function.comp_def, Multiset.prod_cons]
  rw [Multiset.sum_map_mul_left]

lemma esymm_zero' (s : Multiset ℝ) : s.esymm 0 = 1 := by simp [Multiset.esymm]

lemma esymm_empty_succ (r : ℕ) : (0 : Multiset ℝ).esymm (r + 1) = 0 := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_eq_empty (r + 1) (by simp)]; simp

/-- Multiplying `e_{r+1}` by the sum: for signs, `T e_{r+1} = (r+2) e_{r+2} + (N-r) e_r`. -/
lemma sum_mul_esymm {s : Multiset ℝ} (hs : ∀ a ∈ s, a ^ 2 = 1) : s.sum * s.esymm 0 = s.esymm 1 ∧
    ∀ r : ℕ, s.sum * s.esymm (r + 1) = (r + 2) * s.esymm (r + 2) + (Multiset.card s - r) * s.esymm r := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by rw [esymm_empty_succ]; simp, fun r => ?_⟩
    rw [esymm_empty_succ, esymm_empty_succ]
    cases r with
    | zero => simp
    | succ r => rw [esymm_empty_succ]; simp
  | cons a s ih =>
    obtain ⟨h0, h1⟩ := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have ha := hs a (Multiset.mem_cons_self a s)
    rw [esymm_zero'] at h0
    refine ⟨?_, fun r => ?_⟩
    · rw [esymm_cons_succ, esymm_zero', esymm_zero', Multiset.sum_cons]; linarith
    · rw [Multiset.sum_cons, esymm_cons_succ, esymm_cons_succ, Multiset.card_cons]
      push_cast
      cases r with
      | zero =>
        have h2 := h1 0
        rw [esymm_zero'] at h2
        rw [esymm_zero', esymm_zero']
        push_cast at h2 ⊢
        linear_combination h2 + a * h0 + ha
      | succ r =>
        have h2 := h1 (r + 1)
        have h3 := h1 r
        rw [esymm_cons_succ]
        push_cast at h2 ⊢
        linear_combination h2 + a * h3 + ha * s.esymm (r + 1)

/-- `r! e_r = p_r(T)` for signs. -/
theorem esymm_eq_signPoly {s : Multiset ℝ} (hs : ∀ a ∈ s, a ^ 2 = 1) (r : ℕ) :
    (r.factorial : ℝ) * s.esymm r = signPoly (Multiset.card s : ℝ) s.sum r := by
  obtain ⟨h0, h1⟩ := sum_mul_esymm hs
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 => simp [signPoly, Multiset.esymm]
    | 1 => rw [signPoly_one, ← h0, esymm_zero']; simp
    | r + 2 =>
      rw [signPoly_add_two, ← ih (r + 1) (by omega), ← ih r (by omega), Nat.factorial_succ (r + 1),
        Nat.factorial_succ r]
      push_cast
      linear_combination (-(((r : ℝ) + 1) * (r.factorial : ℝ))) * h1 r

/-! ## The roots are real -/

/-- In the upper half plane consecutive polynomials satisfy `Im (p_{r+1} \bar p_r) > 0`. -/
lemma im_signPoly_pos {N : ℕ} {t : ℂ} (ht : 0 < t.im) {r : ℕ} (hr : r ≤ N) :
    0 < (signPoly (N : ℂ) t (r + 1) * (starRingEnd ℂ) (signPoly (N : ℂ) t r)).im := by
  induction r with
  | zero => simpa [signPoly] using ht
  | succ r ih =>
    have h1 := ih (by omega)
    have hc : (0 : ℝ) < ((r : ℝ) + 1) * (N - r) := by
      have : (r : ℝ) + 1 ≤ N := by exact_mod_cast hr
      exact mul_pos (by positivity) (by linarith)
    set A := signPoly (N : ℂ) t (r + 1) with hA
    set B := signPoly (N : ℂ) t r with hB
    have e : signPoly (N : ℂ) t (r + 1 + 1) = t * A - (((((r : ℝ) + 1) * (N - r) : ℝ)) : ℂ) * B := by
      rw [show r + 1 + 1 = r + 2 by ring, signPoly_add_two]; push_cast; ring
    rw [e]
    have e2 : ((t * A - (((((r : ℝ) + 1) * (N - r) : ℝ)) : ℂ) * B) * (starRingEnd ℂ) A).im
        = t.im * (A.re ^ 2 + A.im ^ 2) + (((r : ℝ) + 1) * (N - r)) * (A * (starRingEnd ℂ) B).im := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re, Complex.conj_im, Complex.conj_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [e2]
    have := mul_pos hc h1
    have h3 : 0 ≤ t.im * (A.re ^ 2 + A.im ^ 2) := by positivity
    linarith

lemma signPoly_ne_zero {N : ℕ} {t : ℂ} (ht : 0 < t.im) {r : ℕ} (hr : r ≤ N) : signPoly (N : ℂ) t (r + 1) ≠ 0 := by
  intro h
  have := im_signPoly_pos ht hr
  rw [h] at this; simp at this

/-- Values at zero alternate in sign. -/
lemma evenOdd_zero_pos {N : ℕ} {m : ℕ} (hm : 2 * m ≤ N) :
    0 < (-1) ^ m * (evenOdd (N : ℝ) 0 m).1 ∧ 0 < (-1) ^ m * (evenOdd (N : ℝ) 0 m).2 := by
  induction m with
  | zero => simp [evenOdd]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have c1 : (0 : ℝ) < (2 * m + 1) * (N - 2 * m) := by
      have : (2 : ℝ) * (m + 1) ≤ N := by exact_mod_cast hm
      exact mul_pos (by positivity) (by linarith)
    have c2 : (0 : ℝ) < (2 * m + 2) * (N - (2 * m + 1)) := by
      have : (2 : ℝ) * (m + 1) ≤ N := by exact_mod_cast hm
      exact mul_pos (by positivity) (by linarith)
    have k1 := mul_pos c1 h1
    have k2 := mul_pos c2 h2
    simp only [evenOdd, zero_mul, zero_sub, pow_succ]
    constructor <;> nlinarith

/-- Over the complex numbers every root of the odd part is a positive real number. -/
lemma root_pos {N m : ℕ} (hm : 2 * m ≤ N) {u : ℂ} (hu : (evenOdd (N : ℂ) u m).2 = 0) :
    ∃ v : ℝ, 0 < v ∧ (v : ℂ) = u := by
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t ^ 2 = u := IsAlgClosed.exists_pow_nat_eq u (by norm_num)
  have key : ∀ t : ℂ, t ^ 2 = u → ¬ 0 < t.im := fun t ht hi => by
    have h1 := signPoly_ne_zero (N := N) hi (r := 2 * m) hm
    rw [(signPoly_evenOdd (N : ℂ) t m).2, ht, hu, mul_zero] at h1
    exact h1 rfl
  have h1 : t.im = 0 := by
    refine le_antisymm (not_lt.1 (key t ht)) ?_
    have := not_lt.1 (key (-t) (by rw [neg_sq, ht]))
    simpa using this
  have h2 : ((t.re ^ 2 : ℝ) : ℂ) = u := by
    rw [← ht]
    conv_rhs => rw [← Complex.re_add_im t, h1]
    push_cast; ring
  refine ⟨t.re ^ 2, ?_, h2⟩
  rcases (sq_nonneg t.re).lt_or_eq with h | h
  · exact h
  · exfalso
    have hu0 : u = ((0 : ℝ) : ℂ) := by rw [← h2, ← h]
    have h3 := (map_evenOdd Complex.ofRealHom (N : ℝ) 0 m).2
    simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_natCast] at h3
    rw [← hu0, hu] at h3
    have h4 := (evenOdd_zero_pos hm).2
    rw [Complex.ofReal_eq_zero.1 h3] at h4
    simp at h4

/-- The even and the odd part are monic of degree `m`. -/
lemma evenOdd_monic (N : ℝ) (m : ℕ) :
    ((evenOdd (C N) X m).1.Monic ∧ (evenOdd (C N) X m).1.natDegree = m) ∧
      ((evenOdd (C N) X m).2.Monic ∧ (evenOdd (C N) X m).2.natDegree = m) := by
  induction m with
  | zero => simp [evenOdd]
  | succ m ih =>
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := ih
    set E := (evenOdd (C N) X m).1 with hE
    set O := (evenOdd (C N) X m).2 with hO
    have c1 : ((2 * (m : ℝ[X]) + 1) * (C N - 2 * (m : ℝ[X]))) = C ((2 * (m : ℝ) + 1) * (N - 2 * m)) := by
      simp only [C_mul, C_add, C_sub, map_natCast, map_ofNat, map_one]
    have c2 : ((2 * (m : ℝ[X]) + 2) * (C N - (2 * (m : ℝ[X]) + 1))) = C ((2 * (m : ℝ) + 2) * (N - (2 * m + 1))) := by
      simp only [C_mul, C_add, C_sub, map_natCast, map_ofNat, map_one]
    have s1 : (evenOdd (C N) X (m + 1)).1 = X * O - C ((2 * (m : ℝ) + 1) * (N - 2 * m)) * E := by
      rw [← c1]; simp only [evenOdd, ← hE, ← hO]
    have s2 : (evenOdd (C N) X (m + 1)).2 = (evenOdd (C N) X (m + 1)).1 - C ((2 * (m : ℝ) + 2) * (N - (2 * m + 1))) * O := by
      rw [← c2]; simp only [evenOdd, ← hE, ← hO]
    have mX : (X * O).Monic := monic_X.mul b1
    have dX : (X * O).natDegree = m + 1 := by rw [natDegree_X_mul b1.ne_zero, b2]
    have lt : ∀ (c : ℝ) (q : ℝ[X]) (p : ℝ[X]), q.natDegree = m → p.Monic → p.natDegree = m + 1 →
        (p - C c * q).Monic ∧ (p - C c * q).natDegree = m + 1 := fun c q p hq hp hd => by
      have h1 : (C c * q).natDegree < p.natDegree := (natDegree_C_mul_le c q).trans_lt (by omega)
      have h2 : (C c * q).degree < p.degree := degree_lt_degree h1
      exact ⟨hp.sub_of_left h2, by rw [natDegree_sub_eq_left_of_natDegree_lt h1, hd]⟩
    have r1 := lt ((2 * (m : ℝ) + 1) * (N - 2 * m)) E (X * O) a2 mX dX
    rw [← s1] at r1
    have r2 := lt ((2 * (m : ℝ) + 2) * (N - (2 * m + 1))) O _ b2 r1.1 r1.2
    rw [← s2] at r2
    exact ⟨r1, r2⟩

/-- `p_{2h+1}(T) = T ∏ (T² - u_l)` with `h` positive numbers `u_l`. -/
theorem signPoly_factor {N h : ℕ} (hN : 2 * h ≤ N) : ∃ u : Fin h → ℝ, (∀ l, 0 < u l) ∧
    ∀ t : ℝ, signPoly (N : ℝ) t (2 * h + 1) = t * ∏ l, (t ^ 2 - u l) := by
  set G : ℝ[X] := (evenOdd (C (N : ℝ)) X h).2 with hG
  obtain ⟨mG, dG⟩ := (evenOdd_monic (N : ℝ) h).2
  rw [← hG] at mG dG
  have ev : ∀ v : ℝ, G.eval v = (evenOdd (N : ℝ) v h).2 := fun v => by
    have := (map_evenOdd (evalRingHom v) (C (N : ℝ)) X h).2
    rw [← hG] at this
    simpa only [coe_evalRingHom, eval_C, eval_X] using this
  have evC : ∀ v : ℂ, (G.map Complex.ofRealHom).eval v = (evenOdd (N : ℂ) v h).2 := fun v => by
    have := (map_evenOdd (eval₂RingHom Complex.ofRealHom v) (C (N : ℝ)) X h).2
    rw [← hG] at this
    rw [eval_map]
    simpa only [coe_eval₂RingHom, eval₂_C, eval₂_X, Complex.ofRealHom_eq_coe, Complex.ofReal_natCast] using this
  have mem : ∀ a ∈ (G.map Complex.ofRealHom).roots, ∃ v : ℝ, 0 < v ∧ (v : ℂ) = a := fun a ha => by
    have h1 : (G.map Complex.ofRealHom).IsRoot a := isRoot_of_mem_roots ha
    exact root_pos hN (by rw [← evC]; exact h1)
  have sp : G.Splits := Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _) fun a ha => by
    obtain ⟨v, -, hv⟩ := mem a ha
    exact ⟨v, hv⟩
  have pos : ∀ a ∈ G.roots, 0 < a := fun a ha => by
    have h1 : (G.map Complex.ofRealHom).IsRoot (a : ℂ) := by
      have := (isRoot_of_mem_roots ha).map (f := Complex.ofRealHom)
      simpa using this
    obtain ⟨v, h2, h3⟩ := mem (a : ℂ) ((mem_roots (mG.map _).ne_zero).2 h1)
    rwa [Complex.ofReal_inj.1 h3] at h2
  have hc : Multiset.card G.roots = h := by rw [← sp.natDegree_eq_card_roots, dG]
  obtain ⟨L, hL⟩ := Quot.exists_rep G.roots
  have hL' : (L : Multiset ℝ) = G.roots := hL
  have len : L.length = h := by rw [← hc, ← hL']; simp
  subst len
  refine ⟨fun l => L.get l, fun l => pos _ (by rw [← hL']; exact List.get_mem L l), fun t => ?_⟩
  rw [(signPoly_evenOdd (N : ℝ) t _).2, ← ev, sp.eval_eq_prod_roots_of_monic mG, ← hL', Multiset.map_coe, Multiset.prod_coe]
  congr 1
  rw [← List.prod_ofFn]
  congr 1
  conv_lhs => rw [← List.ofFn_get L, List.map_ofFn]
  rfl

end TwoStepNetwork
