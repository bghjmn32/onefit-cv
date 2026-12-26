import NoSignal.SelFinal

/-! Elementary symmetric polynomials of the training column: moments. -/

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory Filter Topology
open PolyPrice (Mo mp_int mp_update)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- elementary symmetric polynomial of degree `m` in the coordinates in `S` -/
noncomputable def esp (m : ℕ) (S : Finset ι) (w : ι → ℝ) : ℝ := ∑ B ∈ powersetCard m S, ∏ j ∈ B, w j

omit [Fintype ι] [DecidableEq ι] in
lemma esp_zero (S : Finset ι) (w : ι → ℝ) : esp 0 S w = 1 := by simp [esp]

omit [Fintype ι] in
lemma esp_insert {a : ι} {S : Finset ι} (ha : a ∉ S) (m : ℕ) (w : ι → ℝ) :
    esp (m + 1) (insert a S) w = esp (m + 1) S w + w a * esp m S w := by
  unfold esp
  rw [powersetCard_succ_insert ha, sum_union]
  · congr 1
    rw [sum_image, mul_sum]
    · refine sum_congr rfl fun B hB => ?_
      rw [prod_insert fun h => ha ((mem_powersetCard.1 hB).1 h)]
    · intro B hB C hC h
      have hBa : a ∉ B := fun h => ha ((mem_powersetCard.1 hB).1 h)
      have hCa : a ∉ C := fun h => ha ((mem_powersetCard.1 hC).1 h)
      have h' : insert a B = insert a C := h
      rw [← erase_insert hBa, ← erase_insert hCa, h']
  · rw [disjoint_left]
    intro B hB hB'
    obtain ⟨C, _, rfl⟩ := mem_image.1 hB'
    exact ha ((mem_powersetCard.1 hB).1 (mem_insert_self a C))

omit [Fintype ι] [DecidableEq ι] in
lemma esp_congr {m : ℕ} {S : Finset ι} {w w' : ι → ℝ} (h : ∀ j ∈ S, w j = w' j) :
    esp m S w = esp m S w' :=
  sum_congr rfl fun _ hB => prod_congr rfl fun j hj => h j ((mem_powersetCard.1 hB).1 hj)

omit [Fintype ι] in
lemma esp_swap {m : ℕ} {S : Finset ι} {x y : ι} (hx : x ∈ S) (hy : y ∈ S) (w : ι → ℝ) :
    esp m S (w ∘ Equiv.swap x y) = esp m S w := by
  have hS : S.map (Equiv.swap x y).toEmbedding = S := by
    ext j
    rw [mem_map_equiv, Equiv.symm_swap]
    by_cases h1 : j = x
    · subst h1; rw [Equiv.swap_apply_left]; exact ⟨fun _ => hx, fun _ => hy⟩
    · by_cases h2 : j = y
      · subst h2; rw [Equiv.swap_apply_right]; exact ⟨fun _ => hy, fun _ => hx⟩
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  unfold esp
  rw [← Finset.esymm_map_val, ← Finset.esymm_map_val]
  congr 1
  have h1 : S.val.map (w ∘ Equiv.swap x y) = (S.val.map (Equiv.swap x y)).map w :=
    (Multiset.map_map w (Equiv.swap x y) S.val).symm
  have h2 : S.val.map (Equiv.swap x y) = S.val := by
    have := congrArg Finset.val hS
    rwa [Finset.map_val] at this
  rw [h1, h2]

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

omit [DecidableEq ι] in
lemma mo_esp (hM : Mo ν fun x => x) (m : ℕ) (S : Finset ι) : Mo (colLaw ι ν) (esp m S) := by
  unfold esp
  exact Mo.sum _ fun B => Mo.prod B fun j => hM.pi j

omit [IsProbabilityMeasure ν] in
lemma int_odd (hν : SymLaw ν) {F : ℝ → ℝ} (hF : Measurable F) (hFo : ∀ x, F (-x) = -F x) :
    ∫ x, F x ∂ν = 0 := by
  have h : MeasurePreserving (fun x : ℝ => -x) ν ν := ⟨measurable_neg, hν.symm⟩
  have h1 := mp_int h hF.aestronglyMeasurable
  simp_rw [hFo] at h1
  rw [integral_neg] at h1
  linarith

/-- adding one independent symmetric variable -/
lemma four_add (hν : SymLaw ν) (hM : Mo ν fun x => x) {f g : (ι → ℝ) → ℝ} (hf : Mo (colLaw ι ν) f)
    (hg : Mo (colLaw ι ν) g) (a : ι) (hfa : ∀ w x, f (Function.update w a x) = f w)
    (hga : ∀ w x, g (Function.update w a x) = g w) :
    ∫ w, (f w + w a * g w) ^ 4 ∂colLaw ι ν = ∫ w, f w ^ 4 ∂colLaw ι ν +
      6 * ∫ w, f w ^ 2 * g w ^ 2 ∂colLaw ι ν + (∫ x, x ^ 4 ∂ν) * ∫ w, g w ^ 4 ∂colLaw ι ν := by
  have hmo : Mo (colLaw ι ν) fun w => (f w + w a * g w) ^ 4 :=
    Mo.pow (hf.add ((hM.pi a).mul hg)) 4
  rw [← mp_int (mp_update ν a) hmo.aes]
  have I : ∀ {F : (ι → ℝ) → ℝ} (_ : Mo (colLaw ι ν) F) (r : ℕ),
      Integrable (fun q : (ι → ℝ) × ℝ => F q.1 * q.2 ^ r) ((colLaw ι ν).prod ν) :=
    fun hF r => hF.int.mul_prod (hM.pow r).int
  have m0 := hf.pow 4
  have m1 : Mo (colLaw ι ν) fun w => 4 * (f w ^ 3 * g w) := ((hf.pow 3).mul hg).cmul 4
  have m2 : Mo (colLaw ι ν) fun w => 6 * (f w ^ 2 * g w ^ 2) := ((hf.pow 2).mul (hg.pow 2)).cmul 6
  have m3 : Mo (colLaw ι ν) fun w => 4 * (f w * g w ^ 3) := (hf.mul (hg.pow 3)).cmul 4
  have m4 := hg.pow 4
  have e : ∀ q : (ι → ℝ) × ℝ, (f (Function.update q.1 a q.2) +
      Function.update q.1 a q.2 a * g (Function.update q.1 a q.2)) ^ 4 =
      f q.1 ^ 4 * q.2 ^ 0 + (4 * (f q.1 ^ 3 * g q.1) * q.2 ^ 1 +
        (6 * (f q.1 ^ 2 * g q.1 ^ 2) * q.2 ^ 2 + (4 * (f q.1 * g q.1 ^ 3) * q.2 ^ 3 +
          g q.1 ^ 4 * q.2 ^ 4))) := by
    intro q; rw [hfa, hga, Function.update_self]; ring
  simp_rw [e]
  have j4 : Integrable (fun q : (ι → ℝ) × ℝ => 4 * (f q.1 * g q.1 ^ 3) * q.2 ^ 3 +
    g q.1 ^ 4 * q.2 ^ 4) ((colLaw ι ν).prod ν) := (I m3 3).add (I m4 4)
  have j3 : Integrable (fun q : (ι → ℝ) × ℝ => 6 * (f q.1 ^ 2 * g q.1 ^ 2) * q.2 ^ 2 +
    (4 * (f q.1 * g q.1 ^ 3) * q.2 ^ 3 + g q.1 ^ 4 * q.2 ^ 4)) ((colLaw ι ν).prod ν) :=
    (I m2 2).add j4
  have j2 : Integrable (fun q : (ι → ℝ) × ℝ => 4 * (f q.1 ^ 3 * g q.1) * q.2 ^ 1 +
    (6 * (f q.1 ^ 2 * g q.1 ^ 2) * q.2 ^ 2 + (4 * (f q.1 * g q.1 ^ 3) * q.2 ^ 3 +
      g q.1 ^ 4 * q.2 ^ 4))) ((colLaw ι ν).prod ν) := (I m1 1).add j3
  rw [integral_add (I m0 0) j2, integral_add (I m1 1) j3, integral_add (I m2 2) j4,
    integral_add (I m3 3) (I m4 4),
    integral_prod_mul (fun w => f w ^ 4) (fun x : ℝ => x ^ 0),
    integral_prod_mul (fun w => 4 * (f w ^ 3 * g w)) (fun x : ℝ => x ^ 1),
    integral_prod_mul (fun w => 6 * (f w ^ 2 * g w ^ 2)) (fun x : ℝ => x ^ 2),
    integral_prod_mul (fun w => 4 * (f w * g w ^ 3)) (fun x : ℝ => x ^ 3),
    integral_prod_mul (fun w => g w ^ 4) (fun x : ℝ => x ^ 4), hν.var,
    int_odd hν (F := fun x => x ^ 1) (by fun_prop) (fun x => by ring),
    int_odd hν (F := fun x => x ^ 3) (by fun_prop) (fun x => by ring)]
  have h0 : ∫ x : ℝ, x ^ 0 ∂ν = 1 := by simp
  rw [h0, integral_const_mul 6]
  ring

/-- **fourth moments of elementary symmetric polynomials** (one variable at a time) -/
lemma four_esp (hν : SymLaw ν) (hM : Mo ν fun x => x) {r : ℝ} (hr : 3 ≤ r)
    (hr4 : ∫ x, x ^ 4 ∂ν ≤ r ^ 2) (S : Finset ι) (m : ℕ) :
    ∫ w, esp m S w ^ 4 ∂colLaw ι ν ≤ (r ^ m * ((#S).choose m : ℝ)) ^ 2 := by
  have hr0 : 0 ≤ r := by linarith
  induction S using Finset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero => simp [esp]
    | succ m =>
      have h : powersetCard (m + 1) (∅ : Finset ι) = ∅ := powersetCard_eq_empty.2 (by simp)
      simp [esp, h]
  | insert a S ha ih =>
    cases m with
    | zero => simp [esp_zero]
    | succ m =>
      have hf := mo_esp (ι := ι) hM (m + 1) S
      have hg := mo_esp (ι := ι) hM m S
      have hup : ∀ (n : ℕ) (w : ι → ℝ) (x : ℝ), esp n S (Function.update w a x) = esp n S w :=
        fun n w x => esp_congr fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj ha) _ _
      simp_rw [esp_insert ha]
      rw [four_add hν hM hf hg a (hup _) (hup _), card_insert_of_notMem ha, Nat.choose_succ_succ]
      have h1 := ih (m + 1)
      have h2 := ih m
      set X := ∫ w, esp (m + 1) S w ^ 4 ∂colLaw ι ν
      set Y := ∫ w, esp m S w ^ 4 ∂colLaw ι ν
      have hY : 0 ≤ Y := integral_nonneg fun w => by positivity
      set c1 : ℝ := ((#S).choose (m + 1) : ℝ) with hc1
      set c0 : ℝ := ((#S).choose m : ℝ) with hc0
      have hc1' : 0 ≤ c1 := Nat.cast_nonneg _
      have hc0' : 0 ≤ c0 := Nat.cast_nonneg _
      have h3 := abs_integral_mul_le (hf.pow 2).two (hg.pow 2).two
      have e1 : ∀ w : ι → ℝ, (esp (m + 1) S w ^ 2) ^ 2 = esp (m + 1) S w ^ 4 := fun w => by ring
      have e2 : ∀ w : ι → ℝ, (esp m S w ^ 2) ^ 2 = esp m S w ^ 4 := fun w => by ring
      simp_rw [e1, e2] at h3
      have h4 : √X ≤ r ^ (m + 1) * c1 := Real.sqrt_le_iff.2 ⟨by positivity, h1⟩
      have h5 : √Y ≤ r ^ m * c0 := Real.sqrt_le_iff.2 ⟨by positivity, h2⟩
      have h6 : ∫ w, esp (m + 1) S w ^ 2 * esp m S w ^ 2 ∂colLaw ι ν ≤
          (r ^ (m + 1) * c1) * (r ^ m * c0) :=
        (le_abs_self _).trans (h3.trans (mul_le_mul h4 h5 (Real.sqrt_nonneg _) (by positivity)))
      have h7 : (∫ x, x ^ 4 ∂ν) * Y ≤ r ^ 2 * (r ^ m * c0) ^ 2 :=
        mul_le_mul hr4 h2 hY (by positivity)
      have h8 : 0 ≤ (r - 3) * (r * (r ^ m) ^ 2 * (c1 * c0)) :=
        mul_nonneg (by linarith) (by positivity)
      push_cast
      calc _ ≤ (r ^ (m + 1) * c1) ^ 2 + 6 * ((r ^ (m + 1) * c1) * (r ^ m * c0)) +
            r ^ 2 * (r ^ m * c0) ^ 2 := by gcongr
        _ = (r ^ (m + 1) * (c0 + c1)) ^ 2 - 2 * ((r - 3) * (r * (r ^ m) ^ 2 * (c1 * c0))) := by ring
        _ ≤ _ := by linarith

/-- monomials are orthonormal -/
lemma mono_orth (hν : SymLaw ν) (B B' : Finset ι) :
    ∫ w : ι → ℝ, (∏ j ∈ B, w j) * ∏ j ∈ B', w j ∂colLaw ι ν = if B = B' then 1 else 0 := by
  have e : ∀ w : ι → ℝ, (∏ j ∈ B, w j) * ∏ j ∈ B', w j =
      ∏ j, (fun j (x : ℝ) => (if j ∈ B then x else 1) * (if j ∈ B' then x else 1)) j (w j) := by
    intro w
    simp only
    rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter]
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun j (x : ℝ) => (if j ∈ B then x else 1) * (if j ∈ B' then x else 1))]
  have h1 : ∫ x : ℝ, x ∂ν = 0 := int_odd hν (F := fun x => x) measurable_id fun x => rfl
  have h2 : ∫ x : ℝ, x * x ∂ν = 1 := by
    have := hν.var; simp_rw [sq] at this; exact this
  split_ifs with h
  · subst h
    refine prod_eq_one fun j _ => ?_
    by_cases hj : j ∈ B
    · simp only [hj, ite_true]; exact h2
    · simp [hj]
  · obtain ⟨j, hj⟩ : ∃ j, ¬(j ∈ B ↔ j ∈ B') := by
      by_contra hcon
      push Not at hcon
      exact h (Finset.ext hcon)
    refine prod_eq_zero (mem_univ j) ?_
    by_cases hB : j ∈ B
    · have hB' : j ∉ B' := fun h' => hj ⟨fun _ => h', fun _ => hB⟩
      simp only [hB, hB', ite_true, ite_false, mul_one]; exact h1
    · have hB' : j ∈ B' := by
        by_contra h'; exact hj ⟨fun h => absurd h hB, fun h => absurd h h'⟩
      simp only [hB, hB', ite_true, ite_false, one_mul]; exact h1

/-- second moment -/
lemma two_esp (hν : SymLaw ν) (hM : Mo ν fun x => x) (m : ℕ) (S : Finset ι) :
    ∫ w, esp m S w ^ 2 ∂colLaw ι ν = (#S).choose m := by
  have hmo : ∀ B B' : Finset ι, Integrable (fun w : ι → ℝ => (∏ j ∈ B, w j) * ∏ j ∈ B', w j)
      (colLaw ι ν) := fun B B' => ((Mo.prod B fun j => hM.pi j).mul (Mo.prod B' fun j => hM.pi j)).int
  unfold esp
  simp_rw [sq, sum_mul_sum]
  rw [integral_finsetSum _ fun B _ => integrable_finsetSum _ fun B' _ => hmo B B']
  have h1 : ∀ B ∈ powersetCard m S, ∫ w : ι → ℝ, ∑ B' ∈ powersetCard m S,
      (∏ j ∈ B, w j) * ∏ j ∈ B', w j ∂colLaw ι ν = 1 := by
    intro B hB
    rw [integral_finsetSum _ fun B' _ => hmo B B']
    simp_rw [mono_orth hν]
    rw [sum_ite_eq, ite_eq_left hB]
  rw [sum_congr rfl h1, sum_const, card_powersetCard, nsmul_eq_mul, mul_one]

/-- covariance of two contributions -/
lemma cov_esp_ge (hν : SymLaw ν) (hM : Mo ν fun x => x) (k : ℕ) {S S' : Finset ι} {i j : ι}
    (hi : i ∉ S) (hj : j ∉ S') (hi' : i ∈ S') (hj' : j ∈ S) :
    ((#(S ∩ S')).choose k : ℝ) ≤
      ∫ w, w i * esp (k + 1) S w * (w j * esp (k + 1) S' w) ∂colLaw ι ν := by
  have hmo : ∀ B B' : Finset ι, Integrable (fun w : ι → ℝ => (∏ l ∈ insert i B, w l) *
      ∏ l ∈ insert j B', w l) (colLaw ι ν) := fun B B' =>
    ((Mo.prod _ fun l => hM.pi l).mul (Mo.prod _ fun l => hM.pi l)).int
  have e : ∀ w : ι → ℝ, w i * esp (k + 1) S w * (w j * esp (k + 1) S' w) =
      ∑ B ∈ powersetCard (k + 1) S, ∑ B' ∈ powersetCard (k + 1) S',
        (∏ l ∈ insert i B, w l) * ∏ l ∈ insert j B', w l := by
    intro w
    unfold esp
    rw [mul_sum, mul_sum, sum_mul_sum]
    refine sum_congr rfl fun B hB => sum_congr rfl fun B' hB' => ?_
    rw [prod_insert fun h => hi ((mem_powersetCard.1 hB).1 h),
      prod_insert fun h => hj ((mem_powersetCard.1 hB').1 h)]
  simp_rw [e]
  rw [integral_finsetSum _ fun B _ => integrable_finsetSum _ fun B' _ => hmo B B']
  simp_rw [integral_finsetSum _ fun B' _ => hmo _ B', mono_orth hν]
  rw [← sum_product', sum_boole]
  have h := card_le_card_of_injOn (s := powersetCard k (S ∩ S'))
    (t := (powersetCard (k + 1) S ×ˢ powersetCard (k + 1) S').filter
      fun q : Finset ι × Finset ι => insert i q.1 = insert j q.2)
    (fun C => (insert j C, insert i C)) (by
      intro C hC
      have hC' := mem_powersetCard.1 (mem_coe.1 hC)
      have hjC : j ∉ C := fun h => hj (mem_inter.1 (hC'.1 h)).2
      have hiC : i ∉ C := fun h => hi (mem_inter.1 (hC'.1 h)).1
      rw [mem_coe, mem_filter, mem_product]
      refine ⟨⟨mem_powersetCard.2 ⟨?_, ?_⟩, mem_powersetCard.2 ⟨?_, ?_⟩⟩, insert_comm _ _ _⟩
      · exact insert_subset hj' (hC'.1.trans inter_subset_left)
      · rw [card_insert_of_notMem hjC, hC'.2]
      · exact insert_subset hi' (hC'.1.trans inter_subset_right)
      · rw [card_insert_of_notMem hiC, hC'.2])
    (by
      intro C hC D hD hCD
      have hC' := mem_powersetCard.1 (mem_coe.1 hC)
      have hD' := mem_powersetCard.1 (mem_coe.1 hD)
      have hjC : j ∉ C := fun h => hj (mem_inter.1 (hC'.1 h)).2
      have hjD : j ∉ D := fun h => hj (mem_inter.1 (hD'.1 h)).2
      have h' : insert j C = insert j D := (Prod.mk.inj hCD).1
      rw [← erase_insert hjC, ← erase_insert hjD, h'])
  rw [card_powersetCard] at h
  exact_mod_cast h

end NoSignal
