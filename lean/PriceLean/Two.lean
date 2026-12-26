import PriceLean.Overlap
/-! # Two runs that share part of the coordinates -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

section Pattern
variable {Z : Type*} [MeasurableSpace Z]

lemma measurable_comp_idx {κ ι : Type*} (e : κ → ι) : Measurable fun x : ι → Z => x ∘ e :=
  Measurable.of_eval fun j => measurable_pi_apply (e j)

variable {P : Measure Z} [IsProbabilityMeasure P]

lemma int_comp_inj {κ ι : Type*} [Fintype κ] [Fintype ι] {e : κ → ι} (he : Function.Injective e)
    {G : (κ → Z) → ℝ} (hG : Measurable G) :
    ∫ x : ι → Z, G (x ∘ e) ∂(Measure.pi fun _ => P) = ∫ y, G y ∂(Measure.pi fun _ => P) := by
  have mp := mp_comp_inj P he
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable hG.aestronglyMeasurable]

theorem int_pattern {κ κ' ι₁ ι₂ : Type*} [Fintype κ] [Fintype κ'] [Fintype ι₁] [Fintype ι₂]
    {F : (κ → Z) → ℝ} {H : (κ' → Z) → ℝ} (hF : Measurable F) (hH : Measurable H)
    {a : κ → ι₁} {a' : κ' → ι₁} {c : κ → ι₂} {c' : κ' → ι₂}
    (ha : Function.Injective a) (ha' : Function.Injective a') (hc : Function.Injective c)
    (hc' : Function.Injective c') (hp : ∀ i j, a i = a' j ↔ c i = c' j) :
    ∫ x : ι₁ → Z, F (x ∘ a) * H (x ∘ a') ∂(Measure.pi fun _ => P)
      = ∫ x : ι₂ → Z, F (x ∘ c) * H (x ∘ c') ∂(Measure.pi fun _ => P) := by
  classical
  let κ₂ := {j : κ' // ∀ i, a i ≠ a' j}
  let can : κ' → κ ⊕ κ₂ := fun j =>
    if h : ∃ i, a i = a' j then .inl h.choose else .inr ⟨j, fun i hi => h ⟨i, hi⟩⟩
  let e₁ : κ ⊕ κ₂ → ι₁ := Sum.elim a fun j => a' j.1
  let e₂ : κ ⊕ κ₂ → ι₂ := Sum.elim c fun j => c' j.1
  have h1 : Function.Injective e₁ :=
    ha.sumElim (fun i j h => Subtype.ext (ha' h)) fun i j => j.2 i
  have h2 : Function.Injective e₂ :=
    hc.sumElim (fun i j h => Subtype.ext (hc' h)) fun i j h => j.2 i ((hp i j.1).2 h)
  have c1 : ∀ j, e₁ (can j) = a' j := fun j => by
    by_cases h : ∃ i, a i = a' j
    · have : can j = .inl h.choose := dite_eq_left h
      rw [this]; exact h.choose_spec
    · have : can j = .inr ⟨j, fun i hi => h ⟨i, hi⟩⟩ := dite_eq_right h
      rw [this]; rfl
  have c2 : ∀ j, e₂ (can j) = c' j := fun j => by
    by_cases h : ∃ i, a i = a' j
    · have : can j = .inl h.choose := dite_eq_left h
      rw [this]; exact (hp _ _).1 h.choose_spec
    · have : can j = .inr ⟨j, fun i hi => h ⟨i, hi⟩⟩ := dite_eq_right h
      rw [this]; rfl
  have mG : Measurable fun t : κ ⊕ κ₂ → Z => F (t ∘ Sum.inl) * H (t ∘ can) :=
    (hF.comp (measurable_comp_idx _)).mul (hH.comp (measurable_comp_idx _))
  have r1 := int_comp_inj (P := P) h1 mG
  have r2 := int_comp_inj (P := P) h2 mG
  have d1 : ∀ x : ι₁ → Z, (x ∘ e₁) ∘ can = x ∘ a' := fun x => funext fun j => congrArg x (c1 j)
  have d2 : ∀ x : ι₂ → Z, (x ∘ e₂) ∘ can = x ∘ c' := fun x => funext fun j => congrArg x (c2 j)
  have d3 : ∀ x : ι₁ → Z, (x ∘ e₁) ∘ Sum.inl = x ∘ a := fun x => rfl
  have d4 : ∀ x : ι₂ → Z, (x ∘ e₂) ∘ Sum.inl = x ∘ c := fun x => rfl
  simp only [d1, d3] at r1
  simp only [d2, d4] at r2
  rw [r1, r2]

end Pattern

section Two
variable {Z : Type*} [MeasurableSpace Z] {ι : Type*} [DecidableEq ι]

/-- Takes the coordinates in `S` from the first copy and the others from the second. -/
def gl (S : Finset ι) (i : ι) : ι ⊕ ι := if i ∈ S then .inl i else .inr i

lemma gl_mem {S : Finset ι} {i : ι} (h : i ∈ S) : gl S i = .inl i := by unfold gl; rw [ite_eq_left h]
lemma gl_notMem {S : Finset ι} {i : ι} (h : i ∉ S) : gl S i = .inr i := by unfold gl; rw [ite_eq_right h]

lemma gl_injective (S : Finset ι) : Function.Injective (gl S) := by
  intro i j h
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp only [gl_mem, gl_notMem, hi, hj, not_false_eq_true, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;>
    exact h

lemma inl_eq_gl {S : Finset ι} {i j : ι} : (Sum.inl i : ι ⊕ ι) = gl S j ↔ i = j ∧ j ∈ S := by
  by_cases hj : j ∈ S
  · rw [gl_mem hj]; simp [hj]
  · rw [gl_notMem hj]; simp [hj]

variable [Fintype ι]

/-- Expected product of two runs that share the coordinates in `S` and draw the others
separately, i.e. `E[E[F | x_S] · E[H | x_S]]`. -/
noncomputable def two (P : Measure Z) (F H : (ι → Z) → ℝ) (S : Finset ι) : ℝ :=
  ∫ t : ι ⊕ ι → Z, F (t ∘ Sum.inl) * H (t ∘ gl S) ∂(Measure.pi fun _ => P)

variable {P : Measure Z} [IsProbabilityMeasure P] {F H : (ι → Z) → ℝ}

lemma two_symm (hF : Measurable F) (hH : Measurable H) (S : Finset ι) : two P F H S = two P H F S := by
  unfold two
  rw [int_pattern hF hH Sum.inl_injective (gl_injective S) (gl_injective S) Sum.inl_injective fun i j => by
    rw [inl_eq_gl, eq_comm (a := gl S i), inl_eq_gl]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩]
  exact integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)

lemma two_univ (hF : Measurable F) (hH : Measurable H) :
    two P F H Finset.univ = ∫ x, F x * H x ∂(Measure.pi fun _ => P) := by
  have e : gl (Finset.univ : Finset ι) = Sum.inl := funext fun i => gl_mem (Finset.mem_univ i)
  unfold two; rw [e]
  exact int_comp_inj (P := P) Sum.inl_injective (hF.mul hH)

omit [IsProbabilityMeasure P] in
lemma two_dep_right {T : Finset ι} (hT : ∀ x x', (∀ i ∈ T, x i = x' i) → H x = H x') (S : Finset ι) :
    two P F H S = two P F H (S ∩ T) := by
  unfold two
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  show F (t ∘ Sum.inl) * H (t ∘ gl S) = F (t ∘ Sum.inl) * H (t ∘ gl (S ∩ T))
  rw [hT (t ∘ gl S) (t ∘ gl (S ∩ T)) fun i hi => ?_]
  show t (gl S i) = t (gl (S ∩ T) i)
  by_cases h : i ∈ S
  · rw [gl_mem h, gl_mem (Finset.mem_inter.2 ⟨h, hi⟩)]
  · rw [gl_notMem h, gl_notMem fun hh => h (Finset.mem_inter.1 hh).1]

lemma two_dep_left (hF : Measurable F) (hH : Measurable H) {T : Finset ι}
    (hT : ∀ x x', (∀ i ∈ T, x i = x' i) → F x = F x') (S : Finset ι) :
    two P F H S = two P F H (S ∩ T) := by
  rw [two_symm hF hH, two_dep_right hT, two_symm hH hF]

lemma integrable_two (h2F : MemLp F 2 (Measure.pi fun _ => P)) (h2H : MemLp H 2 (Measure.pi fun _ => P))
    (S : Finset ι) :
    Integrable (fun t : ι ⊕ ι → Z => F (t ∘ Sum.inl) * H (t ∘ gl S)) (Measure.pi fun _ => P) :=
  (h2F.comp_measurePreserving (mp_comp_inj P Sum.inl_injective)).integrable_mul
    (h2H.comp_measurePreserving (mp_comp_inj P (gl_injective S)))

lemma two_center_right (hF : Measurable F) (hH : Measurable H) (h2F : MemLp F 2 (Measure.pi fun _ => P))
    (h2H : MemLp H 2 (Measure.pi fun _ => P)) {p : ι} (hc : ∀ x, ∫ z, H (Function.update x p z) ∂P = 0)
    {S : Finset ι} (hp : p ∉ S) : two P F H S = 0 := by
  have mp := update_mp' (ι := ι ⊕ ι) P (.inr p)
  have mG : Measurable fun t : ι ⊕ ι → Z => F (t ∘ Sum.inl) * H (t ∘ gl S) :=
    (hF.comp (measurable_comp_idx _)).mul (hH.comp (measurable_comp_idx _))
  have hi' := (mp.integrable_comp mG.aestronglyMeasurable).2 (integrable_two h2F h2H S)
  unfold two
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable mG.aestronglyMeasurable]
  refine (integral_prod _ hi').trans ?_
  have : ∀ t : ι ⊕ ι → Z, ∫ z, ((fun t : ι ⊕ ι → Z => F (t ∘ Sum.inl) * H (t ∘ gl S)) ∘
      fun q : (ι ⊕ ι → Z) × Z => Function.update q.1 (.inr p) q.2) (t, z) ∂P = 0 := fun t => by
    have e1 : ∀ z, (Function.update t (.inr p) z) ∘ Sum.inl = t ∘ Sum.inl := fun z => funext fun i =>
      Function.update_of_ne (by simp) _ _
    have e2 : ∀ z, (Function.update t (.inr p) z) ∘ gl S = Function.update (t ∘ gl S) p z := fun z =>
      funext fun i => by
        by_cases hi : i = p
        · subst hi; simp [gl_notMem hp]
        · rw [Function.update_of_ne hi]
          refine Function.update_of_ne (fun hh => hi ?_) _ _
          exact gl_injective S (hh.trans (gl_notMem hp).symm)
    have e3 : ∀ z, ((fun t : ι ⊕ ι → Z => F (t ∘ Sum.inl) * H (t ∘ gl S)) ∘
        fun q : (ι ⊕ ι → Z) × Z => Function.update q.1 (.inr p) q.2) (t, z)
        = F (t ∘ Sum.inl) * H (Function.update (t ∘ gl S) p z) := fun z => by
      show F ((Function.update t (.inr p) z) ∘ Sum.inl) * H ((Function.update t (.inr p) z) ∘ gl S) = _
      rw [e1, e2]
    simp only [e3]
    rw [integral_const_mul, hc, mul_zero]
  simp only [this, integral_zero]

lemma two_center_left (hF : Measurable F) (hH : Measurable H) (h2F : MemLp F 2 (Measure.pi fun _ => P))
    (h2H : MemLp H 2 (Measure.pi fun _ => P)) {p : ι} (hc : ∀ x, ∫ z, F (Function.update x p z) ∂P = 0)
    {S : Finset ι} (hp : p ∉ S) : two P F H S = 0 := by
  rw [two_symm hF hH]; exact two_center_right hH hF h2H h2F hc hp

lemma two_perm (hF : Measurable F) (hH : Measurable H) (σ : Equiv.Perm ι) (S : Finset ι) :
    two P (fun x => F (x ∘ σ)) (fun x => H (x ∘ σ)) (S.map σ.toEmbedding) = two P F H S := by
  unfold two
  refine int_pattern (a := fun i => (Sum.inl (σ i) : ι ⊕ ι)) (a' := fun i => gl (S.map σ.toEmbedding) (σ i))
    hF hH (Sum.inl_injective.comp σ.injective) ((gl_injective _).comp σ.injective) Sum.inl_injective
    (gl_injective S) fun i j => ?_
  rw [inl_eq_gl, inl_eq_gl]
  simp

theorem two_comb {U : Type*} (s : Finset U) {F : U → (ι → Z) → ℝ} (hF : ∀ u, Measurable (F u))
    (h2 : ∀ u, MemLp (F u) 2 (Measure.pi fun _ => P)) (σ : U → ℝ) (S : U → Finset ι) :
    0 ≤ ∑ u ∈ s, ∑ v ∈ s, σ u * σ v * two P (F u) (F v) (S u ∩ S v) := by
  let g : (ι ⊕ ι → Z) → ℝ := fun t => ∑ u ∈ s, σ u * F u (t ∘ gl (S u))
  have mF : ∀ u, Measurable fun t : ι ⊕ ι → Z => F u (t ∘ gl (S u)) := fun u =>
    (hF u).comp (measurable_comp_idx _)
  have lF : ∀ u, MemLp (fun t : ι ⊕ ι → Z => F u (t ∘ gl (S u))) 2 (Measure.pi fun _ => P) := fun u =>
    (h2 u).comp_measurePreserving (mp_comp_inj P (gl_injective (S u)))
  have mg : Measurable g := Finset.measurable_fun_sum _ fun u _ => (mF u).const_mul _
  have g2 : MemLp g 2 (Measure.pi fun _ => P) := memLp_finsetSum _ fun u _ => (lF u).const_mul _
  have h0 := two_copy_nonneg mg g2
  have ex : ∀ x : ι ⊕ (ι ⊕ ι) → Z, g (x ∘ cp1 ι ι) * g (x ∘ cp2 ι ι)
      = ∑ u ∈ s, ∑ v ∈ s, σ u * σ v * (F u (x ∘ fun i => cp1 ι ι (gl (S u) i))
        * F v (x ∘ fun i => cp2 ι ι (gl (S v) i))) := fun x => by
    simp only [g, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      show σ u * F u (x ∘ fun i => cp1 ι ι (gl (S u) i)) * (σ v * F v (x ∘ fun i => cp2 ι ι (gl (S v) i))) = _
      ring
  have i1 : ∀ u, Function.Injective fun i => cp1 ι ι (gl (S u) i) := fun u =>
    (cp1 ι ι).injective.comp (gl_injective _)
  have i2 : ∀ u, Function.Injective fun i => cp2 ι ι (gl (S u) i) := fun u =>
    (cp2 ι ι).injective.comp (gl_injective _)
  have hint : ∀ u v, Integrable (fun x : ι ⊕ (ι ⊕ ι) → Z => F u (x ∘ fun i => cp1 ι ι (gl (S u) i))
      * F v (x ∘ fun i => cp2 ι ι (gl (S v) i))) (Measure.pi fun _ => P) := fun u v =>
    ((h2 u).comp_measurePreserving (mp_comp_inj P (i1 u))).integrable_mul
      ((h2 v).comp_measurePreserving (mp_comp_inj P (i2 v)))
  have key : ∀ u v, ∫ x : ι ⊕ (ι ⊕ ι) → Z, F u (x ∘ fun i => cp1 ι ι (gl (S u) i))
      * F v (x ∘ fun i => cp2 ι ι (gl (S v) i)) ∂(Measure.pi fun _ => P) = two P (F u) (F v) (S u ∩ S v) :=
    fun u v => by
      unfold two
      refine int_pattern (hF u) (hF v) (i1 u) (i2 v) Sum.inl_injective (gl_injective _) fun i j => ?_
      rw [inl_eq_gl, Finset.mem_inter]
      by_cases hi : i ∈ S u <;> by_cases hj : j ∈ S v
      · rw [gl_mem hi, gl_mem hj]
        show (Sum.inl i : ι ⊕ (ι ⊕ ι)) = Sum.inl j ↔ _
        rw [Sum.inl.injEq]
        constructor
        · rintro rfl; exact ⟨rfl, hi, hj⟩
        · exact fun h => h.1
      · rw [gl_mem hi, gl_notMem hj]
        show (Sum.inl i : ι ⊕ (ι ⊕ ι)) = Sum.inr (Sum.inr j) ↔ _
        simp [hj]
      · rw [gl_notMem hi, gl_mem hj]
        show (Sum.inr (Sum.inl i) : ι ⊕ (ι ⊕ ι)) = Sum.inl j ↔ _
        simp only [reduceCtorEq, false_iff]
        rintro ⟨rfl, h, -⟩; exact hi h
      · rw [gl_notMem hi, gl_notMem hj]
        show (Sum.inr (Sum.inl i) : ι ⊕ (ι ⊕ ι)) = Sum.inr (Sum.inr j) ↔ _
        simp [hj]
  simp only [ex] at h0
  rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => (hint u v).const_mul _] at h0
  refine h0.trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_))
  rw [integral_finsetSum _ fun v _ => (hint u v).const_mul _]
  exact Finset.sum_congr rfl fun v _ => by rw [integral_const_mul, key]

omit [Fintype ι] in
lemma alt_zero (g : Finset ι → ℝ) {A B : Finset ι} (hA : A ⊆ B) (hne : A ≠ B) :
    ∑ E ∈ B.powerset, (-1 : ℝ) ^ E.card * g (A ∩ E) = 0 := by
  obtain ⟨i, hi, hiA⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hA, hne⟩)
  rw [← Finset.insert_erase hi, Finset.sum_powerset_insert (Finset.notMem_erase i B), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun E hE => ?_
  have hiE : i ∉ E := fun h => (Finset.mem_erase.1 (Finset.mem_powerset.1 hE h)).1 rfl
  rw [Finset.card_insert_of_notMem hiE, Finset.inter_insert_of_notMem hiA, pow_succ]
  ring

theorem two_diff (hF : Measurable F) (h2 : MemLp F 2 (Measure.pi fun _ => P)) (S₀ B : Finset ι) :
    0 ≤ ∑ A ∈ B.powerset, (-1 : ℝ) ^ B.card * (-1) ^ A.card * two P F F (S₀ ∪ A) := by
  have h0 := two_comb (P := P) B.powerset (F := fun _ => F) (fun _ => hF) (fun _ => h2)
    (fun A => (-1 : ℝ) ^ A.card) fun A => S₀ ∪ A
  rw [Finset.sum_eq_single B] at h0
  · refine h0.trans (le_of_eq (Finset.sum_congr rfl fun A hA => ?_))
    rw [← Finset.union_inter_distrib_left, Finset.inter_eq_right.2 (Finset.mem_powerset.1 hA)]
  · intro A hA hne
    have := alt_zero (fun E => two P F F (S₀ ∪ E)) (Finset.mem_powerset.1 hA) hne
    simp only [← Finset.union_inter_distrib_left, mul_assoc, ← Finset.mul_sum]
    rw [this, mul_zero]
  · intro h; exact absurd (Finset.mem_powerset_self B) h

end Two

end PriceOfTable
