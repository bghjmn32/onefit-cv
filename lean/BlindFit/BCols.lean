import BlindFit.BChi
/-! # Orthonormal combinations of the columns of the table

For orthonormal vectors `u 1, …, u d` the numbers `∑ c, u t c * G a c` have the same joint law as a fixed linear map of
independent centred normals, and the correlation `ρ` enters only through the variances of `d²` of these normals: they are
`1 + ρ` or `1 - ρ`. -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable NetPrice

namespace BlindFit.BlkB
variable {d N : ℕ}

/-- The index set of the independent normals: a block of the size `d × d` and a block of the size `d × N`. -/
abbrev Idx (d N : ℕ) := (Fin d × Fin d) ⊕ (Fin d × Fin N)

/-- The variances of the small block. -/
noncomputable def vr (ρ : ℝ) (p q : Fin d) : ℝ := if p ≤ q then 1 + ρ else 1 - ρ

/-- The standard deviations of all independent normals. -/
noncomputable def sc (ρ : ℝ) : Idx d N → ℝ
  | .inl q => √(vr ρ q.1 q.2)
  | .inr _ => 1

/-- The coefficient of the normal `(s, q)` in the entry `(s, q)` of the small block. -/
noncomputable def ca (s q : Fin d) : ℝ := if s = q then 1 else if s < q then √(1 / 2) else -√(1 / 2)

/-- The coefficient of the normal `(q, s)` in the entry `(s, q)` of the small block. -/
noncomputable def cb (s q : Fin d) : ℝ := if s = q then 0 else √(1 / 2)

theorem ca_sq (ρ : ℝ) (s q : Fin d) :
    ca s q * ca s q * vr ρ s q + cb s q * cb s q * vr ρ q s = 1 + ρ * (if s = q then 1 else 0) := by
  have e : √(1 / 2 : ℝ) * √(1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  unfold ca cb vr
  rcases lt_trichotomy s q with h | h | h
  · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right h.ne, ite_eq_left h.le, ite_eq_right (not_le.2 h), ite_eq_right h.ne, e]; ring
  · subst h; simp
  · rw [ite_eq_right h.ne', ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne', ite_eq_right (not_le.2 h), ite_eq_left h.le, ite_eq_right h.ne', neg_mul_neg, e]
    ring

theorem ca_cb (ρ : ℝ) (s t : Fin d) :
    ca s t * cb t s * vr ρ s t + cb s t * ca t s * vr ρ t s = ρ * (if s = t then 0 else 1) := by
  have e : √(1 / 2 : ℝ) * √(1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  unfold ca cb vr
  rcases lt_trichotomy s t with h | h | h
  · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right h.ne', ite_eq_left h.le, ite_eq_right h.ne, ite_eq_right h.ne', ite_eq_right (not_lt.2 h.le),
      ite_eq_right (not_le.2 h), ite_eq_right h.ne, mul_neg, e]
    ring
  · subst h; simp
  · rw [ite_eq_right h.ne', ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne, ite_eq_right (not_le.2 h), ite_eq_right h.ne', ite_eq_right h.ne, ite_eq_left h,
      ite_eq_left h.le, ite_eq_right h.ne', neg_mul, e]
    ring

/-- The fixed linear map. The second block carries the part of the columns that is orthogonal to `u`, the first block the
rest. -/
noncomputable def phi (u : Fin d → Fin N → ℝ) (t : Fin d × Fin N) : Idx d N → ℝ
  | .inl q => (if q.1 = t.1 then ca t.1 q.2 * u q.2 t.2 else 0) + (if q.2 = t.1 then cb t.1 q.1 * u q.1 t.2 else 0)
  | .inr q => if q.1 = t.1 then (if q.2 = t.2 then 1 else 0) - ∑ j, u j q.2 * u j t.2 else 0

/-! ### Sums over the small block -/

theorem sum_row (s t : Fin d) (f g : Fin d → ℝ) (v : Fin d → Fin d → ℝ) :
    ∑ p, ∑ q, (if p = s then f q else 0) * (if p = t then g q else 0) * v p q
      = if s = t then ∑ q, f q * g q * v s q else 0 := by
  rw [Finset.sum_eq_single s (fun p _ hp => by simp [hp]) (by simp)]
  by_cases h : s = t
  · simp [h]
  · simp [h]

theorem sum_cross (s t : Fin d) (f g : Fin d → ℝ) (v : Fin d → Fin d → ℝ) :
    ∑ p, ∑ q, (if p = s then f q else 0) * (if q = t then g p else 0) * v p q = f t * g s * v s t := by
  rw [Finset.sum_eq_single s (fun p _ hp => by simp [hp]) (by simp),
    Finset.sum_eq_single t (fun q _ hq => by simp [hq]) (by simp)]
  simp

/-- The covariance of the first block. -/
theorem sum_inl (ρ : ℝ) (u : Fin d → Fin N → ℝ) (s t : Fin d) (a a' : Fin N) :
    ∑ p, ∑ q, ((if p = s then ca s q * u q a else 0) + (if q = s then cb s p * u p a else 0))
        * ((if p = t then ca t q * u q a' else 0) + (if q = t then cb t p * u p a' else 0)) * vr ρ p q
      = (if s = t then ∑ j, u j a * u j a' else 0) + ρ * (u s a' * u t a) := by
  have h1 := sum_row s t (fun q => ca s q * u q a) (fun q => ca t q * u q a') (vr ρ)
  have h2 := sum_cross s t (fun q => ca s q * u q a) (fun p => cb t p * u p a') (vr ρ)
  have h3 := sum_cross t s (fun q => ca t q * u q a') (fun p => cb s p * u p a) (vr ρ)
  have h4 := sum_row s t (fun p => cb s p * u p a) (fun p => cb t p * u p a') (fun q p => vr ρ p q)
  rw [Finset.sum_comm] at h4
  have e : ∀ p q, ((if p = s then ca s q * u q a else 0) + (if q = s then cb s p * u p a else 0))
        * ((if p = t then ca t q * u q a' else 0) + (if q = t then cb t p * u p a' else 0)) * vr ρ p q
      = (if p = s then ca s q * u q a else 0) * (if p = t then ca t q * u q a' else 0) * vr ρ p q
        + (if p = s then ca s q * u q a else 0) * (if q = t then cb t p * u p a' else 0) * vr ρ p q
        + (if p = t then ca t q * u q a' else 0) * (if q = s then cb s p * u p a else 0) * vr ρ p q
        + (if q = s then cb s p * u p a else 0) * (if q = t then cb t p * u p a' else 0) * vr ρ p q := fun p q => by ring
  simp only [e, Finset.sum_add_distrib]
  rw [h1, h2, h3, h4]
  have c := ca_cb ρ s t
  by_cases h : s = t
  · subst h
    rw [ite_eq_left rfl, mul_zero] at c
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    have k : ∀ q, ca s q * u q a * (ca s q * u q a') * vr ρ s q + cb s q * u q a * (cb s q * u q a') * vr ρ q s
        = u q a * u q a' + (if s = q then ρ * (u q a * u q a') else 0) := fun q => by
      have := ca_sq ρ s q
      split_ifs at this ⊢ <;> linear_combination (u q a * u q a') * this
    have k2 := Finset.sum_congr rfl fun q (_ : q ∈ univ) => k q
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ s)] at k2
    linear_combination k2 + (u s a * u s a') * c
  · rw [ite_eq_right h, mul_one] at c
    rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    linear_combination (u t a * u s a') * c

/-- The covariance of the second block. -/
theorem sum_inr (u : Fin d → Fin N → ℝ) (hu : ∀ s t, ∑ c, u s c * u t c = if s = t then 1 else 0) (s t : Fin d)
    (a a' : Fin N) :
    ∑ p, ∑ c, (if p = s then (if c = a then 1 else 0) - ∑ j, u j c * u j a else 0)
        * (if p = t then (if c = a' then 1 else 0) - ∑ j, u j c * u j a' else 0)
      = if s = t then (if a = a' then 1 else 0) - ∑ j, u j a * u j a' else 0 := by
  rw [Finset.sum_eq_single s (fun p _ hp => by simp [hp]) (by simp)]
  by_cases h : s = t
  · subst h
    simp only [ite_true]
    have k : ∑ c, (∑ j, u j c * u j a) * (∑ j, u j c * u j a') = ∑ j, u j a * u j a' := by
      simp_rw [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      have e : ∀ l, ∑ c, u j c * u j a * (u l c * u l a') = (if j = l then 1 else 0) * (u j a * u l a') := fun l => by
        rw [← hu j l, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
      simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [k]
    have m : ∑ j, u j a' * u j a = ∑ j, u j a * u j a' := Finset.sum_congr rfl fun j _ => mul_comm _ _
    have m' : (if a' = a then (1 : ℝ) else 0) = if a = a' then 1 else 0 := by simp only [eq_comm]
    rw [m, m']
    ring
  · simp [h]

/-- The covariances of the fixed linear map of the independent normals. -/
theorem dot_phi {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (u : Fin d → Fin N → ℝ)
    (hu : ∀ s t, ∑ c, u s c * u t c = if s = t then 1 else 0) (x y : Fin d × Fin N) :
    dot (fun i => phi u x i * sc ρ i) (fun i => phi u y i * sc ρ i)
      = (if x.1 = y.1 ∧ x.2 = y.2 then 1 else 0) + ρ * (u x.1 y.2 * u y.1 x.2) := by
  obtain ⟨s, a⟩ := x
  obtain ⟨t, a'⟩ := y
  have hv : ∀ p q : Fin d, √(vr ρ p q) * √(vr ρ p q) = vr ρ p q := fun p q =>
    Real.mul_self_sqrt (by unfold vr; split_ifs <;> linarith)
  unfold dot
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have i1 := sum_inl ρ u s t a a'
  have i2 := sum_inr u hu s t a a'
  have e1 : ∀ p q : Fin d, phi u (s, a) (.inl (p, q)) * sc ρ (.inl (p, q) : Idx d N)
        * (phi u (t, a') (.inl (p, q)) * sc ρ (.inl (p, q) : Idx d N))
      = ((if p = s then ca s q * u q a else 0) + (if q = s then cb s p * u p a else 0))
        * ((if p = t then ca t q * u q a' else 0) + (if q = t then cb t p * u p a' else 0)) * vr ρ p q := fun p q => by
    rw [← hv p q]; simp only [phi, sc]; ring
  have e2 : ∀ (p : Fin d) (c : Fin N), phi u (s, a) (.inr (p, c)) * sc ρ (.inr (p, c) : Idx d N)
        * (phi u (t, a') (.inr (p, c)) * sc ρ (.inr (p, c) : Idx d N))
      = (if p = s then (if c = a then 1 else 0) - ∑ j, u j c * u j a else 0)
        * (if p = t then (if c = a' then 1 else 0) - ∑ j, u j c * u j a' else 0) := fun p c => by
    simp only [phi, sc, mul_one]
  simp only [e1, e2]
  rw [i1, i2]
  by_cases h : s = t
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [h, true_and]
    ring
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right fun h' => h h'.1]
    ring

/-- The covariances of the orthonormal combinations of the columns of the table. -/
theorem ip_cols {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (u : Fin d → Fin N → ℝ)
    (hu : ∀ s t, ∑ c, u s c * u t c = if s = t then 1 else 0) (x y : Fin d × Fin N) :
    ip (∑ c, u x.1 c • coef ρ x.2 c) (∑ c, u y.1 c • coef ρ y.2 c)
      = (if x.1 = y.1 ∧ x.2 = y.2 then 1 else 0) + ρ * (u x.1 y.2 * u y.1 x.2) := by
  obtain ⟨s, a⟩ := x
  obtain ⟨t, a'⟩ := y
  simp only [ip_sum_left, ip_sum_right, ip_smul_left, ip_smul_right, ip_coef h0 h1]
  have f1 : ∀ x, ∑ c, u s c * (if a = a' ∧ c = x then (1 : ℝ) else 0) = if a = a' then u s x else 0 := fun x => by
    by_cases h : a = a'
    · simp [h]
    · simp [h]
  have f2 : ∀ x, ∑ c, u s c * (ρ * if a = x ∧ c = a' then (1 : ℝ) else 0) = if a = x then ρ * u s a' else 0 := fun x => by
    by_cases h : a = x
    · simp [h, mul_comm]
    · simp [h]
  simp only [mul_add, Finset.sum_add_distrib, f1, f2]
  have g1 : ∑ x, u t x * (if a = a' then u s x else 0) = if s = t ∧ a = a' then 1 else 0 := by
    by_cases h : a = a'
    · simp only [h, ite_true, and_true]
      rw [← hu s t]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    · simp [h]
  have g2 : ∑ x, u t x * (if a = x then ρ * u s a' else 0) = ρ * (u s a' * u t a) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  rw [g1, g2]

/-- **The orthonormal combinations of the columns.** Their joint law is the law of the fixed linear map `phi u` of independent
centred normals with the standard deviations `sc ρ`. -/
theorem map_cols {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (u : Fin d → Fin N → ℝ)
    (hu : ∀ s t, ∑ c, u s c * u t c = if s = t then 1 else 0) :
    (tabLaw N ρ).map (fun G (x : Fin d × Fin N) => ∑ c, u x.1 c * G x.2 c)
      = ((gs (Idx d N)).map fun z i => sc ρ i * z i).map (fun z x => dot (phi u x) z) := by
  have m1 : Measurable (fun (G : Tab N) (x : Fin d × Fin N) => ∑ c, u x.1 c * G x.2 c) := by fun_prop
  have m2 : Measurable (fun (z : Idx d N → ℝ) i => sc ρ i * z i) := by fun_prop
  have m3 : Measurable (fun (z : Idx d N → ℝ) (x : Fin d × Fin N) => dot (phi u x) z) :=
    Measurable.of_eval fun x => measurable_dot _
  have h := map_lin_eq_of_ip_eq (fun x : Fin d × Fin N => ∑ c, u x.1 c • coef ρ x.2 c)
    (fun x (_ : Unit) => fun i : Idx d N => phi u x i * sc ρ i) (fun x y => by
      rw [ip_unit, dot_phi h0 h1 u hu, ip_cols h0 h1 u hu])
  rw [tabLaw, Measure.map_map m1 (measurable_tab ρ), Measure.map_map m3 m2, gs_eq,
    Measure.map_map (m3.comp m2) (measurable_pi_apply ())]
  have e1 : ((fun (G : Tab N) (x : Fin d × Fin N) => ∑ c, u x.1 c * G x.2 c) ∘ tab ρ)
      = fun γ x => lin (∑ c, u x.1 c • coef ρ x.2 c) γ := by
    funext γ x
    simp only [Function.comp, lin_sum, lin_smul, tab_eq_lin]
  have e2 : (((fun (z : Idx d N → ℝ) (x : Fin d × Fin N) => dot (phi u x) z) ∘ fun z i => sc ρ i * z i)
      ∘ fun γ : Unit → Idx d N → ℝ => γ ()) = fun γ x => lin (fun _ : Unit => fun i => phi u x i * sc ρ i) γ := by
    funext γ x
    simp only [Function.comp, lin_unit, dot, mul_assoc]
  rw [e1, e2]
  exact h

end BlindFit.BlkB
