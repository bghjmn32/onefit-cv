import EchoFit.Iface
/-! # Calculus on random subsets

Expectation, conditioning on one coordinate, Efron–Stein, moments of the centred indicators, and the passage from
uniform random numbers to random subsets. -/

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit

section Basic
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {F F' : Finset ι → ℝ}

theorem prod_ite_split (G : Finset ι) (f g : ι → ℝ) :
    ∏ j, (if j ∈ G then f j else g j) = (∏ j ∈ G, f j) * ∏ j ∈ univ \ G, g j := by
  rw [← Finset.prod_sdiff (Finset.subset_univ G), mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun j hj => by simp [hj]
  · exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_sdiff.mp hj).2]

/-- Expectation of a product over the coordinates. -/
theorem Ex_prod (p f g : ι → ℝ) :
    Ex p (fun G => ∏ j, if j ∈ G then f j else g j) = ∏ j, (p j * f j + (1 - p j) * g j) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [wt, ← Finset.prod_mul_distrib, ← prod_ite_split]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j ∈ G <;> simp [h]

theorem sum_wt (p : ι → ℝ) : ∑ G : Finset ι, wt p G = 1 := by
  have h := Ex_prod p (fun _ => 1) (fun _ => 1)
  simpa [Ex] using h

theorem wt_nonneg (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1) (G : Finset ι) : 0 ≤ wt p G :=
  Finset.prod_nonneg fun j _ => by by_cases h : j ∈ G <;> simp [h, h0 j, h1 j]

theorem Ex_const (p : ι → ℝ) (c : ℝ) : Ex p (fun _ => c) = c := by
  unfold Ex; rw [← Finset.sum_mul, sum_wt, one_mul]

theorem Ex_add (p : ι → ℝ) (F F' : Finset ι → ℝ) : Ex p (fun G => F G + F' G) = Ex p F + Ex p F' := by
  unfold Ex; simp only [mul_add, Finset.sum_add_distrib]

theorem Ex_sub (p : ι → ℝ) (F F' : Finset ι → ℝ) : Ex p (fun G => F G - F' G) = Ex p F - Ex p F' := by
  unfold Ex; simp only [mul_sub, Finset.sum_sub_distrib]

theorem Ex_const_mul (p : ι → ℝ) (c : ℝ) (F : Finset ι → ℝ) : Ex p (fun G => c * F G) = c * Ex p F := by
  unfold Ex; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun G _ => by ring

theorem Ex_mul_const (p : ι → ℝ) (c : ℝ) (F : Finset ι → ℝ) : Ex p (fun G => F G * c) = Ex p F * c := by
  unfold Ex; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun G _ => by ring

theorem Ex_div_const (p : ι → ℝ) (c : ℝ) (F : Finset ι → ℝ) : Ex p (fun G => F G / c) = Ex p F / c := by
  simp only [div_eq_mul_inv]; exact Ex_mul_const p c⁻¹ F

theorem Ex_neg (p : ι → ℝ) (F : Finset ι → ℝ) : Ex p (fun G => - F G) = - Ex p F := by
  unfold Ex; simp only [mul_neg, Finset.sum_neg_distrib]

theorem Ex_sum {κ : Type*} (s : Finset κ) (p : ι → ℝ) (F : κ → Finset ι → ℝ) :
    Ex p (fun G => ∑ i ∈ s, F i G) = ∑ i ∈ s, Ex p (F i) := by
  unfold Ex; simp only [Finset.mul_sum]; exact Finset.sum_comm

theorem Ex_congr (h : ∀ G, F G = F' G) : Ex p F = Ex p F' := by rw [show F = F' from funext h]

theorem Ex_mono (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1) (h : ∀ G, F G ≤ F' G) : Ex p F ≤ Ex p F' :=
  Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (h G) (wt_nonneg h0 h1 G)

theorem Ex_nonneg (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1) (h : ∀ G, 0 ≤ F G) : 0 ≤ Ex p F :=
  Finset.sum_nonneg fun G _ => mul_nonneg (wt_nonneg h0 h1 G) (h G)

theorem abs_Ex_le (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1) (F : Finset ι → ℝ) : |Ex p F| ≤ Ex p (fun G => |F G|) := by
  rw [abs_le, ← Ex_neg]
  exact ⟨Ex_mono h0 h1 fun G => neg_abs_le _, Ex_mono h0 h1 fun G => le_abs_self _⟩

/-- Cauchy–Schwarz. -/
theorem Ex_mul_sq_le (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1) (F F' : Finset ι → ℝ) :
    Ex p (fun G => F G * F' G) ^ 2 ≤ Ex p (fun G => F G ^ 2) * Ex p (fun G => F' G ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Finset ι)) (fun G => √(wt p G) * F G)
    (fun G => √(wt p G) * F' G)
  have e : ∀ G, √(wt p G) * √(wt p G) = wt p G := fun G => Real.mul_self_sqrt (wt_nonneg h0 h1 G)
  have e1 : ∀ G, √(wt p G) * F G * (√(wt p G) * F' G) = wt p G * (F G * F' G) := fun G => by
    calc _ = √(wt p G) * √(wt p G) * (F G * F' G) := by ring
      _ = _ := by rw [e]
  have e2 : ∀ (f : Finset ι → ℝ) G, (√(wt p G) * f G) ^ 2 = wt p G * f G ^ 2 := fun f G => by
    calc _ = √(wt p G) * √(wt p G) * f G ^ 2 := by ring
      _ = _ := by rw [e]
  simp only [e1, e2] at h
  exact h

theorem sq_Ex_le (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1) (F : Finset ι → ℝ) : Ex p F ^ 2 ≤ Ex p (fun G => F G ^ 2) := by
  have h := Ex_mul_sq_le h0 h1 F (fun _ => 1)
  simpa [Ex_const] using h

theorem Ex_abs_le_sqrt (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1) (F : Finset ι → ℝ) :
    Ex p (fun G => |F G|) ≤ √(Ex p (fun G => F G ^ 2)) := by
  refine Real.le_sqrt_of_sq_le ((sq_Ex_le h0 h1 _).trans (le_of_eq (Ex_congr fun G => sq_abs _)))

/-- Second moment about the mean. -/
theorem Ex_sq_eq (p : ι → ℝ) (F : Finset ι → ℝ) (c : ℝ) :
    Ex p (fun G => (F G - c) ^ 2) = Ex p (fun G => (F G - Ex p F) ^ 2) + (Ex p F - c) ^ 2 := by
  have e : ∀ G, (F G - c) ^ 2 = (F G - Ex p F) ^ 2 + (2 * (Ex p F - c) * (F G - Ex p F) + (Ex p F - c) ^ 2) :=
    fun G => by ring
  rw [Ex_congr e, Ex_add, Ex_add, Ex_const_mul, Ex_sub, Ex_const, Ex_const]
  ring

/-! ### Conditioning on one coordinate -/

/-- Weight of the coordinates other than `j`. -/
noncomputable def wtOff (p : ι → ℝ) (j : ι) (G : Finset ι) : ℝ := ∏ i ∈ univ.erase j, if i ∈ G then p i else 1 - p i

theorem wt_notMem (p : ι → ℝ) {j : ι} {G : Finset ι} (h : j ∉ G) : wt p G = (1 - p j) * wtOff p j G := by
  unfold wt wtOff
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ j)]
  simp [h]

theorem wt_insert (p : ι → ℝ) (j : ι) (G : Finset ι) : wt p (insert j G) = p j * wtOff p j G := by
  unfold wt wtOff
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ j)]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun i hi => by simp [Finset.mem_insert, Finset.ne_of_mem_erase hi]

/-- Sum over the subsets that avoid `j`. -/
theorem Ex_eq_off (p : ι → ℝ) (j : ι) (F : Finset ι → ℝ) :
    Ex p F = ∑ G ∈ (univ.erase j).powerset, wtOff p j G * ((1 - p j) * F G + p j * F (insert j G)) := by
  have h : (univ : Finset (Finset ι)) = (insert j (univ.erase j)).powerset := by
    rw [Finset.insert_erase (Finset.mem_univ j), Finset.powerset_univ]
  unfold Ex
  rw [h, Finset.sum_powerset_insert (Finset.notMem_erase j univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun G hG => ?_
  have hj : j ∉ G := fun hj => Finset.notMem_erase j univ (Finset.mem_powerset.mp hG hj)
  rw [wt_notMem p hj, wt_insert]; ring

/-- Averaging over whether `j` is selected. -/
theorem Ex_split (p : ι → ℝ) (j : ι) (F : Finset ι → ℝ) :
    Ex p F = Ex p (fun G => p j * F (insert j G) + (1 - p j) * F (G.erase j)) := by
  rw [Ex_eq_off p j F, Ex_eq_off p j]
  refine Finset.sum_congr rfl fun G hG => ?_
  have hj : j ∉ G := fun hj => Finset.notMem_erase j univ (Finset.mem_powerset.mp hG hj)
  rw [Finset.insert_idem, Finset.erase_insert hj, Finset.erase_eq_of_notMem hj]; ring

/-- A function that does not look at `j` is independent of the event `j ∈ G`. -/
theorem Ex_ite_mem (p : ι → ℝ) (j : ι) (α β : ℝ) (F : Finset ι → ℝ) :
    Ex p (fun G => (if j ∈ G then α else β) * F (G.erase j)) = (p j * α + (1 - p j) * β) * Ex p (fun G => F (G.erase j)) := by
  rw [Ex_split p j, ← Ex_const_mul]
  refine Ex_congr fun G => ?_
  simp only [Finset.mem_insert_self, ite_true, Finset.notMem_erase, ite_false, Finset.erase_insert_eq_erase, Finset.erase_idem]
  ring

/-- The value at the subset with `j` taken out, from the value on the event `j ∉ G`. -/
theorem Ex_erase (p : ι → ℝ) (j : ι) (F : Finset ι → ℝ) :
    (1 - p j) * Ex p (fun G => F (G.erase j)) = Ex p (fun G => if j ∈ G then 0 else F G) := by
  have h := Ex_ite_mem p j 0 1 F
  rw [mul_zero, zero_add, mul_one] at h
  rw [← h]
  refine Ex_congr fun G => ?_
  by_cases hj : j ∈ G
  · simp [hj]
  · simp [hj]

/-! ### Moments of the centred indicators -/

omit [Fintype ι] in
theorem dev_erase_self (t : ℝ) (G : Finset ι) (j : ι) : dev t (G.erase j) j = -t := by simp [dev]
omit [Fintype ι] in
theorem dev_insert_self (t : ℝ) (G : Finset ι) (j : ι) : dev t (insert j G) j = 1 - t := by simp [dev]
omit [Fintype ι] in
theorem dev_erase_ne (t : ℝ) (G : Finset ι) {i j : ι} (h : i ≠ j) : dev t (G.erase j) i = dev t G i := by simp [dev, h]
omit [Fintype ι] in
theorem dev_insert_ne (t : ℝ) (G : Finset ι) {i j : ι} (h : i ≠ j) : dev t (insert j G) i = dev t G i := by simp [dev, h]

theorem Ex_dev_mul_dev (t : ℝ) (i j : ι) :
    Ex (fun _ : ι => t) (fun G => dev t G i * dev t G j) = if i = j then t * (1 - t) else 0 := by
  rw [Ex_split _ i]
  by_cases h : i = j
  · subst h
    simp only [dev_insert_self, dev_erase_self, ite_true]
    rw [Ex_const]; ring
  · simp only [dev_insert_self, dev_erase_self, dev_insert_ne t _ (Ne.symm h), dev_erase_ne t _ (Ne.symm h), h, ite_false]
    rw [show (fun G : Finset ι => t * ((1 - t) * dev t G j) + (1 - t) * (-t * dev t G j)) = fun _ => (0 : ℝ) from
      funext fun G => by ring, Ex_const]

/-- Second moment of a linear statistic of the centred indicators. -/
theorem Ex_sum_dev_sq (t : ℝ) (c : ι → ℝ) :
    Ex (fun _ : ι => t) (fun G => (∑ j, c j * dev t G j) ^ 2) = t * (1 - t) * ∑ j, c j ^ 2 := by
  have e : ∀ G : Finset ι, (∑ j, c j * dev t G j) ^ 2 = ∑ i, ∑ j, c i * c j * (dev t G i * dev t G j) := fun G => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [Ex_congr e, Ex_sum]
  simp only [Ex_sum, Ex_const_mul, Ex_dev_mul_dev, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Ex_sum_sq_dev (t : ℝ) : Ex (fun _ : ι => t) (fun G => ∑ j, dev t G j ^ 2) = Fintype.card ι * (t * (1 - t)) := by
  rw [Ex_sum]
  have : ∀ j, Ex (fun _ : ι => t) (fun G => dev t G j ^ 2) = t * (1 - t) := fun j => by
    have h := Ex_dev_mul_dev t j j
    simp only [ite_true] at h
    rw [← h]; exact Ex_congr fun G => sq _
  simp [this]

theorem sum_dev_sq (t : ℝ) (G : Finset ι) :
    ∑ j, dev t G j ^ 2 = G.card * (1 - t) ^ 2 + ((Fintype.card ι : ℝ) - G.card) * t ^ 2 := by
  have e : ∀ j, dev t G j ^ 2 = (if j ∈ G then (1 - 2 * t) else 0) + t ^ 2 := fun j => by
    by_cases h : j ∈ G
    · simp [dev, h]; ring
    · simp [dev, h]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem sum_abs_dev_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (G : Finset ι) :
    ∑ j, |dev t G j| ≤ G.card + Fintype.card ι * t := by
  have e : ∀ j ∈ (univ : Finset ι), |dev t G j| ≤ (if j ∈ G then (1 : ℝ) else 0) + t := fun j _ => by
    by_cases h : j ∈ G
    · simp only [dev, h, ite_true]; rw [abs_of_nonneg (by linarith)]; linarith
    · simp only [dev, h, ite_false]; rw [zero_sub, abs_neg, abs_of_nonneg h0]; linarith
  refine (Finset.sum_le_sum e).trans (le_of_eq ?_)
  simp [Finset.sum_add_distrib]

end Basic

/-- The transposed matrix has the same operator norm. -/
theorem transpose_le {ι κ : Type*} [Fintype ι] [Fintype κ] {M : ι → κ → ℝ} {L : ℝ}
    (h : ∀ c : κ → ℝ, ∑ i, (∑ j, c j * M i j) ^ 2 ≤ L ^ 2 * ∑ j, c j ^ 2) (d : ι → ℝ) :
    ∑ j, (∑ i, d i * M i j) ^ 2 ≤ L ^ 2 * ∑ i, d i ^ 2 := by
  set c : κ → ℝ := fun j => ∑ i, d i * M i j with hc
  have h1 : ∑ j, c j ^ 2 = ∑ i, d i * ∑ j, c j * M i j := by
    have : ∀ j, c j ^ 2 = ∑ i, d i * (c j * M i j) := fun j => by
      rw [sq]; conv_lhs => rw [hc]
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [this]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ d fun i => ∑ j, c j * M i j
  rw [← h1] at h2
  have h3 := h c
  have h4 : 0 ≤ ∑ j, c j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h5 : 0 ≤ ∑ i, d i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases h4.eq_or_lt with h6 | h6
  · rw [← h6]; positivity
  · have h7 := h2.trans (mul_le_mul_of_nonneg_left h3 h5)
    refine le_of_mul_le_mul_right ?_ h6
    calc _ = (∑ j, c j ^ 2) ^ 2 := by ring
      _ ≤ _ := h7
      _ = _ := by ring

/-! ### From uniform numbers to random subsets -/

section Uniform
variable {b : ℕ}

theorem bm_ind {X : Type*} [MeasurableSpace X] {s : Set X} (hs : MeasurableSet s) :
    CVNet.BM (s.indicator fun _ => (1 : ℝ)) :=
  ⟨measurable_const.indicator hs, 1, fun x => by by_cases h : x ∈ s <;> simp [h]⟩

theorem unif_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : unif.real {t | t ≤ a} = a := by
  have hs : MeasurableSet {t : ℝ | t ≤ a} := measurableSet_Iic
  rw [unif, measureReal_restrict_apply hs]
  have : {t : ℝ | t ≤ a} ∩ Set.Icc 0 1 = Set.Icc 0 a := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨h2, h3, _⟩; exact ⟨h3, h2⟩
    · rintro ⟨h2, h3⟩; exact ⟨h3, h2, h3.trans h1⟩
  rw [this, Real.volume_real_Icc_of_le h0, sub_zero]

/-- A function of the selected subset is measurable when its values and the probabilities are. -/
theorem measurable_pick {X : Type*} [MeasurableSpace X] {p u : X → Fin b → ℝ} (hp : ∀ j, Measurable fun x => p x j)
    (hu : ∀ j, Measurable fun x => u x j) {F : X → Finset (Fin b) → ℝ} (hF : ∀ G, Measurable fun x => F x G) :
    Measurable fun x => F x (pick (p x) (u x)) := by
  classical
  have e : ∀ x, F x (pick (p x) (u x)) = ∑ G : Finset (Fin b), if pick (p x) (u x) = G then F x G else 0 := fun x => by simp
  simp only [e]
  refine Finset.measurable_sum _ fun G _ => Measurable.ite ?_ (hF G) measurable_const
  have : {x | pick (p x) (u x) = G} = ⋂ j, {x | u x j ≤ p x j ↔ j ∈ G} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, pick, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [this]
  refine MeasurableSet.iInter fun j => ?_
  by_cases h : j ∈ G
  · simp only [h, iff_true]; exact measurableSet_le (hu j) (hp j)
  · simp only [h, iff_false, not_le]; exact measurableSet_lt (hp j) (hu j)

theorem bm_pick {p : Fin b → ℝ} (F : Finset (Fin b) → ℝ) : CVNet.BM fun u : Fin b → ℝ => F (pick p u) := by
  refine ⟨measurable_pick (p := fun _ => p) (u := fun u => u) (fun _ => measurable_const) (fun j => measurable_pi_apply j)
    (F := fun _ => F) fun _ => measurable_const, ∑ G : Finset (Fin b), |F G|, fun u => ?_⟩
  exact Finset.single_le_sum (f := fun G => |F G|) (fun G _ => abs_nonneg _) (Finset.mem_univ _)

/-- Averaging over independent uniform numbers is averaging over the random subset. -/
theorem integral_pick {p : Fin b → ℝ} (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1) (F : Finset (Fin b) → ℝ) :
    ∫ u, F (pick p u) ∂(Measure.pi fun _ : Fin b => unif) = Ex p F := by
  classical
  have e : ∀ u : Fin b → ℝ, F (pick p u)
      = ∑ G : Finset (Fin b), F G * ∏ j, (if j ∈ G then {t : ℝ | t ≤ p j}.indicator (fun _ => (1 : ℝ)) (u j)
          else {t : ℝ | t ≤ p j}ᶜ.indicator (fun _ => (1 : ℝ)) (u j)) := by
    intro u
    rw [Finset.sum_eq_single (pick p u)]
    · rw [Finset.prod_eq_one, mul_one]
      intro j _
      by_cases h : u j ≤ p j <;> simp [pick, h]
    · intro G _ hG
      have : ∃ j, ¬ (j ∈ G ↔ u j ≤ p j) := by
        by_contra hc
        push Not at hc
        exact hG (Finset.ext fun j => by simp [pick, hc j])
      obtain ⟨j, hj⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
      by_cases h : j ∈ G
      · have h2 : ¬ u j ≤ p j := fun h3 => hj ⟨fun _ => h3, fun _ => h⟩
        simp [h, h2]
      · have h2 : u j ≤ p j := by
          by_contra h3; exact hj ⟨fun h4 => absurd h4 h, fun h4 => absurd h4 h3⟩
        simp [h, h2]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS : ∀ j, MeasurableSet {t : ℝ | t ≤ p j} := fun j => measurableSet_Iic
  have hm : ∀ (G : Finset (Fin b)) (j : Fin b), CVNet.BM fun t : ℝ => (if j ∈ G then
      {t : ℝ | t ≤ p j}.indicator (fun _ => (1 : ℝ)) t else {t : ℝ | t ≤ p j}ᶜ.indicator (fun _ => (1 : ℝ)) t) := by
    intro G j
    by_cases h : j ∈ G
    · simp only [h, ite_true]; exact bm_ind (hS j)
    · simp only [h, ite_false]; exact bm_ind (hS j).compl
  simp only [e]
  have hprod : ∀ G : Finset (Fin b), CVNet.BM fun u : Fin b → ℝ => ∏ j, (if j ∈ G then
      {t : ℝ | t ≤ p j}.indicator (fun _ => (1 : ℝ)) (u j) else {t : ℝ | t ≤ p j}ᶜ.indicator (fun _ => (1 : ℝ)) (u j)) := by
    intro G
    refine ⟨Finset.measurable_prod _ fun j _ => (hm G j).1.comp (measurable_pi_apply j), 1, fun u => ?_⟩
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
    by_cases h : j ∈ G <;> by_cases h2 : u j ≤ p j <;> simp [h, h2]
  rw [integral_finsetSum _ fun G _ => ((hprod G).const_mul _).integrable]
  unfold Ex
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [integral_const_mul, mul_comm]
  congr 1
  rw [MeasureTheory.integral_fintype_prod_eq_prod (fun (j : Fin b) (t : ℝ) => (if j ∈ G then
      {t : ℝ | t ≤ p j}.indicator (fun _ => (1 : ℝ)) t else {t : ℝ | t ≤ p j}ᶜ.indicator (fun _ => (1 : ℝ)) t))]
  unfold wt
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j ∈ G
  · simp only [h, ite_true]
    rw [integral_indicator_const _ (hS j), unif_le (h0 j) (h1 j)]; simp
  · simp only [h, ite_false]
    rw [integral_indicator_const _ (hS j).compl, probReal_compl_eq_one_sub (hS j), unif_le (h0 j) (h1 j)]; simp

/-- **Efron–Stein for a random subset**: the variance is at most the sum over `j` of `p j` times the mean squared
change when `j` is added. -/
theorem Ex_var_le {p : Fin b → ℝ} (h0 : ∀ j, 0 ≤ p j) (h1 : ∀ j, p j ≤ 1) (F : Finset (Fin b) → ℝ) :
    Ex p (fun G => (F G - Ex p F) ^ 2) ≤ ∑ j, p j * Ex p (fun G => (F G - F (insert j G)) ^ 2) := by
  have h := CVNet.efronStein_fintype unif (bm_pick (p := p) F)
  rw [integral_pick h0 h1 F, integral_pick h0 h1 fun G => (F G - Ex p F) ^ 2] at h
  refine h.trans (Finset.sum_le_sum fun r _ => le_of_eq ?_)
  have hS : MeasurableSet {t : ℝ | t ≤ p r} := measurableSet_Iic
  have e1 : ∀ (x : Fin b → ℝ) (z : ℝ), F (pick p (Function.update x r z))
      = F ((pick p x).erase r) + {t : ℝ | t ≤ p r}.indicator (fun _ => (1 : ℝ)) z
          * (F (insert r (pick p x)) - F ((pick p x).erase r)) := by
    intro x z
    by_cases hz : z ≤ p r
    · have : pick p (Function.update x r z) = insert r (pick p x) := by
        ext j; by_cases hj : j = r
        · subst hj; simp [pick, hz]
        · simp [pick, hj]
      simp [this, hz]
    · have : pick p (Function.update x r z) = (pick p x).erase r := by
        ext j; by_cases hj : j = r
        · subst hj; simp [pick, hz]
        · simp [pick, hj]
      simp [this, hz]
  have e2 : ∀ x : Fin b → ℝ, ∫ z, F (pick p (Function.update x r z)) ∂unif
      = p r * F (insert r (pick p x)) + (1 - p r) * F ((pick p x).erase r) := by
    intro x
    simp only [e1]
    rw [integral_add (integrable_const _) ((bm_ind hS).integrable.mul_const _), integral_mul_const,
      integral_indicator_const _ hS, unif_le (h0 r) (h1 r)]
    simp; ring
  simp only [e2]
  rw [integral_pick h0 h1 fun G => (F G - (p r * F (insert r G) + (1 - p r) * F (G.erase r))) ^ 2, Ex_split p r,
    Ex_split p r (fun G => (F G - F (insert r G)) ^ 2), ← Ex_const_mul]
  refine Ex_congr fun G => ?_
  simp only [Finset.insert_idem, Finset.erase_insert_eq_erase, Finset.insert_erase_eq_insert, Finset.erase_idem]
  ring

end Uniform

end EchoFit
