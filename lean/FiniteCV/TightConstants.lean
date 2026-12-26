import FiniteCV.VarianceDecomposition

/-! # Feasible covariances, finite factor models and a tight bound for the inflation -/
namespace FiniteCV

open Lean.Grind
variable {F : Type} [OrderedField F] {Ω : Type} {K : Nat}

def PSD (A : Fin K → Fin K → F) : Prop := ∀ w, 0 ≤ quad A w

def Feasible (K : Nat) (v c : F) : Prop := -v / ((K : F) - 1) ≤ c ∧ c ≤ v

def spike (i j : Fin K) : F := if i = j then 1 else 0
def contrast (i j l : Fin K) : F := spike i l - spike j l

theorem spike_sum (i : Fin K) : finSum K (spike (F := F) i) = 1 :=
  finSum_pick i (fun _ => 1)

theorem contrast_sum (i j : Fin K) : finSum K (contrast (F := F) i j) = 0 := by
  unfold contrast
  rw [finSum_sub, spike_sum, spike_sum]; grind only

theorem contrast_norm {i j : Fin K} (h : i ≠ j) :
    finSum K (fun l => (contrast (F := F) i j l)^2) = 2 := by
  have e (l : Fin K) : (contrast (F := F) i j l)^2 = spike i l + spike j l := by
    unfold contrast spike
    split <;> split <;> grind only
  simp only [e, finSum_add, spike_sum]
  grind only

theorem quad_contrast (v c : F) {i j : Fin K} (h : i ≠ j) :
    quad (compound v c) (contrast i j) = 2 * (v - c) := by
  rw [quad_compound, contrast_sum, contrast_norm h]
  grind only

theorem feasible_iff (hk : 2 ≤ K) (v c : F) :
    Feasible K v c ↔ 0 ≤ v + ((K : F) - 1) * c ∧ 0 ≤ v - c := by
  have h := cast_gt_one (F := F) hk
  unfold Feasible
  rw [div_le (show 0 < (K : F) - 1 by grind only), CommSemiring.mul_comm c]
  grind only

theorem psd_necessary (hk : 2 ≤ K) {v c : F}
    (h : PSD (K := K) (compound v c)) : Feasible K v c := by
  have h1 := h (fun _ => 1)
  have hp := cast_pos (F := F) (show 0 < K by omega)
  rw [quad_ones, CommSemiring.mul_comm] at h1
  have h2 := h (contrast (⟨0, by omega⟩ : Fin K) ⟨1, hk⟩)
  rw [quad_contrast v c (by intro e; have := congrArg Fin.val e; simp at this)] at h2
  rw [feasible_iff hk]
  constructor
  · apply (mul_le_cancel hp).mp
    rw [Semiring.zero_mul]
    exact h1
  · grind only

theorem sum_sq_gap (w : Fin K → F) :
    0 ≤ (K : F) * finSum K (fun i => (w i)^2) - (finSum K w)^2 := by
  have h := cauchy_schwarz (fun _ => 1) w
  simp only [Semiring.one_mul, finSum_const] at h
  grind only

theorem quad_split (v c : F) (w : Fin K → F) :
    quad (compound v c) w * (K : F) =
      (v - c) * ((K : F) * finSum K (fun i => (w i)^2) - (finSum K w)^2)
      + (v + ((K : F) - 1) * c) * (finSum K w)^2 := by
  rw [quad_compound]; grind only

theorem psd_sufficient (hk : 2 ≤ K) {v c : F} (h : Feasible K v c) :
    PSD (K := K) (compound v c) := by
  obtain ⟨h1,h2⟩ := (feasible_iff hk v c).mp h
  intro w
  apply (mul_le_cancel (cast_pos (F := F) (show 0 < K by omega))).mp
  rw [Semiring.zero_mul, quad_split]
  have := OrderedRing.mul_nonneg h2 (sum_sq_gap w)
  have := OrderedRing.mul_nonneg h1 (sq_nonneg (finSum K w))
  grind only

theorem psd_iff (hk : 2 ≤ K) (v c : F) :
    PSD (K := K) (compound v c) ↔ -v / ((K : F) - 1) ≤ c ∧ c ≤ v :=
  ⟨psd_necessary hk, psd_sufficient hk⟩

theorem corr_bounds (hk : 2 ≤ K) {v : F} (hv : 0 < v) (c : F) :
    Feasible K v c ↔ -1 / ((K : F) - 1) ≤ c / v ∧ c / v ≤ 1 := by
  have h := cast_gt_one (F := F) hk
  have hd : 0 < (K : F) - 1 := by grind only
  unfold Feasible
  rw [div_le hd, le_div hv, div_le hv, Semiring.one_mul]
  have e : -1 / ((K : F) - 1) * v = -v / ((K : F) - 1) := by grind only
  rw [e, div_le hd]

theorem psd_iff_corr (hk : 2 ≤ K) {v : F} (hv : 0 < v) (c : F) :
    PSD (K := K) (compound v c) ↔ -1 / ((K : F) - 1) ≤ c / v ∧ c / v ≤ 1 :=
  (psd_iff hk v c).trans (corr_bounds hk hv c)

theorem inflation_strict (hk : 2 ≤ K) {r s : F} (hrs : r < s) (hs : s < 1) :
    inflation K r < inflation K s := by
  have h := OrderedRing.mul_pos (cast_pos (F := F) (show 0 < K by omega))
    (show 0 < s - r by grind only)
  unfold inflation
  rw [div_cross (show 0 < 1 - r by grind only) (show 0 < 1 - s by grind only)]
  have d : (1 + ((K : F) - 1) * s) * (1 - r) - (1 + ((K : F) - 1) * r) * (1 - s)
      = (K : F) * (s - r) := by grind only
  grind only

theorem inflation_unique_max (hk : 2 ≤ K) {r cap : F} (hr : r ≤ cap) (hc : cap < 1) :
    inflation K r ≤ inflation K cap ∧ (inflation K r = inflation K cap ↔ r = cap) := by
  by_cases he : r = cap
  · subst r; exact ⟨Std.le_refl _, by simp⟩
  · have := inflation_strict hk (Std.lt_of_le_of_ne hr he) hc
    grind only

namespace Law

def independent {A B : Type} (P : Law A F) (Q : Law B F) : Law (A × B) F :=
  P.bind (fun a => Q.bind (fun b => .point (a,b)))

theorem E_independent {A B : Type} (P : Law A F) (Q : Law B F) (f : A × B → F) :
    (P.independent Q).E f = P.E (fun a => Q.E (fun b => f (a,b))) := by
  simp only [independent, E_bind, E]

theorem independent_product {A B : Type} (P : Law A F) (Q : Law B F) (f : A → F) (g : B → F) :
    (P.independent Q).E (fun t => f t.1 * g t.2) = P.E f * Q.E g := by
  simp only [E_independent, E_mul, E_mul_right]

/-- Takes the values `−1` and `t` with probabilities `t/(1+t)` and `1/(1+t)`. The construction
uses field operations only. -/
def binary {t : F} (ht : 0 ≤ t) : Law F F :=
  let hd : 0 < 1 + t := by grind only
  .mix (t / (1 + t)) (1 / (1 + t)) (div_nonneg ht hd)
    (div_nonneg (Std.le_of_lt OrderedRing.zero_lt_one) hd)
    (by have := nz hd; grind only) (.point (-1)) (.point t)

theorem binary_mean {t : F} (ht : 0 ≤ t) : (binary ht).E (fun a => a) = 0 := by
  simp only [binary, E]; grind only

theorem binary_second {t : F} (ht : 0 ≤ t) : (binary ht).E (fun a => a * a) = t := by
  have : 1 + t ≠ 0 := by grind only
  simp only [binary, E]; grind only

def prepend (a : F) (b : Fin K → F) : Fin (K+1) → F := Fin.cases a b

def copies (P : Law F F) : (n : Nat) → Law (Fin n → F) F
  | 0 => .point (fun _ => 0)
  | n+1 => P.bind (fun a => (copies P n).bind (fun b => .point (prepend a b)))

theorem E_copies_succ (P : Law F F) (f : (Fin (K+1) → F) → F) :
    (P.copies (K+1)).E f = P.E (fun a => (P.copies K).E (fun b => f (prepend a b))) := by
  simp only [copies, E_bind, E]

def finProd : (n : Nat) → (Fin n → F) → F
  | 0, _ => 1
  | n+1, f => f 0 * finProd n (fun i => f i.succ)

theorem iid_product (P : Law F F) (f : Fin K → F → F) :
    (P.copies K).E (fun x => finProd K (fun i => f i (x i))) =
      finProd K (fun i => P.E (f i)) := by
  induction K with
  | zero => rfl
  | succ n ih =>
    rw [E_copies_succ]
    simp only [finProd, prepend, Fin.cases_zero, Fin.cases_succ, E_mul, E_mul_right]
    rw [ih (fun i => f i.succ)]

theorem copies_mean (P : Law F F) (i : Fin K) :
    (P.copies K).E (fun x => x i) = P.E (fun a => a) := by
  induction K with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [E_copies_succ]
    cases i using Fin.cases with
    | zero => simp only [prepend, Fin.cases_zero, E_const]
    | succ i => simp only [prepend, Fin.cases_succ, E_const, ih]

theorem copies_second (P : Law F F) (i j : Fin K) :
    (P.copies K).E (fun x => x i * x j) =
      compound (P.E (fun a => a * a)) ((P.E (fun a => a))^2) i j := by
  induction K with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [E_copies_succ]
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp only [prepend, Fin.cases_zero, E_const, compound, ↓reduceIte]
    · simp only [prepend, Fin.cases_zero, Fin.cases_succ, E_mul, E_mul_right, copies_mean,
        compound, Ne.symm (Fin.succ_ne_zero _), ↓reduceIte, Semiring.pow_two]
    · simp only [prepend, Fin.cases_zero, Fin.cases_succ, E_mul_right, copies_mean,
        compound, Fin.succ_ne_zero, ↓reduceIte, Semiring.pow_two]
      exact P.E_mul _ (fun a => a)
    · simp only [prepend, Fin.cases_succ, E_const, ih, compound, Fin.succ_inj]

theorem E_swap {A B : Type} (P : Law A F) (Q : Law B F) (f : A → B → F) :
    P.E (fun a => Q.E (f a)) = Q.E (fun b => P.E (fun a => f a b)) := by
  induction P with
  | point => rfl
  | mix p q hp hq hu l r hl hr => simp only [E, E_add, E_mul, hl, hr]

def replaceAt (x : Fin K → F) (i : Fin K) (a : F) (j : Fin K) : F :=
  if j = i then a else x j

theorem resample (P : Law F F) (i : Fin K) (f : (Fin K → F) → F) :
    (P.copies K).E f = P.E (fun a => (P.copies K).E (fun x => f (replaceAt x i a))) := by
  induction K with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have e (b : F) (x : Fin n → F) (a : F) : replaceAt (prepend b x) 0 a = prepend a x := by
        funext j
        cases j using Fin.cases <;>
          simp only [replaceAt, prepend, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
      simp only [E_copies_succ, e, E_const]
    | succ i =>
      have e (b : F) (x : Fin n → F) (a : F) :
          replaceAt (prepend b x) i.succ a = prepend b (replaceAt x i a) := by
        funext j
        cases j using Fin.cases <;>
          simp only [replaceAt, prepend, Fin.cases_zero, Fin.cases_succ,
            Ne.symm (Fin.succ_ne_zero _), Fin.succ_inj, ↓reduceIte]
      simp only [E_copies_succ, e]
      conv =>
        rhs
        rw [E_swap P P (fun a b => (P.copies n).E (fun x => f (prepend b (replaceAt x i a))))]
      apply congrArg P.E
      funext b
      exact ih i (fun x => f (prepend b x))

theorem copies_reindex {n : Nat} (P : Law F F) (σ : Fin n → Fin K)
    (hi : ∀ i j, σ i = σ j → i = j) (f : (Fin n → F) → F) :
    (P.copies K).E (fun x => f (fun i => x (σ i))) = (P.copies n).E f := by
  induction n with
  | zero =>
    have e (x : Fin K → F) : (fun i => x (σ i)) = (fun _ => 0) := by
      funext i; exact Fin.elim0 i
    simp only [e, E_const, copies, E]
  | succ n ih =>
    have ht (i j : Fin n) (he : σ i.succ = σ j.succ) : i = j :=
      Fin.succ_inj.mp (hi _ _ he)
    have d (x : Fin K → F) (a : F) :
        (fun i => replaceAt x (σ 0) a (σ i)) = prepend a (fun j => x (σ j.succ)) := by
      funext i
      cases i using Fin.cases with
      | zero => simp only [replaceAt, ↓reduceIte, prepend, Fin.cases_zero]
      | succ j =>
        have hj : σ j.succ ≠ σ 0 := fun h => Fin.succ_ne_zero _ (hi _ _ h)
        simp only [replaceAt, hj, ↓reduceIte, prepend, Fin.cases_succ]
    rw [P.resample (σ 0), E_copies_succ]
    apply congrArg P.E
    funext a
    simp only [d]
    exact ih (fun i => σ i.succ) ht (fun x => f (prepend a x))

end Law

def coordinate (i : Fin K) (x : Fin K → F) : F := x i

theorem iid_noise (K : Nat) {u : F} (hu : 0 ≤ u) :
    Exchangeable ((Law.binary hu).copies K) coordinate 0 u 0 := by
  constructor
  · intro i; exact (Law.copies_mean _ i).trans (Law.binary_mean hu)
  · intro i j
    rw [Law.cov_eq]
    unfold coordinate
    rw [Law.copies_second, Law.copies_mean, Law.copies_mean, Law.binary_second, Law.binary_mean]
    have h : (0 : F)^2 = 0 := by grind only
    rw [h]; grind only

/-- Subtracts the mean over the folds, i.e. projects onto the subspace of vectors with sum zero. -/
def simplex (X : Fin K → Ω → F) (i : Fin K) (t : Ω) : F := X i t - avgRV X t

theorem simplex_zero_sum (hk : 0 < K) (X : Fin K → Ω → F) (t : Ω) :
    finSum K (fun i => simplex X i t) = 0 := sum_centered hk (fun i => X i t)

theorem simplex_moments (hk : 0 < K) {P : Law Ω F} {X : Fin K → Ω → F} {u : F}
    (H : Exchangeable P X 0 u 0) :
    Exchangeable P (simplex X) 0 (u - u / (K : F)) (0 - u / (K : F)) := by
  have mean0 := H.mean_avg hk
  have e (i j : Fin K) : P.E (fun t => X i t * X j t) = compound u 0 i j := by
    have h := H.matrix i j
    rw [Law.cov_eq, H.common, H.common] at h; grind only
  have row (i : Fin K) : P.E (fun t => X i t * avgRV X t) = u / (K : F) := by
    have d (t : Ω) : X i t * avgRV X t =
        finSum K (fun j => X i t * X j t) / (K : F) := by
      unfold avgRV mean
      rw [finSum_mul]; grind only
    simp only [d, Law.E_div, Law.E_sum, e, compound_row_sum, Semiring.mul_zero, Semiring.add_zero]
  have v : P.E (fun t => (avgRV X t)^2) = u / (K : F) := by
    have h := H.true_formula hk
    rw [Law.var_eq, mean0] at h; grind only
  have z (i : Fin K) : P.E (simplex X i) = 0 := by
    unfold simplex
    rw [P.E_sub, H.common, mean0]; grind only
  refine ⟨z, ?_⟩
  intro i j
  have d (t : Ω) : simplex X i t * simplex X j t =
      X i t * X j t - X i t * avgRV X t - X j t * avgRV X t + (avgRV X t)^2 := by
    unfold simplex; grind only
  rw [P.cov_eq, z, z]
  simp only [d, Law.E_add, Law.E_sub, e, row, v]
  unfold compound
  split <;> grind only

def withCommon (μ : F) (X : Fin K → Ω → F) (i : Fin K) (t : F × Ω) : F :=
  μ + t.1 + X i t.2

theorem common_moments {P : Law Ω F} {X : Fin K → Ω → F} {v c a : F}
    (H : Exchangeable P X 0 v c) (μ : F) (ha : 0 ≤ a) :
    Exchangeable ((Law.binary ha).independent P) (withCommon μ X) μ (v + a) (c + a) := by
  have z (i : Fin K) :
      ((Law.binary ha).independent P).E (withCommon μ X i) = μ := by
    rw [Law.E_independent]
    unfold withCommon
    simp only [Law.E_add, H.common, Law.E_const, Semiring.add_zero]
    rw [(Law.binary ha).E_add (fun _ => μ) (fun b => b), Law.E_const, Law.binary_mean,
      Semiring.add_zero]
  refine ⟨z, ?_⟩
  intro i j
  have q : P.E (fun t => X i t * X j t) = compound v c i j := by
    have h := H.matrix i j
    rw [Law.cov_eq, H.common, H.common] at h; grind only
  have e (b : F) (t : Ω) : (withCommon μ X i (b,t) - μ) * (withCommon μ X j (b,t) - μ) =
      b * b + b * X i t + b * X j t + X i t * X j t := by
    unfold withCommon; grind only
  unfold Law.cov Law.center
  rw [z, z, Law.E_independent]
  simp only [e, Law.E_add, Law.E_mul, Law.E_const, q, H.common, Semiring.mul_zero,
    Semiring.add_zero, Law.binary_second]
  unfold compound
  split <;> grind only

abbrev FactorSpace (K : Nat) (F : Type) := F × (Fin K → F)

/-- Equality of joint laws, expressed through all test functions. `σ` and `τ` are inverse to each
other and represent an arbitrary permutation of the coordinates. -/
def Invariant (P : Law Ω F) (X : Fin K → Ω → F) : Prop :=
  ∀ (σ τ : Fin K → Fin K), (∀ i, τ (σ i) = i) → (∀ j, σ (τ j) = j) →
  ∀ f : (Fin K → F) → F,
    P.E (fun t => f (fun i => X (σ i) t)) = P.E (fun t => f (fun i => X i t))

theorem finSum_permutation (σ τ : Fin K → Fin K) (l : ∀ i, τ (σ i) = i)
    (r : ∀ j, σ (τ j) = j) (x : Fin K → F) :
    finSum K (fun i => x (σ i)) = finSum K x := by
  calc
    _ = finSum K (fun i => finSum K (fun j => if σ i = j then x j else 0)) := by
      simp only [finSum_pick]
    _ = finSum K (fun j => finSum K (fun i => if σ i = j then x j else 0)) :=
      finSum_swap (fun i j => if σ i = j then x j else 0)
    _ = finSum K x := by
      apply finSum_congr
      intro j
      have e (i : Fin K) : σ i = j ↔ τ j = i := by
        constructor
        · intro h; rw [← h, l]
        · intro h; rw [← h, r]
      simp only [e]
      exact finSum_pick (τ j) (fun _ => x j)

theorem common_invariant (K : Nat) (P Q : Law F F) (μ : F) :
    Invariant (P.independent (Q.copies K)) (withCommon μ coordinate) := by
  intro σ τ l _ f
  have hi (i j : Fin K) (e : σ i = σ j) : i = j := by rw [← l i, ← l j, e]
  rw [Law.E_independent, Law.E_independent]
  apply congrArg P.E
  funext a
  exact Q.copies_reindex σ hi (fun x => f (fun i => μ + a + x i))

theorem simplex_invariant (K : Nat) (P Q : Law F F) (μ : F) :
    Invariant (P.independent (Q.copies K)) (withCommon μ (simplex coordinate)) := by
  intro σ τ l r f
  have hi (i j : Fin K) (e : σ i = σ j) : i = j := by rw [← l i, ← l j, e]
  rw [Law.E_independent, Law.E_independent]
  apply congrArg P.E
  funext a
  have d := Q.copies_reindex σ hi (fun x => f (fun i => μ + a + (x i - mean x)))
  simp only [mean, finSum_permutation σ τ l r] at d
  exact d

/-- An independent common factor and `K` independent identically distributed fold noises. -/
def factorLaw (K : Nat) {a u : F} (ha : 0 ≤ a) (hu : 0 ≤ u) : Law (FactorSpace K F) F :=
  (Law.binary ha).independent ((Law.binary hu).copies K)

theorem realize_nonnegative (K : Nat) (μ : F) {v c : F} (hc : 0 ≤ c) (hd : 0 ≤ v - c) :
    Exchangeable (factorLaw K hc hd) (withCommon μ coordinate) μ v c := by
  have h := common_moments (iid_noise K hd) μ hc
  rw [show v - c + c = v by grind only, show 0 + c = c by grind only] at h
  exact h

theorem realize_invariant (hk : 2 ≤ K) (μ : F) {v c : F} (h : Feasible K v c) :
    ∃ P : Law (FactorSpace K F) F,
      Exchangeable P (withCommon μ (simplex coordinate)) μ v c ∧
      Invariant P (withCommon μ (simplex coordinate)) := by
  have hp : 0 < K := by omega
  have hp' := cast_pos (F := F) hp
  have hn := nz hp'
  obtain ⟨h1,h2⟩ := (feasible_iff hk v c).mp h
  have ha := div_nonneg h1 hp'
  have H := common_moments (simplex_moments hp (iid_noise K h2)) μ ha
  have e : (v + ((K : F) - 1) * c) / (K : F) = c + (v - c) / (K : F) := by grind only
  have off : 0 - (v - c) / (K : F) + (v + ((K : F) - 1) * c) / (K : F) = c := by
    rw [e]; grind only
  have diag : v - c - (v - c) / (K : F) + (v + ((K : F) - 1) * c) / (K : F) = v := by
    rw [e]; grind only
  rw [off, diag] at H
  exact ⟨factorLaw K ha h2, H, simplex_invariant K _ _ μ⟩

theorem realize_feasible (hk : 2 ≤ K) (μ : F) {v c : F} (h : Feasible K v c) :
    ∃ P : Law (FactorSpace K F) F,
      Exchangeable P (withCommon μ (simplex coordinate)) μ v c := by
  obtain ⟨P,H,_⟩ := realize_invariant hk μ h
  exact ⟨P,H⟩

theorem Exchangeable.feasible {P : Law Ω F} {X : Fin K → Ω → F} {μ v c : F}
    (H : Exchangeable P X μ v c) (hk : 2 ≤ K) : Feasible K v c := by
  apply psd_necessary hk
  intro w
  have h := P.covariance_psd X w
  simp only [H.matrix] at h
  exact h

theorem feasible_iff_realizable (hk : 2 ≤ K) (μ v c : F) :
    Feasible K v c ↔ ∃ P : Law (FactorSpace K F) F,
      Exchangeable P (withCommon μ (simplex coordinate)) μ v c := by
  constructor
  · exact realize_feasible hk μ
  · rintro ⟨_,H⟩; exact H.feasible hk

theorem realize_correlation (hk : 2 ≤ K) (μ : F) {v ρ : F} (hv : 0 < v)
    (lo : -1 / ((K : F) - 1) ≤ ρ) (hi : ρ ≤ 1) :
    ∃ (P : Law (FactorSpace K F) F) (X : Fin K → FactorSpace K F → F) (c : F),
      Exchangeable P X μ v c ∧ c / v = ρ := by
  have e : ρ * v / v = ρ := ((eq_div (nz hv)).mpr rfl).symm
  have h : Feasible K v (ρ * v) :=
    (corr_bounds hk hv _).mpr (by rw [e]; exact ⟨lo, hi⟩)
  obtain ⟨P,H⟩ := realize_feasible hk μ h
  exact ⟨P, _, ρ * v, H, e⟩

theorem ratio_bound {P : Law Ω F} {X : Fin K → Ω → F} {μ v c cap : F}
    (H : Exchangeable P X μ v c) (hk : 2 ≤ K) (hv : 0 < v)
    (hr : c / v ≤ cap) (hc : cap < 1) :
    P.var (avgRV X) / P.E (naive X) ≤ inflation K cap ∧
    (P.var (avgRV X) / P.E (naive X) = inflation K cap ↔ c / v = cap) := by
  have h := Std.lt_of_le_of_lt hr hc
  rw [div_lt hv, Semiring.one_mul] at h
  rw [H.ratio hk h]
  exact inflation_unique_max hk hr hc

theorem sharp_ratio (hk : 2 ≤ K) (μ : F) {v cap : F} (hv : 0 < v)
    (lo : -1 / ((K : F) - 1) ≤ cap) (hc : cap < 1) :
    ∃ (P : Law (FactorSpace K F) F) (X : Fin K → FactorSpace K F → F) (c : F),
      Exchangeable P X μ v c ∧ c / v = cap ∧ 0 < P.E (naive X) ∧
      P.var (avgRV X) / P.E (naive X) = inflation K cap := by
  obtain ⟨P,X,c,H,e⟩ := realize_correlation hk μ hv lo (Std.le_of_lt hc)
  have he : c / v < 1 := by rw [e]; exact hc
  rw [div_lt hv, Semiring.one_mul] at he
  exact ⟨P,X,c,H,e,H.naive_positive hk he, by rw [H.ratio hk he, e]⟩

#check quad_ones
#check quad_contrast
#check psd_iff
#check psd_iff_corr
#check Law.iid_product
#check realize_invariant
#check feasible_iff_realizable
#check realize_correlation
#check inflation_strict
#check ratio_bound
#check sharp_ratio

end FiniteCV
