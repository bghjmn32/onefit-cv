import FiniteCV.TightConstants

/-! # Two models with the same observable variance scale -/
namespace FiniteCV

open Lean.Grind
variable {F : Type} [OrderedField F] {Ω : Type} {K : Nat}

namespace BlackBox
variable {s c : F}

/-- Every value of the tree satisfies the given statement, leaves of weight zero included. -/
def allLeaves {A : Type} : Law A F → (A → Prop) → Prop
  | .point a, f => f a
  | .mix _ _ _ _ _ l r, f => allLeaves l f ∧ allLeaves r f

theorem all_bind {A B : Type} (P : Law A F) (k : A → Law B F) (f : B → Prop) :
    allLeaves (P.bind k) f ↔ allLeaves P (fun a => allLeaves (k a) f) := by
  induction P with
  | point => rfl
  | mix _ _ _ _ _ _ _ hl hr => simp only [Law.bind, allLeaves, hl, hr]

theorem noise_bound (K : Nat) (hc : 0 ≤ c) :
    allLeaves ((Law.binary hc).copies K) (fun x => ∀ i, -1 ≤ x i) := by
  induction K with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [Law.copies, all_bind]
    have step (a : F) (ha : -1 ≤ a) :
        allLeaves (((Law.binary hc).copies n).bind (fun x => .point (Law.prepend a x)))
          (fun y => ∀ i, -1 ≤ y i) := by
      rw [all_bind]
      have e (x : Fin n → F) : allLeaves (Law.point (F := F) (Law.prepend a x))
          (fun y => ∀ i, -1 ≤ y i) = (∀ i, -1 ≤ x i) := by
        apply propext
        constructor
        · intro h i; exact h i.succ
        · intro h
          change ∀ i, -1 ≤ Law.prepend a x i
          intro i
          cases i using Fin.cases with
          | zero => exact ha
          | succ i => exact h i
      simp only [e]
      exact ih
    exact ⟨step (-1) (Std.le_refl _), step c (by grind only)⟩

theorem noise_pos (hk : 2 ≤ K) (hs : 0 < s) : 0 < (K : F) * s :=
  OrderedRing.mul_pos (cast_pos (by omega)) hs

/-- Keeps the independent identically distributed noise and changes the common factor only. -/
def model (hk : 2 ≤ K) (hs : 0 < s) (hc : 0 ≤ c) : Law (FactorSpace K F) F :=
  factorLaw K hc (Std.le_of_lt (noise_pos hk hs))

def M₀ (hk : 2 ≤ K) (hs : 0 < s) := model hk hs (Std.le_refl (0 : F))
def M₁ (hk : 2 ≤ K) (hs : 0 < s) (hc : 0 < c) := model hk hs (Std.le_of_lt hc)

def losses (μ : F) : Fin K → FactorSpace K F → F := withCommon μ coordinate

theorem nonnegative_losses (hk : 2 ≤ K) (hs : 0 < s) (hc : 0 ≤ c) {μ : F} (hμ : 2 ≤ μ) :
    allLeaves (model hk hs hc) (fun t => ∀ i, 0 ≤ losses μ i t) := by
  unfold model factorLaw Law.independent
  rw [all_bind]
  have step (a : F) (ha : -1 ≤ a) :
      allLeaves (((Law.binary (Std.le_of_lt (noise_pos hk hs))).copies K).bind
        (fun x => .point (a,x))) (fun t => ∀ i, 0 ≤ losses μ i t) := by
    rw [all_bind]
    have lift {A : Type} (Q : Law A F) (f g : A → Prop) (h : ∀ x, f x → g x) :
        allLeaves Q f → allLeaves Q g := by
      induction Q with
      | point x => exact h x
      | mix _ _ _ _ _ _ _ hl hr => exact fun hh => ⟨hl hh.1, hr hh.2⟩
    apply lift _ _ _ _ (noise_bound K (Std.le_of_lt (noise_pos hk hs)))
    intro x hx
    change ∀ i, 0 ≤ μ + a + x i
    intro i
    have := hx i
    grind only
  exact ⟨step (-1) (Std.le_refl _), step c (by grind only)⟩

theorem model_moments (hk : 2 ≤ K) (hs : 0 < s) (hc : 0 ≤ c) (μ : F) :
    Exchangeable (model hk hs hc) (losses μ) μ ((K : F) * s + c) c := by
  have H := common_moments (iid_noise K (Std.le_of_lt (noise_pos hk hs))) μ hc
  rw [show 0 + c = c by grind only] at H
  exact H

theorem two_models (hk : 2 ≤ K) (hs : 0 < s) (hc : 0 < c) (μ : F) :
    Exchangeable (M₀ hk hs) (losses μ) μ ((K : F) * s) 0 ∧
    Exchangeable (M₁ hk hs hc) (losses μ) μ ((K : F) * s + c) c := by
  have H := model_moments hk hs (Std.le_refl (0 : F)) μ
  rw [Semiring.add_zero] at H
  exact ⟨H, model_moments hk hs (Std.le_of_lt hc) μ⟩

theorem both_invariant (hk : 2 ≤ K) (hs : 0 < s) (hc : 0 < c) (μ : F) :
    Invariant (M₀ hk hs) (losses μ) ∧ Invariant (M₁ hk hs hc) (losses μ) :=
  ⟨common_invariant K _ _ μ, common_invariant K _ _ μ⟩

def Interior (K : Nat) (v c : F) : Prop :=
  0 < v ∧ -v / ((K : F) - 1) < c ∧ c < v ∧ PSD (K := K) (compound v c)

theorem model_interior (hk : 2 ≤ K) (hs : 0 < s) (hc : 0 ≤ c) :
    Interior K ((K : F) * s + c) c := by
  have hd := noise_pos hk hs
  have h := cast_gt_one (F := F) hk
  have h1 : 0 < (K : F) - 1 := by grind only
  have h2 := OrderedRing.mul_nonneg hc (Std.le_of_lt h1)
  have hlo : -((K : F) * s + c) / ((K : F) - 1) < c := (div_lt h1).mpr (by grind only)
  have hhi : c < (K : F) * s + c := by grind only
  exact ⟨by grind only, hlo, hhi, psd_sufficient hk ⟨Std.le_of_lt hlo, Std.le_of_lt hhi⟩⟩

theorem both_interior (hk : 2 ≤ K) (hs : 0 < s) (hc : 0 < c) :
    Interior K ((K : F) * s) 0 ∧ Interior K ((K : F) * s + c) c := by
  have h := model_interior hk hs (Std.le_refl (0 : F))
  rw [Semiring.add_zero] at h
  exact ⟨h, model_interior hk hs (Std.le_of_lt hc)⟩

theorem model_scales (hk : 2 ≤ K) (hs : 0 < s) (hc : 0 ≤ c) (μ : F) :
    (model hk hs hc).E (naive (losses μ)) = s ∧
    (model hk hs hc).var (avgRV (losses μ)) = s + c := by
  have H := model_moments hk hs hc μ
  have e := H.naive_formula hk
  have ht := H.bias hk
  have := nz (cast_pos (F := F) (show 0 < K by omega))
  grind only

theorem indistinguishable (hk : 2 ≤ K) (hs : 0 < s) (hc : 0 < c) (μ : F) :
    (M₀ hk hs).E (naive (losses μ)) = s ∧ (M₁ hk hs hc).E (naive (losses μ)) = s :=
  ⟨(model_scales hk hs (Std.le_refl (0 : F)) μ).1,
   (model_scales hk hs (Std.le_of_lt hc) μ).1⟩

theorem separated (hk : 2 ≤ K) (hs : 0 < s) (hc : 0 < c) (μ : F) :
    (M₁ hk hs hc).var (avgRV (losses μ)) - (M₀ hk hs).var (avgRV (losses μ)) = c ∧ 0 < c := by
  unfold M₀ M₁
  rw [(model_scales hk hs (Std.le_of_lt hc) μ).2,
      (model_scales hk hs (Std.le_refl (0 : F)) μ).2]
  exact ⟨by grind only, hc⟩

theorem naive_ignores_shock (hk : 2 ≤ K) (μ a : F) (x : Fin K → F) :
    naive (losses μ) (a,x) = naive coordinate x := by
  have hp : 0 < K := by omega
  have e : avgRV (losses μ) (a,x) = μ + a + mean x := by
    change mean (fun i => μ + a + x i) = _
    rw [mean, finSum_add, finSum_const]
    unfold mean
    have := nz (cast_pos (F := F) hp)
    grind only
  unfold naive
  rw [e]
  apply congrArg (fun z : F => z / ((K : F) * ((K : F) - 1)))
  apply finSum_congr
  intro i
  change (μ + a + x i - (μ + a + mean x))^2 = (x i - mean x)^2
  grind only

theorem identical_naive_law (hk : 2 ≤ K) (hs : 0 < s) (hc : 0 < c) (μ : F) (g : F → F) :
    (M₀ hk hs).E (fun t => g (naive (losses μ) t)) =
      (M₁ hk hs hc).E (fun t => g (naive (losses μ) t)) := by
  simp only [M₀, M₁, model, factorLaw, Law.E_independent, naive_ignores_shock hk, Law.E_const]

open scoped Classical in
noncomputable def magnitude (x : F) : F := if 0 ≤ x then x else -x

theorem magnitude_bounds (x : F) : x ≤ magnitude x ∧ -x ≤ magnitude x ∧ 0 ≤ magnitude x := by
  unfold magnitude
  split <;> grind only

theorem two_point_error {x y : F} (h : y - x = c) (t : F) :
    c / 2 ≤ magnitude (t - x) ∨ c / 2 ≤ magnitude (t - y) := by
  have h1 := (magnitude_bounds (t - x)).1
  have h2 := (magnitude_bounds (t - y)).2.1
  have hp : (0 : F) < 2 := by grind only
  rw [div_le hp, div_le hp]
  grind only

theorem blackbox_lower_bound (hk : 2 ≤ K) (hs : 0 < s) (hc : 0 < c) (μ : F) (g : F → F) :
    c / 2 ≤ magnitude (g ((M₀ hk hs).E (naive (losses μ))) - (M₀ hk hs).var (avgRV (losses μ))) ∨
    c / 2 ≤ magnitude (g ((M₁ hk hs hc).E (naive (losses μ))) -
                      (M₁ hk hs hc).var (avgRV (losses μ))) := by
  obtain ⟨h0,h1⟩ := indistinguishable hk hs hc μ
  rw [h0, h1]
  exact two_point_error (separated hk hs hc μ).1 (g s)

theorem interval_lower_bound (hk : 2 ≤ K) (hs : 0 < s) (hc : 0 < c) (μ : F)
    (interval : F → F × F) (scale : F × F → F) :
    c / 2 ≤ magnitude (scale (interval s) - (M₀ hk hs).var (avgRV (losses μ))) ∨
    c / 2 ≤ magnitude (scale (interval s) - (M₁ hk hs hc).var (avgRV (losses μ))) :=
  two_point_error (separated hk hs hc μ).1 (scale (interval s))

theorem unbounded_error (hk : 2 ≤ K) (hs : 0 < s) (μ : F) (g : F → F) (B : F) :
    ∃ c : F, ∃ hc : 0 < c, B < c / 2 ∧
      (B < magnitude (g s - (M₀ hk hs).var (avgRV (losses μ))) ∨
       B < magnitude (g s - (M₁ hk hs hc).var (avgRV (losses μ)))) := by
  let d := magnitude B + 1
  have hb := magnitude_bounds B
  have h : B < d := by unfold d; grind only
  have hc : 0 < d * 2 := by unfold d; grind only
  have ht : B < d * 2 / 2 := (lt_div (by grind only)).mpr (by grind only)
  refine ⟨_, hc, ht, ?_⟩
  have he := two_point_error (separated hk hs hc μ).1 (g s)
  exact he.imp (Std.lt_of_lt_of_le ht) (Std.lt_of_lt_of_le ht)

theorem eventual_error (hk : 2 ≤ K) (hs : 0 < s) (μ : F) (g : F → F) (B : F)
    (hc : 0 < c) (h : B + g s - s < c) :
    B < magnitude (g ((M₁ hk hs hc).E (naive (losses μ))) -
                   (M₁ hk hs hc).var (avgRV (losses μ))) := by
  obtain ⟨he,hv⟩ := model_scales hk hs (Std.le_of_lt hc) μ
  unfold M₁
  rw [he, hv]
  have := (magnitude_bounds (g s - (s + c))).2.1
  grind only

end BlackBox

#check BlackBox.nonnegative_losses
#check BlackBox.two_models
#check BlackBox.both_invariant
#check BlackBox.both_interior
#check BlackBox.indistinguishable
#check BlackBox.identical_naive_law
#check BlackBox.separated
#check BlackBox.blackbox_lower_bound
#check BlackBox.interval_lower_bound
#check BlackBox.unbounded_error
#check BlackBox.eventual_error

end FiniteCV
