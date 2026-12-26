import NoSignal.Walsh
import NoSignal.Law
import PolyPrice.Mo

/-! One feature column: the vector `w ∈ ℝ^ι` of label-signed entries of a feature has independent
coordinates with a symmetric law `ν`; fold `k` gives the feature the weight `T k w`, which depends
only on the coordinates outside fold `k`, symmetrically. -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory
open PolyPrice (mp_int mp_update)

/-- symmetric law with variance one and finite fourth moment -/
structure SymLaw (ν : Measure ℝ) : Prop where
  symm : ν.map (fun x => -x) = ν
  var : ∫ x, x ^ 2 ∂ν = 1
  fourth : Integrable (fun x => x ^ 4) ν

/-- law of a column -/
noncomputable abbrev colLaw (ι : Type*) [Fintype ι] (ν : Measure ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun _ => ν

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- weights computed from a training column: `T k` ignores fold `k`, is symmetric in the other
coordinates and has second moment one -/
structure SelRule (fold : ι → κ) (ν : Measure ℝ) (T : κ → (ι → ℝ) → ℝ) : Prop where
  meas : ∀ k, Measurable (T k)
  sq : ∀ k, Integrable (fun w => T k w ^ 2) (colLaw ι ν)
  one : ∀ k, ∫ w, T k w ^ 2 ∂colLaw ι ν = 1
  blind : ∀ k w i x, fold i = k → T k (Function.update w i x) = T k w
  symm : ∀ k w x y, (fold x = k ↔ fold y = k) → T k (w ∘ Equiv.swap x y) = T k w

/-- multiply the coordinates by signs -/
noncomputable def sflip (s : ι → Bool) (w : ι → ℝ) (i : ι) : ℝ := sg (s i) * w i

/-- contribution of the feature to the signed score of point `i` -/
noncomputable def Ac (fold : ι → κ) (T : κ → (ι → ℝ) → ℝ) (i : ι) (w : ι → ℝ) : ℝ :=
  w i * T (fold i) w

lemma abs_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h1 := hf.integrable_sq
  have h2 := hg.integrable_sq
  have h3 : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hq : ∀ s : ℝ, 0 ≤ (∫ x, g x ^ 2 ∂μ) * (s * s) + (2 * ∫ x, f x * g x ∂μ) * s +
      ∫ x, f x ^ 2 ∂μ := by
    intro s
    have h4 : ∫ x, (f x + s * g x) ^ 2 ∂μ = (∫ x, g x ^ 2 ∂μ) * (s * s) +
        (2 * ∫ x, f x * g x ∂μ) * s + ∫ x, f x ^ 2 ∂μ := by
      have e : ∀ x, (f x + s * g x) ^ 2 = (s * s) * g x ^ 2 + ((2 * s) * (f x * g x) + f x ^ 2) := by
        intro x; ring
      simp_rw [e]
      have i1 : Integrable (fun x => (2 * s) * (f x * g x) + f x ^ 2) μ := (h3.const_mul _).add h1
      rw [integral_add (h2.const_mul _) i1, integral_add (h3.const_mul _) h1, integral_const_mul,
        integral_const_mul]
      ring
    rw [← h4]; exact integral_nonneg fun x => sq_nonneg _
  have hd := discrim_le_zero hq
  unfold discrim at hd
  rw [← Real.sqrt_mul (integral_nonneg fun x => sq_nonneg _)]
  apply Real.abs_le_sqrt
  nlinarith

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {fold : ι → κ} {T : κ → (ι → ℝ) → ℝ}

lemma measurable_sflip (s : ι → Bool) : Measurable (sflip s : (ι → ℝ) → ι → ℝ) := by
  unfold sflip; fun_prop

lemma mp_sflip (hν : SymLaw ν) (s : ι → Bool) :
    MeasurePreserving (sflip s : (ι → ℝ) → ι → ℝ) (colLaw ι ν) (colLaw ι ν) := by
  refine measurePreserving_pi (fun _ => ν) (fun _ => ν) (f := fun i x => sg (s i) * x) fun i => ?_
  cases h : s i
  · have : (fun x : ℝ => sg false * x) = fun x => -x := by funext x; simp
    rw [this]; exact ⟨by fun_prop, hν.symm⟩
  · have : (fun x : ℝ => sg true * x) = id := by funext x; simp
    rw [this]; exact MeasurePreserving.id _

lemma mp_perm (e : Equiv.Perm ι) :
    MeasurePreserving (fun w : ι → ℝ => w ∘ e) (colLaw ι ν) (colLaw ι ν) := by
  have hm : Measurable fun w : ι → ℝ => w ∘ e := by unfold Function.comp; fun_prop
  refine ⟨hm, (Measure.pi_eq fun t ht => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht)]
  have h1 : (fun w : ι → ℝ => w ∘ e) ⁻¹' Set.univ.pi t = Set.univ.pi fun i => t (e.symm i) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp]
    constructor
    · intro h i; have := h (e.symm i); rwa [e.apply_symm_apply] at this
    · intro h i; have := h (e i); rwa [e.symm_apply_apply] at this
  rw [h1, Measure.pi_pi]
  exact Equiv.prod_comp e.symm fun i => ν (t i)

/-- flipping one coordinate -/
lemma int_flip_one (hν : SymLaw ν) (i : ι) {H : (ι → ℝ) → ℝ} (hH : Measurable H) :
    ∫ w, H (Function.update w i (-w i)) ∂colLaw ι ν = ∫ w, H w ∂colLaw ι ν := by
  rw [← mp_int (mp_sflip hν (Function.update (fun _ => true) i false)) hH.aestronglyMeasurable]
  congr 1; funext w; congr 1; funext l
  unfold sflip
  by_cases h : l = i
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne h]; simp

section rule
variable (hν : SymLaw ν) (hT : SelRule fold ν T)
include hT

lemma measurable_Ac (i : ι) : Measurable (Ac fold T i) := by
  unfold Ac; exact (measurable_pi_apply i).mul (hT.meas _)

/-- resampling the own coordinate: the law of `Ac i` depends on the fold only -/
lemma int_Ac (i : ι) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ w, F (Ac fold T i w) ∂colLaw ι ν =
      ∫ q : (ι → ℝ) × ℝ, F (q.2 * T (fold i) q.1) ∂((colLaw ι ν).prod ν) := by
  have hm : Measurable fun w => F (Ac fold T i w) := hF.comp (measurable_Ac hT i)
  rw [← mp_int (mp_update ν i) hm.aestronglyMeasurable]
  congr 1; funext q
  unfold Ac
  rw [Function.update_self, hT.blind _ _ _ _ rfl]

include hν

omit [Fintype κ] [DecidableEq κ] hT [DecidableEq ι] [Fintype ι] in
lemma integrable_id_sq : Integrable (fun x : ℝ => x ^ 2) ν := by
  refine Integrable.mono' ((integrable_const (1:ℝ)).add hν.fourth) (by fun_prop)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  show x ^ 2 ≤ 1 + x ^ 4
  nlinarith [sq_nonneg (x ^ 2 - 1)]

lemma integrable_prod_sq (k : κ) :
    Integrable (fun q : (ι → ℝ) × ℝ => (q.2 * T k q.1) ^ 2) ((colLaw ι ν).prod ν) := by
  have h := (hT.sq k).mul_prod (integrable_id_sq hν)
  refine h.congr (ae_of_all _ fun q => ?_)
  simp only; ring

lemma int_prod_sq (k : κ) :
    ∫ q : (ι → ℝ) × ℝ, (q.2 * T k q.1) ^ 2 ∂((colLaw ι ν).prod ν) = 1 := by
  have e : ∀ q : (ι → ℝ) × ℝ, (q.2 * T k q.1) ^ 2 = T k q.1 ^ 2 * q.2 ^ 2 := fun q => by ring
  simp_rw [e]
  rw [integral_prod_mul (fun w => T k w ^ 2) (fun x : ℝ => x ^ 2), hT.one, hν.var, one_mul]

lemma int_Ac_sq (i : ι) : ∫ w, Ac fold T i w ^ 2 ∂colLaw ι ν = 1 := by
  rw [int_Ac hT i (F := fun z => z ^ 2) (by fun_prop)]; exact int_prod_sq hν hT _

lemma memLp_Ac (i : ι) : MemLp (Ac fold T i) 2 (colLaw ι ν) := by
  refine (memLp_two_iff_integrable_sq (measurable_Ac hT i).aestronglyMeasurable).2 ?_
  have h1 := integrable_prod_sq hν hT (fold i)
  refine ((mp_update ν i).integrable_comp
    ((measurable_Ac hT i).pow_const 2).aestronglyMeasurable).1 ?_
  refine h1.congr (ae_of_all _ fun q => ?_)
  simp only [Function.comp, Ac]
  rw [Function.update_self, hT.blind _ _ _ _ rfl]

lemma memLp_F {F : ℝ → ℝ} (hF : Measurable F) {c : ℝ} (hc : ∀ z, |F z| ≤ c * |z|) (i : ι) :
    MemLp (fun w => F (Ac fold T i w)) 2 (colLaw ι ν) :=
  (memLp_Ac hν hT i).of_le_mul (hF.comp (measurable_Ac hT i)).aestronglyMeasurable
    (ae_of_all _ fun _w => hc _)

/-- points of one fold do not interact -/
lemma int_within {i j : ι} (hij : i ≠ j) (hf : fold i = fold j) {F G : ℝ → ℝ}
    (hF : Measurable F) (hG : Measurable G) (hFo : ∀ z, F (-z) = -F z) :
    ∫ w, F (Ac fold T i w) * G (Ac fold T j w) ∂colLaw ι ν = 0 := by
  have hm : Measurable fun w => F (Ac fold T i w) * G (Ac fold T j w) :=
    (hF.comp (measurable_Ac hT i)).mul (hG.comp (measurable_Ac hT j))
  have h := int_flip_one hν i hm
  have e : ∀ w : ι → ℝ, F (Ac fold T i (Function.update w i (-w i))) *
      G (Ac fold T j (Function.update w i (-w i))) = -(F (Ac fold T i w) * G (Ac fold T j w)) := by
    intro w
    unfold Ac
    rw [Function.update_self, Function.update_of_ne hij.symm, hT.blind _ _ _ _ rfl,
      hT.blind _ _ _ _ hf, neg_mul, hFo]
    ring
  simp_rw [e] at h
  rw [integral_neg] at h
  linarith

omit hν in
/-- exchangeability inside folds -/
lemma int_pair_swap {i i' j j' : ι} (hi : fold i = fold i') (hj : fold j = fold j')
    (hij : fold i ≠ fold j) {F G : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G) :
    ∫ w, F (Ac fold T i w) * G (Ac fold T j w) ∂colLaw ι ν =
      ∫ w, F (Ac fold T i' w) * G (Ac fold T j' w) ∂colLaw ι ν := by
  have hm : ∀ a c : ι, Measurable fun w => F (Ac fold T a w) * G (Ac fold T c w) := fun a c =>
    (hF.comp (measurable_Ac hT a)).mul (hG.comp (measurable_Ac hT c))
  have s1 : ∫ w, F (Ac fold T i w) * G (Ac fold T j w) ∂colLaw ι ν =
      ∫ w, F (Ac fold T i' w) * G (Ac fold T j w) ∂colLaw ι ν := by
    rw [← mp_int (mp_perm (Equiv.swap i i')) (hm i j).aestronglyMeasurable]
    congr 1; funext w
    have h1 : j ≠ i := fun h => hij (by rw [h])
    have h2 : j ≠ i' := fun h => hij (by rw [h, hi])
    unfold Ac
    rw [hT.symm (fold i) w i i' ⟨fun _ => hi.symm, fun _ => rfl⟩,
      hT.symm (fold j) w i i' ⟨fun h => absurd h hij, fun h => absurd (hi.trans h) hij⟩]
    simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hi]
  have s2 : ∫ w, F (Ac fold T i' w) * G (Ac fold T j w) ∂colLaw ι ν =
      ∫ w, F (Ac fold T i' w) * G (Ac fold T j' w) ∂colLaw ι ν := by
    rw [← mp_int (mp_perm (Equiv.swap j j')) (hm i' j).aestronglyMeasurable]
    congr 1; funext w
    have h1 : i' ≠ j := fun h => hij (by rw [hi, h])
    have h2 : i' ≠ j' := fun h => hij (by rw [hi, h, hj])
    have h3 : fold i' ≠ fold j := by rw [← hi]; exact hij
    unfold Ac
    rw [hT.symm (fold j) w j j' ⟨fun _ => hj.symm, fun _ => rfl⟩,
      hT.symm (fold i') w j j' ⟨fun h => absurd h.symm h3, fun h => absurd (h.symm.trans hj.symm) h3⟩]
    simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hj]
  exact s1.trans s2

omit hν in
/-- squared `L²` norm of `F(Ac i)`, a function of the fold -/
lemma int_F_sq (i : ι) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ w, F (Ac fold T i w) ^ 2 ∂colLaw ι ν =
      ∫ q : (ι → ℝ) × ℝ, F (q.2 * T (fold i) q.1) ^ 2 ∂((colLaw ι ν).prod ν) :=
  int_Ac hT i (F := fun z => F z ^ 2) (hF.pow_const 2)

lemma int_block_sq (k : κ) {F : ℝ → ℝ} (hF : Measurable F) {c : ℝ} (hc : ∀ z, |F z| ≤ c * |z|)
    (hFo : ∀ z, F (-z) = -F z) :
    ∫ w, (∑ i with fold i = k, F (Ac fold T i w)) ^ 2 ∂colLaw ι ν =
      #{i | fold i = k} * ∫ q : (ι → ℝ) × ℝ, F (q.2 * T k q.1) ^ 2 ∂((colLaw ι ν).prod ν) := by
  have hL := fun i => memLp_F hν hT hF hc i
  have hi : ∀ i j, Integrable (fun w => F (Ac fold T i w) * F (Ac fold T j w)) (colLaw ι ν) :=
    fun i j => (hL i).integrable_mul (hL j)
  simp_rw [sq, sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  have h1 : ∀ i ∈ ({i | fold i = k} : Finset ι),
      ∫ w, ∑ j with fold j = k, F (Ac fold T i w) * F (Ac fold T j w) ∂colLaw ι ν =
        ∫ q : (ι → ℝ) × ℝ, F (q.2 * T k q.1) * F (q.2 * T k q.1) ∂((colLaw ι ν).prod ν) := by
    intro i hik
    have hk := (mem_filter.1 hik).2
    rw [integral_finsetSum _ fun j _ => hi i j, sum_eq_single_of_mem i hik]
    · have := int_F_sq hT i hF
      simp_rw [sq] at this
      rw [this, hk]
    · intro j hj hji
      exact int_within hν hT hji.symm (hk.trans (mem_filter.1 hj).2.symm) hF hF hFo
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]

/-- **pair bounds**: correlations across folds are small because each point is one of `b`
exchangeable training points -/
lemma abs_int_any_odd {b : ℕ} (hcard : ∀ k, #{i | fold i = k} = b) {i j : ι}
    (hij : fold i ≠ fold j) {F G : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G) {c c' : ℝ}
    (hc : ∀ z, |F z| ≤ c * |z|) (hc' : ∀ z, |G z| ≤ c' * |z|) (hGo : ∀ z, G (-z) = -G z) :
    |∫ w, F (Ac fold T i w) * G (Ac fold T j w) ∂colLaw ι ν| ≤ 1 / √(b:ℝ) *
      (√(∫ q : (ι → ℝ) × ℝ, F (q.2 * T (fold i) q.1) ^ 2 ∂((colLaw ι ν).prod ν)) *
        √(∫ q : (ι → ℝ) × ℝ, G (q.2 * T (fold j) q.1) ^ 2 ∂((colLaw ι ν).prod ν))) := by
  have hb : (0:ℝ) < b := by
    have : 0 < #{l | fold l = fold i} := card_pos.2 ⟨i, by simp⟩
    rw [hcard] at this; exact_mod_cast this
  have hLF := memLp_F hν hT hF hc i
  have hLG := fun l => memLp_F hν hT hG hc' l
  have hi : ∀ l, Integrable (fun w => F (Ac fold T i w) * G (Ac fold T l w)) (colLaw ι ν) :=
    fun l => hLF.integrable_mul (hLG l)
  have h1 : (b:ℝ) * ∫ w, F (Ac fold T i w) * G (Ac fold T j w) ∂colLaw ι ν =
      ∫ w, F (Ac fold T i w) * ∑ l with fold l = fold j, G (Ac fold T l w) ∂colLaw ι ν := by
    simp_rw [mul_sum]
    rw [integral_finsetSum _ fun l _ => hi l]
    rw [sum_congr rfl fun l hl => (int_pair_swap hT (i := i) (i' := i) (j := j) (j' := l) rfl
      (mem_filter.1 hl).2.symm hij hF hG).symm, sum_const, hcard, nsmul_eq_mul]
  have h2 := abs_integral_mul_le hLF
    (memLp_finsetSum (univ.filter fun l => fold l = fold j) fun l _ => hLG l)
  rw [← h1, int_block_sq hν hT (fold j) hG hc' hGo, hcard, int_F_sq hT i hF, abs_mul,
    abs_of_pos hb, Real.sqrt_mul hb.le] at h2
  have hs : 0 < √(b:ℝ) := Real.sqrt_pos.2 hb
  have hs2 : √(b:ℝ) * √(b:ℝ) = b := Real.mul_self_sqrt hb.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hs, one_mul]
  refine le_of_mul_le_mul_right ?_ hs
  calc |∫ w, F (Ac fold T i w) * G (Ac fold T j w) ∂colLaw ι ν| * √(b:ℝ) * √(b:ℝ) =
        (√(b:ℝ) * √(b:ℝ)) * |∫ w, F (Ac fold T i w) * G (Ac fold T j w) ∂colLaw ι ν| := by ring
    _ = (b:ℝ) * |∫ w, F (Ac fold T i w) * G (Ac fold T j w) ∂colLaw ι ν| := by rw [hs2]
    _ ≤ _ := h2
    _ = _ := by ring

lemma abs_int_odd_odd {b : ℕ} (hcard : ∀ k, #{i | fold i = k} = b) {i j : ι}
    (hij : fold i ≠ fold j) {F G : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G) {c c' : ℝ}
    (hc : ∀ z, |F z| ≤ c * |z|) (hc' : ∀ z, |G z| ≤ c' * |z|) (hFo : ∀ z, F (-z) = -F z)
    (hGo : ∀ z, G (-z) = -G z) :
    |∫ w, F (Ac fold T i w) * G (Ac fold T j w) ∂colLaw ι ν| ≤ 1 / (b:ℝ) *
      (√(∫ q : (ι → ℝ) × ℝ, F (q.2 * T (fold i) q.1) ^ 2 ∂((colLaw ι ν).prod ν)) *
        √(∫ q : (ι → ℝ) × ℝ, G (q.2 * T (fold j) q.1) ^ 2 ∂((colLaw ι ν).prod ν))) := by
  have hb : (0:ℝ) < b := by
    have : 0 < #{l | fold l = fold i} := card_pos.2 ⟨i, by simp⟩
    rw [hcard] at this; exact_mod_cast this
  have hLF := fun l => memLp_F hν hT hF hc l
  have hLG := fun l => memLp_F hν hT hG hc' l
  have hi : ∀ m l, Integrable (fun w => F (Ac fold T m w) * G (Ac fold T l w)) (colLaw ι ν) :=
    fun m l => (hLF m).integrable_mul (hLG l)
  have h1 : (b:ℝ) * (b * ∫ w, F (Ac fold T i w) * G (Ac fold T j w) ∂colLaw ι ν) =
      ∫ w, (∑ m with fold m = fold i, F (Ac fold T m w)) *
        ∑ l with fold l = fold j, G (Ac fold T l w) ∂colLaw ι ν := by
    simp_rw [sum_mul_sum]
    rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun l _ => hi m l]
    have h3 : ∀ m ∈ (univ.filter fun m => fold m = fold i), ∫ w, ∑ l with fold l = fold j,
        F (Ac fold T m w) * G (Ac fold T l w) ∂colLaw ι ν =
        b * ∫ w, F (Ac fold T i w) * G (Ac fold T j w) ∂colLaw ι ν := by
      intro m hm
      rw [integral_finsetSum _ fun l _ => hi m l]
      rw [sum_congr rfl fun l hl => (int_pair_swap hT (i := i) (i' := m) (j := j) (j' := l)
        (mem_filter.1 hm).2.symm (mem_filter.1 hl).2.symm hij hF hG).symm, sum_const, hcard,
        nsmul_eq_mul]
    rw [sum_congr rfl h3, sum_const, hcard, nsmul_eq_mul]
  have h2 := abs_integral_mul_le
    (memLp_finsetSum (univ.filter fun l => fold l = fold i) fun l _ => hLF l)
    (memLp_finsetSum (univ.filter fun l => fold l = fold j) fun l _ => hLG l)
  rw [← h1, int_block_sq hν hT (fold j) hG hc' hGo, int_block_sq hν hT (fold i) hF hc hFo, hcard,
    hcard, abs_mul, abs_mul, abs_of_pos hb, Real.sqrt_mul hb.le, Real.sqrt_mul hb.le] at h2
  have hs2 : √(b:ℝ) * √(b:ℝ) = b := Real.mul_self_sqrt hb.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hb, one_mul]
  refine le_of_mul_le_mul_right ?_ hb
  calc _ = (b:ℝ) * (b * |∫ w, F (Ac fold T i w) * G (Ac fold T j w) ∂colLaw ι ν|) := by ring
    _ ≤ _ := h2
    _ = (√(b:ℝ) * √(b:ℝ)) *
      (√(∫ q : (ι → ℝ) × ℝ, F (q.2 * T (fold i) q.1) ^ 2 ∂((colLaw ι ν).prod ν)) *
        √(∫ q : (ι → ℝ) × ℝ, G (q.2 * T (fold j) q.1) ^ 2 ∂((colLaw ι ν).prod ν))) := by ring
    _ = _ := by rw [hs2]; ring

end rule

end NoSignal
