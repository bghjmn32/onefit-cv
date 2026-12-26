import BW.World
/-! # Concentration: collisions, risks and averages over members -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

lemma intB {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (mf : Measurable f) {B : ℝ}
    (h : ∀ ω, |f ω| ≤ B) : Integrable f μ :=
  Integrable.of_bound mf.aestronglyMeasurable B (Filter.Eventually.of_forall h)

section coll
variable {ι : Type*} [Fintype ι] {M : ℕ} [NeZero M]

lemma pair_coll {a c : ι} (hac : a ≠ c) : (Measure.pi fun _ : ι => unf M) {x | x a = x c} ≤ (M : ℝ≥0∞)⁻¹ := by
  classical
  have mp := update_mp' (ι := ι) (unf M) a
  have mS : MeasurableSet {x : ι → Fin M | x a = x c} := MeasurableSet.of_discrete
  rw [← mp.measure_preimage mS.nullMeasurableSet, Measure.prod_apply (mp.measurable mS)]
  have : ∀ x : ι → Fin M, unf M (Prod.mk x ⁻¹' ((fun q : (ι → Fin M) × Fin M => Function.update q.1 a q.2) ⁻¹' {x | x a = x c}))
      = (M : ℝ≥0∞)⁻¹ := fun x => by
    have e : (Prod.mk x ⁻¹' ((fun q : (ι → Fin M) × Fin M => Function.update q.1 a q.2) ⁻¹' {x | x a = x c})) = {x c} := by
      ext z; simp [Function.update_of_ne hac.symm]
    rw [e, uniformOn_univ, Measure.count_singleton]; simp
  simp_rw [this]
  simp

theorem coll : (Measure.pi fun _ : ι => unf M).real {x | ¬ Function.Injective x} ≤ (Fintype.card ι : ℝ) ^ 2 / M := by
  classical
  have M0 : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have sub : {x : ι → Fin M | ¬ Function.Injective x} ⊆ ⋃ p : {p : ι × ι // p.1 ≠ p.2}, {x | x p.1.1 = x p.1.2} := by
    intro x hx
    simp only [Function.Injective, not_forall, mem_ofPred_eq] at hx
    obtain ⟨a, c, h, hac⟩ := hx
    exact mem_iUnion.2 ⟨⟨(a, c), hac⟩, h⟩
  have h : (Measure.pi fun _ : ι => unf M) {x | ¬ Function.Injective x} ≤ ((Fintype.card ι : ℝ≥0∞) ^ 2) / M := by
    refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
    rw [tsum_fintype]
    refine (Finset.sum_le_sum fun p _ => pair_coll p.2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, div_eq_mul_inv]
    gcongr
    have h : Fintype.card {p : ι × ι // p.1 ≠ p.2} ≤ (Fintype.card ι) ^ 2 := by
      refine (Fintype.card_subtype_le _).trans ?_
      simp [sq]
    exact_mod_cast h
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_div_of_pos M0, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end coll

section avgconc
variable {κ : Type*} [Fintype κ] {M : ℕ} [NeZero M] {𝒵 : Type*} [MeasurableSpace 𝒵] (P : Measure 𝒵) [IsProbabilityMeasure P]

lemma two_mp {j j' : κ → Fin M} (h : Function.Injective (Sum.elim j j')) :
    MeasurePreserving (fun Z : Fin M → 𝒵 => ((fun t => Z (j t), fun t => Z (j' t)) : (κ → 𝒵) × (κ → 𝒵)))
      (Measure.pi fun _ : Fin M => P) ((Measure.pi fun _ : κ => P).prod (Measure.pi fun _ : κ => P)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : κ ⊕ κ => P)).comp (mp_comp_inj P h)

theorem avg_conc {F : (κ → 𝒵) → ℝ} (mF : Measurable F) {B : ℝ} (hB : ∀ s, |F s| ≤ B) :
    ∫ Z, (∫ j, F (fun t => Z (j t)) ∂(Measure.pi fun _ : κ => unf M) - ∫ s, F s ∂(Measure.pi fun _ : κ => P)) ^ 2
      ∂(Measure.pi fun _ : Fin M => P) ≤ (2 * B) ^ 2 * ((2 * Fintype.card κ : ℝ) ^ 2 / M) := by
  classical
  set J := (Measure.pi fun _ : κ => unf M) with hJ
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ s, F s ∂(Measure.pi fun _ : κ => P) := ⟨_, rfl⟩
  rw [← hc]
  have cB : |c| ≤ B := by
    rw [hc]
    have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : κ => P) (f := F) (C := B)
      (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hB s)
    simpa using this
  let G : (κ → 𝒵) → ℝ := fun s => F s - c
  have mG : Measurable G := mF.sub measurable_const
  have gB : ∀ s, |G s| ≤ 2 * B := fun s => (abs_sub _ _).trans (by linarith [hB s])
  have B0 : 0 ≤ 2 * B := by have := (abs_nonneg _).trans cB; linarith
  have G0 : ∫ s, G s ∂(Measure.pi fun _ : κ => P) = 0 := by
    simp only [G]
    rw [integral_sub (intB mF hB) (integrable_const _), ← hc]; simp
  have mj : ∀ j : κ → Fin M, Measurable fun Z : Fin M → 𝒵 => (fun t => Z (j t) : κ → 𝒵) := fun j =>
    Measurable.of_eval fun t => measurable_pi_apply (j t)
  have e1 : ∀ Z : Fin M → 𝒵, (∫ j, F (fun t => Z (j t)) ∂J - c) ^ 2
      = ∫ q, G (fun t => Z (q.1 t)) * G (fun t => Z (q.2 t)) ∂(J.prod J) := fun Z => by
    rw [integral_prod_mul (fun j : κ → Fin M => G fun t => Z (j t)) (fun j : κ → Fin M => G fun t => Z (j t)), ← sq]
    congr 1
    simp only [G]
    rw [integral_sub (intB Measurable.of_discrete fun j => hB _) (integrable_const _)]; simp
  simp_rw [e1]
  have mGG : Measurable fun w : (Fin M → 𝒵) × ((κ → Fin M) × (κ → Fin M)) =>
      G (fun t => w.1 (w.2.1 t)) * G (fun t => w.1 (w.2.2 t)) :=
    measurable_from_prod_countable_left fun q => ((mG.comp (mj q.1)).mul (mG.comp (mj q.2)))
  have bGG : ∀ w : (Fin M → 𝒵) × ((κ → Fin M) × (κ → Fin M)),
      |G (fun t => w.1 (w.2.1 t)) * G (fun t => w.1 (w.2.2 t))| ≤ (2 * B) ^ 2 := fun w => by
    rw [abs_mul, sq]; exact mul_le_mul (gB _) (gB _) (abs_nonneg _) B0
  rw [integral_integral_swap (f := fun (Z : Fin M → 𝒵) (q : (κ → Fin M) × (κ → Fin M)) =>
    G (fun t => Z (q.1 t)) * G (fun t => Z (q.2 t))) (intB mGG bGG)]
  let bad : Set ((κ → Fin M) × (κ → Fin M)) := {q | ¬ Function.Injective (Sum.elim q.1 q.2)}
  have pt : ∀ q : (κ → Fin M) × (κ → Fin M),
      ∫ Z, G (fun t => Z (q.1 t)) * G (fun t => Z (q.2 t)) ∂(Measure.pi fun _ : Fin M => P)
        ≤ bad.indicator (fun _ => (2 * B) ^ 2) q := fun q => by
    by_cases hq : Function.Injective (Sum.elim q.1 q.2)
    · have mp := two_mp P hq
      have mm : Measurable fun a : (κ → 𝒵) × (κ → 𝒵) => G a.1 * G a.2 := (mG.comp measurable_fst).mul (mG.comp measurable_snd)
      have : ∫ Z, G (fun t => Z (q.1 t)) * G (fun t => Z (q.2 t)) ∂(Measure.pi fun _ : Fin M => P)
          = ∫ a, G a.1 * G a.2 ∂((Measure.pi fun _ : κ => P).prod (Measure.pi fun _ : κ => P)) := by
        rw [← mp.map_eq]
        exact (integral_map mp.measurable.aemeasurable mm.aestronglyMeasurable).symm
      rw [this, integral_prod_mul, G0, zero_mul]
      exact indicator_nonneg (fun _ _ => by positivity) _
    · rw [indicator_of_mem (show q ∈ bad from hq)]
      refine (le_abs_self _).trans ?_
      have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin M => P)
        (f := fun Z : Fin M → 𝒵 => G (fun t => Z (q.1 t)) * G (fun t => Z (q.2 t)))
        (Filter.Eventually.of_forall fun Z => bGG (Z, q))
      simpa using this
  have mbad : MeasurableSet bad := MeasurableSet.of_discrete
  have pb : (J.prod J).real bad ≤ (2 * Fintype.card κ : ℝ) ^ 2 / M := by
    have mp := measurePreserving_sumPiEquivProdPi_symm (fun _ : κ ⊕ κ => unf M)
    have e : bad = (MeasurableEquiv.sumPiEquivProdPi fun _ : κ ⊕ κ => Fin M).symm ⁻¹' {x | ¬ Function.Injective x} := by
      ext q
      have : (MeasurableEquiv.sumPiEquivProdPi fun _ : κ ⊕ κ => Fin M).symm q = Sum.elim q.1 q.2 := by
        funext x; cases x <;> rfl
      simp only [bad, mem_preimage, mem_ofPred_eq, this]
    rw [e, hJ]
    have h2 := mp.measureReal_preimage (s := {x : κ ⊕ κ → Fin M | ¬ Function.Injective x}) MeasurableSet.of_discrete.nullMeasurableSet
    rw [h2]
    refine coll.trans (le_of_eq ?_)
    rw [Fintype.card_sum]; push_cast; ring
  calc ∫ q, ∫ Z, G (fun t => Z (q.1 t)) * G (fun t => Z (q.2 t)) ∂(Measure.pi fun _ : Fin M => P) ∂(J.prod J)
      ≤ ∫ q, bad.indicator (fun _ => (2 * B) ^ 2) q ∂(J.prod J) :=
        integral_mono (Integrable.of_finite) (Integrable.of_finite) pt
    _ = (J.prod J).real bad * (2 * B) ^ 2 := by rw [integral_indicator_const _ mbad, smul_eq_mul]
    _ ≤ (2 * Fintype.card κ : ℝ) ^ 2 / M * (2 * B) ^ 2 := mul_le_mul_of_nonneg_right pb (by positivity)
    _ = _ := by ring

end avgconc

section risk
variable {K b M : ℕ} [NeZero M] {𝒵 : Type*} [MeasurableSpace 𝒵] (P : Measure 𝒵) [IsProbabilityMeasure P]
  {β : Multiset 𝒵 → 𝒵 → Bool}

lemma measurable_bit : Measurable bit := Measurable.of_discrete

lemma risk_mem (s : Pt K b → 𝒵) (k : Fin K) : 0 ≤ foldRisk (ellB β) P s k ∧ foldRisk (ellB β) P s k ≤ 1 := by
  constructor
  · exact integral_nonneg fun z => bit_nonneg _
  · unfold foldRisk
    by_cases h : Integrable (fun z => ellB β (trainSet s k) z) P
    · calc ∫ z, ellB β (trainSet s k) z ∂P ≤ ∫ _z, (1 : ℝ) ∂P := integral_mono h (integrable_const _) fun z => bit_le _
        _ = 1 := by simp
    · rw [integral_undef h]; exact zero_le_one

theorem risk_conc (hb : 0 < b) (k : Fin K)
    (hβ : Measurable fun q : (Pt K b → 𝒵) × 𝒵 => β ((setO K b (some k)).val.map q.1) q.2)
    {j : Pt K b → Fin M} (hj : Function.Injective j) :
    ∫ Z, (rskB j (bZ β Z j) k - foldRisk (ellB β) P (fun t => Z (j t)) k) ^ 2 ∂(Measure.pi fun _ : Fin M => P)
      ≤ 4 * (K * b) / M := by
  classical
  have M0 : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have mj : Measurable fun Z : Fin M → 𝒵 => (fun t => Z (j t) : Pt K b → 𝒵) :=
    Measurable.of_eval fun t => measurable_pi_apply (j t)
  let π := Measure.pi fun _ : Fin M => P
  let Js : Finset (Fin M) := (setO K b (some k)).image j
  let h : (Fin M → 𝒵) → 𝒵 → ℝ := fun Z z => bit (β ((setO K b (some k)).val.map fun t => Z (j t)) z)
  have mh : Measurable fun q : (Fin M → 𝒵) × 𝒵 => h q.1 q.2 :=
    measurable_bit.comp (hβ.comp ((mj.comp measurable_fst).prodMk measurable_snd))
  let r : (Fin M → 𝒵) → ℝ := fun Z => foldRisk (ellB β) P (fun t => Z (j t)) k
  have rdef : ∀ Z, r Z = ∫ z, h Z z ∂P := fun Z => rfl
  have mr : Measurable r := (mh.stronglyMeasurable.integral_prod_right).measurable
  have r01 : ∀ Z, 0 ≤ r Z ∧ r Z ≤ 1 := fun Z => risk_mem P _ k
  have mb : ∀ i, Measurable fun Z : Fin M → 𝒵 => h Z (Z i) := fun i => mh.comp (measurable_id.prodMk (measurable_pi_apply i))
  let g : Fin M → (Fin M → 𝒵) → ℝ := fun i Z => rb j (bZ β Z j) (some k) i - r Z
  have gin : ∀ i, i ∉ Js → ∀ Z, g i Z = h Z (Z i) - r Z := fun i hi Z => by
    simp only [g]; unfold rb; rw [ite_eq_right hi]; rfl
  have mg : ∀ i, Measurable (g i) := fun i => by
    by_cases hi : i ∈ Js
    · have : g i = fun Z => 0 - r Z := by funext Z; simp only [g]; unfold rb; rw [ite_eq_left hi]
      rw [this]; exact measurable_const.sub mr
    · rw [show g i = fun Z => h Z (Z i) - r Z from funext (gin i hi)]; exact (mb i).sub mr
  have gB : ∀ i Z, |g i Z| ≤ 1 := fun i Z => by
    have a1 := rb_nonneg j (bZ β Z j) (some k) i
    have a2 := rb_le j (bZ β Z j) (some k) i
    have a3 := r01 Z
    simp only [g]; rw [abs_le]; constructor <;> linarith
  have orth : ∀ i ∈ Jsᶜ, ∀ i' ∈ Jsᶜ, i ≠ i' → ∫ Z, g i Z * g i' Z ∂π = 0 := by
    intro i hi i' hi' hne
    rw [Finset.mem_compl] at hi hi'
    have mp := update_mp' (ι := Fin M) P i
    have mgg : Measurable fun Z => g i Z * g i' Z := (mg i).mul (mg i')
    have hfix : ∀ (Z : Fin M → 𝒵) z, ((setO K b (some k)).val.map fun t => Function.update Z i z (j t))
        = (setO K b (some k)).val.map fun t => Z (j t) := fun Z z =>
      Multiset.map_congr rfl fun t ht => by
        have : j t ≠ i := fun e => hi (e ▸ Finset.mem_image_of_mem j ht)
        rw [Function.update_of_ne this]
    have hh : ∀ (Z : Fin M → 𝒵) z w, h (Function.update Z i z) w = h Z w := fun Z z w => by simp only [h]; rw [hfix]
    have hr : ∀ (Z : Fin M → 𝒵) z, r (Function.update Z i z) = r Z := fun Z z => by
      rw [rdef, rdef]; simp_rw [hh]
    have e1 : ∫ Z, g i Z * g i' Z ∂π = ∫ q, g i (Function.update q.1 i q.2) * g i' (Function.update q.1 i q.2) ∂(π.prod P) := by
      conv_lhs => rw [show π = _ from mp.map_eq.symm]
      exact integral_map mp.measurable.aemeasurable mgg.aestronglyMeasurable
    have iG : Integrable (fun q : (Fin M → 𝒵) × 𝒵 => g i (Function.update q.1 i q.2) * g i' (Function.update q.1 i q.2)) (π.prod P) :=
      intB (mgg.comp mp.measurable) (B := 1) fun q => by
        rw [abs_mul]; exact (mul_le_mul (gB _ _) (gB _ _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    rw [e1, integral_prod _ iG]
    have e2 : ∀ Z : Fin M → 𝒵, ∫ z, g i (Function.update Z i z) * g i' (Function.update Z i z) ∂P = 0 := fun Z => by
      have : ∀ z, g i (Function.update Z i z) * g i' (Function.update Z i z) = (h Z z - r Z) * (h Z (Z i') - r Z) := fun z => by
        rw [gin i hi, gin i' hi', hh, hh, hr, Function.update_self, Function.update_of_ne hne.symm]
      simp_rw [this]
      have ih : Integrable (fun z => h Z z) P := intB (mh.comp measurable_prodMk_left) (B := 1) fun z => by
        show |h Z z| ≤ 1
        rw [abs_of_nonneg (bit_nonneg _)]; exact bit_le _
      rw [integral_mul_const, integral_sub ih (integrable_const _), ← rdef]
      simp
    simp_rw [e2]
    simp
  have cardJ : (Js.card : ℝ) ≤ K * b := by
    have h1 : Js.card ≤ Fintype.card (Pt K b) := Finset.card_image_le.trans (Finset.card_le_univ _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    exact_mod_cast h1
  have cM : (K * b : ℝ) ≤ M := by
    have h1 := Fintype.card_le_of_injective j hj
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h1
    exact_mod_cast h1
  have n1 : (1 : ℝ) ≤ K * b := by
    have : 0 < K := Fin.pos k
    exact_mod_cast Nat.mul_pos this hb
  have split : ∀ Z, rskB j (bZ β Z j) k - r Z = (∑ i ∈ Js, g i Z + ∑ i ∈ Jsᶜ, g i Z) / M := fun Z => by
    rw [Finset.sum_add_sum_compl]
    unfold rskB
    rw [unf_integral]
    simp only [g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have pt : ∀ Z, (rskB j (bZ β Z j) k - r Z) ^ 2 ≤ (2 * (K * b) ^ 2 + 2 * (∑ i ∈ Jsᶜ, g i Z) ^ 2) / M ^ 2 := fun Z => by
    rw [split, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have a1 : |∑ i ∈ Js, g i Z| ≤ K * b := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => gB i Z).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact cardJ
    have a2 : (∑ i ∈ Js, g i Z) ^ 2 ≤ (K * b) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a1 2
    nlinarith [sq_nonneg (∑ i ∈ Js, g i Z - ∑ i ∈ Jsᶜ, g i Z)]
  have ms : Measurable fun Z => (∑ i ∈ Jsᶜ, g i Z) ^ 2 := (Finset.measurable_fun_sum _ fun i _ => mg i).pow_const 2
  have sB : ∀ Z, |(∑ i ∈ Jsᶜ, g i Z) ^ 2| ≤ (M : ℝ) ^ 2 := fun Z => by
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => gB i Z).trans ?_)) 2
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  have var : ∫ Z, (∑ i ∈ Jsᶜ, g i Z) ^ 2 ∂π ≤ M := by
    rw [sq_sum_orth Jsᶜ g mg gB orth]
    have one : ∀ i, ∫ Z, g i Z ^ 2 ∂π ≤ 1 := fun i => by
      calc ∫ Z, g i Z ^ 2 ∂π ≤ ∫ _Z, (1 : ℝ) ∂π := integral_mono (intB ((mg i).pow_const 2) (B := 1) fun Z => by
            rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (gB i Z)) (integrable_const _) fun Z => by
              rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (gB i Z)
        _ = 1 := by simp
    refine (Finset.sum_le_sum fun i _ => one i).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  have mR : Measurable fun Z => rskB j (bZ β Z j) k - r Z := by
    rw [show (fun Z => rskB j (bZ β Z j) k - r Z) = _ from funext split]
    exact ((Finset.measurable_fun_sum _ fun i _ => mg i).add (Finset.measurable_fun_sum _ fun i _ => mg i)).div_const _
  have ub : Integrable (fun Z => (2 * (K * b : ℝ) ^ 2 + 2 * (∑ i ∈ Jsᶜ, g i Z) ^ 2) / M ^ 2) π :=
    ((integrable_const _).add ((intB ms sB).const_mul 2)).div_const _
  have lb : Integrable (fun Z => (rskB j (bZ β Z j) k - r Z) ^ 2) π := by
    refine ub.mono' (mR.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pt Z
  calc ∫ Z, (rskB j (bZ β Z j) k - r Z) ^ 2 ∂π
      ≤ ∫ Z, (2 * (K * b : ℝ) ^ 2 + 2 * (∑ i ∈ Jsᶜ, g i Z) ^ 2) / M ^ 2 ∂π := integral_mono lb ub pt
    _ = (2 * (K * b : ℝ) ^ 2 + 2 * ∫ Z, (∑ i ∈ Jsᶜ, g i Z) ^ 2 ∂π) / M ^ 2 := by
        have e : ∫ Z, 2 * (∑ i ∈ Jsᶜ, g i Z) ^ 2 ∂π = 2 * ∫ Z, (∑ i ∈ Jsᶜ, g i Z) ^ 2 ∂π := integral_const_mul _ _
        rw [integral_div, integral_add (integrable_const _) ((intB ms sB).const_mul 2), e]; simp
    _ ≤ (2 * (K * b : ℝ) ^ 2 + 2 * M) / M ^ 2 := by gcongr
    _ ≤ 4 * (K * b) / M := by
        rw [div_le_div_iff₀ (by positivity) M0]
        have n0 : (0 : ℝ) ≤ K * b := by linarith
        have x1 : (K * b : ℝ) ^ 2 ≤ K * b * M := by rw [sq]; exact mul_le_mul_of_nonneg_left cM n0
        have x2 : (M : ℝ) ≤ K * b * M := le_mul_of_one_le_left M0.le n1
        have : (2 * (K * b : ℝ) ^ 2 + 2 * M) ≤ 4 * (K * b) * M := by linarith
        calc (2 * (K * b : ℝ) ^ 2 + 2 * M) * M ≤ 4 * (K * b) * M * M := mul_le_mul_of_nonneg_right this M0.le
          _ = _ := by ring

end risk
end PriceOfTable.BW
