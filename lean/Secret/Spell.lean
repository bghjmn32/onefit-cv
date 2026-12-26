import Secret.Rest
import Secret.Textbook
/-! # A training objective kept secret at one step: every definition written out

`price_spelled` and `returned_spelled` restate `statement_linear` with notions of Mathlib only. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec LSpec CVArray BarsOK LInstP chatOf center srcs srcMean)
open NetPrice (gs dot)
open PriceOfTable (zq)
open scoped ENNReal NNReal

namespace Secret

section Bridge
variable {K b T d : ℕ}

/-- `D̂` computed from the evaluation losses in a record: average over the folds of the sample
variance of the held-out losses after the last step. -/
noncomputable def dhatRec (r : Rec K b T d) : ℝ :=
  (∑ k : Fin K, (∑ i : Fin b, (r.2.2.1 k (Fin.last T) (k, i) - (∑ u : Fin b, r.2.2.1 k (Fin.last T) (k, u)) / b) ^ 2)
    / ((b : ℝ) - 1)) / K

/-- The variance estimate computed from a record and a choice of points in every fold: the
positive part of `D̂ + Ĉ_h`, `h` the number of points chosen in each fold. -/
noncomputable def varRec (r : Rec K b T d) (a : Fin K → Finset (Fin b)) : ℝ :=
  max (dhatRec r + chatOf ((∑ k, (a k).card) / K) a (readTable (fun t => t) r a)) 0

theorem measurable_chatOf {X : Type*} [MeasurableSpace X] (h : ℕ) (a : Fin K → Finset (Fin b)) {D : X → Pt K b → Pt K b → ℝ}
    (hD : ∀ p q, Measurable fun x => D x p q) : Measurable fun x => chatOf h a (D x) := by
  have hc : ∀ p q, Measurable fun x => center (D x) p q := fun p q => by
    unfold center
    exact (hD p q).sub ((Finset.measurable_fun_sum _ fun u _ => hD _ _).div_const _)
  unfold chatOf
  refine (Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun l _ => ?_).const_mul _
  split_ifs
  · exact measurable_const
  · exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => (hc _ _).mul (hc _ _)

theorem measurable_varRec (a : Fin K → Finset (Fin b)) : Measurable fun r : Rec K b T d => varRec r a := by
  have h1 : Measurable fun r : Rec K b T d => dhatRec r := by
    have h0 : ∀ (k : Fin K) (i : Fin b), Measurable fun r : Rec K b T d => r.2.2.1 k (Fin.last T) (k, i) := fun k i => by fun_prop
    unfold dhatRec
    exact (Finset.measurable_fun_sum _ fun k _ => (Finset.measurable_fun_sum _ fun i _ =>
      ((h0 k i).sub ((Finset.measurable_fun_sum _ fun u _ => h0 k u).div_const _)).pow_const 2).div_const _).div_const _
  exact (h1.add (measurable_chatOf _ a fun p q => measurable_readTable _ a p q)).max measurable_const

theorem srcMean_congr_mem {h : ℕ} {f g : (Fin K → Finset (Fin b)) → ℝ} (H : ∀ a ∈ srcs K b h, f a = g a) :
    srcMean h f = srcMean h g := by
  unfold srcMean
  rw [Finset.sum_congr rfl H]

/-- For members of the class the variance estimate computed from the record is integrable, and
its intervals have the right coverage and length. -/
theorem returned_core (hK : 2 ≤ K) (T : ℕ) (Γ : Gam) {α ε τ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ b ≥ N, ∀ (d : ℕ) (M : Member d), InClass Γ K b T (fun t => t) M →
      (1 / 2 : ℝ) ^ 2 ≤ s2W (K := K) (b := b) (fun t => t) M.mean (foldW T M) →
      ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
        (∀ a ∈ srcs K b h, Integrable (fun x => varRec (record (fun t => t) T ∅ M x) a) (sampleLaw K b (pop M.mean))) ∧
        |srcMean h (fun a => (sampleLaw K b (pop M.mean)).real {x | |√((K : ℝ) * b) *
            (RhatW (fun t => t) x (foldW T M x) - RbarW (fun t => t) M.mean (foldW T M x))|
              ≤ zq (α / 2) * √(varRec (record (fun t => t) T ∅ M x) a)}) - (1 - α)| ≤ ε ∧
        srcMean h (fun a => ∫ x, |√(varRec (record (fun t => t) T ∅ M x) a)
            / √(s2W (K := K) (b := b) (fun t => t) M.mean (foldW T M)) - 1| ∂sampleLaw K b (pop M.mean)) ≤ ε := by
  obtain ⟨N, hN⟩ := LInstP.bars_ok.{0} (Γ.toP hK T) (σ := 1 / 2) (by norm_num) (PolyPrice.isTwoSided_zq hα hα1) hτ hε
  refine ⟨max N 2, fun b hb d M hM hs h h1 h2 => ?_⟩
  have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hh1 : 1 ≤ h := by
    have h3 : (1 : ℝ) ≤ h := (Real.one_le_rpow hbr hτ.le).trans h1
    exact_mod_cast h3
  have hhb : h ≤ b := by
    have h3 : (h : ℝ) ≤ b := h2.trans ((Real.rpow_le_rpow_of_exponent_le hbr (by linarith)).trans (Real.rpow_one _).le)
    exact_mod_cast h3
  obtain ⟨E, i1, i2, i3, i4, i5, S, hS, hyp⟩ := hM
  let I : LInstP.{0} (Γ.toP hK T) := { b := b, two_le_b := hb2, Z := Raw d, Θ := Par d, E := E, P := pop M.mean, S := S, hyp := hyp }
  have hs' : (1 / 2 : ℝ) ^ 2 ≤ I.cv.s2 I.P := hs.trans (hS.s2_eq (T := T)).ge
  have B := (hN I ((le_max_left _ _).trans hb) hs').read h h1 h2
  have eT : ∀ x a, S.dfold T x a = readTable (fun t => t) (record (fun t => t) T ∅ M x) a := fun x a =>
    Realises.dfold_eq differentiable_id hS x a
  have eR : ∀ x, (S.toCV T).Rhat x = RhatW (fun t => t) x (foldW T M x) := fun x => by
    unfold CVArray.Rhat RhatW
    congr 1
    exact Finset.sum_congr rfl fun p _ => hS.phi_eq (T := T) x p.1 (x p)
  have eB : ∀ x, (S.toCV T).Rbar (pop M.mean) x = RbarW (fun t => t) M.mean (foldW T M x) := fun x => by
    unfold CVArray.Rbar RbarW
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold CVArray.risk risk
    exact integral_congr_ae (ae_of_all _ fun z => hS.phi_eq (T := T) x k z)
  have eD : ∀ x, (S.toCV T).Dhat x = dhatRec (record (fun t => t) T ∅ M x) := fun x => by
    unfold CVArray.Dhat dhatRec
    have e1 : ∀ p : Pt K b, (S.toCV T).loss x p ∅ = (record (fun t => t) T ∅ M x).2.2.1 p.1 (Fin.last T) p := fun p =>
      hS.phi_eq (T := T) x p.1 (x p)
    simp only [e1]
  have eV : ∀ a ∈ srcs K b h, ∀ x, varRec (record (fun t => t) T ∅ M x) a
      = max ((S.toCV T).Dhat x + chatOf h a (S.dfold T x a)) 0 := fun a ha x => by
    have e2 : (∑ k, (a k).card) / K = h := by
      rw [Finset.sum_congr rfl fun k _ => CVNet.dsg_mem_srcs.1 ha k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_div_cancel_left h (by omega)
    unfold varRec
    rw [e2, eD, eT]
  have sq : ∀ v : ℝ, √(max v 0) = √v := fun v => by
    rcases le_total 0 v with hv | hv
    · rw [max_eq_left hv]
    · rw [max_eq_right hv, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos hv]
  refine ⟨fun a ha => ?_, ?_, ?_⟩
  · have w := (CVNet.trace_reading_history_rad_unbounded_wellposed I hh1 hhb (CVNet.dsg_mem_srcs.1 ha) (fun _ => true) 0).2.2.1
    simp only [eV a ha]
    exact w.pos_part
  · have c := B.1.det
    have e3 : srcMean h (fun a => (sampleLaw K b (pop M.mean)).real {x | |√((K : ℝ) * b) *
            (RhatW (fun t => t) x (foldW T M x) - RbarW (fun t => t) M.mean (foldW T M x))|
              ≤ zq (α / 2) * √(varRec (record (fun t => t) T ∅ M x) a)})
        = srcMean h (fun a => (sampleLaw K b (pop M.mean)).real {x | |√((K : ℝ) * b) *
            ((S.toCV T).Rhat x - (S.toCV T).Rbar (pop M.mean) x)| ≤ zq (α / 2) * √((S.toCV T).Dhat x + chatOf h a (S.dfold T x a))}) := by
      refine srcMean_congr_mem fun a ha => ?_
      simp only [eV a ha, eR, eB, sq]
    rw [e3]
    exact c
  · have c := B.2.det
    have e3 : srcMean h (fun a => ∫ x, |√(varRec (record (fun t => t) T ∅ M x) a)
            / √(s2W (K := K) (b := b) (fun t => t) M.mean (foldW T M)) - 1| ∂sampleLaw K b (pop M.mean))
        = srcMean h (fun a => ∫ x, |√(max ((S.toCV T).Dhat x + chatOf h a (S.dfold T x a)) 0) / √((S.toCV T).s2 (pop M.mean)) - 1|
            ∂sampleLaw K b (pop M.mean)) := by
      refine srcMean_congr_mem fun a ha => ?_
      simp only [eV a ha, hS.s2_eq (T := T)]
    rw [e3]
    exact c

/-- For members of the class, one factor `ρ` at a time: the coverage of the textbook interval
`R̂ ± z √(D̂/n)`, computed from the evaluation losses in the record. -/
theorem textbook_core (hK : 2 ≤ K) (T : ℕ) (Γ : Gam) {z ρ : ℝ} (hz : 0 < z) (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ b ≥ N, ∀ (d : ℕ) (M : Member d), InClass Γ K b T (fun t => t) M →
      (1 / 2 : ℝ) ^ 2 ≤ s2W (K := K) (b := b) (fun t => t) M.mean (foldW T M) →
      (s2W (K := K) (b := b) (fun t => t) M.mean (foldW T M) ≤ ρ * DnW (K := K) (b := b) (fun t => t) M.mean (foldW T M) →
        PolyPrice.gIn (z / √ρ) - η ≤ (sampleLaw K b (pop M.mean)).real {x | |√((K : ℝ) * b) *
          (RhatW (fun t => t) x (foldW T M x) - RbarW (fun t => t) M.mean (foldW T M x))|
            ≤ z * √(dhatRec (record (fun t => t) T ∅ M x))}) ∧
      (ρ * DnW (K := K) (b := b) (fun t => t) M.mean (foldW T M) ≤ s2W (K := K) (b := b) (fun t => t) M.mean (foldW T M) →
        (sampleLaw K b (pop M.mean)).real {x | |√((K : ℝ) * b) *
          (RhatW (fun t => t) x (foldW T M x) - RbarW (fun t => t) M.mean (foldW T M x))|
            ≤ z * √(dhatRec (record (fun t => t) T ∅ M x))} ≤ PolyPrice.gIn (z / √ρ) + η) := by
  obtain ⟨N, hN⟩ := textbook_cover.{0} (Γ.toP hK T) (σ := 1 / 2) (by norm_num) hz hρ hη
  refine ⟨max N 2, fun b hb d M hM hs => ?_⟩
  obtain ⟨E, i1, i2, i3, i4, i5, S, hS, hyp⟩ := hM
  let I : LInstP.{0} (Γ.toP hK T) :=
    { b := b, two_le_b := (le_max_right _ _).trans hb, Z := Raw d, Θ := Par d, E := E, P := pop M.mean, S := S, hyp := hyp }
  have h := hN I ((le_max_left _ _).trans hb) (hs.trans (hS.s2_eq (T := T)).ge)
  have eR : ∀ x, (S.toCV T).Rhat x = RhatW (fun t => t) x (foldW T M x) := fun x => by
    unfold CVArray.Rhat RhatW
    congr 1
    exact Finset.sum_congr rfl fun p _ => hS.phi_eq (T := T) x p.1 (x p)
  have er : ∀ x k, (S.toCV T).risk (pop M.mean) x k ∅ = risk (fun t => t) M.mean (foldW T M x k) := fun x k => by
    unfold CVArray.risk risk
    exact integral_congr_ae (ae_of_all _ fun z => hS.phi_eq (T := T) x k z)
  have eB : ∀ x, (S.toCV T).Rbar (pop M.mean) x = RbarW (fun t => t) M.mean (foldW T M x) := fun x => by
    unfold CVArray.Rbar RbarW
    congr 1
    exact Finset.sum_congr rfl fun k _ => er x k
  have eN : (S.toCV T).Dn (pop M.mean) = DnW (K := K) (b := b) (fun t => t) M.mean (foldW T M) := by
    unfold CVArray.Dn DnW
    congr 1
    refine Finset.sum_congr rfl fun k _ => integral_congr_ae (ae_of_all _ fun x => ?_)
    unfold CVArray.condVar
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    have e1 : (S.toCV T).φ x k ∅ s = evalLoss (fun t => t) s (traj M x k T) := hS.phi_eq (T := T) x k s
    simp only [e1, er]
    rfl
  have eD : ∀ x, (S.toCV T).Dhat x = dhatRec (record (fun t => t) T ∅ M x) := fun x => by
    unfold CVArray.Dhat dhatRec
    have e1 : ∀ p : Pt K b, (S.toCV T).loss x p ∅ = (record (fun t => t) T ∅ M x).2.2.1 p.1 (Fin.last T) p := fun p =>
      hS.phi_eq (T := T) x p.1 (x p)
    simp only [e1]
  rw [← hS.s2_eq (T := T), ← eN]
  simp only [← eR, ← eB, ← eD]
  exact h

end Bridge

/-- **The withheld objective is returned: the intervals are right again.** Every definition is
written out; the setting is the one of `price_spelled`. The record `Rec H i x` contains
everything that is computed in the run, except the per-example gradients and Hessians of the
training objectives at the steps in the set `H`. The same two families have both properties; the
textbook interval has the nominal coverage on the easy family and is too short on the hard one.
With `H = {t₀}`, a set computed from the record and an independent seed that contains `R̄` with
probability at least `1 - α - δ` at every member of the hard family has, at some member of the
easy family, an expected length of at least `√(1+μ_K) - ε` times the length `2z√(D/n)` of the
textbook interval. With `H = ∅`, one measurable function `V` of the record and of a choice of `h`
points per fold gives the intervals `R̂ ± z√(V/n)`, for every `h` between `b^τ` and `b^(1-τ)`:
at every member of both families, on average over the choices of the points, their coverage is
within `ε` of `1 - α` and their length divided by the ideal length `2z√(s2/n)` differs from `1` by
at most `ε` in mean absolute value. -/
theorem returned_spelled (K T t₀ : ℕ) (hK : 2 ≤ K) (h1 : 1 ≤ t₀) (h2 : t₀ < T) (α ε τ z μ : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hε : 0 < ε) (hτ : 0 < τ) (hz : (gaussianReal 0 1).real (Set.Iic z) = 1 - α / 2)
    (hμ : μ = ((K : ℝ) - 1) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (K - 2)) :
    ∃ (κ b₀ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ b ≥ b₀, ∀ d, d = κ * ((K - 1) * b) →
    -- two families; member `i` has the training objectives `g i t` (one for every step `t`) and the unknown mean `u i`
    ∃ (ι : Type) (Easy Hard : Set ι) (g : ι → ℕ → (Fin d → ℝ) × (Fin d → ℝ) → EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ) (u : ι → Fin d → ℝ),
      Easy.Nonempty ∧ Hard.Nonempty ∧
      -- the objectives are smooth, and the members share them at every step other than `t₀`
      (∀ i ∈ Easy ∪ Hard, ∀ t s, ∀ m : ℕ, ContDiff ℝ m (g i t s)) ∧
      (∀ i ∈ Easy ∪ Hard, ∀ j ∈ Easy ∪ Hard, ∀ t, t ≠ t₀ → g i t = g j t) ∧
    ∀ (P : ι → Measure ((Fin d → ℝ) × (Fin d → ℝ)))
      (θ : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) → Fin K → ℕ → EuclideanSpace ℝ (Fin d ⊕ Fin d))
      (e : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) → Fin K → ℕ → (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
      (R : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) → Fin K → ℝ)
      (Rhat Rbar Dhat : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) → ℝ) (D s2 : ι → ℝ)
      (Rec : Finset ℕ → ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) →
        (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) × (Fin K → Fin (T + 1) → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin (T + 1) → Fin K × Fin b → ℝ) × (Fin K → Fin T → Fin K × Fin b → ℝ)
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin d))),
      -- a data point is a pair of independent vectors `x ~ N(u, I)` and `x' ~ N(0, I)`
      (∀ i, P i = (Measure.pi fun j => gaussianReal (u i j) 1).prod (Measure.pi fun _ => gaussianReal 0 1)) →
      -- `θ i x k t`: parameters of the model of fold `k` after `t` full-batch gradient steps on the data outside fold `k`
      (∀ i x k, θ i x k 0 = 0) →
      (∀ i x k t, θ i x k (t + 1) = θ i x k t
        - (((K : ℝ) - 1) * b)⁻¹ • ∑ p : Fin K × Fin b with p.1 ≠ k, gradient (g i t (x p)) (θ i x k t)) →
      -- evaluation loss of this model at a data point `s`: inner product of `x` with the second half of the parameters
      (∀ i x k t s, e i x k t s = ∑ j, s.1 j * θ i x k t (Sum.inr j)) →
      -- risk of the model of fold `k`, the cross-validation estimate, and the average of the `K` risks
      (∀ i x k, R i x k = ∫ s, e i x k T s ∂P i) → (∀ i x, Rhat i x = (∑ p, e i x p.1 T (x p)) / ((K : ℝ) * b)) →
      (∀ i x, Rbar i x = (∑ k, R i x k) / K) →
      -- the usual variance estimate: average over the folds of the sample variance of the held-out losses
      (∀ i x, Dhat i x = (∑ k, (∑ j, (e i x k T (x (k, j)) - (∑ l, e i x k T (x (k, l))) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- within-fold variance and total variance
      (∀ i, D i = (∑ k, ∫ x, ∫ s, (e i x k T s - R i x k) ^ 2 ∂P i ∂Measure.pi fun _ : Fin K × Fin b => P i) / K) →
      (∀ i, s2 i = (K : ℝ) * b * ∫ x, (Rhat i x - Rbar i x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P i) →
      -- the record: data with folds, parameters after every step, evaluation losses, values of the training objectives, their
      -- gradients and Hessians at every data point; gradients and Hessians of the steps in `H` are replaced by zero
      (∀ H i x, Rec H i x = (x, fun k (t : Fin (T + 1)) => θ i x k t, fun k (t : Fin (T + 1)) p => e i x k t (x p),
        fun k (t : Fin T) p => g i t (x p) (θ i x k t),
        fun k (t : Fin T) p => if (t : ℕ) ∈ H then 0 else gradient (g i t (x p)) (θ i x k t),
        fun k (t : Fin T) p => if (t : ℕ) ∈ H then 0 else fderiv ℝ (gradient (g i t (x p))) (θ i x k t))) →
      (∀ i ∈ Easy ∪ Hard, |D i - 1| ≤ ε) ∧ (∀ i ∈ Easy, |s2 i - D i| ≤ ε) ∧ (∀ i ∈ Hard, |(s2 i - D i) / D i - μ| ≤ ε) ∧
      -- the textbook interval `R̂ ± z √(D̂ / n)` has the nominal coverage on the easy family, but not on the hard family
      (∀ i ∈ Easy, |(Measure.pi fun _ : Fin K × Fin b => P i).real
        {x | |Rhat i x - Rbar i x| ≤ z * √(Dhat i x / ((K : ℝ) * b))} - (1 - α)| ≤ ε) ∧
      (∀ i ∈ Hard, |(Measure.pi fun _ : Fin K × Fin b => P i).real {x | |Rhat i x - Rbar i x| ≤ z * √(Dhat i x / ((K : ℝ) * b))}
        - (gaussianReal 0 1).real (Set.Icc (-(z / √(1 + μ))) (z / √(1 + μ)))| ≤ ε) ∧
      -- step `t₀` withheld: a set valid on the hard family is long on the easy family
      (∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (S : Set ((((Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) × (Fin K → Fin (T + 1) → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin (T + 1) → Fin K × Fin b → ℝ) × (Fin K → Fin T → Fin K × Fin b → ℝ)
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin d))) × 𝒰) × ℝ)),
        MeasurableSet S →
        (∀ i ∈ Hard, 1 - α - δ ≤ ((Measure.pi fun _ : Fin K × Fin b => P i).prod ν).real
          {w | ((Rec {t₀} i w.1, w.2), Rbar i w.1) ∈ S}) →
        ∃ i ∈ Easy, ENNReal.ofReal ((√(1 + μ) - ε) * (2 * z * √(D i / ((K : ℝ) * b))))
          ≤ ∫⁻ w, volume {r : ℝ | ((Rec {t₀} i w.1, w.2), r) ∈ S} ∂((Measure.pi fun _ : Fin K × Fin b => P i).prod ν)) ∧
      -- nothing withheld: one function `V` of the record gives intervals `R̂ ± z √(V / n)` that are right on both families
      (∃ V : (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) × (Fin K → Fin (T + 1) → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin (T + 1) → Fin K × Fin b → ℝ) × (Fin K → Fin T → Fin K × Fin b → ℝ)
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin d)) →
          (Fin K → Finset (Fin b)) → ℝ,
        (∀ a, Measurable fun r => V r a) ∧ ∀ i ∈ Easy ∪ Hard, ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
        -- averages over all choices `a` of `h` points in every fold
        ∀ A : Finset (Fin K → Finset (Fin b)), (∀ a, a ∈ A ↔ ∀ k, (a k).card = h) →
          (∀ a ∈ A, Integrable (fun x => V (Rec ∅ i x) a) (Measure.pi fun _ : Fin K × Fin b => P i)) ∧
          |(∑ a ∈ A, (Measure.pi fun _ : Fin K × Fin b => P i).real
              {x | |Rhat i x - Rbar i x| ≤ z * √(V (Rec ∅ i x) a / ((K : ℝ) * b))}) / A.card - (1 - α)| ≤ ε ∧
          (∑ a ∈ A, ∫ x, |√(V (Rec ∅ i x) a) / √(s2 i) - 1| ∂Measure.pi fun _ : Fin K × Fin b => P i) / A.card ≤ ε) := by
  obtain rfl : z = zq (α / 2) := PriceOfTable.Phi_strictMono.injective (hz.trans (PriceOfTable.Phi_zq (by linarith) (by linarith)).symm)
  have hmu := mu_pos hK
  have hz0 : 0 < zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨y, hy0, hy1, -, r1, r2, r3, r4⟩ := PolyPrice.exists_ratio hz0 hmu.le (half_pos hε)
  obtain ⟨ε', e0, e1, e2, e3⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ε' ≤ 1 / 4 ∧ ε' ≤ y / 2 :=
    ⟨min ε (min (1 / 4) (y / 2)), lt_min hε (lt_min (by norm_num) (by linarith)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have p1 : 0 < 1 - y := by linarith
  have p2 : 0 < 1 + y := by linarith
  have p3 : 0 < 1 + mu K + y := by linarith
  have p4 : 0 < 1 + mu K - y := by linarith
  obtain ⟨Γ, κ, δ, hδ, b₀, H⟩ := statement_linear K T t₀ hK h1 h2 α hα hα1 ε' e0 τ hτ
  obtain ⟨N, hN⟩ := returned_core hK T Γ hα hα1 hε hτ
  obtain ⟨N₁, g1⟩ := textbook_core hK T Γ hz0 p2 (half_pos hε)
  obtain ⟨N₂, g2⟩ := textbook_core hK T Γ hz0 p1 (half_pos hε)
  obtain ⟨N₃, g3⟩ := textbook_core hK T Γ hz0 (div_pos p3 p1) (half_pos hε)
  obtain ⟨N₄, g4⟩ := textbook_core hK T Γ hz0 (div_pos p4 p2) (half_pos hε)
  refine ⟨κ, max (max (max b₀ N) 1) (max (max N₁ N₂) (max N₃ N₄)), δ, hδ, fun b hb' d hd => ?_⟩
  have hb := (le_max_left _ _).trans hb'
  have n1 : N₁ ≤ b := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb'
  have n2 : N₂ ≤ b := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hb'
  have n3 : N₃ ≤ b := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb'
  have n4 : N₄ ≤ b := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb'
  have hd' : d = dim K b κ := hd
  clear hd
  subst hd'
  obtain ⟨Easy, Hard, S⟩ := H b ((le_max_left _ _).trans ((le_max_left _ _).trans hb))
  have hNb : N ≤ b := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hb1 : 1 ≤ b := (le_max_right _ _).trans hb
  refine ⟨Member (dim K b κ), Easy, Hard, Member.obj, Member.mean, S.easy_ne, S.hard_ne, S.smooth, S.same, ?_⟩
  intro P θ e R Rhat Rbar Dhat D s2 Rec hP hθ0 hθ he hR hRh hRb hDh hD hs2 hRec
  obtain rfl : P = fun i => pop i.mean := funext hP
  obtain rfl : θ = fun i x k t => traj i x k t := by
    funext i x k t
    induction t with
    | zero => exact hθ0 i x k
    | succ t ih =>
      rw [hθ, ih]
      change _ = traj i x k t - _
      congr 2
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p
      simp [GDSpec.trainPts]
  obtain rfl : e = fun i x k t s => evalLoss (fun r => r) s (traj i x k t) := by
    funext i x k t s; exact he i x k t s
  obtain rfl : R = fun i x k => risk (fun r => r) i.mean (foldW T i x k) := by
    funext i x k; exact hR i x k
  obtain rfl : Rhat = fun i x => RhatW (fun r => r) x (foldW T i x) := by
    funext i x; exact hRh i x
  obtain rfl : Rbar = fun i x => RbarW (fun r => r) i.mean (foldW T i x) := by
    funext i x; exact hRb i x
  obtain rfl : Dhat = fun i x => dhatRec (record (fun r => r) T ∅ i x) := by
    funext i x; exact hDh i x
  obtain rfl : D = fun i => DnW (K := K) (b := b) (fun r => r) i.mean (foldW T i) := funext hD
  obtain rfl : s2 = fun i => s2W (K := K) (b := b) (fun r => r) i.mean (foldW T i) := funext hs2
  obtain rfl : Rec = fun H i x => record (fun r => r) T H i x := by
    funext H i x; exact hRec H i x
  have hμ' : μ = mu K := hμ
  subst hμ'
  have hn : 0 < (K : ℝ) * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have ev : ∀ (r v : ℝ), |r| ≤ zq (α / 2) * √(v / ((K : ℝ) * b)) ↔ |√((K : ℝ) * b) * r| ≤ zq (α / 2) * √v := fun r v => by
    have hr : 0 < √((K : ℝ) * b) := Real.sqrt_pos.2 hn
    rw [Real.sqrt_div' _ hn.le, abs_mul, abs_of_pos hr, ← mul_div_assoc, le_div_iff₀ hr, mul_comm]
  -- `s² = D + C` with `D` close to one and `C / D` close to zero or to `μ`
  have key : ∀ i ∈ Easy ∪ Hard, 3 / 4 ≤ DnW (K := K) (b := b) (fun r => r) i.mean (foldW T i) := fun i hi => by
    have h : -ε' ≤ DnW (K := K) (b := b) (fun r => r) i.mean (foldW T i) - 1 := (abs_le.1 (S.Dn_near i hi)).1
    linarith
  have easy : ∀ i ∈ Easy, |s2W (K := K) (b := b) (fun r => r) i.mean (foldW T i) - DnW (K := K) (b := b) (fun r => r) i.mean (foldW T i)|
      ≤ y / 2 := fun i hi => (S.Cn_easy i hi).trans e3
  have hard : ∀ i ∈ Hard, (1 + mu K - y / 2) * DnW (K := K) (b := b) (fun r => r) i.mean (foldW T i)
      ≤ s2W (K := K) (b := b) (fun r => r) i.mean (foldW T i) ∧ s2W (K := K) (b := b) (fun r => r) i.mean (foldW T i)
      ≤ (1 + mu K + y / 2) * DnW (K := K) (b := b) (fun r => r) i.mean (foldW T i) := fun i hi => by
    have k := key i (Or.inr hi)
    have h : |CnW (K := K) (b := b) (fun r => r) i.mean (foldW T i) / DnW (K := K) (b := b) (fun r => r) i.mean (foldW T i) - mu K| ≤ y / 2 :=
      (S.Cn_hard i hi).trans e3
    obtain ⟨h5, h6⟩ := abs_le.1 h
    have h7 : mu K - y / 2 ≤ CnW (K := K) (b := b) (fun r => r) i.mean (foldW T i) / DnW (K := K) (b := b) (fun r => r) i.mean (foldW T i) := by linarith
    have h8 : CnW (K := K) (b := b) (fun r => r) i.mean (foldW T i) / DnW (K := K) (b := b) (fun r => r) i.mean (foldW T i) ≤ mu K + y / 2 := by linarith
    rw [le_div_iff₀ (by linarith)] at h7
    rw [div_le_iff₀ (by linarith)] at h8
    unfold CnW at h7 h8
    constructor <;> linarith
  have low : ∀ i ∈ Easy ∪ Hard, (1 / 2 : ℝ) ^ 2 ≤ s2W (K := K) (b := b) (fun r => r) i.mean (foldW T i) := fun i hi => by
    have k := key i hi
    rcases id hi with hi' | hi'
    · linarith [(abs_le.1 (easy i hi')).1]
    · nlinarith [(hard i hi').1]
  refine ⟨fun i hi => (S.Dn_near i hi).trans e1, fun i hi => (S.Cn_easy i hi).trans e1, fun i hi => (S.Cn_hard i hi).trans e1, ?_, ?_, ?_,
    varRec, measurable_varRec, ?_⟩
  · intro i hi
    have k := key i (Or.inl hi)
    obtain ⟨h5, h6⟩ := abs_le.1 (easy i hi)
    have u1 := (g1 b n1 _ i (S.inClass i (Or.inl hi)) (low i (Or.inl hi))).1 (by nlinarith)
    have u2 := (g2 b n2 _ i (S.inClass i (Or.inl hi)) (low i (Or.inl hi))).2 (by nlinarith)
    rw [Real.sqrt_one, div_one, PolyPrice.gIn_zq hα hα1] at r1 r2
    simp only [ev]
    change |(sampleLaw K b (pop i.mean)).real {x | |√((K : ℝ) * b) *
      (RhatW (fun t => t) x (foldW T i x) - RbarW (fun t => t) i.mean (foldW T i x))|
        ≤ zq (α / 2) * √(dhatRec (record (fun t => t) T ∅ i x))} - (1 - α)| ≤ ε
    rw [abs_le]
    constructor <;> linarith
  · intro i hi
    have k := key i (Or.inr hi)
    have l := low i (Or.inr hi)
    obtain ⟨h5, h6⟩ := hard i hi
    have u3 := (g3 b n3 _ i (S.inClass i (Or.inr hi)) l).1 (by
      rw [div_mul_eq_mul_div, le_div_iff₀ p1]; nlinarith)
    have u4 := (g4 b n4 _ i (S.inClass i (Or.inr hi)) l).2 (by
      rw [div_mul_eq_mul_div, div_le_iff₀ p2]; nlinarith)
    simp only [ev]
    change |(sampleLaw K b (pop i.mean)).real {x | |√((K : ℝ) * b) *
      (RhatW (fun t => t) x (foldW T i x) - RbarW (fun t => t) i.mean (foldW T i x))|
        ≤ zq (α / 2) * √(dhatRec (record (fun t => t) T ∅ i x))} - PolyPrice.gIn (zq (α / 2) / √(1 + mu K))| ≤ ε
    rw [abs_le]
    constructor <;> linarith
  · intro 𝒰 _ ν _ C hC hcov
    obtain ⟨i, hi, hw⟩ := S.price 𝒰 ν C hC hcov
    refine ⟨i, hi, le_trans (ENNReal.ofReal_le_ofReal ?_) hw⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  · intro i hi h hh1 hh2 A hA
    obtain rfl : A = srcs K b h := by ext a; rw [hA, CVNet.dsg_mem_srcs]
    obtain ⟨j1, j2, j3⟩ := hN b hNb _ i (S.inClass i hi) (low i hi) h hh1 hh2
    refine ⟨j1, ?_, j3⟩
    simp only [ev]
    exact j2

/-- **One training objective is withheld: the full price remains.** Every definition is written out.
There are `K ≥ 2` folds of `b` points, `n = K b`. The model of fold `k` is trained on the points
outside fold `k` by `T` full-batch gradient steps of size one from zero; step `t` uses the
training objective `g i t` of the member `i` of a family. A data point is a pair of vectors of
dimension `d = κ(K-1)b`, and the evaluation loss is linear in the parameters. `D` is the
within-fold variance and `s2` the variance of `√n (R̂ - R̄)`, so `s2 - D` is the cross-fold
covariance; `D̂` is the usual estimate of `D`. The record `Rec i x` contains the data with their
folds, the parameters of all `K` models after every step, all evaluation losses, all values of the
training objectives, and all per-example gradients and Hessians of the training objectives except
those of the single step `t₀`. For every `ε > 0` there are two families with these properties. All
training objectives are smooth, and the members differ only in the objective of step `t₀` and in
the unknown mean of the data: at every other step they share one objective. `D` is within `ε` of
`1` on both; `s2 - D` is within `ε` of `0` on the easy family, and `(s2 - D) / D` is within `ε` of
`μ_K` on the hard family. The probability that the textbook interval `R̂ ± z√(D̂/n)` contains `R̄`
is within `ε` of `1 - α` at every member of the easy family; at every member of the hard family it
is within `ε` of `P(|N(0,1)| ≤ z/√(1+μ_K))`, which is less than `1 - α`. If a measurable set
computed from the record and an independent seed contains `R̄` with probability at least
`1 - α - δ` at every member of the hard family, then at some member of the easy family its
expected length is at least `√(1+μ_K) - ε` times the length `2z√(D/n)` of the textbook interval.
The numbers `κ` and `δ > 0` do not depend on `b`. -/
theorem price_spelled (K T t₀ : ℕ) (hK : 2 ≤ K) (h1 : 1 ≤ t₀) (h2 : t₀ < T) (α ε z μ : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hε : 0 < ε) (hz : (gaussianReal 0 1).real (Set.Iic z) = 1 - α / 2)
    (hμ : μ = ((K : ℝ) - 1) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (K - 2)) :
    ∃ (κ b₀ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ b ≥ b₀, ∀ d, d = κ * ((K - 1) * b) →
    -- two families; member `i` has the training objectives `g i t` (one for every step `t`) and the unknown mean `u i`
    ∃ (ι : Type) (Easy Hard : Set ι) (g : ι → ℕ → (Fin d → ℝ) × (Fin d → ℝ) → EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ) (u : ι → Fin d → ℝ),
      Easy.Nonempty ∧ Hard.Nonempty ∧
      -- the objectives are smooth, and the members share them at every step other than `t₀`
      (∀ i ∈ Easy ∪ Hard, ∀ t s, ∀ m : ℕ, ContDiff ℝ m (g i t s)) ∧
      (∀ i ∈ Easy ∪ Hard, ∀ j ∈ Easy ∪ Hard, ∀ t, t ≠ t₀ → g i t = g j t) ∧
    ∀ (P : ι → Measure ((Fin d → ℝ) × (Fin d → ℝ)))
      (θ : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) → Fin K → ℕ → EuclideanSpace ℝ (Fin d ⊕ Fin d))
      (e : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) → Fin K → ℕ → (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
      (R : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) → Fin K → ℝ)
      (Rhat Rbar Dhat : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) → ℝ) (D s2 : ι → ℝ)
      (Rec : ι → (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) →
        (Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) × (Fin K → Fin (T + 1) → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin (T + 1) → Fin K × Fin b → ℝ) × (Fin K → Fin T → Fin K × Fin b → ℝ)
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin d))),
      -- a data point is a pair of independent vectors `x ~ N(u, I)` and `x' ~ N(0, I)`
      (∀ i, P i = (Measure.pi fun j => gaussianReal (u i j) 1).prod (Measure.pi fun _ => gaussianReal 0 1)) →
      -- `θ i x k t`: parameters of the model of fold `k` after `t` full-batch gradient steps on the data outside fold `k`
      (∀ i x k, θ i x k 0 = 0) →
      (∀ i x k t, θ i x k (t + 1) = θ i x k t
        - (((K : ℝ) - 1) * b)⁻¹ • ∑ p : Fin K × Fin b with p.1 ≠ k, gradient (g i t (x p)) (θ i x k t)) →
      -- evaluation loss of this model at a data point `s`: inner product of `x` with the second half of the parameters
      (∀ i x k t s, e i x k t s = ∑ j, s.1 j * θ i x k t (Sum.inr j)) →
      -- risk of the model of fold `k`, the cross-validation estimate, and the average of the `K` risks
      (∀ i x k, R i x k = ∫ s, e i x k T s ∂P i) → (∀ i x, Rhat i x = (∑ p, e i x p.1 T (x p)) / ((K : ℝ) * b)) →
      (∀ i x, Rbar i x = (∑ k, R i x k) / K) →
      -- the usual variance estimate: average over the folds of the sample variance of the held-out losses
      (∀ i x, Dhat i x = (∑ k, (∑ j, (e i x k T (x (k, j)) - (∑ l, e i x k T (x (k, l))) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- within-fold variance and total variance
      (∀ i, D i = (∑ k, ∫ x, ∫ s, (e i x k T s - R i x k) ^ 2 ∂P i ∂Measure.pi fun _ : Fin K × Fin b => P i) / K) →
      (∀ i, s2 i = (K : ℝ) * b * ∫ x, (Rhat i x - Rbar i x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P i) →
      -- the record: data with folds, parameters after every step, evaluation losses, values of the training objectives, their
      -- gradients and Hessians at every data point; gradients and Hessians of the step `t₀` are replaced by zero
      (∀ i x, Rec i x = (x, fun k (t : Fin (T + 1)) => θ i x k t, fun k (t : Fin (T + 1)) p => e i x k t (x p),
        fun k (t : Fin T) p => g i t (x p) (θ i x k t),
        fun k (t : Fin T) p => if (t : ℕ) = t₀ then 0 else gradient (g i t (x p)) (θ i x k t),
        fun k (t : Fin T) p => if (t : ℕ) = t₀ then 0 else fderiv ℝ (gradient (g i t (x p))) (θ i x k t))) →
      (∀ i ∈ Easy ∪ Hard, |D i - 1| ≤ ε) ∧ (∀ i ∈ Easy, |s2 i - D i| ≤ ε) ∧ (∀ i ∈ Hard, |(s2 i - D i) / D i - μ| ≤ ε) ∧
      -- the textbook interval `R̂ ± z √(D̂ / n)` has the nominal coverage on the easy family, but not on the hard family
      (∀ i ∈ Easy, |(Measure.pi fun _ : Fin K × Fin b => P i).real
        {x | |Rhat i x - Rbar i x| ≤ z * √(Dhat i x / ((K : ℝ) * b))} - (1 - α)| ≤ ε) ∧
      (∀ i ∈ Hard, |(Measure.pi fun _ : Fin K × Fin b => P i).real {x | |Rhat i x - Rbar i x| ≤ z * √(Dhat i x / ((K : ℝ) * b))}
        - (gaussianReal 0 1).real (Set.Icc (-(z / √(1 + μ))) (z / √(1 + μ)))| ≤ ε) ∧
      -- a set computed from the record and an independent seed that is valid on the hard family is long on the easy family
      ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (S : Set ((((Fin K × Fin b → (Fin d → ℝ) × (Fin d → ℝ)) × (Fin K → Fin (T + 1) → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin (T + 1) → Fin K × Fin b → ℝ) × (Fin K → Fin T → Fin K × Fin b → ℝ)
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d))
          × (Fin K → Fin T → Fin K × Fin b → EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin d))) × 𝒰) × ℝ)),
        MeasurableSet S →
        (∀ i ∈ Hard, 1 - α - δ ≤ ((Measure.pi fun _ : Fin K × Fin b => P i).prod ν).real
          {w | ((Rec i w.1, w.2), Rbar i w.1) ∈ S}) →
        ∃ i ∈ Easy, ENNReal.ofReal ((√(1 + μ) - ε) * (2 * z * √(D i / ((K : ℝ) * b))))
          ≤ ∫⁻ w, volume {r : ℝ | ((Rec i w.1, w.2), r) ∈ S} ∂((Measure.pi fun _ : Fin K × Fin b => P i).prod ν) := by
  obtain ⟨κ, b₀, δ, hδ, H⟩ := returned_spelled K T t₀ hK h1 h2 α ε 1 z μ hα hα1 hε one_pos hz hμ
  refine ⟨κ, b₀, δ, hδ, fun b hb d hd => ?_⟩
  obtain ⟨ι, Easy, Hard, g, u, he, hh, hg, hs, H⟩ := H b hb d hd
  refine ⟨ι, Easy, Hard, g, u, he, hh, hg, hs, fun P θ e R Rhat Rbar Dhat D s2 Rec hP hθ0 hθ hev hR hRh hRb hDh hD hs2 hRec => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := H P θ e R Rhat Rbar Dhat D s2 _ hP hθ0 hθ hev hR hRh hRb hDh hD hs2 fun _ _ _ => rfl
  simp only [Finset.mem_singleton, ← hRec] at c6
  exact ⟨c1, c2, c3, c4, c5, c6⟩

end Secret
