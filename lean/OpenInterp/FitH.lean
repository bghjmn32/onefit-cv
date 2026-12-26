import OpenInterp.Flow
/-! # Predictions and risks after training to zero error: general form, and the hard family

Both families have the same structure: the `q` active features sit in some of the `N` coordinates and have one scale `d`;
the other coordinates are `0`. Theorem `fit_general` treats this structure once. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
namespace Fit
open PriceOfTable TwoStepNetwork OpenPrice

/-! ## The training set of one fold -/

section Folds
variable {N K b : ℕ}

lemma trainSet_eq {ν : ℝ} {X : Fin N → Pt K b → ℝ} {y r : Pt K b → ℝ} {x : Pt K b → Feat N × ℝ}
    (hx : ∀ i, x i = dat ν (y i) (r i) fun u => X u i) (k : Fin K) :
    trainSet x k = setJ ν (fun u (j : Out K b k) => X u j.1) (fun j => y j.1) (fun j => r j.1) := by
  have e : outFold K b k = (univ : Finset (Out K b k)).map (Function.Embedding.subtype _) := by
    rw [Finset.univ_map_subtype]; rfl
  unfold trainSet setJ
  rw [e, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun j _ => hx j.1

lemma nonempty_out (hK : 2 ≤ K) (hb : 1 ≤ b) (k : Fin K) : Nonempty (Out K b k) := by
  have : Nontrivial (Fin K) := Fin.nontrivial_iff_two_le.2 hK
  obtain ⟨l, hl⟩ := exists_ne k
  exact ⟨⟨(l, ⟨0, hb⟩), hl⟩⟩

end Folds

/-! ## Active features with one scale -/

section Embed
variable {N q : ℕ}

/-- The features `X` are `d ζ` on the coordinates `ι v`, and `0` elsewhere. -/
structure Emb (ι : Fin q → Fin N) (d : ℝ) (emb : (Fin q → ℝ) → Fin N → ℝ) : Prop where
  inj : Function.Injective ι
  on : ∀ z v, emb z (ι v) = d * z v
  off : ∀ z u, u ∉ Set.range ι → emb z u = 0

variable {ι : Fin q → Fin N} {d : ℝ} {emb : (Fin q → ℝ) → Fin N → ℝ} (H : Emb ι d emb)
include H

lemma Emb.measurable : Measurable emb := by
  refine Measurable.of_eval fun u => ?_
  by_cases hu : u ∈ Set.range ι
  · obtain ⟨v, rfl⟩ := hu
    simp only [H.on]; fun_prop
  · simp only [H.off _ u hu]; fun_prop

variable {J : Type*} [Fintype J]

lemma Emb.dot (ζ : Fin q → J → ℝ) (s : J → ℝ) (v : Fin q) :
    ∑ j, s j * emb (fun v => ζ v j) (ι v) = ∑ j, d * s j * ζ v j :=
  Finset.sum_congr rfl fun j _ => by rw [H.on]; ring

lemma Emb.sinh_sum (a : ℝ) (ζ : Fin q → J → ℝ) (s : J → ℝ) (z : Fin q → ℝ) :
    a * ∑ u, Real.sinh (∑ j, s j * emb (fun v => ζ v j) u) * emb z u
      = a * d * ∑ v, Real.sinh (∑ j, d * s j * ζ v j) * z v := by
  rw [← Fintype.sum_of_injective ι H.inj
    (fun v => Real.sinh (∑ j, s j * emb (fun v => ζ v j) (ι v)) * emb z (ι v)) _
    (fun u hu => by rw [H.off z u hu, mul_zero]) (fun _ => rfl), mul_assoc, Finset.mul_sum (a := d)]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [H.dot, H.on]; ring

lemma Emb.sep {ζ : Fin q → J → ℝ} (hζ : Sep 1 ζ) : Sep (d ^ 2) fun u j => emb (fun v => ζ v j) u := fun δ => by
  rw [← Fintype.sum_of_injective ι H.inj (fun v => (∑ j, δ j * emb (fun v => ζ v j) (ι v)) ^ 2) _
    (fun u hu => by simp [H.off _ u hu]) (fun _ => rfl)]
  have h := mul_le_mul_of_nonneg_left (hζ δ) (sq_nonneg d)
  rw [one_mul, Finset.mul_sum (s := univ (α := Fin q))] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
  rw [H.dot, ← mul_pow, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

end Embed

/-! ## The general theorem -/

section General
variable {N q K b : ℕ}

/-- A point of a population with active features of one scale. -/
noncomputable def ptG (ν m σ : ℝ) (emb : (Fin q → ℝ) → Fin N → ℝ) (z : ℝ × ℝ × (Fin q → ℝ)) : Feat N × ℝ :=
  dat ν z.1 (m - σ * z.2.1) (emb z.2.2)

/-- **Training to zero error.** On the good event the gradient flow has a unique limit on every training set, the training
error there is `0`, and all predictions and the target are given by the solution of the interpolation equations. -/
theorem fit_general (hK : 2 ≤ K) (hb : 1 ≤ b) {ω : ℝ} (hω : 0 < ω) {ν A d : ℝ} (hA : 0 ≤ A) (hd : 0 < d)
    (hν : ν ^ 2 / 2 = A * d) {ι : Fin q → Fin N} {emb : (Fin q → ℝ) → Fin N → ℝ} (H : Emb ι d emb) (m σ : ℝ)
    {y g : Pt K b → ℝ} {ζ : Fin q → Pt K b → ℝ} (hy : Signs y) (hζ : AllPat ζ) :
    let x : Pt K b → Feat N × ℝ := fun i => ptG ν m σ emb (y i, g i, fun u => ζ u i)
    let r : Pt K b → ℝ := fun j => m - σ * g j
    AllFit ω x ∧ predTab ω x = tabOf y (resI A (ω ^ 2 / 2 * d) ζ r) ∧
      Rbar (flowRule N ω) ((ptLaw q).map (ptG ν m σ emb)) x = rskI A (ω ^ 2 / 2 * d) ζ r m (σ ^ 2) := by
  intro x r
  have hy2 : ∀ j, y j ^ 2 = 1 := fun j => by rcases hy j with e | e <;> rw [e] <;> norm_num
  have ha : 0 < ω ^ 2 / 2 * d := by positivity
  let X : Fin N → Pt K b → ℝ := fun u i => emb (fun v => ζ v i) u
  have hx : ∀ i, x i = dat ν (y i) (r i) fun u => X u i := fun i => rfl
  let S : Fin K → Pt K b → ℝ := fun k => sol A (ω ^ 2 / 2 * d) ζ r k
  have hS : ∀ k, IsSol A (ω ^ 2 / 2 * d) ζ r k (S k) := fun k => sol_isSol hA ha hζ r k
  -- the multipliers of the flow are `S / d`
  have hs : ∀ k, ∀ i : Out K b k, phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) (fun u (j : Out K b k) => X u j.1)
      (fun j => d⁻¹ * S k j.1) i = r i.1 := fun k i => by
    rw [← ((isSol_iff _ _ _ _ _ _).1 (hS k)).2 i]
    unfold phiJ
    rw [H.sinh_sum (ω ^ 2 / 2) (fun v (j : Out K b k) => ζ v j.1) (fun j => d⁻¹ * S k j.1) (fun v => ζ v i.1),
      hν, ← Finset.mul_sum]
    simp only [mul_inv_cancel_left₀ hd.ne']
    congr 1
    field_simp
  have core : ∀ k, _ := fun k => by
    have := nonempty_out hK hb k
    exact flow_core hω ν (pow_pos hd 2) (H.sep (sep_out hζ k)) (fun j : Out K b k => hy2 j.1) (hs k)
  have pr : ∀ k y₀ r₀ z, predict (fitInf ω (trainSet x k)) (dat ν y₀ r₀ (emb z)).1
      = y₀ * (1 - (r₀ - A * ∑ j, S k j - ω ^ 2 / 2 * d * ∑ v, Real.sinh (∑ j, S k j * ζ v j) * z v)) := fun k y₀ r₀ z => by
    have h0 := (hS k).1
    rw [trainSet_eq hx k, fitInf_eq (core k).1 (core k).2.1, predict_par,
      H.sinh_sum (ω ^ 2 / 2) (fun v (j : Out K b k) => ζ v j.1) (fun j => d⁻¹ * S k j.1) z, hν, ← Finset.mul_sum,
      sum_out h0]
    simp only [mul_inv_cancel_left₀ hd.ne']
    have e : ∀ v, ∑ j, S k j * ζ v j = ∑ j : Out K b k, S k j.1 * ζ v j.1 := fun v =>
      sum_out fun j hj => by rw [h0 j hj, zero_mul]
    simp only [e]
    field_simp
  refine ⟨fun k => ?_, ?_, ?_⟩
  · rw [trainSet_eq hx k]; exact ⟨_, core k⟩
  · funext k i
    have h1 : predTab ω x k i = y i * (1 - (r i - Phi A (ω ^ 2 / 2 * d) ζ (S k) i)) := by
      show predict (fitInf ω (trainSet x k)) (dat ν (y i) (r i) (emb fun v => ζ v i)).1 = _
      rw [pr]; unfold Phi; ring
    rw [h1]
    unfold tabOf
    split_ifs with h
    · subst h; rfl
    · rw [(hS k).2 i h, sub_self, sub_zero, mul_one]
  · unfold Rbar rskI
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have mp : Measurable (ptG ν m σ emb) := by
      have := H.measurable
      unfold ptG
      exact (measurable_dat ν).comp (measurable_fst.prodMk
        (((measurable_fst.comp measurable_snd).const_mul σ).const_sub m |>.prodMk
          (this.comp (measurable_snd.comp measurable_snd))))
    have ml : Measurable fun z : Feat N × ℝ => flowRule N ω (trainSet x k) z := by
      unfold flowRule
      exact (measurable_snd.sub ((measurable_predict _).comp measurable_fst)).pow_const 2
    unfold foldRisk
    rw [integral_map mp.aemeasurable ml.aestronglyMeasurable]
    have e : ∀ᵐ z ∂ptLaw q, flowRule N ω (trainSet x k) (ptG ν m σ emb z)
        = ((m - A * ∑ j, S k j) - σ * z.2.1
          - ∑ v, (ω ^ 2 / 2 * d * Real.sinh (∑ j, S k j * ζ v j)) * z.2.2 v) ^ 2 := by
      have h1 : ∀ᵐ z ∂ptLaw q, z.1 = 1 ∨ z.1 = -1 :=
        (Measure.quasiMeasurePreserving_fst (μ := signCoin)
          (ν := (gaussianReal 0 1).prod (Measure.pi fun _ : Fin q => signCoin))).ae signCoin_ae
      filter_upwards [h1] with z hz
      have hz' : z.1 ^ 2 = 1 := by rcases hz with e | e <;> rw [e] <;> norm_num
      show (z.1 - predict (fitInf ω (trainSet x k)) (dat ν z.1 (m - σ * z.2.1) (emb z.2.2)).1) ^ 2 = _
      rw [pr]
      have e2 : ∑ v, (ω ^ 2 / 2 * d * Real.sinh (∑ j, S k j * ζ v j)) * z.2.2 v
          = ω ^ 2 / 2 * d * ∑ v, Real.sinh (∑ j, S k j * ζ v j) * z.2.2 v := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      rw [e2]
      linear_combination (m - σ * z.2.1 - A * ∑ j, S k j
        - ω ^ 2 / 2 * d * ∑ v, Real.sinh (∑ j, S k j * ζ v j) * z.2.2 v) ^ 2 * hz'
    rw [integral_congr_ae e, integral_pt]
    unfold meanI varI
    simp only [mul_pow, ← Finset.mul_sum]
    ring

end General

/-! ## The hard family -/

lemma emb_hard (p q : ℕ) : Emb (Fin.castAdd q : Fin p → Fin (p + q)) 1 fun z => Fin.append z fun _ => 0 where
  inj := Fin.castAdd_injective p q
  on z v := by rw [Fin.append_left, one_mul]
  off z u hu := by
    refine Fin.addCases (motive := fun u => u ∉ Set.range (Fin.castAdd q) → Fin.append z (fun _ => (0 : ℝ)) u = 0)
      (fun v hv => absurd ⟨v, rfl⟩ hv) (fun v _ => ?_) u hu
    rw [Fin.append_right]

end Fit

/-- **Training on the hard family.** -/
theorem flowH : FlowH := fun K b p q ω ν σ hK hb hω y g ζ hy hζ => by
  have h := Fit.fit_general hK hb hω (ν := ν) (A := ν ^ 2 / 2) (by positivity) one_pos (by ring) (Fit.emb_hard p q) 1 σ
    (g := g) hy hζ.2
  rw [mul_one] at h
  exact h

end OpenInterp
