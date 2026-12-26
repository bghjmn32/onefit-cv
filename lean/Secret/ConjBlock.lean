import Secret.Iface
import Secret.Basic
import PolyPrice.Mo
import NetPrice.Law
/-! # Raw data as an image of standard normals, and the conjugacy block

`sample_gs`: a centred raw-data sample is the coordinate reading of one standard normal vector.
`conjBlock`: seen from the raw data, the unknown mean is its posterior mean plus independent noise. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg dot_single dot_add_left dot_smul_left)
open scoped ENNReal NNReal

namespace Secret

variable {K b d : ℕ}

/-- Index set of the coordinates of a raw-data sample. -/
abbrev Sx (K b d : ℕ) := (Pt K b × Fin d) ⊕ (Pt K b × Fin d)

/-- A raw-data sample read off from its coordinates. -/
def smp (y : Sx K b d → ℝ) : Pt K b → Raw d := fun p => (fun j => y (Sum.inl (p, j)), fun j => y (Sum.inr (p, j)))

theorem measurable_smp : Measurable (smp (K := K) (b := b) (d := d)) := by unfold smp; fun_prop

/-- **A centred sample is an image of one standard normal vector.** -/
theorem sample_gs : sampleLaw K b (pop (0 : Fin d → ℝ)) = (gs (Sx K b d)).map smp := by
  have h1 := (PolyPrice.mp_curry (ι := Pt K b) (κ := Fin d) (gaussianReal 0 1)).prod (PolyPrice.mp_curry (ι := Pt K b) (κ := Fin d) (gaussianReal 0 1))
  have h2 := (measurePreserving_arrowProdEquivProdArrow (Fin d → ℝ) (Fin d → ℝ) (Pt K b) (fun _ => gs (Fin d)) (fun _ => gs (Fin d))).symm
  have h3 := (h2.comp h1).map_eq
  have e : sampleLaw K b (pop (0 : Fin d → ℝ)) = Measure.pi fun _ : Pt K b => (gs (Fin d)).prod (gs (Fin d)) := rfl
  have ms : Measurable fun y : Sx K b d → ℝ => ((fun s => y (Sum.inl s)), fun i => y (Sum.inr i)) := by fun_prop
  rw [e]
  refine h3.symm.trans ?_
  have h4 : (Measure.pi fun _ : Pt K b × Fin d => gaussianReal 0 1).prod (Measure.pi fun _ : Pt K b × Fin d => gaussianReal 0 1)
      = (gs (Sx K b d)).map fun y => ((fun s => y (Sum.inl s)), fun i => y (Sum.inr i)) := (NetPrice.gs_sum).symm
  rw [h4, Measure.map_map (h2.comp h1).measurable ms]
  rfl

/-- The unit coefficient vector. -/
def ec {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℝ := fun j => if j = i then 1 else 0

theorem dot_ec {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (v : ι → ℝ) : dot (ec i) v = v i := dot_single i v

/-- Index set of the coordinates of (raw data, unknown mean). -/
abbrev Tx (K b d : ℕ) := Sx K b d ⊕ Fin d

/-- Reading (raw data, unknown mean). -/
def rdT (y : Tx K b d → ℝ) : (Pt K b → Raw d) × (Fin d → ℝ) := (smp fun s => y (Sum.inl s), fun j => y (Sum.inr j))

theorem measurable_rdT : Measurable (rdT (K := K) (b := b) (d := d)) := by unfold rdT smp; fun_prop

/-- Coefficients of the raw data in terms of the mean and the noise. -/
noncomputable def xc : Sx K b d → Fin d ⊕ Sx K b d → ℝ :=
  Sum.elim (fun q i => sc d * ec (Sum.inl q.2) i + ec (Sum.inr (Sum.inl q)) i) fun q => ec (Sum.inr (Sum.inr q))

/-- Joint coefficients, prior view. -/
noncomputable def cPri : Tx K b d → Fin d ⊕ Sx K b d → ℝ := Sum.elim xc fun j => ec (Sum.inl j)

/-- Joint coefficients, posterior view. -/
noncomputable def cPos : Tx K b d → (Fin d ⊕ Sx K b d) ⊕ Fin d → ℝ :=
  Sum.elim (fun s => Sum.elim (xc s) fun _ => 0) fun j =>
    Sum.elim (fun i => ∑ p : Pt K b, √(d : ℝ) * th K b d * xc (Sum.inl (p, j)) i) fun j' => if j' = j then √(d : ℝ) * √(th K b d) else 0

theorem dot_elim0 {ι ι' : Type*} [Fintype ι] [Fintype ι'] (u v : ι → ℝ) (w : ι' → ℝ) : dot (Sum.elim u fun _ => 0) (Sum.elim v w) = dot u v := by
  simp [dot, Fintype.sum_sum_type]

theorem dot_xc_inl (p : Pt K b) (j : Fin d) (v : Fin d ⊕ Sx K b d → ℝ) :
    dot (xc (Sum.inl (p, j))) v = sc d * v (Sum.inl j) + v (Sum.inr (Sum.inl (p, j))) := by
  show dot (fun i => sc d * ec (Sum.inl j) i + ec (Sum.inr (Sum.inl (p, j))) i) v = _
  rw [dot_add_left, dot_smul_left, dot_ec, dot_ec]

theorem dot_xc_inr (q : Pt K b × Fin d) (v : Fin d ⊕ Sx K b d → ℝ) : dot (xc (Sum.inr q)) v = v (Sum.inr (Sum.inr q)) := dot_ec _ _

theorem gram_conj (hd : 1 ≤ d) (s t : Tx K b d) : dot (cPri s) (cPri t) = dot (cPos s) (cPos t) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt hd0.le
  have h1' : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.2 hd0).ne'
  have hth : 0 < th K b d := by unfold th; positivity
  have h2 : th K b d * ((K : ℝ) * b + d) = 1 := by unfold th; exact inv_mul_cancel₀ (by positivity)
  have hsc : sc d = 1 / √(d : ℝ) := by unfold sc; rw [one_div]
  -- values of the posterior coefficients of the mean
  have v1 : ∀ j j' : Fin d, ∑ p : Pt K b, √(d : ℝ) * th K b d * xc (K := K) (b := b) (Sum.inl (p, j)) (Sum.inl j') = if j' = j then √(d : ℝ) * th K b d * (K * b) * sc d else 0 := fun j j' => by
    have : ∀ p : Pt K b, xc (K := K) (b := b) (Sum.inl (p, j)) (Sum.inl j') = if j' = j then sc d else 0 := fun p => by simp [xc, ec]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    split_ifs <;> ring
  have v2 : ∀ (p : Pt K b) (j j' : Fin d), ∑ p' : Pt K b, √(d : ℝ) * th K b d * xc (K := K) (b := b) (Sum.inl (p', j)) (Sum.inr (Sum.inl (p, j'))) = if j' = j then √(d : ℝ) * th K b d else 0 := fun p j j' => by
    have : ∀ p' : Pt K b, xc (K := K) (b := b) (Sum.inl (p', j)) (Sum.inr (Sum.inl (p, j'))) = if p' = p then (if j' = j then 1 else 0) else 0 := fun p' => by
      simp only [xc, ec, Sum.elim_inl, reduceCtorEq, ite_false, mul_zero, zero_add, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
      by_cases h : p = p' <;> by_cases h' : j' = j <;> simp [h, h', eq_comm]
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have v3 : ∀ (q : Pt K b × Fin d) (j : Fin d), ∑ p' : Pt K b, √(d : ℝ) * th K b d * xc (K := K) (b := b) (Sum.inl (p', j)) (Sum.inr (Sum.inr q)) = 0 := fun q j => by simp [xc, ec]
  have key : ∀ (p : Pt K b) (j j' : Fin d), sc d * (if j = j' then √(d : ℝ) * th K b d * (K * b) * sc d else 0) + (if j = j' then √(d : ℝ) * th K b d else 0) = sc d * if j = j' then 1 else 0 := fun p j j' => by
    split_ifs
    · rw [hsc]; field_simp
      rw [Real.sq_sqrt hd0.le]; linarith
    · ring
  have cross : ∀ (s : Sx K b d) (j : Fin d), dot (cPri (Sum.inl s)) (cPri (Sum.inr j)) = dot (cPos (Sum.inl s)) (cPos (Sum.inr j)) := fun s j => by
    simp only [cPri, cPos, Sum.elim_inl, Sum.elim_inr, dot_elim0]
    rcases s with ⟨p, j'⟩ | q
    · rw [dot_xc_inl, dot_xc_inl, v1, v2, key p j' j]
      simp [ec]
    · rw [dot_xc_inr, dot_xc_inr, v3]; simp [ec]
  rcases s with s | j <;> rcases t with t | j'
  · simp only [cPri, cPos, Sum.elim_inl, dot_elim0]
  · exact cross s j'
  · rw [dot_comm, cross t j, dot_comm]
  · have e1 : dot (cPri (K := K) (b := b) (Sum.inr j)) (cPri (Sum.inr j')) = if j = j' then 1 else 0 := by
      simp only [cPri, Sum.elim_inr, dot_ec]; simp [ec]
    have e2 : dot (cPos (K := K) (b := b) (Sum.inr j)) (cPos (Sum.inr j')) = ∑ p : Pt K b, √(d : ℝ) * th K b d * dot (xc (K := K) (b := b) (Sum.inl (p, j)))
          (fun i => ∑ p : Pt K b, √(d : ℝ) * th K b d * xc (Sum.inl (p, j')) i)
        + ∑ i : Fin d, (if i = j then √(d : ℝ) * √(th K b d) else 0) * (if i = j' then √(d : ℝ) * √(th K b d) else 0) := by
      have : dot (cPos (K := K) (b := b) (Sum.inr j)) (cPos (Sum.inr j')) = dot (fun i => ∑ p : Pt K b, √(d : ℝ) * th K b d * xc (K := K) (b := b) (Sum.inl (p, j)) i)
          (fun i => ∑ p : Pt K b, √(d : ℝ) * th K b d * xc (Sum.inl (p, j')) i)
          + ∑ i : Fin d, (if i = j then √(d : ℝ) * √(th K b d) else 0) * (if i = j' then √(d : ℝ) * √(th K b d) else 0) := by
        simp only [cPos, Sum.elim_inr, dot, Fintype.sum_sum_type (α₁ := Fin d ⊕ Sx K b d) (α₂ := Fin d), Sum.elim_inl]
      rw [this, NetPrice.dot_sum_left univ (fun (p : Pt K b) i => √(d : ℝ) * th K b d * xc (K := K) (b := b) (Sum.inl (p, j)) i)]
      congr 1
      exact Finset.sum_congr rfl fun p _ => dot_smul_left _ _ _
    rw [e1, e2]
    simp only [dot_xc_inl, v1, v2, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have e3 : ∑ i : Fin d, (if i = j then √(d : ℝ) * √(th K b d) else 0) * (if i = j' then √(d : ℝ) * √(th K b d) else 0) = if j = j' then d * th K b d else 0 := by
      rw [Finset.sum_eq_single j]
      · simp only [ite_true]
        split_ifs
        · rw [mul_mul_mul_comm, h1, Real.mul_self_sqrt hth.le]
        · ring
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [e3, hsc]
    split_ifs
    · field_simp
      rw [Real.sq_sqrt hd0.le]
      linear_combination -((K : ℝ) * b * th K b d + 1) * h2
    · ring

/-- **The conjugacy block.** -/
theorem conjBlock : ConjBlock := by
  intro K b d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have ms1 : Measurable fun y : Fin d ⊕ Sx K b d → ℝ => ((fun s => y (Sum.inl s)), fun i => y (Sum.inr i)) := by fun_prop
  have ms2 : Measurable fun y : (Fin d ⊕ Sx K b d) ⊕ Fin d → ℝ => ((fun s => y (Sum.inl s)), fun i => y (Sum.inr i)) := by fun_prop
  have mc : ∀ {ι : Type} [Fintype ι] (w : Tx K b d → ι → ℝ), Measurable fun (y : ι → ℝ) (t : Tx K b d) => dot (w t) y := fun w =>
    Measurable.of_eval fun t => NetPrice.measurable_dot _
  have msh : Measurable fun q : (Fin d → ℝ) × (Pt K b → Raw d) => shift q.1 q.2 := Measurable.shift measurable_fst measurable_snd
  have h0 : (gs (Fin d)).prod (sampleLaw K b (pop 0)) = (gs (Fin d ⊕ Sx K b d)).map fun y => ((fun j => y (Sum.inl j)), smp fun s => y (Sum.inr s)) := by
    have a1 := Measure.map_prod_map (gs (Fin d)) (gs (Sx K b d)) measurable_id (measurable_smp (K := K) (b := b) (d := d))
    rw [Measure.map_id, ← sample_gs] at a1
    rw [a1, ← NetPrice.gs_sum, Measure.map_map (measurable_id.prodMap measurable_smp) ms1]
    rfl
  have m0 : Measurable fun y : Fin d ⊕ Sx K b d → ℝ => ((fun j => y (Sum.inl j)), smp fun s => y (Sum.inr s)) :=
    (measurable_id.prodMap measurable_smp).comp ms1
  have hx : ∀ (y : Fin d ⊕ Sx K b d → ℝ), shift (fun j => y (Sum.inl j)) (smp fun s => y (Sum.inr s)) = smp fun s => dot (xc s) y := fun y => by
    funext p
    refine Prod.ext ?_ ?_
    · funext j
      show sc d * y (Sum.inl j) + y (Sum.inr (Sum.inl (p, j))) = dot (xc (Sum.inl (p, j))) y
      rw [dot_xc_inl]
    · funext j
      show y (Sum.inr (Sum.inr (p, j))) = dot (xc (Sum.inr (p, j))) y
      rw [dot_xc_inr]
  have hD : dataLaw K b d = (gs (Fin d ⊕ Sx K b d)).map fun y => smp fun s => dot (xc s) y := by
    unfold dataLaw
    rw [h0, Measure.map_map msh m0]
    congr 1
    funext y; exact hx y
  have mD : Measurable fun y : Fin d ⊕ Sx K b d → ℝ => smp fun s => dot (xc s) y :=
    measurable_smp.comp (Measurable.of_eval fun s => NetPrice.measurable_dot _)
  have mpo : Measurable fun q : (Pt K b → Raw d) × (Fin d → ℝ) => (q.1, postv q.1 q.2) := by
    unfold postv total; fun_prop
  have L : ((gs (Fin d)).prod (sampleLaw K b (pop 0))).map (fun q => (shift q.1 q.2, q.1)) = ((gs (Fin d ⊕ Sx K b d)).map fun y t => dot (cPri t) y).map rdT := by
    rw [h0, Measure.map_map (msh.prodMk measurable_fst) m0, Measure.map_map measurable_rdT (mc _)]
    congr 1
    funext y
    refine Prod.ext (hx y) ?_
    funext j
    exact (dot_ec (Sum.inl j) y).symm
  have R : ((dataLaw K b d).prod (gs (Fin d))).map (fun q => (q.1, postv q.1 q.2)) = ((gs ((Fin d ⊕ Sx K b d) ⊕ Fin d)).map fun y t => dot (cPos t) y).map rdT := by
    have a1 := Measure.map_prod_map (gs (Fin d ⊕ Sx K b d)) (gs (Fin d)) mD measurable_id
    rw [Measure.map_id, ← hD] at a1
    rw [a1, ← NetPrice.gs_sum, Measure.map_map (mD.prodMap measurable_id) ms2, Measure.map_map mpo ((mD.prodMap measurable_id).comp ms2),
      Measure.map_map measurable_rdT (mc _)]
    congr 1
    funext y
    have b1 : ∀ s : Sx K b d, dot (cPos (Sum.inl s)) y = dot (xc s) fun i => y (Sum.inl i) := fun s => by
      simp [cPos, dot, Fintype.sum_sum_type (α₁ := Fin d ⊕ Sx K b d) (α₂ := Fin d)]
    refine Prod.ext ?_ ?_
    · show smp (fun s => dot (xc s) fun i => y (Sum.inl i)) = smp fun s => dot (cPos (Sum.inl s)) y
      simp only [b1]
    · funext j
      show √(d : ℝ) * (th K b d * total (smp fun s => dot (xc s) fun i => y (Sum.inl i)) j + √(th K b d) * y (Sum.inr j)) = dot (cPos (Sum.inr j)) y
      have b2 : dot (cPos (K := K) (b := b) (Sum.inr j)) y = dot (fun i => ∑ p : Pt K b, √(d : ℝ) * th K b d * xc (K := K) (b := b) (Sum.inl (p, j)) i) (fun i => y (Sum.inl i))
          + ∑ i : Fin d, (if i = j then √(d : ℝ) * √(th K b d) else 0) * y (Sum.inr i) := by
        simp only [cPos, Sum.elim_inr, dot, Fintype.sum_sum_type (α₁ := Fin d ⊕ Sx K b d) (α₂ := Fin d), Sum.elim_inl]
      rw [b2, NetPrice.dot_sum_left univ (fun (p : Pt K b) i => √(d : ℝ) * th K b d * xc (K := K) (b := b) (Sum.inl (p, j)) i)]
      simp only [dot_smul_left, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      unfold total smp
      simp only [Finset.mul_sum, mul_add]
      congr 1
      · exact Finset.sum_congr rfl fun p _ => by ring
      · ring
  rw [L, R, NetPrice.map_dot_eq cPri cPos (gram_conj hd)]

end Secret
