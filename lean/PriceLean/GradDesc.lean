import PriceLean.LinSquare
/-! # Linear models trained by gradient descent -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

section GD
variable {ι : Type*} [Fintype ι]

/-- The `i`-th partial derivative of the objective `mean_S ½(y-⟨x,w⟩)² + (lam/2)|w|²`. -/
noncomputable def gdGrad (lam : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (w : ι → ℝ) (i : ι) : ℝ :=
  (S.map fun z => (∑ j, z.2 j * w j - z.1) * z.2 i).sum / Multiset.card S + lam * w i

/-- `t` steps of step size `h`, started at `0`. -/
noncomputable def gdFit (h lam : ℝ) (S : Multiset (ℝ × (ι → ℝ))) : ℕ → ι → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun i => gdFit h lam S t i - h * gdGrad lam S (gdFit h lam S t) i

/-- The learning rule: `t` steps of gradient descent on `S`, followed by the squared loss at the
test point. -/
noncomputable def gdRule (ι : Type*) [Fintype ι] (h lam : ℝ) (t : ℕ) : Rule (ℝ × (ι → ℝ)) :=
  fun S z => sqLoss (gdFit h lam S t) z

theorem hasDerivAt_sqObj [DecidableEq ι] (lam : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (w : ι → ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ => sqObj lam S (w + s • Pi.single i 1)) (gdGrad lam S w i) 0 := by
  have e1 : ∀ (s : ℝ) (z : ℝ × (ι → ℝ)), sqLoss (w + s • Pi.single i 1) z
      = sqLoss w z + s * ((∑ j, z.2 j * w j - z.1) * z.2 i) + s ^ 2 * (z.2 i ^ 2 / 2) := fun s z => by
    have : ∑ j, z.2 j * (w + s • (Pi.single i 1 : ι → ℝ)) j = ∑ j, z.2 j * w j + s * z.2 i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    unfold sqLoss
    rw [this]; ring
  have e2 : ∀ s : ℝ, ∑ j, (w + s • (Pi.single i 1 : ι → ℝ)) j ^ 2 = ∑ j, w j ^ 2 + (2 * s * w i + s ^ 2) := fun s => by
    have : ∀ j, (w + s • (Pi.single i 1 : ι → ℝ)) j ^ 2 = w j ^ 2 + if j = i then 2 * s * w j + s ^ 2 else 0 := fun j => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e3 : (fun s : ℝ => sqObj lam S (w + s • Pi.single i 1)) = fun s => sqObj lam S w + (s * gdGrad lam S w i
      + s ^ 2 * ((S.map fun z => z.2 i ^ 2 / 2).sum / Multiset.card S + lam / 2)) := by
    funext s
    unfold sqObj gdGrad
    rw [e2]
    have : (S.map (sqLoss (w + s • Pi.single i 1))).sum = (S.map (sqLoss w)).sum
        + s * (S.map fun z => (∑ j, z.2 j * w j - z.1) * z.2 i).sum + s ^ 2 * (S.map fun z => z.2 i ^ 2 / 2).sum := by
      rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_add, ← Multiset.sum_map_add]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => e1 s z)
    rw [this]; ring
  rw [e3]
  have d := (((hasDerivAt_id' (0 : ℝ)).mul_const (gdGrad lam S w i)).add (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const
    ((S.map fun z => z.2 i ^ 2 / 2).sum / Multiset.card S + lam / 2))).const_add (sqObj lam S w)
  simpa using d

/-- For small features the weights after `t` steps are `gdGain · mean_S(y·x)`; for `lam = 0` the
factor is `h·t`. -/
noncomputable def gdGain (h lam : ℝ) (t : ℕ) : ℝ := h * ∑ s ∈ Finset.range t, (1 - h * lam) ^ s

lemma gdGain_succ (h lam : ℝ) (t : ℕ) : gdGain h lam (t + 1) = (1 - h * lam) * gdGain h lam t + h := by
  unfold gdGain
  rw [geom_sum_succ]; ring

lemma gdGain_pos {h lam : ℝ} (hh : 0 < h) (h2 : h * lam < 2) {t : ℕ} (ht : 1 ≤ t) : 0 < gdGain h lam t :=
  mul_pos hh (geom_sum_pos' (by linarith) (by omega))

/-- The normalised iterates. -/
noncomputable def gdV (h lam l ε : ℝ) (S : Multiset (ℝ × (ι → ℝ))) : ℕ → ι → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun i => gdV h lam l ε S t i
      - h * (l * (ε ^ 2 * ∑ j, gramS S i j * gdV h lam l ε S t j - mS ε S i) + lam * gdV h lam l ε S t i)

lemma sum_gram (S : Multiset (ℝ × (ι → ℝ))) (v : ι → ℝ) (i : ι) :
    (S.map fun z => ∑ j, z.2 i * z.2 j * v j).sum = ∑ j, (S.map fun z => z.2 i * z.2 j).sum * v j := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, add_mul, Finset.sum_add_distrib]

lemma gdGrad_sc {l ε : ℝ} (hl : 0 < l) (hε : ε ≠ 0) (lam : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (v : ι → ℝ) (i : ι) :
    gdGrad lam (S.map (sc l ε)) ((√l)⁻¹ • v) i
      = (√l)⁻¹ * (l * (ε ^ 2 * ∑ j, gramS S i j * v j - mS ε S i) + lam * v i) := by
  have hs : √l ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have ss : √l * √l = l := Real.mul_self_sqrt hl.le
  have e1 : ∀ z : ℝ × (ι → ℝ), (∑ j, (sc l ε z).2 j * ((√l)⁻¹ • v) j - (sc l ε z).1) * (sc l ε z).2 i
      = √l * (ε ^ 2 * ∑ j, z.2 i * z.2 j * v j) - √l * ((1 + ε ^ 2 * z.1) * z.2 i) := fun z => by
    have k1 : ∑ j, (sc l ε z).2 j * ((√l)⁻¹ • v) j = ε * ∑ j, z.2 j * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [sc, Pi.smul_apply, smul_eq_mul]
      field_simp
    have k2 : ∑ j, z.2 i * z.2 j * v j = z.2 i * ∑ j, z.2 j * v j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [k1, k2]
    simp only [sc]
    field_simp
  have e2 : ((S.map (sc l ε)).map fun z => (∑ j, z.2 j * ((√l)⁻¹ • v) j - z.1) * z.2 i).sum
      = √l * (ε ^ 2 * ∑ j, (S.map fun z => z.2 i * z.2 j).sum * v j) - √l * (S.map fun z => (1 + ε ^ 2 * z.1) * z.2 i).sum := by
    rw [Multiset.map_map, ← sum_gram, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left,
      ← Multiset.sum_map_sub]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => e1 z)
  have e3 : ∑ j, gramS S i j * v j = (∑ j, (S.map fun z => z.2 i * z.2 j).sum * v j) / Multiset.card S := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [gramS, Matrix.of_apply]; ring
  unfold gdGrad
  rw [e2, e3, Multiset.card_map]
  simp only [mS, Pi.smul_apply, smul_eq_mul]
  have hs2 : (√l)⁻¹ * l = √l := by rw [inv_mul_eq_iff_eq_mul₀ hs, ss]
  linear_combination (-(ε ^ 2 * ((∑ j, (S.map fun z => z.2 i * z.2 j).sum * v j) / Multiset.card S)
    - (S.map fun z => (1 + ε ^ 2 * z.1) * z.2 i).sum / Multiset.card S)) * hs2

theorem gdFit_scaled {l ε : ℝ} (hl : 0 < l) (hε : ε ≠ 0) (h lam : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (t : ℕ) :
    gdFit h lam (S.map (sc l ε)) t = (√l)⁻¹ • gdV h lam l ε S t := by
  induction t with
  | zero => funext i; simp [gdFit, gdV]
  | succ t ih =>
    funext i
    simp only [gdFit, gdV, Pi.smul_apply, smul_eq_mul]
    rw [ih, gdGrad_sc hl hε]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

lemma gdV_zero (h lam l : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (t : ℕ) (i : ι) :
    gdV h lam l 0 S t i = l * gdGain h lam t * ((S.map fun z => z.2 i).sum / Multiset.card S) := by
  have e : mS 0 S i = (S.map fun z => z.2 i).sum / Multiset.card S := by simp [mS]
  induction t with
  | zero => simp [gdV, gdGain]
  | succ t ih =>
    simp only [gdV]
    rw [ih, e, gdGain_succ]
    ring

end GD

section Reg
variable {K b : ℕ} (h lam l : ℝ)

lemma tame_gdV (m : ℕ) (π : RPar) (k : Fin K) (t : ℕ) (i : Option (Fin m)) :
    Tame fun ε (ω : Pt K b → Option (Option (Fin m)) → ℝ) =>
      gdV h lam l ε (trainSet (fun q => rpoint π m (ω q)) k) t i := by
  have tG : ∀ i j, Tame fun (_ : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) =>
      gramS (trainSet (fun q => rpoint π m (ω q)) k) i j := fun i j =>
    Tame.congr ((Tame.sum (outFold K b k) fun a => (tame_x π m a i).mul (tame_x π m a j)).div_const (((K - 1) * b : ℕ) : ℝ))
      fun ε ω => by simp only [gramS, Matrix.of_apply, sq_sum_trainSet, card_trainSet']
  have tM : ∀ i, Tame fun ε (ω : Pt K b → Option (Option (Fin m)) → ℝ) =>
      mS ε (trainSet (fun q => rpoint π m (ω q)) k) i := fun i =>
    Tame.congr ((Tame.sum (outFold K b k) fun a =>
      ((Tame.const 1).add (Tame.eps.sq.mul (tame_y π m a))).mul (tame_x π m a i)).div_const (((K - 1) * b : ℕ) : ℝ))
      fun ε ω => by simp only [mS, sq_sum_trainSet, card_trainSet']
  induction t generalizing i with
  | zero => exact Tame.const 0
  | succ t ih =>
    exact (ih i).sub ((((((Tame.eps.sq.mul (Tame.sum Finset.univ fun j => (tG i j).mul (ih j))).sub (tM i)).const_mul l)).add
      ((ih i).const_mul lam)).const_mul h)

lemma measurable_gdFit {ι : Type*} [Fintype ι] (k : Fin K) (t : ℕ) (i : ι) :
    Measurable fun x : Pt K b → ℝ × (ι → ℝ) => gdFit h lam (trainSet x k) t i := by
  induction t generalizing i with
  | zero => exact measurable_const
  | succ t ih =>
    have my : ∀ a : Pt K b, Measurable fun x : Pt K b → ℝ × (ι → ℝ) => (x a).1 := fun a => by fun_prop
    have mx : ∀ (a : Pt K b) (j : ι), Measurable fun x : Pt K b → ℝ × (ι → ℝ) => (x a).2 j := fun a j => by fun_prop
    have h1 : Measurable fun x : Pt K b → ℝ × (ι → ℝ) => gdGrad lam (trainSet x k) (gdFit h lam (trainSet x k) t) i := by
      simp only [gdGrad, sq_sum_trainSet, card_trainSet']
      refine Measurable.add (Measurable.div_const (Finset.measurable_fun_sum _ fun a _ => ?_) _) ((ih i).const_mul lam)
      exact ((Finset.measurable_fun_sum _ fun j _ => (mx a j).mul (ih j)).sub (my a)).mul (mx a i)
    exact (ih i).sub (h1.const_mul h)

lemma measurable_gd_table {ι : Type*} [Fintype ι] (t : ℕ) :
    Measurable (lossTable (K := K) (b := b) (gdRule ι h lam t)) := by
  refine Measurable.of_eval fun p => ?_
  unfold lossTable gdRule sqLoss
  have my : Measurable fun x : Pt K b → ℝ × (ι → ℝ) => (x p).1 := by fun_prop
  have mx : ∀ j : ι, Measurable fun x : Pt K b → ℝ × (ι → ℝ) => (x p).2 j := fun j => by fun_prop
  exact ((my.sub (Finset.measurable_fun_sum _ fun i _ => (mx i).mul (measurable_gdFit h lam p.1 t i))).pow_const 2).div_const 2

end Reg

theorem gd_limit {K b : ℕ} {h lam : ℝ} {t : ℕ} (hg : 0 < gdGain h lam t) :
    LinLimit K b (gdGain h lam t)⁻¹ (fun m => gdRule (Option (Fin m)) h lam t)
      (fun _ ε S => gdV h lam (gdGain h lam t)⁻¹ ε S t) where
  meas m := measurable_gd_table h lam t
  measz m S := by unfold gdRule sqLoss; fun_prop
  tame m π k i := tame_gdV h lam _ m π k t i
  zero m S i := by rw [gdV_zero, inv_mul_cancel₀ hg.ne', one_mul]
  scaled m ε hε S z := by
    unfold gdRule
    rw [gdFit_scaled (inv_pos.2 hg) hε]
    exact sqLoss_sc (inv_pos.2 hg) hε _ _

theorem gd_pair {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {h lam : ℝ} (hh : 0 < h) (h2 : h * lam < 2) {t : ℕ} (ht : 1 ≤ t) {η : ℝ}
    (hη : 0 < η) : ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), IsGaussian P₀ ∧ IsGaussian P₁ ∧
      LearnerPair K b (gdRule (Option (Fin m)) h lam t) η P₀ P₁ :=
  linear_pair hK hb (gd_limit (gdGain_pos hh h2 ht)) hη

end PriceOfTable
