import PriceLean.LimitPair
/-! # Linear models with the squared loss -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

section Loss
variable {ι : Type*} [Fintype ι]

/-- The residual `o - ⟨x,v⟩`. -/
noncomputable def resV (v : ι → ℝ) (z : ℝ × (ι → ℝ)) : ℝ := z.1 - ∑ i, z.2 i * v i

/-- The transformed loss minus the common constant, `r + ½ε²r²`. -/
noncomputable def losV (ε : ℝ) (v : ι → ℝ) (z : ℝ × (ι → ℝ)) : ℝ := resV v z + ε ^ 2 * resV v z ^ 2 / 2

theorem sqLoss_sc {l ε : ℝ} (hl : 0 < l) (hε : ε ≠ 0) (v : ι → ℝ) (z : ℝ × (ι → ℝ)) :
    sqLoss ((√l)⁻¹ • v) (sc l ε z) = 1 / (2 * ε ^ 2) + losV ε v z := by
  have hs : √l ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have e : ∑ i, (sc l ε z).2 i * ((√l)⁻¹ • v) i = ε * ∑ i, z.2 i * v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sc, Pi.smul_apply, smul_eq_mul]
    field_simp
  unfold sqLoss
  rw [e]
  unfold losV resV
  simp only [sc]
  field_simp
  ring

end Loss

variable {K b m : ℕ}

section Lin
variable (π : RPar) (V : ℝ → Multiset (ℝ × (Option (Fin m) → ℝ)) → Option (Fin m) → ℝ)

/-- The loss table minus the common constant. -/
noncomputable def linT (ε : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (p : Pt K b) : ℝ :=
  losV ε (V ε (trainSet (fun q => rpoint π m (ω q)) p.1)) (rpoint π m (ω p))

/-- The fold risk minus the common constant. -/
noncomputable def linR (ε : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (k : Fin K) : ℝ :=
  ∫ z, losV ε (V ε (trainSet (fun q => rpoint π m (ω q)) k)) z ∂rpop π m

lemma linR_eq (ε : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (k : Fin K) : linR π V ε ω k
    = (∫ z, z.1 ∂rpop π m - ∑ i, V ε (trainSet (fun q => rpoint π m (ω q)) k) i * ∫ z, z.2 i ∂rpop π m)
      + ε ^ 2 * (∫ z, z.1 * z.1 ∂rpop π m
        - 2 * ∑ i, V ε (trainSet (fun q => rpoint π m (ω q)) k) i * ∫ z, z.1 * z.2 i ∂rpop π m
        + ∑ i, ∑ j, V ε (trainSet (fun q => rpoint π m (ω q)) k) i * V ε (trainSet (fun q => rpoint π m (ω q)) k) j
          * ∫ z, z.2 i * z.2 j ∂rpop π m) / 2 := by
  have h := rpop_ridgeSq π m
  have m1 := sq_memLp h (V ε (trainSet (fun q => rpoint π m (ω q)) k))
  have i1 := m1.integrable one_le_two
  have i2 : Integrable (fun z : ℝ × (Option (Fin m) → ℝ) =>
      ε ^ 2 * (z.1 - ∑ i, z.2 i * V ε (trainSet (fun q => rpoint π m (ω q)) k) i) ^ 2 / 2) (rpop π m) :=
    (m1.integrable_sq.const_mul _).div_const 2
  unfold linR losV resV
  rw [integral_add i1 i2, integral_div, integral_const_mul, sq_int1 h, sq_int2 h]

variable {π V}

theorem linear_near (hV : ∀ (k : Fin K) i, Tame fun ε (ω : Pt K b → Option (Option (Fin m)) → ℝ) =>
      V ε (trainSet (fun q => rpoint π m (ω q)) k) i)
    (hV0 : ∀ S i, V 0 S i = (S.map fun z => z.2 i).sum / Multiset.card S) : NearAff (K := K) (b := b) π (linT π V) (linR π V) where
  tab p := by
    have h : Tame fun ε (ω : Pt K b → Option (Option (Fin m)) → ℝ) =>
        resV (V ε (trainSet (fun q => rpoint π m (ω q)) p.1)) (rpoint π m (ω p)) :=
      (tame_y π m p).sub (Tame.sum Finset.univ fun i => (tame_x π m p i).mul (hV p.1 i))
    exact h.add ((Tame.eps.sq.mul h.sq).div_const 2)
  risk k := by
    refine Tame.congr (((Tame.const (∫ z, z.1 ∂rpop π m)).sub (Tame.sum Finset.univ fun i =>
        (hV k i).mul (Tame.const (∫ z, z.2 i ∂rpop π m)))).add ((Tame.eps.sq.mul (((Tame.const (∫ z, z.1 * z.1 ∂rpop π m)).sub
          ((Tame.sum Finset.univ fun i => (hV k i).mul (Tame.const (∫ z, z.1 * z.2 i ∂rpop π m))).const_mul 2)).add
          (Tame.sum Finset.univ fun i => Tame.sum Finset.univ fun j =>
            ((hV k i).mul (hV k j)).mul (Tame.const (∫ z, z.2 i * z.2 j ∂rpop π m))))).div_const 2)) fun ε ω => ?_
    exact linR_eq π V ε ω k
  tab0 ω p := by
    unfold linT losV resV lossTable ridge affLoss ridgeFit
    simp only [hV0, mul_neg, Finset.sum_neg_distrib]
    ring
  risk0 ω k := by
    unfold linR foldRisk
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [losV, resV, ridge, affLoss, ridgeFit, hV0, mul_neg, Finset.sum_neg_distrib]
    ring

theorem linear_repr {ℓ : Rule (ℝ × (Option (Fin m) → ℝ))} {l : ℝ} (mℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (mz : ∀ S, Measurable (ℓ S)) {ε : ℝ}
    (hℓ : ∀ S z, ℓ (S.map (sc l ε)) (sc l ε z) = 1 / (2 * ε ^ 2) + losV ε (V ε S) z) :
    Repr (K := K) (b := b) ℓ (spop l ε π m) (sqPt π m l ε) (1 / (2 * ε ^ 2)) (linT π V ε) (linR π V ε) where
  prob := inferInstance
  meas := mℓ
  measΦ := measurable_sqPt π m l ε
  law := sampleLaw_spop π m l ε
  table ω p := by
    unfold lossTable sqPt
    rw [trainSet_comp (sc l ε) (fun q => rpoint π m (ω q)) p.1, hℓ]
    rfl
  fold ω k := by
    unfold foldRisk sqPt spop
    rw [trainSet_comp (sc l ε) (fun q => rpoint π m (ω q)) k]
    set S := trainSet (fun q => rpoint π m (ω q)) k with hS
    rw [integral_map (measurable_sc l ε).aemeasurable (mz _).aestronglyMeasurable]
    simp only [hℓ]
    have m1 := sq_memLp (rpop_ridgeSq π m) (V ε S)
    have i1 : Integrable (fun z : ℝ × (Option (Fin m) → ℝ) => losV ε (V ε S) z) (rpop π m) :=
      (m1.integrable one_le_two).add ((m1.integrable_sq.const_mul _).div_const 2)
    rw [integral_add (integrable_const _) i1, integral_const]
    simp only [probReal_univ, one_smul]
    rfl

end Lin

/-- Learning rules for the linear model with squared loss whose weights, in the limit of small
features, are the training mean. `ℓ m` is the rule for `m+1` features. -/
structure LinLimit (K b : ℕ) (l : ℝ) (ℓ : ∀ m : ℕ, Rule (ℝ × (Option (Fin m) → ℝ)))
    (V : ∀ m : ℕ, ℝ → Multiset (ℝ × (Option (Fin m) → ℝ)) → Option (Fin m) → ℝ) : Prop where
  meas : ∀ m, Measurable (lossTable (K := K) (b := b) (ℓ m))
  measz : ∀ m S, Measurable (ℓ m S)
  tame : ∀ m (π : RPar) (k : Fin K) i, Tame fun ε (ω : Pt K b → Option (Option (Fin m)) → ℝ) =>
    V m ε (trainSet (fun q => rpoint π m (ω q)) k) i
  zero : ∀ m S i, V m 0 S i = (S.map fun z => z.2 i).sum / Multiset.card S
  scaled : ∀ m ε, ε ≠ 0 → ∀ S z, ℓ m (S.map (sc l ε)) (sc l ε z) = 1 / (2 * ε ^ 2) + losV ε (V m ε S) z

/-- The label is almost a positive constant: there is `A > 0` such that `y/A` is further than `η`
from `1` with probability at most `η`. -/
def LabelNear {ι : Type*} (η : ℝ) (P : Measure (ℝ × (ι → ℝ))) : Prop := ∃ A : ℝ, 0 < A ∧ P.real {z | η < |z.1 / A - 1|} ≤ η

lemma label_near (l : ℝ) (m : ℕ) (π : RPar) {η : ℝ} (hη : 0 < η) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), LabelNear η (spop l ε π m) := by
  set E := ∫ z, z.1 ^ 2 ∂rpop π m with hE
  have my : MemLp (fun z : ℝ × (Option (Fin m) → ℝ) => z.1) 2 (rpop π m) := (rpop_ridgeSq π m).y
  have c : Tendsto (fun ε : ℝ => ε ^ 4 * E / η ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun ε : ℝ => ε ^ 4 * E / η ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [c.eventually (gt_mem_nhds hη), self_mem_nhdsWithin] with ε h1 h2
  have h2' : 0 < ε := h2
  refine ⟨1 / ε, by positivity, ?_⟩
  have mS : MeasurableSet {z : ℝ × (Option (Fin m) → ℝ) | η < |z.1 / (1 / ε) - 1|} :=
    measurableSet_lt measurable_const (by fun_prop)
  unfold spop
  rw [map_measureReal_apply (measurable_sc l ε) mS]
  have sub : sc l ε ⁻¹' {z : ℝ × (Option (Fin m) → ℝ) | η < |z.1 / (1 / ε) - 1|}
      ⊆ {z : ℝ × (Option (Fin m) → ℝ) | η ^ 2 ≤ ε ^ 4 * z.1 ^ 2} := fun z hz => by
    have hz' : η < |(1 / ε + ε * z.1) / (1 / ε) - 1| := hz
    rw [show (1 / ε + ε * z.1) / (1 / ε) - 1 = ε ^ 2 * z.1 by field_simp; ring] at hz'
    show η ^ 2 ≤ ε ^ 4 * z.1 ^ 2
    have := pow_le_pow_left₀ hη.le hz'.le 2
    rw [sq_abs] at this
    calc η ^ 2 ≤ (ε ^ 2 * z.1) ^ 2 := this
      _ = ε ^ 4 * z.1 ^ 2 := by ring
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := rpop π m) (f := fun z : ℝ × (Option (Fin m) → ℝ) => ε ^ 4 * z.1 ^ 2)
    (ae_of_all _ fun z => by positivity) (my.integrable_sq.const_mul _) (η ^ 2)
  rw [integral_const_mul, ← hE] at mk
  have hη2 : 0 < η ^ 2 := by positivity
  have h3 : (rpop π m).real {z : ℝ × (Option (Fin m) → ℝ) | η ^ 2 ≤ ε ^ 4 * z.1 ^ 2} ≤ ε ^ 4 * E / η ^ 2 := by
    rw [le_div_iff₀ hη2, mul_comm]; exact mk
  linarith [measureReal_mono (μ := rpop π m) sub]

theorem linear_pair_label (hK : 2 ≤ K) (hb : 1 ≤ b) {l : ℝ} {ℓ : ∀ m : ℕ, Rule (ℝ × (Option (Fin m) → ℝ))}
    {V : ∀ m : ℕ, ℝ → Multiset (ℝ × (Option (Fin m) → ℝ)) → Option (Fin m) → ℝ} (h : LinLimit K b l ℓ V) {η : ℝ}
    (hη : 0 < η) : ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), (IsGaussian P₀ ∧ IsGaussian P₁) ∧
      (LabelNear η P₀ ∧ LabelNear η P₁) ∧ LearnerPair K b (ℓ m) η P₀ P₁ := by
  obtain ⟨m, π₀, π₁, ε, _, _, G0, G1, H⟩ := pair_of_limit hK hb (ℓ := ℓ) (P := fun m π ε => spop l ε π m)
    (Φ := fun m π ε => sqPt π m l ε) (c := fun ε => 1 / (2 * ε ^ 2)) (T := fun m π => linT π (V m))
    (R := fun m π => linR π (V m)) (fun m π => linear_near (h.tame m π) (h.zero m))
    (fun m π ε h0 _ => linear_repr (h.meas m) (h.measz m) (h.scaled m ε h0.ne'))
    (G := fun m π ε => LabelNear η (spop l ε π m)) (fun m π => label_near l m π hη) hη
  exact ⟨m, _, _, ⟨isGaussian_spop _ _ _ _, isGaussian_spop _ _ _ _⟩, ⟨G0, G1⟩, H⟩

theorem linear_pair (hK : 2 ≤ K) (hb : 1 ≤ b) {l : ℝ} {ℓ : ∀ m : ℕ, Rule (ℝ × (Option (Fin m) → ℝ))}
    {V : ∀ m : ℕ, ℝ → Multiset (ℝ × (Option (Fin m) → ℝ)) → Option (Fin m) → ℝ} (h : LinLimit K b l ℓ V) {η : ℝ}
    (hη : 0 < η) : ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), IsGaussian P₀ ∧ IsGaussian P₁ ∧
      LearnerPair K b (ℓ m) η P₀ P₁ := by
  obtain ⟨m, P₀, P₁, ⟨G0, G1⟩, -, H⟩ := linear_pair_label hK hb h hη
  exact ⟨m, P₀, P₁, G0, G1, H⟩

theorem ridge_limit {lam : ℝ} (hl : 0 < lam) :
    LinLimit K b lam (fun m => sqRidge (Option (Fin m)) lam) (fun _ ε S => vS ε S) where
  meas m := measurable_sq_table hl
  measz m S := by unfold sqRidge sqLoss; fun_prop
  tame m π k i := tame_v π m k i
  zero m S i := by rw [vS_zero]
  scaled m ε hε S z := by
    unfold sqRidge
    rw [sqFit_scaled hl hε]
    exact sqLoss_sc hl hε _ _

end PriceOfTable
