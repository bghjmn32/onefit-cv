import Secret.CrossCalc
import Secret.CrossMom
import Secret.RawRows
import Secret.MomentParts
/-! # Two samples with a common mean as rows of one Gaussian matrix

`Prm K`: admissible parameters; `evF K`: the filter that expresses the order of choice of the
parameters (`Ev`). `gm_law`: the unknown mean and two independent samples are read from two
independent Gaussian matrices. `xib_row`, `avec_row`, `meanOf_row`, `shift_row`: the vectors of
the construction are rows with explicit weights. -/

open MeasureTheory ProbabilityTheory Finset Filter
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg measurable_dot₂)
open scoped ENNReal NNReal Topology

namespace Secret

/-- Admissible parameters for `K` folds. -/
structure Prm (K : ℕ) where
  e0 : ℝ
  κ : ℕ
  b : ℕ
  he : 0 < e0
  he1 : e0 ≤ 1
  hK : 2 ≤ K
  hκ : 1 ≤ κ
  hb : κ ≤ b

namespace Prm
variable {K : ℕ}

/-- Dimension. -/
abbrev d (p : Prm K) : ℕ := dim K p.b p.κ

theorem big (p : Prm K) : Big K p.b p.d p.κ where
  hK := p.hK
  hκ := p.hκ
  hb := p.hb
  hd := by
    have := p.hK
    show ((p.κ * ((K - 1) * p.b) : ℕ) : ℝ) = _
    push_cast [Nat.cast_sub (by omega : 1 ≤ K)]; ring

end Prm

/-- The order of choice of the parameters as a filter. -/
def evF (K : ℕ) : Filter (Prm K) where
  sets := {S | Ev fun e κ b => ∀ p : Prm K, p.e0 = e → p.κ = κ → p.b = b → p ∈ S}
  univ_sets := Ev.of_forall fun _ _ _ _ _ _ _ _ _ _ _ => Set.mem_univ _
  sets_of_superset := fun hs hst => Ev.mono hs fun _ _ _ h p h1 h2 h3 => hst (h p h1 h2 h3)
  inter_sets := fun hs ht => Ev.mono (Ev.and hs ht) fun _ _ _ h p h1 h2 h3 => ⟨h.1 p h1 h2 h3, h.2 p h1 h2 h3⟩

theorem eventually_evF {K : ℕ} {Q : Prm K → Prop} :
    (∀ᶠ p in evF K, Q p) ↔ Ev fun e κ b => ∀ p : Prm K, p.e0 = e → p.κ = κ → p.b = b → Q p := Iff.rfl

section Scalars
variable {K : ℕ}

theorem tendsto_evF {s : Prm K → ℝ} (h0 : ∀ p, 0 ≤ s p) (h : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ p in evF K, s p ≤ ρ) : Tendsto s (evF K) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h (ε / 2) (by positivity)] with p hp
  rw [Real.dist_0_eq_abs, abs_of_nonneg (h0 p)]; linarith

theorem tendsto_e0 : Tendsto (fun p : Prm K => p.e0) (evF K) (𝓝 0) :=
  tendsto_evF (fun p => p.he.le) fun ρ hρ => eventually_evF.2 ⟨ρ, hρ, fun e0 _ hle => ⟨0, fun _ _ => ⟨0, fun _ _ p h1 _ _ => by rw [h1]; exact hle⟩⟩⟩

theorem tendsto_invκ : Tendsto (fun p : Prm K => 1 / (p.κ : ℝ)) (evF K) (𝓝 0) := by
  refine tendsto_evF (fun p => by positivity) fun ρ hρ => eventually_evF.2 ⟨1, one_pos, fun e0 _ _ => ⟨⌈1 / ρ⌉₊, fun κ hκ => ⟨0, fun _ _ p _ h2 _ => ?_⟩⟩⟩
  have h1 := p.big.κ1
  have h3 : 1 / ρ ≤ p.κ := (Nat.le_ceil _).trans (by rw [h2]; exact_mod_cast hκ)
  rw [div_le_iff₀ (by linarith)]
  rw [div_le_iff₀ hρ] at h3; linarith

theorem tendsto_invd : Tendsto (fun p : Prm K => 1 / (p.d : ℝ)) (evF K) (𝓝 0) := by
  refine squeeze_zero (fun p => by positivity) (fun p => ?_) (tendsto_invκ (K := K))
  have h1 := p.big.κ1
  exact one_div_le_one_div_of_le (by linarith) (le_trans (by nlinarith) p.big.sqd)

/-- `κ · (κ^{-3/4})² = κ^{-1/2}` tends to zero. -/
theorem mask_eq (p : Prm K) : ((p.κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 * p.κ = √(1 / (p.κ : ℝ)) := by
  have h1 : (0 : ℝ) < p.κ := lt_of_lt_of_le one_pos p.big.κ1
  rw [Real.sqrt_eq_rpow, one_div (p.κ : ℝ), ← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul h1.le, ← Real.rpow_mul h1.le]
  nth_rewrite 2 [← Real.rpow_one (p.κ : ℝ)]
  rw [← Real.rpow_add h1]
  norm_num

theorem tendsto_mask : Tendsto (fun p : Prm K => ((p.κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 * p.κ) (evF K) (𝓝 0) := by
  simp only [mask_eq]
  simpa using (tendsto_invκ (K := K)).sqrt

theorem mean_le (p : Prm K) : ((p.κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / p.d ≤ p.κ / p.b := by
  have h1 := p.big.κ1; have h2 := p.big.b1; have h3 := p.big.bd; have h4 := p.big.d1
  have h5 : ((p.κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 ≤ (p.κ : ℝ) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc (p.κ : ℝ) ^ (3 / 4 : ℝ) ≤ (p.κ : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = p.κ := Real.rpow_one _
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem tendsto_mean : Tendsto (fun p : Prm K => ((p.κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / p.d) (evF K) (𝓝 0) := by
  refine tendsto_evF (fun p => by positivity) fun ρ hρ => eventually_evF.2 ⟨1, one_pos, fun e0 _ _ => ⟨0, fun κ _ => ⟨⌈(κ : ℝ) / ρ⌉₊, fun b hb p _ h2 h3 => ?_⟩⟩⟩
  refine (mean_le p).trans ?_
  have h4 : (κ : ℝ) / ρ ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast hb)
  have h5 := p.big.b1
  rw [div_le_iff₀ (by linarith), h2, h3]
  rw [div_le_iff₀ hρ] at h4; linarith

end Scalars

section Read
variable {K b d : ℕ}

/-- Rows of the first matrix: the unknown mean, then the points of the two samples. -/
abbrev Sg (K b : ℕ) := Option (Bool × Pt K b)
/-- Rows of the second matrix: the points of the two samples. -/
abbrev Tu (K b : ℕ) := Bool × Pt K b
/-- Two Gaussian matrices. -/
abbrev GmX (K b d : ℕ) := (Sg K b × Fin d → ℝ) × (Tu K b × Fin d → ℝ)

/-- Law of the two matrices: independent standard normal entries. -/
noncomputable def gmN (K b d : ℕ) : Measure (GmX K b d) := (gs (Sg K b × Fin d)).prod (gs (Tu K b × Fin d))

instance : IsProbabilityMeasure (gmN K b d) := by unfold gmN; infer_instance

/-- The normals behind the unknown mean. -/
def vz (z : GmX K b d) : Fin d → ℝ := fun j => z.1 (none, j)
/-- Centred sample number `s`. -/
def sz (s : Bool) (z : GmX K b d) : Pt K b → Raw d := fun p => (fun j => z.1 (some (s, p), j), fun j => z.2 ((s, p), j))

@[fun_prop] theorem measurable_vz : Measurable (vz (K := K) (b := b) (d := d)) := by unfold vz; fun_prop
@[fun_prop] theorem measurable_sz (s : Bool) : Measurable (sz (K := K) (b := b) (d := d) s) := by unfold sz; fun_prop

/-- Reading distinct coordinates of a standard normal vector gives a standard normal vector. -/
theorem gs_reindex_of_inj {ι ι' : Type*} [Fintype ι] [Fintype ι'] (g : ι' → ι) (hg : Function.Injective g) :
    (gs ι).map (fun y t => y (g t)) = gs ι' := by
  classical
  have h := NetPrice.map_dot_eq (fun t => ec (g t)) (fun t : ι' => ec t) fun s t => by
    rw [dot_ec, dot_ec]; simp only [ec, hg.eq_iff]
  simp only [dot_ec] at h
  rw [h]; exact Measure.map_id

/-- Positions of the coordinates of (mean, two samples) in the two matrices. -/
def pos2 : Fin d ⊕ (Sx K b d ⊕ Sx K b d) → (Sg K b × Fin d) ⊕ (Tu K b × Fin d)
  | Sum.inl j => Sum.inl (none, j)
  | Sum.inr (Sum.inl (Sum.inl q)) => Sum.inl (some (false, q.1), q.2)
  | Sum.inr (Sum.inl (Sum.inr q)) => Sum.inr ((false, q.1), q.2)
  | Sum.inr (Sum.inr (Sum.inl q)) => Sum.inl (some (true, q.1), q.2)
  | Sum.inr (Sum.inr (Sum.inr q)) => Sum.inr ((true, q.1), q.2)

theorem pos2_inj : Function.Injective (pos2 (K := K) (b := b) (d := d)) := by
  rintro (j | (⟨p, j⟩ | ⟨p, j⟩) | (⟨p, j⟩ | ⟨p, j⟩)) (j' | (⟨p', j'⟩ | ⟨p', j'⟩) | (⟨p', j'⟩ | ⟨p', j'⟩)) h <;> simp [pos2] at h ⊢ <;> tauto

/-- **The unknown mean and two independent samples are read from the two matrices.** -/
theorem gm_law : (gmN K b d).map (fun z => (vz z, (sz false z, sz true z)))
    = (gs (Fin d)).prod ((sampleLaw K b (pop (0 : Fin d → ℝ))).prod (sampleLaw K b (pop 0))) := by
  have ms := measurable_smp (K := K) (b := b) (d := d)
  have a1 := Measure.map_prod_map (gs (Sx K b d)) (gs (Sx K b d)) ms ms
  rw [← sample_gs, ← NetPrice.gs_sum, Measure.map_map (ms.prodMap ms) (by fun_prop)] at a1
  have m1 : Measurable (Prod.map (smp (K := K) (b := b) (d := d)) (smp (K := K) (b := b) (d := d))
      ∘ fun x : Sx K b d ⊕ Sx K b d → ℝ => ((fun i => x (Sum.inl i)), fun j => x (Sum.inr j))) := (ms.prodMap ms).comp (by fun_prop)
  have a2 := Measure.map_prod_map (gs (Fin d)) (gs (Sx K b d ⊕ Sx K b d)) measurable_id m1
  rw [Measure.map_id, ← a1, ← NetPrice.gs_sum, Measure.map_map (measurable_id.prodMap m1) (by fun_prop), ← gs_reindex_of_inj _ (pos2_inj (K := K) (b := b) (d := d)),
    Measure.map_map ((measurable_id.prodMap m1).comp (by fun_prop)) (by fun_prop)] at a2
  rw [a2]
  unfold gmN
  rw [← NetPrice.gs_sum, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end Read

end Secret
