import PriceLean.ExactTable
import PriceLean.ExactWeights
/-! # One learner and two populations with the same law of the loss table: assembly

A row carries one point of the extremal family for each value `j` of the seed, and the seed tells which point all fits use (`seedRule`). The
population chooses the parameters of each point (`seedPop`). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfTable
variable {K b : ℕ}

/-- The two numbers that become the prescribed ones after a rare exchange of the two sides. -/
lemma solve_pair {μ : ℝ} {c : Fin 2 → ℝ} (hc : ∀ m, -1 < c m ∧ c m < μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ, 0 ≤ θ → θ ≤ δ → ∃ c' : Fin 2 → ℝ, (∀ m, -1 < c' m ∧ c' m < μ) ∧
      ∀ m, (1 - θ) * c' m + θ * c' (1 - m) = c m := by
  obtain ⟨g, hg0, hg⟩ : ∃ g : ℝ, 0 < g ∧ ∀ m, g ≤ c m + 1 ∧ g ≤ μ - c m := by
    refine ⟨min (min (c 0 + 1) (μ - c 0)) (min (c 1 + 1) (μ - c 1)), ?_, ?_⟩
    · obtain ⟨a1, a2⟩ := hc 0; obtain ⟨a3, a4⟩ := hc 1
      refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> linarith
    · rw [Fin.forall_fin_two]
      exact ⟨⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩,
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = |c 0 - c 1| := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hR ▸ abs_nonneg _
  have hRm : ∀ m, |c m - c (1 - m)| = R := by
    rw [Fin.forall_fin_two]
    refine ⟨hR.symm, ?_⟩
    show |c 1 - c 0| = R
    rw [abs_sub_comm]; exact hR.symm
  refine ⟨min (1 / 4) (g / (4 * (R + 1))), lt_min (by norm_num) (by positivity), fun θ h0 h1 => ?_⟩
  have h2 : θ ≤ 1 / 4 := h1.trans (min_le_left _ _)
  have h3 : θ * (4 * (R + 1)) ≤ g := (le_div_iff₀ (by positivity)).1 (h1.trans (min_le_right _ _))
  have h4 : 0 < 1 - 2 * θ := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = θ / (1 - 2 * θ) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ div_nonneg h0 h4.le
  have ht1 : t * (1 - 2 * θ) = θ := by rw [ht, div_mul_cancel₀ _ h4.ne']
  have ht2 : t ≤ 2 * θ := by nlinarith [mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ 1 / 2 - 2 * θ)]
  have hb : ∀ m, |t * (c m - c (1 - m))| < g := fun m => by
    rw [abs_mul, abs_of_nonneg ht0, hRm]
    nlinarith [mul_le_mul_of_nonneg_right ht2 hR0]
  refine ⟨fun m => c m + t * (c m - c (1 - m)), fun m => ?_, fun m => ?_⟩
  · obtain ⟨a1, a2⟩ := abs_lt.1 (hb m)
    obtain ⟨a3, a4⟩ := hg m
    constructor <;> linarith
  · have e : (1 : Fin 2) - (1 - m) = m := by revert m; decide
    show (1 - θ) * (c m + t * (c m - c (1 - m))) + θ * (c (1 - m) + t * (c (1 - m) - c (1 - (1 - m)))) = c m
    rw [e]
    linear_combination (c m - c (1 - m)) * ht1

/-- **Two mixtures of the extremal family with equal laws of the table.** The weights `r`, the numbers of identifiers `n` and the sides do not
depend on the within part `D₀`. -/
theorem exact_pair (hK : 2 ≤ K) (hb : 1 ≤ b) {c : Fin 2 → ℝ} (hc : ∀ m, -1 < c m ∧ c m < mu K b) :
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (r : 𝒥 → ℝ) (n : 𝒥 → ℕ) (side : Fin 2 → 𝒥 → Fin 2) (c' : Fin 2 → ℝ),
      (∀ j, 0 ≤ r j) ∧ ∑ j, r j = 1 ∧ (∀ m, ∑ j, r j * c' (side m j) = c m) ∧
      ∀ D₀ : ℝ, 0 < D₀ → ∃ (π : Fin 2 → Par) (B : Fin 2 → ℝ) (A : ℝ), (∀ m, Calib K b (π m) D₀ (c' m) (B m) A) ∧
        ∀ S : Set (Pt K b → ℝ), MeasurableSet S →
          ∑ j, r j * (tableLaw K b (hashRule K (n j + 1)) (pop (n j + 1) (π (side 0 j)))).real S
            = ∑ j, r j * (tableLaw K b (hashRule K (n j + 1)) (pop (n j + 1) (π (side 1 j)))).real S := by
  classical
  obtain ⟨δ, hδ, H⟩ := solve_pair hc
  obtain ⟨𝒥, _, r, n, side, θ, h0, h1, hθ0, hθ1, hs, hg⟩ := exact_weights (Q := Pt K b → Pt K b → Prop) (fun R => R = fun a c => a = c)
    (w := fun n => patWt K b (n + 1)) (fun R hR => patWt_tendsto hR) hδ
  obtain ⟨c', hc', hcc⟩ := H θ hθ0 hθ1
  refine ⟨𝒥, inferInstance, r, n, side, c', h0, h1, fun m => (hs c' m).trans (hcc m), fun D₀ hD => ?_⟩
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = min (c' 0) (c' 1) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = max 0 (max (c' 0) (c' 1)) := ⟨_, rfl⟩
  have l1 : -1 < lo := hlo ▸ lt_min (hc' 0).1 (hc' 1).1
  have l2 : 0 ≤ hi := hhi ▸ le_max_left _ _
  have l3 : hi < mu K b := hhi ▸ max_lt (mu_pos hK hb) (max_lt (hc' 0).2 (hc' 1).2)
  have l4 : ∀ m, lo ≤ c' m ∧ c' m ≤ hi := by
    rw [hlo, hhi, Fin.forall_fin_two]
    exact ⟨⟨min_le_left _ _, (le_max_left _ _).trans (le_max_right _ _)⟩, min_le_right _ _, (le_max_right _ _).trans (le_max_right _ _)⟩
  have cal : ∀ m, Calib K b (member K b lo hi D₀ (c' m) 0) D₀ (c' m) (shiftB hi (c' m)) (shiftA K b lo hi) := fun m =>
    calib_member hK hb l1 l2 l3 hD (l4 m).1 (l4 m).2
  refine ⟨fun m => member K b lo hi D₀ (c' m) 0, fun m => shiftB hi (c' m), shiftA K b lo hi, cal, fun S hS => ?_⟩
  choose t ht using fun m : Fin 2 => exists_patTable (K := K) (b := b) (member K b lo hi D₀ (c' m) 0)
  have e : ∀ m j, (tableLaw K b (hashRule K (n j + 1)) (pop (n j + 1) (member K b lo hi D₀ (c' (side m j)) 0))).real S
      = ∑ R, patWt K b (n j + 1) R * (t (side m j) R).real S := fun m j => tableLaw_pat _ (ht (side m j)) hS
  simp only [e]
  refine hg (fun m R => (t m R).real S) fun R hR => ?_
  let i₀ : Pt K b → Fin (K * b) := finProdFinEquiv
  have hi0 : Function.Injective i₀ := finProdFinEquiv.injective
  have e0 : (fun a c => i₀ a = i₀ c) = R := by rw [hR]; funext a c; exact propext hi0.eq_iff
  have h2 := idTable_good hK hb hi0 (cal 0) (cal 1) rfl (by rw [shiftB_sum, shiftB_sum])
  rw [ht 0, ht 1, e0] at h2
  show (t 0 R).real S = (t 1 R).real S
  rw [h2]

section World
variable {𝒥 : Type} [Fintype 𝒥] (n : 𝒥 → ℕ)

/-- A row carries one point of the extremal family for each value of the seed. -/
abbrev Rows := (j : 𝒥) → Pnt (n j + 1)

/-- The seed tells which point is used, in the training rows and in the test row. -/
noncomputable def seedRule (K : ℕ) (j : 𝒥) : Rule (Rows n) := fun S z => hashRule K (n j + 1) (S.map fun z => z j) (z j)

/-- The points of a row are independent. -/
noncomputable def seedPop (π : 𝒥 → Par) : Measure (Rows n) := Measure.pi fun j => pop (n j + 1) (π j)

instance (π : 𝒥 → Par) : IsProbabilityMeasure (seedPop n π) := by unfold seedPop; infer_instance

lemma mp_row (π : 𝒥 → Par) (j : 𝒥) : MeasurePreserving (fun z : Rows n => z j) (seedPop n π) (pop (n j + 1) (π j)) :=
  measurePreserving_eval (fun j => pop (n j + 1) (π j)) j

lemma mp_rows (π : 𝒥 → Par) (j : 𝒥) : MeasurePreserving (fun (x : Pt K b → Rows n) a => x a j) (sampleLaw K b (seedPop n π))
    (sampleLaw K b (pop (n j + 1) (π j))) :=
  measurePreserving_pi (fun _ : Pt K b => seedPop n π) (fun _ : Pt K b => pop (n j + 1) (π j)) fun _ => mp_row n π j

omit [Fintype 𝒥] in
lemma seedRule_new (x : Pt K b → Rows n) (j : 𝒥) (k : Fin K) (z : Rows n) :
    seedRule n K j (trainSet x k) z = hashRule K (n j + 1) (trainSet (fun a => x a j) k) (z j) := by
  unfold seedRule trainSet; rw [Multiset.map_map]; rfl

omit [Fintype 𝒥] in
lemma seedRule_loss (x : Pt K b → Rows n) (j : 𝒥) (p : Pt K b) :
    lossTable (seedRule n K j) x p = lossTable (hashRule K (n j + 1)) (fun a => x a j) p := seedRule_new n x j p.1 (x p)

lemma seedRule_integrable (hb : 1 ≤ b) (π : 𝒥 → Par) (x : Pt K b → Rows n) (j : 𝒥) (k : Fin K) :
    Integrable (fun z => seedRule n K j (trainSet x k) z) (seedPop n π) := by
  have h := (mp_row n π j).integrable_comp_of_integrable (integrable_newLoss (N := n j + 1) hb (π j) (fun a => x a j) k)
  have e : (fun z => seedRule n K j (trainSet x k) z) = (fun z => hashRule K (n j + 1) (trainSet (fun a => x a j) k) z) ∘ fun z : Rows n => z j :=
    funext fun z => seedRule_new n x j k z
  rw [e]; exact h

lemma seedRule_risk (hb : 1 ≤ b) (π : 𝒥 → Par) (x : Pt K b → Rows n) (j : 𝒥) (k : Fin K) :
    foldRisk (seedRule n K j) (seedPop n π) x k = foldRisk (hashRule K (n j + 1)) (pop (n j + 1) (π j)) (fun a => x a j) k := by
  have h := mp_row n π j
  have hi := (integrable_newLoss (N := n j + 1) hb (π j) (fun a => x a j) k).aestronglyMeasurable
  unfold foldRisk
  simp only [seedRule_new]
  rw [← h.map_eq] at hi ⊢
  exact (integral_map h.measurable.aemeasurable hi).symm

lemma seedRule_resid (hb : 1 ≤ b) (π : 𝒥 → Par) (x : Pt K b → Rows n) (j : 𝒥) (p : Pt K b) :
    resid (seedRule n K j) (seedPop n π) x p = resid (hashRule K (n j + 1)) (pop (n j + 1) (π j)) (fun a => x a j) p := by
  unfold resid; rw [seedRule_loss, seedRule_risk n hb]

lemma seedRule_Rbar (hb : 1 ≤ b) (π : 𝒥 → Par) (x : Pt K b → Rows n) (j : 𝒥) :
    Rbar (seedRule n K j) (seedPop n π) x = Rbar (hashRule K (n j + 1)) (pop (n j + 1) (π j)) fun a => x a j := by
  unfold Rbar; simp only [seedRule_risk n hb]

variable [MeasurableSpace 𝒥] [MeasurableSingletonClass 𝒥]

lemma measurable_seedTable : Measurable fun ω : (Pt K b → Rows n) × 𝒥 => lossTable (seedRule n K ω.2) ω.1 := by
  refine measurable_from_prod_countable_left fun j => ?_
  have e : (fun x : Pt K b → Rows n => lossTable (seedRule n K j) x) = fun x => lossTable (hashRule K (n j + 1)) fun a => x a j :=
    funext fun x => funext fun p => seedRule_loss n x j p
  show Measurable fun x : Pt K b → Rows n => lossTable (seedRule n K j) x
  rw [e]
  have m : Measurable fun (x : Pt K b → Rows n) a => x a j := Measurable.of_eval fun a => measurable_pi_iff.1 (measurable_pi_apply a) j
  exact measurable_lossTable.comp m

variable {ρ : Measure 𝒥} [IsProbabilityMeasure ρ]

/-- The law of the table is the average over the seed. -/
theorem seed_tableLaw (π : 𝒥 → Par) {S : Set (Pt K b → ℝ)} (hS : MeasurableSet S) :
    (((sampleLaw K b (seedPop n π)).prod ρ).map fun ω => lossTable (seedRule n K ω.2) ω.1).real S
      = ∫ j, (tableLaw K b (hashRule K (n j + 1)) (pop (n j + 1) (π j))).real S ∂ρ := by
  have m := measurable_seedTable (K := K) (b := b) n
  rw [map_measureReal_apply m hS, ← integral_indicator_one (m hS)]
  have mj : ∀ j, MeasurableSet (lossTable (K := K) (b := b) (hashRule K (n j + 1)) ⁻¹' S) := fun j => measurable_lossTable hS
  have h := (seed_integral (ρ := ρ) (mp_rows (K := K) (b := b) n π)
    (F := fun j => (lossTable (K := K) (b := b) (hashRule K (n j + 1)) ⁻¹' S).indicator 1) (fun j => measurable_one.indicator (mj j))
    fun j => (integrable_const (1 : ℝ)).indicator (mj j)).2
  refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans (h.trans (integral_congr_ae (ae_of_all _ fun j => ?_)))
  · have e : lossTable (seedRule n K ω.2) ω.1 = lossTable (hashRule K (n ω.2 + 1)) fun a => ω.1 a ω.2 := funext fun p => seedRule_loss n ω.1 ω.2 p
    have he : ω ∈ (fun ω : (Pt K b → Rows n) × 𝒥 => lossTable (seedRule n K ω.2) ω.1) ⁻¹' S
        ↔ (fun a => ω.1 a ω.2) ∈ lossTable (K := K) (b := b) (hashRule K (n ω.2 + 1)) ⁻¹' S := by rw [mem_preimage, mem_preimage, e]
    by_cases hω : ω ∈ (fun ω : (Pt K b → Rows n) × 𝒥 => lossTable (seedRule n K ω.2) ω.1) ⁻¹' S
    · rw [indicator_of_mem hω, indicator_of_mem (he.1 hω)]; rfl
    · rw [indicator_of_notMem hω, indicator_of_notMem fun h' => hω (he.2 h')]
  · show ∫ y, (lossTable (K := K) (b := b) (hashRule K (n j + 1)) ⁻¹' S).indicator 1 y ∂_
      = (Measure.map (lossTable (hashRule K (n j + 1))) (sampleLaw K b (pop (n j + 1) (π j)))).real S
    rw [integral_indicator_one (mj j), map_measureReal_apply measurable_lossTable hS]

/-- All second moments of the mixture. -/
theorem seed_moments (hK : 2 ≤ K) (hb : 1 ≤ b) {π : 𝒥 → Par} {D A : ℝ} {c B : 𝒥 → ℝ} (h : ∀ j, Calib K b (π j) D (c j) (B j) A) :
    (∀ p, MemLp (fun ω : (Pt K b → Rows n) × 𝒥 => lossTable (seedRule n K ω.2) ω.1 p) 2 ((sampleLaw K b (seedPop n π)).prod ρ)) ∧
    (∀ p, MemLp (fun ω : (Pt K b → Rows n) × 𝒥 => resid (seedRule n K ω.2) (seedPop n π) ω.1 p) 2 ((sampleLaw K b (seedPop n π)).prod ρ)) ∧
    (∀ p, ∫ ω, resid (seedRule n K ω.2) (seedPop n π) ω.1 p ^ 2 ∂(sampleLaw K b (seedPop n π)).prod ρ = D) ∧
    (∀ p q : Pt K b, p.1 ≠ q.1 → ∫ ω, resid (seedRule n K ω.2) (seedPop n π) ω.1 p * resid (seedRule n K ω.2) (seedPop n π) ω.1 q
      ∂(sampleLaw K b (seedPop n π)).prod ρ = (∫ j, c j ∂ρ) * D / (((K - 1) * b : ℕ) : ℝ)) ∧
    ∫ ω, (Rhat (lossTable (seedRule n K ω.2) ω.1) - Rbar (seedRule n K ω.2) (seedPop n π) ω.1) ^ 2 ∂(sampleLaw K b (seedPop n π)).prod ρ
      = (1 + ∫ j, c j ∂ρ) * D / ((K : ℝ) * b) := by
  have mp := mp_rows (K := K) (b := b) n π
  have m1 : ∀ j p, Measurable fun x : Pt K b → Pnt (n j + 1) => lossTable (hashRule K (n j + 1)) x p := fun j p =>
    (measurable_pi_apply p).comp measurable_lossTable
  have m2 : ∀ j p, Measurable fun x : Pt K b → Pnt (n j + 1) => resid (hashRule K (n j + 1)) (pop (n j + 1) (π j)) x p := fun j p =>
    measurable_resid hb (π j) p
  have l2 : ∀ j p, MemLp (fun x => resid (hashRule K (n j + 1)) (pop (n j + 1) (π j)) x p) 2 (sampleLaw K b (pop (n j + 1) (π j))) :=
    fun j p => memLp_resid hK hb (h j) p
  simp only [seedRule_loss, seedRule_resid n hb, seedRule_Rbar n hb]
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_, fun p q hpq => ?_, ?_⟩
  · exact seed_memLp mp (F := fun j x => lossTable (hashRule K (n j + 1)) x p) (fun j => m1 j p) fun j => memLp_lossTable (π j) p
  · exact seed_memLp mp (F := fun j x => resid (hashRule K (n j + 1)) (pop (n j + 1) (π j)) x p) (fun j => m2 j p) fun j => l2 j p
  · have h1 := (seed_integral (ρ := ρ) mp (F := fun j x => resid (hashRule K (n j + 1)) (pop (n j + 1) (π j)) x p ^ 2)
      (fun j => (m2 j p).pow_const 2) fun j => (l2 j p).integrable_sq).2
    refine h1.trans ?_
    have h2 : ∀ j, ∫ x, resid (hashRule K (n j + 1)) (pop (n j + 1) (π j)) x p ^ 2 ∂sampleLaw K b (pop (n j + 1) (π j)) = D := fun j => by
      simp only [sq, (moment_resid hK hb (h j) p p).2, ite_true]
    simp [h2]
  · have h1 := (seed_integral (ρ := ρ) mp (F := fun j x => resid (hashRule K (n j + 1)) (pop (n j + 1) (π j)) x p
      * resid (hashRule K (n j + 1)) (pop (n j + 1) (π j)) x q) (fun j => (m2 j p).mul (m2 j q)) fun j => (moment_resid hK hb (h j) p q).1).2
    refine h1.trans ?_
    have hne : p ≠ q := fun e => hpq (e ▸ rfl)
    simp only [(moment_resid hK hb (h _) p q).2, hne, hpq, ite_false]
    rw [integral_div, integral_mul_const]
  · have e1 : ∀ j, (fun x : Pt K b → Pnt (n j + 1) => (Rhat (lossTable (hashRule K (n j + 1)) x)
        - Rbar (hashRule K (n j + 1)) (pop (n j + 1) (π j)) x) ^ 2)
        = fun x => ((∑ p, resid (hashRule K (n j + 1)) (pop (n j + 1) (π j)) x p) / ((K : ℝ) * b)) ^ 2 := fun j => funext fun x => by
      rw [Rhat_sub_Rbar (by omega) hb]
    have m3 : ∀ j, Measurable fun x : Pt K b → Pnt (n j + 1) => (Rhat (lossTable (hashRule K (n j + 1)) x)
        - Rbar (hashRule K (n j + 1)) (pop (n j + 1) (π j)) x) ^ 2 := fun j =>
      ((measurable_Rhat.comp measurable_lossTable).sub (measurable_Rbar hb (π j))).pow_const 2
    have h1 := (seed_integral (ρ := ρ) mp (F := fun j x => (Rhat (lossTable (hashRule K (n j + 1)) x)
      - Rbar (hashRule K (n j + 1)) (pop (n j + 1) (π j)) x) ^ 2) m3 fun j => by
        rw [e1]
        have := (memLp_finsetSum Finset.univ fun p _ => l2 j p).integrable_sq
        simp only [div_pow]
        exact this.div_const _).2
    have e2 : ∀ (x : Pt K b → Rows n) (j : 𝒥), lossTable (seedRule n K j) x = lossTable (hashRule K (n j + 1)) fun a => x a j :=
      fun x j => funext fun p => seedRule_loss n x j p
    simp only [e2]
    refine h1.trans ?_
    have h2 : ∀ j, ∫ x, (Rhat (lossTable (hashRule K (n j + 1)) x) - Rbar (hashRule K (n j + 1)) (pop (n j + 1) (π j)) x) ^ 2
        ∂sampleLaw K b (pop (n j + 1) (π j)) = (1 + c j) * D / ((K : ℝ) * b) := fun j => by
      rw [mse_eq (by omega) hb measurable_lossTable fun p => memLp_lossTable (π j) p, Dn_eq hK hb (h j), Cn_eq hK hb (h j)]; ring
    simp only [h2]
    rw [integral_div, integral_mul_const, integral_add (integrable_const _) .of_finite]
    simp

end World

end PriceOfTable
