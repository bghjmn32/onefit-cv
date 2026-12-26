import CVNet.FoldMeans.Statements
/-! # Finite-sample length bound for error rates

0–1 losses, rows i.i.d. from any law, any learner whose training ignores the order of the rows
inside a fold.  `error_length_lower_bound` is the analogue of `cv_length_lower_bound`; the
certificate `(κ, τ)` involves only the `K` error counts and the target. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace CVTable

/-- Length bound for any table that is rebuilt from a summary `fm` by common noise `π`. -/
lemma lower_bound_of_rebuild {X X' T' M G Ξ : Type*} [MeasurableSpace X] [MeasurableSpace X']
    [MeasurableSpace T'] [MeasurableSpace M] [MeasurableSpace G] [MeasurableSpace Ξ]
    (μ : Measure X) [IsProbabilityMeasure μ] (μ' : Measure X') [IsProbabilityMeasure μ']
    (π : Measure G) [IsProbabilityMeasure π] (tab : X → T') (tab' : X' → T') (fm : T' → M)
    (tgt : X → ℝ) (reb : M × G → T') (htab : Measurable tab) (htab' : Measurable tab')
    (htgt : Measurable tgt) (hreb : Measurable reb)
    (hA : μ.map (fun q => (tab q, tgt q))
      = ((μ.map (fun q => (fm (tab q), tgt q))).prod π).map (fun r => (reb (r.1.1, r.2), r.1.2)))
    (hB : μ'.map tab' = ((μ'.map (fun q => fm (tab' q))).prod π).map reb)
    (S : Measure Ξ) [IsProbabilityMeasure S] (C : Set ((T' × Ξ) × ℝ)) (hC : MeasurableSet C)
    (κ c : ℝ≥0∞) (τ : Measure (M × ℝ))
    (hτ : κ • μ.map (fun q => (fm (tab q), tgt q))
      ≤ τ + (μ'.map (fun q => fm (tab' q))).prod volume)
    (hcov : c ≤ (μ.prod S) {r | ((tab r.1, r.2), tgt r.1) ∈ C}) :
    κ * c ≤ τ Set.univ + ∫⁻ r, volume {t | ((tab' r.1, r.2), t) ∈ C} ∂(μ'.prod S) := by
  refine (mul_le_mul_right hcov κ).trans ?_
  have hCx : ∀ ξ : Ξ, MeasurableSet {p : T' × ℝ | ((p.1, ξ), p.2) ∈ C} := fun ξ =>
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd) hC
  have hAm : MeasurableSet {r : X × Ξ | ((tab r.1, r.2), tgt r.1) ∈ C} :=
    (((htab.comp measurable_fst).prodMk measurable_snd).prodMk (htgt.comp measurable_fst)) hC
  have hlen : Measurable fun r : X' × Ξ => volume {t : ℝ | ((tab' r.1, r.2), t) ∈ C} :=
    (measurable_measure_prodMk_left hC).comp ((htab'.comp measurable_fst).prodMk measurable_snd)
  rw [Measure.prod_apply_symm hAm, ← lintegral_const_mul _ (measurable_measure_prodMk_right hAm),
    lintegral_prod_symm _ hlen.aemeasurable]
  have hone : ∀ ξ : Ξ, κ * μ {q | ((tab q, ξ), tgt q) ∈ C}
      ≤ τ Set.univ + ∫⁻ q, volume {t : ℝ | ((tab' q, ξ), t) ∈ C} ∂μ' := by
    intro ξ
    have hF : Measurable fun r : (M × ℝ) × G => ((reb (r.1.1, r.2), r.1.2) : T' × ℝ) :=
      (hreb.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst)
    have e1 : μ {q | ((tab q, ξ), tgt q) ∈ C}
        = ((μ.map (fun q => (fm (tab q), tgt q))).prod π)
            {r | (reb (r.1.1, r.2), r.1.2) ∈ {p : T' × ℝ | ((p.1, ξ), p.2) ∈ C}} := by
      have h := congrArg (fun m => m {p : T' × ℝ | ((p.1, ξ), p.2) ∈ C}) hA
      beta_reduce at h
      rw [Measure.map_apply (htab.prodMk htgt) (hCx ξ), Measure.map_apply hF (hCx ξ)] at h
      exact h
    have hl : Measurable fun T : T' => volume {t : ℝ | ((T, ξ), t) ∈ C} :=
      measurable_measure_prodMk_left (hCx ξ)
    have e2 : ∫⁻ q, volume {t : ℝ | ((tab' q, ξ), t) ∈ C} ∂μ'
        = ∫⁻ r, volume {t : ℝ | (reb r, t) ∈ {p : T' × ℝ | ((p.1, ξ), p.2) ∈ C}}
            ∂((μ'.map (fun q => fm (tab' q))).prod π) := by
      have h := congrArg (fun m => ∫⁻ T, volume {t : ℝ | ((T, ξ), t) ∈ C} ∂m) hB
      beta_reduce at h
      rw [lintegral_map hl htab', lintegral_map hl hreb] at h
      exact h
    rw [e1, e2]
    exact weak_duality _ _ π reb hreb _ (hCx ξ) κ τ hτ
  calc _ ≤ ∫⁻ ξ, (τ Set.univ + ∫⁻ q, volume {t : ℝ | ((tab' q, ξ), t) ∈ C} ∂μ') ∂S :=
        lintegral_mono fun ξ => hone ξ
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ (μ := S), mul_one]

variable {K b : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The `K` error counts of a 0–1 table. -/
def counts (e : Fin K → Fin b → Bool) : Fin K → ℕ := fun k => count (e k)

/-- Write out the counts and reshuffle. -/
def rebuild01 (p : (Fin K → ℕ) × (Fin K → Equiv.Perm (Fin b))) : Fin K → Fin b → Bool :=
  fun k i => canon b (p.1 k) (p.2 k i)

lemma measurable_rebuild01 : Measurable (rebuild01 : _ → Fin K → Fin b → Bool) :=
  Measurable.of_discrete

/-- (0–1 table, any function of the training output) from (`K` error counts, the same function). -/
theorem error_table_from_counts {𝒵 𝒮 Θ : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒮]
    [MeasurableSpace Θ] (Q : Measure 𝒵) [IsProbabilityMeasure Q] (P : Measure Ω)
    [IsProbabilityMeasure P] (st : (Fin K → Fin b → 𝒵) × Ω → 𝒮) (hst : Measurable st)
    (hsym : ∀ (σ : Fin K → Equiv.Perm (Fin b)) z ω, st (fun k i => z k (σ k i), ω) = st (z, ω))
    (err : Fin K → 𝒮 × 𝒵 → Bool) (herr : ∀ k, Measurable (err k)) (θ : 𝒮 → Θ) (hθ : Measurable θ) :
    ((Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => Q).prod P).map
        (fun q => ((fun k i => err k (st q, q.1 k i)), θ (st q)))
      = ((((Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => Q).prod P).map
          (fun q => (counts (fun k i => err k (st q, q.1 k i)), θ (st q)))).prod
            (Measure.pi fun _ : Fin K => unif b)).map
          (fun r => (rebuild01 (r.1.1, r.2), r.1.2)) := by
  set μ := (Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => Q).prod P with hμ
  set tab : (Fin K → Fin b → 𝒵) × Ω → Fin K → Fin b → Bool :=
    fun q k i => err k (st q, q.1 k i) with htabdef
  have htab : Measurable tab := Measurable.of_eval fun k => Measurable.of_eval fun i =>
    (herr k).comp (hst.prodMk
      ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_fst)))
  have hf : Measurable fun q => (tab q, st q) := htab.prodMk hst
  have h0 := zeroOne_table_from_counts Q P st hst hsym err herr
  have hΦ : Measurable fun r : ((Fin K → Fin b → Bool) × 𝒮) × (Fin K → Equiv.Perm (Fin b)) =>
      ((rebuild01 (counts r.1.1, r.2), r.1.2) : (Fin K → Fin b → Bool) × 𝒮) :=
    (((Measurable.of_discrete (f := fun p : (Fin K → Fin b → Bool) × (Fin K → Equiv.Perm (Fin b)) =>
      rebuild01 (counts p.1, p.2))).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).prodMk
      (measurable_snd.comp measurable_fst)
  have hsplit : (μ.map (fun q => (tab q, st q))).prod (Measure.pi fun _ : Fin K => unif b)
      = (μ.prod (Measure.pi fun _ : Fin K => unif b)).map (Prod.map (fun q => (tab q, st q)) id) := by
    rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  have h1 : μ.map (fun q => (tab q, st q)) = (μ.prod (Measure.pi fun _ : Fin K => unif b)).map
      (fun r => (rebuild01 (counts (tab r.1), r.2), st r.1)) := by
    have h2 : μ.map (fun q => (tab q, st q))
        = ((μ.map (fun q => (tab q, st q))).prod (Measure.pi fun _ : Fin K => unif b)).map
          (fun r => (rebuild01 (counts r.1.1, r.2), r.1.2)) := h0
    rw [hsplit, Measure.map_map hΦ (hf.prodMap measurable_id)] at h2
    exact h2
  exact push_table μ (Measure.pi fun _ : Fin K => unif b) tab st
    (fun p => rebuild01 (counts p.1, p.2)) id counts rebuild01 θ htab hst Measurable.of_discrete
    measurable_id Measurable.of_discrete measurable_rebuild01 hθ h1 (fun _ _ => rfl)

/-- **Length lower bound for an error rate, every sample size.**  World `A`: rows `Q`, training
output `st`, error rule `err`, target `θ (st ·)` (for instance the average true error rate of the
`K` models), where `C(0–1 table, seed)` covers with probability at least `c`.  World `B`: rows
`Q'`, `st'`, `err'`.  Then the expected length of `C` in `B` is at least `κ c - τ(everything)`. -/
theorem error_length_lower_bound {𝒵 𝒮 𝒵' 𝒮' Ξ : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒮]
    [MeasurableSpace 𝒵'] [MeasurableSpace 𝒮'] [MeasurableSpace Ξ]
    (Q : Measure 𝒵) [IsProbabilityMeasure Q] (P : Measure Ω) [IsProbabilityMeasure P]
    (st : (Fin K → Fin b → 𝒵) × Ω → 𝒮) (hst : Measurable st)
    (hsym : ∀ (σ : Fin K → Equiv.Perm (Fin b)) z ω, st (fun k i => z k (σ k i), ω) = st (z, ω))
    (err : Fin K → 𝒮 × 𝒵 → Bool) (herr : ∀ k, Measurable (err k)) (θ : 𝒮 → ℝ) (hθ : Measurable θ)
    (Q' : Measure 𝒵') [IsProbabilityMeasure Q'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (st' : (Fin K → Fin b → 𝒵') × Ω' → 𝒮') (hst' : Measurable st')
    (hsym' : ∀ (σ : Fin K → Equiv.Perm (Fin b)) z ω, st' (fun k i => z k (σ k i), ω) = st' (z, ω))
    (err' : Fin K → 𝒮' × 𝒵' → Bool) (herr' : ∀ k, Measurable (err' k))
    (S : Measure Ξ) [IsProbabilityMeasure S]
    (C : Set (((Fin K → Fin b → Bool) × Ξ) × ℝ)) (hC : MeasurableSet C)
    (κ c : ℝ≥0∞) (τ : Measure ((Fin K → ℕ) × ℝ))
    (hτ : κ • ((Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => Q).prod P).map
          (fun q => (counts (fun k i => err k (st q, q.1 k i)), θ (st q)))
      ≤ τ + (((Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => Q').prod P').map
          (fun q => counts (fun k i => err' k (st' q, q.1 k i)))).prod volume)
    (hcov : c ≤ (((Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => Q).prod P).prod S)
      {r | (((fun k i => err k (st r.1, r.1.1 k i)), r.2), θ (st r.1)) ∈ C}) :
    κ * c ≤ τ Set.univ
      + ∫⁻ r, volume {t | (((fun k i => err' k (st' r.1, r.1.1 k i)), r.2), t) ∈ C}
          ∂(((Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => Q').prod P').prod S) := by
  have htab : Measurable fun (q : (Fin K → Fin b → 𝒵) × Ω) k i => err k (st q, q.1 k i) :=
    Measurable.of_eval fun k => Measurable.of_eval fun i => (herr k).comp (hst.prodMk
      ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_fst)))
  have htab' : Measurable fun (q : (Fin K → Fin b → 𝒵') × Ω') k i => err' k (st' q, q.1 k i) :=
    Measurable.of_eval fun k => Measurable.of_eval fun i => (herr' k).comp (hst'.prodMk
      ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_fst)))
  have hA := error_table_from_counts Q P st hst hsym err herr θ hθ
  have hB0 := error_table_from_counts Q' P' st' hst' hsym' err' herr' (fun _ => ()) measurable_const
  have hB := congrArg (fun m => m.map Prod.fst) hB0
  beta_reduce at hB
  have hr : Measurable fun r : ((Fin K → ℕ) × Unit) × (Fin K → Equiv.Perm (Fin b)) =>
      ((rebuild01 (r.1.1, r.2), r.1.2) : (Fin K → Fin b → Bool) × Unit) :=
    (measurable_rebuild01.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  have hc' : Measurable fun q : (Fin K → Fin b → 𝒵') × Ω' =>
      counts (fun k i => err' k (st' q, q.1 k i)) :=
    (Measurable.of_discrete (f := (counts : (Fin K → Fin b → Bool) → Fin K → ℕ))).comp htab'
  rw [Measure.map_map measurable_fst (htab'.prodMk measurable_const),
    Measure.map_map measurable_fst hr] at hB
  have hx : Measurable fun n : Fin K → ℕ => (n, ()) := measurable_id.prodMk measurable_const
  have hsplit : (((Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => Q').prod P').map
        (fun q => (counts (fun k i => err' k (st' q, q.1 k i)), ()))).prod
          (Measure.pi fun _ : Fin K => unif b)
      = ((((Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => Q').prod P').map
        (fun q => counts (fun k i => err' k (st' q, q.1 k i)))).prod
          (Measure.pi fun _ : Fin K => unif b)).map (Prod.map (fun n => (n, ())) id) := by
    rw [← Measure.map_prod_map _ _ hx measurable_id, Measure.map_id, Measure.map_map hx hc']
    rfl
  rw [hsplit, Measure.map_map (measurable_fst.comp hr) (hx.prodMap measurable_id)] at hB
  exact lower_bound_of_rebuild _ _ (Measure.pi fun _ : Fin K => unif b)
    (fun q k i => err k (st q, q.1 k i)) (fun q k i => err' k (st' q, q.1 k i)) counts
    (fun q => θ (st q)) rebuild01 htab htab' (hθ.comp hst)
    measurable_rebuild01 hA hB S C hC κ c τ hτ hcov

end CVTable

#print axioms CVTable.error_table_from_counts
#print axioms CVTable.error_length_lower_bound
