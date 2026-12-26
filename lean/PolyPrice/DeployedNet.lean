import CVNet.NetMain
import CVNet.Nondeg.GaussianFeatures
import CVNet.DeployedFixed
import PolyPrice.DeployedTrueWidth
/-! # The deployed model of a tanh network

The rules here are those of `CVNet.NetMain`: a tanh network of any fixed depth and width with one output, trained on the logistic loss and scored
by the Brier score, with bounded initial values and step sizes. The input dimension is at most `d₀`, the inputs are sub-Gaussian in every
direction, the labels are arbitrary, and the number of samples grows.

* `net_rowHyp`: the readout of one sample has moments of every order, with one table of bounds for all such populations;
* `deployed_network`: the interval read from the training trace of the fold models covers the risk `R(f_n)` of the network trained on all the
  data, with a threshold on the sample size that is the same for every population and every rule;
* `net_deployed_gradient`: with full batches the network trained on all the data follows the gradient of the average loss of all `n` points;
* `gauss_subG`: Gaussian inputs with arbitrary labels are an example. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open CVNet
open PriceOfTable (zq)

/-- **Single-sample moments of a tanh network with sub-Gaussian inputs of dimension at most `d₀`**, uniformly over the population. -/
theorem net_rowHyp (m H d₀ : ℕ) {C₁ : ℝ} (hC₁ : 0 < C₁) : ∃ Rp : ℕ → ℝ, ∀ (K b d : ℕ), d ≤ d₀ → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P],
    SubG C₁ P → ∀ q : HP d m H K b, RowHyp (netSpec q) P Rp := by
  have h0 : (0 : ℝ) < d₀ + 1 := by positivity
  choose C hC1 hC using fun r => subG_op m H ((d₀ : ℝ) + 1) C₁ h0 hC₁ r
  refine ⟨C, fun K b d hd P _ hP q => ?_⟩
  have hd' : (d : ℝ) ≤ ((d₀ : ℝ) + 1) * (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) := by
    have : (d : ℝ) ≤ d₀ := by exact_mod_cast hd
    push_cast; linarith
  have mp : MeasurePreserving (fun x : Pt 1 1 → Smp d => x (0, 0)) (sampleLaw 1 1 P) P := measurePreserving_eval (fun _ : Pt 1 1 => P) (0, 0)
  have m1 : ∀ r : ℕ, Measurable fun z : Smp d => ‖rdL d m H z.1‖ ^ r := fun r =>
    (measurable_norm_read (measurable_rdL d m H)).pow_const r
  have key : ∀ (r : ℕ) (x : Pt 1 1 → Smp d), ‖rdL d m H (x (0, 0)).1‖ ^ r ≤ stackNorm (fun z : Smp d => rdL d m H z.1) x ^ r := fun r x =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_read_le_stack (fun z : Smp d => rdL d m H z.1) x (0, 0)) r
  have i1 : ∀ r : ℕ, Integrable (fun x : Pt 1 1 → Smp d => ‖rdL d m H (x (0, 0)).1‖ ^ r) (sampleLaw 1 1 P) := fun r =>
    (hC r 1 1 d P le_rfl le_rfl hd' hP).1.mono' ((m1 r).comp mp.measurable).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by positivity)]; exact key r x)
  refine ⟨fun r => ?_, fun r => ?_⟩
  · have h := (mp.integrable_comp (m1 r).aestronglyMeasurable).1 (i1 r)
    exact h
  · have h1 : ∫ x : Pt 1 1 → Smp d, ‖rdL d m H (x (0, 0)).1‖ ^ r ∂sampleLaw 1 1 P = ∫ z : Smp d, ‖rdL d m H z.1‖ ^ r ∂P :=
      mp_int mp (F := fun z : Smp d => ‖rdL d m H z.1‖ ^ r) (m1 r).aestronglyMeasurable
    show ∫ z : Smp d, ‖rdL d m H z.1‖ ^ r ∂P ≤ C r
    rw [← h1]
    refine (integral_mono (i1 r) (hC r 1 1 d P le_rfl le_rfl hd' hP).1 (key r)).trans
      (((hC r 1 1 d P le_rfl le_rfl hd' hP).2).trans (le_of_eq ?_))
    simp

/-- **A tanh network trained on all the data.** The number of folds `K ≥ 2`, the number of steps `T`, the width `m`, the number of further
hidden layers `H` and a bound `d₀` on the input dimension are fixed. There is one threshold `N` such that for every fold size `b ≥ N`, every
population whose inputs are sub-Gaussian with constant `C₁` (labels arbitrary) and every rule with initial value, step sizes, momentum, decay
and batch weights bounded by `C₀`, `A`, whose folds share the initial value and the total batch weight of each step (full batch, or batches
stratified by fold): if the true variance is at least `σ²`, the interval read from the training
trace of the fold models covers the risk `R(f_n)` of the network trained by the same rule on all `n = K b` points with probability within `η`
of `1-α`, covers `R̄` and `R(f_n)` together with probability within `η` of `1-α`, and its average width is within a factor `1 ± η` of the exact
interval for `R(f_n)`. -/
theorem deployed_network (K T m H d₀ : ℕ) (hK : 2 ≤ K) (A C₀ : ℝ) {C₁ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ κ : Const, ∃ _ : κ.K = K, κ.T = T ∧ ∀ {α : ℝ}, 0 < α → α < 1 → ∀ {σ : ℝ}, 0 < σ → ∀ {ρ : ℝ}, 0 < ρ → ∀ {η : ℝ}, 0 < η →
      ∃ N : ℕ, ∀ (b d : ℕ) (hb : 2 ≤ b), N ≤ b → d ≤ d₀ → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
        ∀ q : HP d m H κ.K b, q.Bdd T A C₀ → (∀ k k', q.init k = q.init k') →
          (∀ t < κ.T, ∀ k k', ∑ s, (netSpec q).foldWt k t s = ∑ s, (netSpec q).foldWt k' t s) →
          ∃ hyp : GDHyp (netSpec q) P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp,
            σ ^ 2 ≤ ((netSpec q).toCV κ.T).s2 P → ∀ (h : ℕ) (w : ℝ) (all : Bool), ReadOK ρ b h w →
              |readCoverOf (netInst κ hb P q hyp) (netInst κ hb P q hyp).riskAll h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
              |readCoverTwo (netInst κ hb P q hyp) (netInst κ hb P q hyp).riskAll h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
              ENNReal.ofReal ((1 - η) * (2 * zq (α / 2) *
                  √(∫ x, (((netSpec q).toCV κ.T).Rhat x - (netInst κ hb P q hyp).riskAll x) ^ 2 ∂sampleLaw κ.K b P)))
                ≤ readWidth (netInst κ hb P q hyp) h w all (zq (α / 2)) ∧
              readWidth (netInst κ hb P q hyp) h w all (zq (α / 2))
                ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) *
                  √(∫ x, (((netSpec q).toCV κ.T).Rhat x - (netInst κ hb P q hyp).riskAll x) ^ 2 ∂sampleLaw κ.K b P))) := by
  have hD : (0 : ℝ) < max C₀ d₀ := lt_of_lt_of_le hC₀ (le_max_left _ _)
  obtain ⟨κ, h1, h2, -, hyp⟩ := net_inst K T m H hK A (max C₀ d₀) C₁ hD hC₁
  obtain ⟨Rp, hRp⟩ := net_rowHyp m H d₀ hC₁
  refine ⟨κ, h1, h2, fun {α} h0 h1' {σ} hσ {ρ} hρ {η} hη => ?_⟩
  obtain ⟨N₁, H₁⟩ := deployed_read.{0} κ Rp h0 h1' hσ hρ hη
  obtain ⟨N₂, H₂⟩ := deployed_true_width.{0} κ Rp h0 h1' hσ hρ hη
  refine ⟨max N₁ N₂, fun b d hb hN hd P _ hP q hq hi hw => ?_⟩
  have hdb : (d : ℝ) ≤ max C₀ d₀ * ((K : ℝ) * b) := by
    have e1 : (d : ℝ) ≤ d₀ := by exact_mod_cast hd
    have e2 : (1 : ℝ) ≤ (K : ℝ) * b := by
      have a1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
      have a2 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
      nlinarith
    have e3 : (d₀ : ℝ) ≤ max C₀ d₀ := le_max_right _ _
    nlinarith
  have hy := hyp b d hb hdb P hP q ⟨fun k => (hq.init_le k).trans (le_max_left _ _), hq.keep_le, hq.mom_le, hq.lr_le, hq.ext_le, hq.wt_le⟩
  refine ⟨hy, fun hs h w all hr => ?_⟩
  have hB : (netInst κ hb P q hy).Balanced := ⟨fun k => hi k _, fun t ht k => hw t ht k _⟩
  have hR : RowHyp (netInst κ hb P q hy).S (netInst κ hb P q hy).P Rp := hRp κ.K b d hd P hP q
  obtain ⟨c1, c2, -, -⟩ := H₁ (netInst κ hb P q hy) h w all ((le_max_left _ _).trans hN) hB hR hr hs
  obtain ⟨c3, c4⟩ := H₂ (netInst κ hb P q hy) h w all ((le_max_right _ _).trans hN) hB hR hr hs
  exact ⟨c1, c2, c3, c4⟩

/-- **Full batch is balanced**: with all weights equal to one, the folds have the same total batch weight. -/
theorem net_fullBatch_mass {d m H K b : ℕ} (hK : 2 ≤ K) (q : HP d m H K b) (h : ∀ k t s, q.wt k t s = 1) (t : ℕ) (k k' : Fin K) :
    ∑ s, (netSpec q).foldWt k t s = ∑ s, (netSpec q).foldWt k' t s := by
  have e : ∀ k : Fin K, ∑ s : Pt K b, (netSpec q).foldWt k t s = ((K : ℝ) - 1) * b * (((K : ℝ) - 1) * b)⁻¹ := by
    intro k
    have h1 : ∀ s : Pt K b, (netSpec q).foldWt k t s = if s.1 ≠ k then (((K : ℝ) - 1) * b)⁻¹ else 0 := fun s => by
      show (if s.1 ≠ k then (((K : ℝ) - 1) * b)⁻¹ * q.wt k t s else 0) = _
      rw [h, mul_one]
    simp only [h1]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have h2 : (univ.filter fun s : Pt K b => s.1 ≠ k) = (univ.erase k) ×ˢ (univ : Finset (Fin b)) := by
      ext p; simp
    rw [h2, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [e, e]

/-- **The deployed network is trained by gradient descent on the average logistic loss of all `n = K b` points**: with full batches the
gradient used in a step is that of `θ ↦ (1/n) ∑ₛ logis (yₛ) (net(xₛ; θ))`, over all parameters. -/
theorem net_deployed_gradient {d m H K b : ℕ} (hK : 2 ≤ K) (q : HP d m H K b) (hq : ∀ k t s, q.wt k t s = 1) (x : Pt K b → Smp d) (t : ℕ)
    (θ : Par d m H) :
    ∑ s, (netSpec q).allWt t s • (netSpec q).psi (x s) θ
      = gradient (fun θ : Par d m H => ((K : ℝ) * b)⁻¹ * ∑ s, logis (x s).2 (netOut (rdL d m H (x s).1 θ))) θ := by
  refine (HasGradientAt.gradient ?_).symm
  have h1 : ∀ s : Pt K b, HasFDerivAt (fun θ : Par d m H => logis (x s).2 (netOut (rdL d m H (x s).1 θ)))
      (InnerProductSpace.toDual ℝ (Par d m H) ((netSpec q).psi (x s) θ)) θ := fun s =>
    (tg_hasGradientAt_comp (rdL d m H (x s).1) θ
      ((tg_temperate_loss (x s).2).1.differentiable (by simp) _)).hasFDerivAt
  have h2 := (HasFDerivAt.fun_sum (u := (univ : Finset (Pt K b))) fun s _ => h1 s).const_mul ((K : ℝ) * b)⁻¹
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h2 using 1
  simp only [(netSpec q).allWt_fullBatch hK hq, map_smul, map_sum, Finset.smul_sum]

/-- **Gaussian inputs with arbitrary labels are sub-Gaussian in every direction**: `d` independent coordinates of standard deviation `C₁/2`. -/
theorem gauss_subG {d : ℕ} {C₁ : ℝ} (hC₁ : 0 < C₁) {P : Measure (Smp d)} (hP : P.map Prod.fst = gaussFeat d (C₁ / 2)) : SubG C₁ P := by
  intro u hu
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (Real.exp ((inner ℝ x u) ^ 2 / C₁ ^ 2)) := by fun_prop
  have h := nd_gaussFeat_subG d hC₁ u hu
  rw [← hP, lintegral_map hm measurable_fst] at h
  exact h

end PolyPrice
