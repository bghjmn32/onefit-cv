import EchoFit.DEqual
import EchoFit.Final
import PriceLean.Mu
/-! # Two more fits, every definition written out

The learner is a function from the multiset of its training points to a loss function. All quantities are written in terms of
the losses of its models, the data and the random numbers; nothing has to be looked up. The first theorem below only prepares
the two that follow it: it has the same hypotheses and both conclusions. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace EchoFit
universe u

namespace BlkD

/-- The `K`-fold procedure of a learner that maps the multiset of its training points to a loss function. -/
def ofTrain {Z : Type u} [MeasurableSpace Z] (K b : ℕ) (train : Multiset Z → Z → ℝ)
    (hm : ∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) :
    CVNet.CVArray Z K b where
  φ x k B ζ := train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k ∧ p ∉ B).val.map x) ζ
  reads := by
    intro k B B' x x' h1 h2
    have e : (univ.filter fun p : Fin K × Fin b => p.1 ≠ k ∧ p ∉ B)
        = univ.filter fun p : Fin K × Fin b => p.1 ≠ k ∧ p ∉ B' := by
      refine Finset.filter_congr fun p _ => ?_
      by_cases h : p.1 = k
      · simp [h]
      · simp [h, h1 p h]
    funext ζ
    show train (Multiset.map x _) ζ = train (Multiset.map x' _) ζ
    rw [← e]
    congr 1
    exact Multiset.map_congr rfl fun p hp => h2 p (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
  meas := fun _ _ => hm _

theorem filter_empty_eq (K b : ℕ) (k : Fin K) : (univ.filter fun p : Fin K × Fin b => p.1 ≠ k ∧ p ∉ (∅ : Finset (Fin K × Fin b)))
    = univ.filter fun p : Fin K × Fin b => p.1 ≠ k := by
  refine Finset.filter_congr fun p _ => ?_
  simp

/-- `|√n a| ≤ z √V` says that `|a| ≤ z √(V / n)`. -/
theorem interval_iff {n : ℝ} (hn : 0 < n) (a z V : ℝ) : |√n * a| ≤ z * √V ↔ |a| ≤ z * √(V / n) := by
  have h : 0 < √n := Real.sqrt_pos.mpr hn
  rw [abs_mul, abs_of_pos h, Real.sqrt_div' V hn.le, ← mul_div_assoc, le_div_iff₀ h, mul_comm]

end BlkD

/-- Both conclusions at once; see `two_more_fits_spelled` and `two_more_fits_clipped_spelled` for the comments. -/
theorem spelled_all [Tuning] (K : ℕ) (hK : 2 ≤ K) (a A₀ c₀ Cω κ₀ : ℝ) (hc₀ : 0 < c₀) (hκ₀ : (K : ℝ) ≤ κ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), 2 ≤ b → 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ),
      (∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) →
      (∀ S ζ, |train S ζ| ≤ A₀) →
    ∀ (e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ) (R : (Fin K × Fin b → Z) → Fin K → ℝ)
      (m T D : (Fin K × Fin b → Z) → ℝ) (v V₀ : ℝ) (good : Set (Fin K × Fin b → Z)),
      (∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i)) →
      (∀ x k, R x k = ∫ ζ, train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ ∂P) →
      (∀ x, m x = (∑ i, e x ∅ i) / ((K : ℝ) * b)) → (∀ x, T x = (∑ k, R x k) / K) →
      (∀ x, D x = (∑ k : Fin K, (∑ i : Fin b, (e x ∅ (k, i) - (∑ j : Fin b, e x ∅ (k, j)) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      (v = (K : ℝ) * b * ∫ x, (m x - T x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) → c₀ ≤ v →
      (V₀ = (∑ k : Fin K, ∫ x, ∫ ζ, (train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ - R x k) ^ 2 ∂P
        ∂Measure.pi fun _ : Fin K × Fin b => P) / K) →
      MeasurableSet good → (Measure.pi fun _ : Fin K × Fin b => P).real goodᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      (∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ 2 * h →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e x B i - e x (insert j B) i| ≤ ℓ / √((K : ℝ) * b)) ∧
        ∀ (k : Fin K) (y : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j * (e x B (k, i) - e x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), y j' *
                (e x B (k, i) - e x (insert j B) (k, i) - e x (insert j' B) (k, i) + e x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2) →
    ∀ (k q : Fin K), k ≠ q → ∀ (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ)))
      (G H : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Finset (Fin b))
      (ω τ c Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → ℝ)
      (δ u w δ' : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Fin b → ℝ),
      (μ = (Measure.pi fun _ : Fin K × Fin b => P).prod ((Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (((2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false).prod
          (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))))) →
      (∀ s, G s = univ.filter fun j => s.2.1 j ≤ (h : ℝ) / b) →
      (∀ s i, δ s i = e s.1 ∅ (k, i) - e s.1 ({q} ×ˢ G s) (k, i)) → (∀ s i, u s i = δ s i - (∑ j, δ s j) / b) →
      (∀ s, ω s = if s.2.2.1 then 1 else -1) → (∀ s, τ s = lam * √((h : ℝ) / b * D s.1)) →
      (∀ s i, w s i = (√(u s i ^ 2 + τ s ^ 2) + ω s * u s i) / 2) →
      (∀ s, c s = min ((h : ℝ) / ∑ i, w s i) (theta / ⨆ i, w s i)) →
      (∀ s, H s = univ.filter fun i => s.2.2.2 i ≤ c s * w s i) →
      (∀ s j, δ' s j = e s.1 ∅ (q, j) - e s.1 ({k} ×ˢ H s) (q, j)) →
      (∀ s, Ĉ s = if G s = ∅ ∨ G s = univ then 0 else
        ω s * (2 * ((K : ℝ) - 1) / c s) * ((b : ℝ) / ((b : ℝ) - 1))
          * ((∑ j ∈ G s, δ' s j) / ((G s).card : ℝ) - (∑ j ∈ (G s)ᶜ, δ' s j) / ((G s)ᶜ.card : ℝ))) →
      (Integrable (fun s => Ĉ s - (v - V₀)) μ ∧ ∫ s, |Ĉ s - (v - V₀)| ∂μ ≤ C * (ℓ ^ 5 * (1 / √(h : ℝ)))) ∧
      (∀ V : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → ℝ,
        ((∀ s, V s = D s.1 + Ĉ s) ∨ ∀ s, V s = min (max (D s.1 + Ĉ s) 0) (κ₀ * D s.1)) →
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {s | |m s.1 - T s.1| ≤ z * √(V s / ((K : ℝ) * b))} - (1 - α)|
            ≤ C * √(ℓ ^ 5 * (1 / √(h : ℝ))) + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        Integrable (fun s => V s - v) μ ∧ ∫ s, |V s - v| ∂μ ≤ C * (ℓ ^ 5 * (1 / √(h : ℝ)))) ∧
      ∀ (κ : ℝ) (V : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → ℝ),
        κ = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (K - 2) / ((K - 1) * b).choose (K - 1) →
        (∀ s, V s = D s.1 + min (max (Ĉ s) 0) (κ * D s.1)) →
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          1 - α - (C * √(ℓ ^ 5 * (1 / √(h : ℝ))) + C * (ℓ ^ 4 / √((K : ℝ) * b)))
            ≤ μ.real {s | |m s.1 - T s.1| ≤ z * √(V s / ((K : ℝ) * b))}) ∧
        (V₀ ≤ v → ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {s | |m s.1 - T s.1| ≤ z * √(V s / ((K : ℝ) * b))} - (1 - α)|
            ≤ C * √(ℓ ^ 5 * (1 / √(h : ℝ))) + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        Integrable (fun s => V s - max v V₀) μ ∧ ∫ s, |V s - max v V₀| ∂μ ≤ C * (ℓ ^ 5 * (1 / √(h : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := two_more_fits.{u} hK a A₀ c₀ Cω κ₀ hc₀
  refine ⟨C, hC0, ?_⟩
  intro b h ℓ hb hℓ1 hℓ2 hh1 hh2 Z _ P _ train hmeas hbdd e R m T D v V₀ good he hR hm hT hD hv hv0 hV₀ hg1 hg2 hg3 k q hkq
    μ G H ω τ c Ĉ δ u w δ' hμ hG hδ hu hω hτ hw hc hH hδ' hĈ
  have hK0 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have h2 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    positivity
  let A : CVNet.CVArray Z K b := BlkD.ofTrain K b train hmeas
  have e0 : ∀ x k ζ, A.φ x k ∅ ζ = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ := fun x k ζ => by
    show train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k ∧ p ∉ (∅ : Finset (Fin K × Fin b))).val.map x) ζ = _
    rw [BlkD.filter_empty_eq]
  have e1 : ∀ x i B, A.loss x i B = e x B i := fun x i B => (he x B i).symm
  have e2 : ∀ x k, A.risk P x k ∅ = R x k := fun x k => by
    rw [hR]
    show ∫ ζ, A.φ x k ∅ ζ ∂P = _
    simp only [e0]
  have e3 : ∀ x, A.Rhat x = m x := fun x => by rw [hm]; simp only [CVNet.CVArray.Rhat, e1]
  have e4 : ∀ x, A.Rbar P x = T x := fun x => by rw [hT]; simp only [CVNet.CVArray.Rbar, e2]
  have e5 : ∀ x, A.Dhat x = D x := fun x => by rw [hD]; simp only [CVNet.CVArray.Dhat, e1]
  have e6 : A.s2 P = v := by rw [hv]; simp only [CVNet.CVArray.s2, e3, e4, CVNet.sampleLaw]
  have e9 : A.Dn P = V₀ := by rw [hV₀]; simp only [CVNet.CVArray.Dn, CVNet.CVArray.condVar, e0, e2, CVNet.sampleLaw]
  have bdd : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀ := fun x k B ζ => hbdd _ ζ
  have hTab : DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) :=
    { good := good
      measurable_good := hg1
      bdd := bdd
      prob := hg2
      entry := fun x hx p j B hpj hB => by rw [e1, e1]; exact (hg3 x hx B hB).1 p j hpj
      first := fun x hx k B hB a => by simp only [e1]; exact ((hg3 x hx B hB).2 k a).1
      second := fun x hx k B hB a => by simp only [e1]; exact ((hg3 x hx B hB).2 k a).2
      one_le := hℓ1
      log_le := hℓ2
      nondeg := by rw [e6]; exact hv0 }
  have hE : EqualPairs A P := equalPairs_of_train A P train e0
  have hs2 : A.Cn P = v - V₀ := by
    rw [← e6, ← e9, (CVNet.s2_decomp hK (by omega) P A bdd).1]; ring
  have RD := hC Z P b h A ℓ hb hTab hE hh1 hh2 k q hkq
  have c1 : ∀ (x : Fin K × Fin b → Z) (k q : Fin K) (B : Finset (Fin b)) (i : Fin b),
      cross A x k q B i = e x ({q} ×ˢ B) (k, i) := fun x k q B i => by
    rw [Finset.singleton_product]; exact e1 x (k, i) _
  have c0 : ∀ (x : Fin K × Fin b → Z) (k q : Fin K) (i : Fin b), cross A x k q ∅ i = e x ∅ (k, i) := fun x k q i => by
    rw [c1, Finset.product_empty]
  have e7 : ∀ s : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ), Chat A h k q s.1 s.2 = Ĉ s := fun s => by
    have a1 : pick (fun _ => (h : ℝ) / b) s.2.1 = G s := (hG s).symm
    have a2 : resp (cross A s.1 k q) (G s) = u s := funext fun i => by
      rw [hu]; simp only [resp, c0, c1, ← hδ]
    have a3 : tau A h s.1 = τ s := by rw [hτ, tau, e5]
    have a4 : sgn s.2.2.1 = ω s := (hω s).symm
    have a5 : wgt (τ s) (ω s) (u s) = w s := funext fun i => (hw s i).symm
    have a6 : cap h (w s) = c s := (hc s).symm
    have a7 : pick (prob h (w s)) s.2.2.2 = H s := by rw [hH, ← a6]; rfl
    unfold Chat
    simp only [a1, a2, a3, a4, a5, a7]
    rw [hĈ]
    unfold reading
    simp only [a2, a5, a6, c0, c1, ← hδ']
  have e8 : (CVNet.sampleLaw K b P).prod (diceLaw b) = μ := hμ.symm
  -- the interval in the two notations
  have ex : ∀ V : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → ℝ,
      Exact A P (diceLaw b) V C (ℓ ^ 5 * (1 / √(h : ℝ))) (ℓ ^ 4 / √((K : ℝ) * b)) →
      (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
        |μ.real {s | |m s.1 - T s.1| ≤ z * √(V s / ((K : ℝ) * b))} - (1 - α)|
          ≤ C * √(ℓ ^ 5 * (1 / √(h : ℝ))) + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
      Integrable (fun s => V s - v) μ ∧ ∫ s, |V s - v| ∂μ ≤ C * (ℓ ^ 5 * (1 / √(h : ℝ))) := by
    intro V HV
    obtain ⟨g1, g2, g3⟩ := HV
    simp only [e3, e4, e6, e8] at g1 g2 g3
    refine ⟨fun z α hz0 hz => ?_, g2, g3⟩
    have g4 := g1 z α ⟨hz0, hz⟩
    simp only [BlkD.interval_iff hn] at g4
    exact g4
  refine ⟨⟨?_, ?_⟩, fun V hV => ex V ?_, fun κ V hκ hV => ?_⟩
  · have g := RD.integrable
    simp only [e7, e8, hs2] at g; exact g
  · have g := RD.mean
    simp only [e7, e8, hs2] at g; exact g
  · rcases hV with hV | hV
    · have g := RD.plain
      simp only [e5, e7, ← hV] at g; exact g
    · have g := RD.range κ₀ (by linarith) le_rfl (s2_le_mul hK (by omega) A P bdd hκ₀)
      simp only [e5, e7, ranged, ← hV] at g; exact g
  · have hμκ : PriceOfTable.mu K b = κ := by rw [hκ]; exact PriceOfTable.mu_eq_count hK (by omega)
    have k0 : 0 ≤ κ := by rw [← hμκ]; exact (PriceOfTable.mu_pos hK (by omega)).le
    have k1 : κ ≤ κ₀ := by rw [← hμκ]; linarith [NetPrice.mu_le hK (by omega : 1 ≤ b)]
    have k2 : A.Cn P ≤ κ * A.Dn P := by rw [← hμκ]; exact NetPrice.Cn_le_mu_mul A P bdd e0 hK (by omega)
    refine ⟨fun z α hz0 hz => ?_, fun h0 => (ex V ?_).1, ?_, ?_⟩
    · have g := RD.safe κ k0 k1 k2 z α ⟨hz0, hz⟩
      simp only [e3, e4, e5, e7, e8, capped, ← hV, BlkD.interval_iff hn] at g; exact g
    · have g := RD.exact κ k0 k1 k2 (by rw [hs2]; linarith)
      simp only [e5, e7, capped, ← hV] at g; exact g
    · have g := RD.safe_integrable κ k0 k1 k2
      simp only [e5, e6, e7, e8, e9, capped, ← hV] at g; exact g
    · have g := RD.safe_mean κ k0 k1 k2
      simp only [e5, e6, e7, e8, e9, capped, ← hV] at g; exact g

/-- **Two more fits are enough, every definition written out.** `K` folds with `b` points each, `n = K b`. The learner may be
any rule that does not look at the order of its training points. `K` models have been trained; `D x` is the average of the
sample variances of the held-out losses inside the folds. Two more models are trained, one without a random group `G` of fold `q`
and one without a random group `H` of fold `k`, about `h` points each, where `30 log (e n) ≤ h ≤ a √n`. The number `Ĉ` read from
them estimates the part of the variance that `D` misses, with a mean error of at most `C ℓ⁵ h^{-1/2}`. With the variance
estimate `V = D + Ĉ`, or with this sum restricted to the range from `0` to `κ₀ D` for a constant `κ₀ ≥ K`, the interval
`m x ± z √(V / n)` covers the average risk of the `K` models with the nominal probability, up to the stated error, and `V` is
close to the true variance `v = n E (m - T)²` in mean. The two tuning constants `lam > 0` and `0 < θ < 1` of the second fit are
`1/10` and `9/10` by default. -/
theorem two_more_fits_spelled (K : ℕ) (hK : 2 ≤ K) (lam θ : ℝ) (hlam : 0 < lam) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (a A₀ c₀ Cω κ₀ : ℝ) (hc₀ : 0 < c₀) (hκ₀ : (K : ℝ) ≤ κ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), 2 ≤ b → 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
    -- a data point `i` is a pair (fold, position); `train S ζ` is the loss at `ζ` of the model trained on the multiset `S`
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ),
      (∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) →
      (∀ S ζ, |train S ζ| ≤ A₀) →
    ∀ (e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ) (R : (Fin K × Fin b → Z) → Fin K → ℝ)
      (m T D : (Fin K × Fin b → Z) → ℝ) (v V₀ : ℝ) (good : Set (Fin K × Fin b → Z)),
      -- `e x B i`: loss at the held-out point `i` of the model trained on the other folds without the points `B`
      (∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i)) →
      -- `R x k`: risk of the model of fold `k` at a new point
      (∀ x k, R x k = ∫ ζ, train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ ∂P) →
      -- cross-validation estimate, target, average within-fold sample variance
      (∀ x, m x = (∑ i, e x ∅ i) / ((K : ℝ) * b)) → (∀ x, T x = (∑ k, R x k) / K) →
      (∀ x, D x = (∑ k : Fin K, (∑ i : Fin b, (e x ∅ (k, i) - (∑ j : Fin b, e x ∅ (k, j)) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- true variance `v`, bounded from below, and its within-fold part `V₀`: the average variance of the loss at a new point
      (v = (K : ℝ) * b * ∫ x, (m x - T x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) → c₀ ≤ v →
      (V₀ = (∑ k : Fin K, ∫ x, ∫ ζ, (train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ - R x k) ^ 2 ∂P
        ∂Measure.pi fun _ : Fin K × Fin b => P) / K) →
      -- the data set lies in `good` with probability at least `1 - Cω / n⁸`
      MeasurableSet good → (Measure.pi fun _ : Fin K × Fin b => P).real goodᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- there, after any `2h` or fewer points have been removed, one more removal moves a held-out loss by at most `ℓ / √n`, and
      -- the tables of first-order and of second-order changes have operator norm at most `ℓ`
      (∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ 2 * h →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e x B i - e x (insert j B) i| ≤ ℓ / √((K : ℝ) * b)) ∧
        ∀ (k : Fin K) (y : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j * (e x B (k, i) - e x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), y j' *
                (e x B (k, i) - e x (insert j B) (k, i) - e x (insert j' B) (k, i) + e x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2) →
    -- the two more fits, for two different folds `k` and `q`. One outcome `s` consists of the data, a uniform number for each
    -- point of fold `q`, a fair coin, a uniform number for each point of fold `k`; all are independent
    ∀ (k q : Fin K), k ≠ q → ∀ (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ)))
      (G H : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Finset (Fin b))
      (ω τ c Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → ℝ)
      (δ u w δ' : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Fin b → ℝ),
      (μ = (Measure.pi fun _ : Fin K × Fin b => P).prod ((Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (((2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false).prod
          (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))))) →
      -- first fit: every point of fold `q` is removed with probability `h / b`. `δ` is the change of the held-out losses of
      -- fold `k`, and `u` is `δ` minus its average
      (∀ s, G s = univ.filter fun j => s.2.1 j ≤ (h : ℝ) / b) →
      (∀ s i, δ s i = e s.1 ∅ (k, i) - e s.1 ({q} ×ˢ G s) (k, i)) → (∀ s i, u s i = δ s i - (∑ j, δ s j) / b) →
      -- second fit: a fair sign `ω`, weights `w`, and the point `i` of fold `k` is removed with probability `c w i`. `δ'` is
      -- the change of the held-out losses of fold `q`
      (∀ s, ω s = if s.2.2.1 then 1 else -1) → (∀ s, τ s = lam * √((h : ℝ) / b * D s.1)) →
      (∀ s i, w s i = (√(u s i ^ 2 + τ s ^ 2) + ω s * u s i) / 2) →
      (∀ s, c s = min ((h : ℝ) / ∑ i, w s i) (θ / ⨆ i, w s i)) →
      (∀ s, H s = univ.filter fun i => s.2.2.2 i ≤ c s * w s i) →
      (∀ s j, δ' s j = e s.1 ∅ (q, j) - e s.1 ({k} ×ˢ H s) (q, j)) →
      -- the reading: scaled difference between the average of `δ'` over the points of `G` and over the other points of fold `q`
      (∀ s, Ĉ s = if G s = ∅ ∨ G s = univ then 0 else
        ω s * (2 * ((K : ℝ) - 1) / c s) * ((b : ℝ) / ((b : ℝ) - 1))
          * ((∑ j ∈ G s, δ' s j) / ((G s).card : ℝ) - (∑ j ∈ (G s)ᶜ, δ' s j) / ((G s)ᶜ.card : ℝ))) →
      -- the reading estimates the part of the true variance that the within-fold part `V₀` misses
      (Integrable (fun s => Ĉ s - (v - V₀)) μ ∧ ∫ s, |Ĉ s - (v - V₀)| ∂μ ≤ C * (ℓ ^ 5 * (1 / √(h : ℝ)))) ∧
      -- two estimates of `v`: the sum `D + Ĉ`, and this sum restricted to the range from `0` to `κ₀ D`
      ∀ V : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → ℝ,
        ((∀ s, V s = D s.1 + Ĉ s) ∨ ∀ s, V s = min (max (D s.1 + Ĉ s) 0) (κ₀ * D s.1)) →
        -- coverage of the interval `m x ± z √(V / n)`, where `z` is the normal quantile; the root of a negative number is `0`
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {s | |m s.1 - T s.1| ≤ z * √(V s / ((K : ℝ) * b))} - (1 - α)|
            ≤ C * √(ℓ ^ 5 * (1 / √(h : ℝ))) + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        -- the estimate is close to the true variance in mean
        Integrable (fun s => V s - v) μ ∧ ∫ s, |V s - v| ∂μ ≤ C * (ℓ ^ 5 * (1 / √(h : ℝ))) := by
  let : Tuning := ⟨lam, θ, hlam, hθ0, hθ1⟩
  obtain ⟨C, hC0, hC⟩ := spelled_all.{u} K hK a A₀ c₀ Cω κ₀ hc₀ hκ₀
  refine ⟨C, hC0, ?_⟩
  intro b h ℓ hb hℓ1 hℓ2 hh1 hh2 Z _ P _ train hmeas hbdd e R m T D v V₀ good he hR hm hT hD hv hv0 hV₀ hg1 hg2 hg3 k q hkq
    μ G H ω τ c Ĉ δ u w δ' hμ hG hδ hu hω hτ hw hc hH hδ' hĈ
  have g := hC b h ℓ hb hℓ1 hℓ2 hh1 hh2 Z P train hmeas hbdd e R m T D v V₀ good he hR hm hT hD hv hv0 hV₀ hg1 hg2 hg3 k q hkq
    μ G H ω τ c Ĉ δ u w δ' hμ hG hδ hu hω hτ hw hc hH hδ' hĈ
  exact ⟨g.1, g.2.1⟩

/-- **The variance estimate with a floor and a cap, every definition written out.** The setting is that of
`two_more_fits_spelled`. The variance estimate is `V = D + min (max Ĉ 0) (κ D)`, where `κ` is an explicit ratio of binomial
coefficients. The interval `m x ± z √(V / n)` covers at least with the nominal probability, up to the stated error, and exactly
with this probability if the missing part of the variance is not negative. In mean, `V` is close to the larger one of the true
variance `v` and its within-fold part `V₀`. -/
theorem two_more_fits_clipped_spelled (K : ℕ) (hK : 2 ≤ K) (lam θ : ℝ) (hlam : 0 < lam) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (a A₀ c₀ Cω : ℝ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), 2 ≤ b → 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
    -- a data point `i` is a pair (fold, position); `train S ζ` is the loss at `ζ` of the model trained on the multiset `S`
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ),
      (∀ S : Finset (Fin K × Fin b), Measurable fun q : (Fin K × Fin b → Z) × Z => train (S.val.map q.1) q.2) →
      (∀ S ζ, |train S ζ| ≤ A₀) →
    ∀ (e : (Fin K × Fin b → Z) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ) (R : (Fin K × Fin b → Z) → Fin K → ℝ)
      (m T D : (Fin K × Fin b → Z) → ℝ) (v V₀ : ℝ) (good : Set (Fin K × Fin b → Z)),
      -- `e x B i`: loss at the held-out point `i` of the model trained on the other folds without the points `B`
      (∀ x B i, e x B i = train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ i.1 ∧ p ∉ B).val.map x) (x i)) →
      -- `R x k`: risk of the model of fold `k` at a new point
      (∀ x k, R x k = ∫ ζ, train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ ∂P) →
      -- cross-validation estimate, target, average within-fold sample variance
      (∀ x, m x = (∑ i, e x ∅ i) / ((K : ℝ) * b)) → (∀ x, T x = (∑ k, R x k) / K) →
      (∀ x, D x = (∑ k : Fin K, (∑ i : Fin b, (e x ∅ (k, i) - (∑ j : Fin b, e x ∅ (k, j)) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- true variance `v`, bounded from below, and its within-fold part `V₀`: the average variance of the loss at a new point
      (v = (K : ℝ) * b * ∫ x, (m x - T x) ^ 2 ∂Measure.pi fun _ : Fin K × Fin b => P) → c₀ ≤ v →
      (V₀ = (∑ k : Fin K, ∫ x, ∫ ζ, (train ((univ.filter fun p : Fin K × Fin b => p.1 ≠ k).val.map x) ζ - R x k) ^ 2 ∂P
        ∂Measure.pi fun _ : Fin K × Fin b => P) / K) →
      -- the data set lies in `good` with probability at least `1 - Cω / n⁸`
      MeasurableSet good → (Measure.pi fun _ : Fin K × Fin b => P).real goodᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- there, after any `2h` or fewer points have been removed, one more removal moves a held-out loss by at most `ℓ / √n`, and
      -- the tables of first-order and of second-order changes have operator norm at most `ℓ`
      (∀ x ∈ good, ∀ B : Finset (Fin K × Fin b), B.card ≤ 2 * h →
        (∀ i j : Fin K × Fin b, i.1 ≠ j.1 → |e x B i - e x (insert j B) i| ≤ ℓ / √((K : ℝ) * b)) ∧
        ∀ (k : Fin K) (y : Fin K × Fin b → ℝ),
          ∑ i : Fin b, (∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j * (e x B (k, i) - e x (insert j B) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2 ∧
          ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k),
              (∑ j' ∈ univ.filter (fun j' : Fin K × Fin b => j'.1 ≠ k ∧ j' ≠ j), y j' *
                (e x B (k, i) - e x (insert j B) (k, i) - e x (insert j' B) (k, i) + e x (insert j' (insert j B)) (k, i))) ^ 2
            ≤ ℓ ^ 2 * ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), y j ^ 2) →
    -- the two more fits, for two different folds `k` and `q`. One outcome `s` consists of the data, a uniform number for each
    -- point of fold `q`, a fair coin, a uniform number for each point of fold `k`; all are independent
    ∀ (k q : Fin K), k ≠ q → ∀ (μ : Measure ((Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ)))
      (G H : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Finset (Fin b))
      (ω τ c Ĉ : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → ℝ)
      (δ u w δ' : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Fin b → ℝ),
      (μ = (Measure.pi fun _ : Fin K × Fin b => P).prod ((Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (((2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false).prod
          (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))))) →
      -- first fit: every point of fold `q` is removed with probability `h / b`. `δ` is the change of the held-out losses of
      -- fold `k`, and `u` is `δ` minus its average
      (∀ s, G s = univ.filter fun j => s.2.1 j ≤ (h : ℝ) / b) →
      (∀ s i, δ s i = e s.1 ∅ (k, i) - e s.1 ({q} ×ˢ G s) (k, i)) → (∀ s i, u s i = δ s i - (∑ j, δ s j) / b) →
      -- second fit: a fair sign `ω`, weights `w`, and the point `i` of fold `k` is removed with probability `c w i`. `δ'` is
      -- the change of the held-out losses of fold `q`
      (∀ s, ω s = if s.2.2.1 then 1 else -1) → (∀ s, τ s = lam * √((h : ℝ) / b * D s.1)) →
      (∀ s i, w s i = (√(u s i ^ 2 + τ s ^ 2) + ω s * u s i) / 2) →
      (∀ s, c s = min ((h : ℝ) / ∑ i, w s i) (θ / ⨆ i, w s i)) →
      (∀ s, H s = univ.filter fun i => s.2.2.2 i ≤ c s * w s i) →
      (∀ s j, δ' s j = e s.1 ∅ (q, j) - e s.1 ({k} ×ˢ H s) (q, j)) →
      -- the reading: scaled difference between the average of `δ'` over the points of `G` and over the other points of fold `q`
      (∀ s, Ĉ s = if G s = ∅ ∨ G s = univ then 0 else
        ω s * (2 * ((K : ℝ) - 1) / c s) * ((b : ℝ) / ((b : ℝ) - 1))
          * ((∑ j ∈ G s, δ' s j) / ((G s).card : ℝ) - (∑ j ∈ (G s)ᶜ, δ' s j) / ((G s)ᶜ.card : ℝ))) →
      -- the constant `κ` is the largest possible ratio of the missing part `v - V₀` to the within-fold part `V₀`
      ∀ (κ : ℝ) (V : (Fin K × Fin b → Z) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → ℝ),
        κ = (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (K - 2) / ((K - 1) * b).choose (K - 1) →
        (∀ s, V s = D s.1 + min (max (Ĉ s) 0) (κ * D s.1)) →
        -- the coverage of the interval `m x ± z √(V / n)` is at least nominal, up to the stated error
        (∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          1 - α - (C * √(ℓ ^ 5 * (1 / √(h : ℝ))) + C * (ℓ ^ 4 / √((K : ℝ) * b)))
            ≤ μ.real {s | |m s.1 - T s.1| ≤ z * √(V s / ((K : ℝ) * b))}) ∧
        -- if the missing part is not negative, the coverage is nominal up to the same error
        (V₀ ≤ v → ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
          |μ.real {s | |m s.1 - T s.1| ≤ z * √(V s / ((K : ℝ) * b))} - (1 - α)|
            ≤ C * √(ℓ ^ 5 * (1 / √(h : ℝ))) + C * (ℓ ^ 4 / √((K : ℝ) * b))) ∧
        -- the estimate is close in mean to the larger one of the true variance and its within-fold part
        Integrable (fun s => V s - max v V₀) μ ∧ ∫ s, |V s - max v V₀| ∂μ ≤ C * (ℓ ^ 5 * (1 / √(h : ℝ))) := by
  let : Tuning := ⟨lam, θ, hlam, hθ0, hθ1⟩
  obtain ⟨C, hC0, hC⟩ := spelled_all.{u} K hK a A₀ c₀ Cω K hc₀ le_rfl
  refine ⟨C, hC0, ?_⟩
  intro b h ℓ hb hℓ1 hℓ2 hh1 hh2 Z _ P _ train hmeas hbdd e R m T D v V₀ good he hR hm hT hD hv hv0 hV₀ hg1 hg2 hg3 k q hkq
    μ G H ω τ c Ĉ δ u w δ' hμ hG hδ hu hω hτ hw hc hH hδ' hĈ
  have g := hC b h ℓ hb hℓ1 hℓ2 hh1 hh2 Z P train hmeas hbdd e R m T D v V₀ good he hR hm hT hD hv hv0 hV₀ hg1 hg2 hg3 k q hkq
    μ G H ω τ c Ĉ δ u w δ' hμ hG hδ hu hω hτ hw hc hH hδ' hĈ
  exact g.2.2

end EchoFit
