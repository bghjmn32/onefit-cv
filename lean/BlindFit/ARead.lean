import BlindFit.Iface
/-! # The reading from two more fits, written with the losses and the random numbers -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace BlindFit.BlkA
variable {N K b : ℕ}

/-- The two extra fits, written with the losses `e`. -/
theorem reading_spelled (G : Tab N) {n C₀ : ℝ} {PX : Measure (Fin K × Fin b → Fin N)} (hn : n = (K : ℝ) * b)
    (hPX : PX = CVNet.sampleLaw K b (unifPt N))
    {e : (Fin N → Fin N → ℝ) → (Fin K × Fin b → Fin N) → Finset (Fin K × Fin b) → Fin K × Fin b → ℝ}
    {D C : (Fin N → Fin N → ℝ) → ℝ}
    (he : ∀ G x B i, e G x B i = (look K b G).loss x i B)
    (hD : ∀ G, D G = (look K b G).Dn (unifPt N)) (hC : ∀ G, C G = (look K b G).Cn (unifPt N))
    (H2 : ∀ k q : Fin K, k ≠ q → ∀ t : ℝ, 0 < t → ((CVNet.sampleLaw K b (unifPt N)).prod (EchoFit.diceLaw b)).real
        {s | t < |EchoFit.Chat (look K b G) (Nat.sqrt b) k q s.1 s.2 / (look K b G).Dhat s.1
          - (look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N)|}
      ≤ C₀ * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ) * (1 + 1 / t)) :
    ∀ k q : Fin K, k ≠ q → ∀ (h : ℕ) (μ : Measure ((Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ)))
      (Dh : (Fin K × Fin b → Fin N) → ℝ) (S H : (Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Finset (Fin b))
      (ω τ c Ch : (Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → ℝ)
      (δ u w δ' : (Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ) → Fin b → ℝ),
      h = Nat.sqrt b →
      (μ = PX.prod ((Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (((2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false).prod
          (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))))) →
      -- `Dh x`: average of the sample variances of the held-out losses inside the folds
      (∀ x, Dh x = (∑ k : Fin K, (∑ i : Fin b, (e G x ∅ (k, i) - (∑ j : Fin b, e G x ∅ (k, j)) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
      -- first extra fit, the model of fold `k` without a random group `S` of fold `q`: every point is removed with probability `h / b`.
      -- `δ` is the change of the held-out losses of fold `k`, and `u` is `δ` minus its average
      (∀ s, S s = univ.filter fun j => s.2.1 j ≤ (h : ℝ) / b) →
      (∀ s i, δ s i = e G s.1 ∅ (k, i) - e G s.1 ({q} ×ˢ S s) (k, i)) → (∀ s i, u s i = δ s i - (∑ j, δ s j) / b) →
      -- second extra fit, the model of fold `q` without a random group `H` of fold `k`: a fair sign `ω`, weights `w`, and the point `i`
      -- is removed with probability `c w i`. `δ'` is the change of the held-out losses of fold `q`
      (∀ s, ω s = if s.2.2.1 then 1 else -1) → (∀ s, τ s = √((h : ℝ) / b * Dh s.1) / 10) →
      (∀ s i, w s i = (√(u s i ^ 2 + τ s ^ 2) + ω s * u s i) / 2) →
      (∀ s, c s = min ((h : ℝ) / ∑ i, w s i) (9 / 10 / ⨆ i, w s i)) →
      (∀ s, H s = univ.filter fun i => s.2.2.2 i ≤ c s * w s i) →
      (∀ s j, δ' s j = e G s.1 ∅ (q, j) - e G s.1 ({k} ×ˢ H s) (q, j)) →
      -- the reading: scaled difference between the average of `δ'` over the points of `S` and over the other points of fold `q`
      (∀ s, Ch s = if S s = ∅ ∨ S s = univ then 0 else
        ω s * (2 * ((K : ℝ) - 1) / c s) * ((b : ℝ) / ((b : ℝ) - 1))
          * ((∑ j ∈ S s, δ' s j) / ((S s).card : ℝ) - (∑ j ∈ (S s)ᶜ, δ' s j) / ((S s)ᶜ.card : ℝ))) →
      -- the quotient `Ch / Dh` is close to `C G / D G`
      ∀ t : ℝ, 0 < t → μ.real {s | t < |Ch s / Dh s.1 - C G / D G|}
        ≤ C₀ * Real.log (Real.exp 1 * n) ^ 3 / (b : ℝ) ^ (1 / 4 : ℝ) * (1 + 1 / t) := by
  intro k q hkq h μ Dh S H ω τ c Ch δ u w δ' hh hμ hDh hS hδ hu hω hτ hw hc hH' hδ' hCh t ht
  subst hh hn hPX
  have h4 := H2 k q hkq t ht
  set A := look K b G with hA
  have he' : ∀ x B i, e G x B i = A.loss x i B := he G
  simp only [he'] at hDh hδ hδ'
  have c1 : ∀ (x : Fin K × Fin b → Fin N) (k q : Fin K) (B : Finset (Fin b)) (i : Fin b),
      EchoFit.cross A x k q B i = A.loss x (k, i) ({q} ×ˢ B) := fun x k q B i => by
    rw [Finset.singleton_product]; rfl
  have c0 : ∀ (x : Fin K × Fin b → Fin N) (k q : Fin K) (i : Fin b), EchoFit.cross A x k q ∅ i = A.loss x (k, i) ∅ :=
    fun x k q i => by rw [c1, Finset.product_empty]
  have e5 : ∀ x, A.Dhat x = Dh x := fun x => (hDh x).symm
  have e7 : ∀ s : (Fin K × Fin b → Fin N) × (Fin b → ℝ) × Bool × (Fin b → ℝ), EchoFit.Chat A (Nat.sqrt b) k q s.1 s.2 = Ch s := by
    intro s
    have a1 : EchoFit.pick (fun _ => (Nat.sqrt b : ℝ) / b) s.2.1 = S s := (hS s).symm
    have a2 : EchoFit.resp (EchoFit.cross A s.1 k q) (S s) = u s := funext fun i => by
      rw [hu]; simp only [EchoFit.resp, c0, c1, hδ]
    -- the library may write the smoothing scale as a quotient by `10` or as a product with `1 / 10`
    have a3 : EchoFit.tau A (Nat.sqrt b) s.1 = τ s := by
      rw [hτ, ← e5]; apply_rules (transparency := .default) [rfl, one_div_mul_eq_div]
    have a4 : EchoFit.sgn s.2.2.1 = ω s := (hω s).symm
    have a5 : EchoFit.wgt (τ s) (ω s) (u s) = w s := funext fun i => (hw s i).symm
    have a6 : EchoFit.cap (Nat.sqrt b) (w s) = c s := (hc s).symm
    have a7 : EchoFit.pick (EchoFit.prob (Nat.sqrt b) (w s)) s.2.2.2 = H s := by rw [hH', ← a6]; rfl
    unfold EchoFit.Chat
    simp only [a1, a2, a3, a4, a5, a7]
    rw [hCh]
    unfold EchoFit.reading
    simp only [a2, a5, a6, c0, c1, hδ']
  have e8 : (CVNet.sampleLaw K b (unifPt N)).prod (EchoFit.diceLaw b) = μ := hμ.symm
  rw [hD, hC]
  simp only [e5, e7, e8] at h4
  exact h4

end BlindFit.BlkA
