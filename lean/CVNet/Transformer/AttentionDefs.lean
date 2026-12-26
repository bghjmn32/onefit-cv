import CVNet.Transformer.Smoothness
import CVNet.Transformer.TokenReadout
/-! # Single-head softmax attention: definition and smoothness -/

open Finset Function

namespace CVNet

/-- Parameters of the feed-forward layer and of the output layer: `B ∈ ℝ^{w × m}`, biases `β ∈
ℝ^w`, output weights `v ∈ ℝ^w`, output bias `v₀`. -/
abbrev AttIx (m w : ℕ) := (Fin w × Fin m) ⊕ Fin w ⊕ Fin w ⊕ Unit

/-- All parameters of the single-head attention network: `(W_Q, W_K, W_V)` and `(B, β, v, v₀)`. -/
abbrev AttPar (d m w : ℕ) := TPar d (Fin 3 × Fin m) (AttIx m w)
/-- The readings: `W_Q x_p, W_K x_p, W_V x_p` for every token, and `(B, β, v, v₀)`. -/
abbrev AttRd (N m w : ℕ) := TRd N (Fin 3 × Fin m) (AttIx m w)

section net
variable {N m w : ℕ}

/-- Attention scores `⟨W_Q x_p, W_K x_q⟩ / √m`. -/
noncomputable def attS (e : AttRd N m w) (p q : Fin N) : ℝ := (∑ i, e.fst (p, (0, i)) * e.fst (q, (1, i))) / √m
/-- Attention weights: softmax over `q`. -/
noncomputable def attW (e : AttRd N m w) (p q : Fin N) : ℝ := smax univ (attS e p) q
/-- The `i`-th component of the attention output `∑_q attW_{pq} W_V x_q`. -/
noncomputable def attH (e : AttRd N m w) (p : Fin N) (i : Fin m) : ℝ := ∑ q, attW e p q * e.fst (q, (2, i))
/-- Unit `a` of the feed-forward layer. -/
noncomputable def attF (e : AttRd N m w) (p : Fin N) (a : Fin w) : ℝ :=
  Real.tanh ((∑ i, e.snd (.inl (a, i)) * attH e p i) + e.snd (.inr (.inl a)))
/-- Network output (a scalar). -/
noncomputable def attOut (e : AttRd N m w) : ℝ :=
  (N : ℝ)⁻¹ * (∑ p, ∑ a, e.snd (.inr (.inr (.inl a))) * attF e p a) + e.snd (.inr (.inr (.inr ())))

section gen
variable {μ ι : Type} [Fintype μ] [Fintype ι]

theorem tok_temperate_fst (ix : Fin N × μ) : (fun e : TRd N μ ι => e.fst ix).HasTemperateGrowth :=
  ((EuclideanSpace.proj ix : EuclideanSpace ℝ (Fin N × μ) →L[ℝ] ℝ).comp
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin N × μ)) (EuclideanSpace ℝ ι))).hasTemperateGrowth

theorem tok_temperate_snd (ix : ι) : (fun e : TRd N μ ι => e.snd ix).HasTemperateGrowth :=
  ((EuclideanSpace.proj ix : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin N × μ)) (EuclideanSpace ℝ ι))).hasTemperateGrowth
end gen

theorem tok_temperate_attS (p q : Fin N) : (fun e : AttRd N m w => attS e p q).HasTemperateGrowth := by
  unfold attS
  simp only [div_eq_mul_inv]
  have h : ∀ i ∈ (univ : Finset (Fin m)),
      (fun e : AttRd N m w => e.fst (p, (0, i)) * e.fst (q, (1, i))).HasTemperateGrowth := fun i _ =>
    (tok_temperate_fst (p, (0, i))).fun_mul (tok_temperate_fst (q, (1, i)))
  exact (HasTemperateGrowth.sum h).fun_mul (HasTemperateGrowth.const _)

theorem tok_temperate_attW (p q : Fin N) : (fun e : AttRd N m w => attW e p q).HasTemperateGrowth :=
  tok_temperate_smax univ (g := fun q e => attS e p q) (fun q => tok_temperate_attS p q) q

theorem tok_temperate_attH (p : Fin N) (i : Fin m) : (fun e : AttRd N m w => attH e p i).HasTemperateGrowth := by
  have h : ∀ q ∈ (univ : Finset (Fin N)), (fun e : AttRd N m w => attW e p q * e.fst (q, (2, i))).HasTemperateGrowth :=
    fun q _ => (tok_temperate_attW p q).fun_mul (tok_temperate_fst (q, (2, i)))
  exact HasTemperateGrowth.sum h

theorem tok_temperate_attF (p : Fin N) (a : Fin w) : (fun e : AttRd N m w => attF e p a).HasTemperateGrowth := by
  have h : ∀ i ∈ (univ : Finset (Fin m)), (fun e : AttRd N m w => e.snd (.inl (a, i)) * attH e p i).HasTemperateGrowth :=
    fun i _ => (tok_temperate_snd (.inl (a, i))).fun_mul (tok_temperate_attH p i)
  have h2 := (HasTemperateGrowth.sum h).fun_add (tok_temperate_snd (N := N) (μ := Fin 3 × Fin m) (ι := AttIx m w) (.inr (.inl a)))
  exact tg_temperate_tanh.comp h2

theorem tok_temperate_attOut : (fun e : AttRd N m w => attOut e).HasTemperateGrowth := by
  have h : ∀ p ∈ (univ : Finset (Fin N)),
      (fun e : AttRd N m w => ∑ a, e.snd (.inr (.inr (.inl a))) * attF e p a).HasTemperateGrowth := fun p _ => by
    have h1 : ∀ a ∈ (univ : Finset (Fin w)),
        (fun e : AttRd N m w => e.snd (.inr (.inr (.inl a))) * attF e p a).HasTemperateGrowth := fun a _ =>
      (tok_temperate_snd (.inr (.inr (.inl a)))).fun_mul (tok_temperate_attF p a)
    exact HasTemperateGrowth.sum h1
  have h2 := ((HasTemperateGrowth.const ((N : ℝ)⁻¹)).fun_mul (HasTemperateGrowth.sum h)).fun_add
    (tok_temperate_snd (N := N) (μ := Fin 3 × Fin m) (ι := AttIx m w) (.inr (.inr (.inr ()))))
  exact h2

end net

theorem attW_explicit {N d m w : ℕ} (x : Tok N d) (θ : AttPar d m w) (p q : Fin N) :
    attW (trdL x θ) p q
      = Real.exp ((∑ i, (∑ j, θ.fst ((0, i), j) * x p j) * (∑ j, θ.fst ((1, i), j) * x q j)) / √m)
        / ∑ r, Real.exp ((∑ i, (∑ j, θ.fst ((0, i), j) * x p j) * (∑ j, θ.fst ((1, i), j) * x r j)) / √m) := by
  unfold attW smax
  rw [ite_eq_left (mem_univ q)]
  rfl

theorem attOut_explicit {N d m w : ℕ} (x : Tok N d) (θ : AttPar d m w) :
    attOut (trdL x θ) = (N : ℝ)⁻¹ * (∑ p, ∑ a, θ.snd (.inr (.inr (.inl a))) *
        Real.tanh ((∑ i, θ.snd (.inl (a, i)) * ∑ q, attW (trdL x θ) p q * ∑ j, θ.fst ((2, i), j) * x q j)
          + θ.snd (.inr (.inl a)))) + θ.snd (.inr (.inr (.inr ()))) := rfl

theorem attW_simplex {N m w : ℕ} (e : AttRd N m w) (p : Fin N) : (∀ q, 0 ≤ attW e p q) ∧ ∑ q, attW e p q = 1 :=
  ⟨fun q => tok_smax_nonneg _ _ q, tok_sum_smax ⟨p, mem_univ p⟩ _⟩

end CVNet
