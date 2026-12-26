import CVNet.Unbounded.TanhNoVarianceAssumption
/-! # Witness: the averages are normalised -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

theorem srcMean_one {K b h : ℕ} (hh : h ≤ b) : srcMean h (fun _ : Fin K → Finset (Fin b) => (1 : ℝ)) = 1 := dsg_srcMean_const hh 1

theorem signMean_one {K b : ℕ} : signMean (fun _ : Pt K b → Bool => (1 : ℝ)) = 1 := dsg_signMean_const 1

/-- Data law of the witness: `x ~ N(0, I_d)`, `y = sin⟨u, x⟩ + ε`, with `ε ~ N(0, 1)` independent
of `x`. -/
noncomputable def auditLaw {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : Measure (Sq d) :=
  regLaw (fun _ : Fin 1 => u) (fun t => Real.sin (t 0)) 1

theorem measurable_auditF : Measurable fun t : Fin 1 → ℝ => Real.sin (t 0) :=
  Real.measurable_sin.comp (measurable_pi_apply 0)

theorem isProb_audit {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (auditLaw u) := isProb_reg measurable_auditF

theorem audit_fst {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : (auditLaw u).map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
  regLaw_fst measurable_auditF

theorem netSq_unbounded {d m H K b : ℕ} (q : HistHP d m H K b) (T : ℕ) (x : Pt K b → Sq d) (k : Fin K) (B : Finset (Pt K b)) (M : ℝ) :
    ∃ ζ : Sq d, M ≤ ((netSq q).toCV T).φ x k B ζ := by
  set c : ℝ := netOut (rdL d m H 0 ((netSq q).theta x k B T)) with hc
  refine ⟨(0, c + (|M| + 1)), ?_⟩
  show M ≤ (c + (|M| + 1) - c) ^ 2
  have h1 := le_abs_self M
  have h2 := abs_nonneg M
  nlinarith

theorem audit_nonvacuous (K T m : ℕ) (hK : 2 ≤ K) (lr : ℝ) :
    (∃ κ : ConstP, ∃ _hK : κ.K = K, κ.T = T ∧ ∀ b : ℕ, 2 ≤ b → ∀ (u : EuclideanSpace ℝ (Fin (κ.K * b))) (init : Fin κ.K → Par (κ.K * b) m 0),
      (∀ k, ‖init k‖ ≤ 1) → IsProbabilityMeasure (auditLaw u) ∧
        LHypR (netSq (gdHist (b := b) init lr)) (auditLaw u) (fun z => z.2) κ.T κ.A κ.C₀ κ.C κ.c κ.Cp ∧
        2 ≤ ((netSq (gdHist (b := b) init lr)).toCV κ.T).s2 (auditLaw u) ∧
        ∀ x k B M, ∃ ζ, M ≤ ((netSq (gdHist (b := b) init lr)).toCV κ.T).φ x k B ζ) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ, 2 ≤ b → ∀ (u : EuclideanSpace ℝ (Fin (K * b))) (init : Fin K → Par (K * b) m 0),
      (∀ k, ‖init k‖ ≤ 1) → ∀ h : ℕ, 1 ≤ h → h ≤ b →
        ReadRad ((netSq (gdHist (b := b) init lr)).toCV T) (auditLaw u) ((netSq (gdHist (b := b) init lr)).dfold T) h
          (C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b)))) ∧
    (∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ b : ℕ, N ≤ b →
      ∀ (u : EuclideanSpace ℝ (Fin (K * b))) (init : Fin K → Par (K * b) m 0), (∀ k, ‖init k‖ ≤ 1) →
        BarsOK ((netSq (gdHist (b := b) init lr)).toCV T) (auditLaw u) ((netSq (gdHist (b := b) init lr)).dfold T) τ z α η) := by
  have hf := measurable_auditF
  have hG : ∀ t : Fin 1 → ℝ, |Real.sin (t 0)| ≤ 1 := fun t => Real.abs_sin_le_one _
  have hd : ∀ b : ℕ, ((K * b : ℕ) : ℝ) ≤ 1 * ((K : ℝ) * b) := fun b => by push_cast; linarith
  set My : ℕ → ℝ := fun q => 2 ^ q * ((1 : ℝ) ^ q + ∫ t, |t| ^ q ∂gaussianReal 0 1) with hMy
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨κ, hKκ, hTκ, hyp⟩ := netSq_inst K T m 0 hK (max |lr| 1) 1 2 one_pos two_pos My
    subst hKκ
    refine ⟨κ, rfl, hTκ, fun b hb u init hi => ?_⟩
    subst hTκ
    have hP := isProb_audit u
    have hq : (gdHist (b := b) init lr).Bdd κ.T (max |lr| 1) 1 := gdHist_bdd init lr κ.T hi
    refine ⟨hP, hyp b _ hb (hd b) (auditLaw u) (subGx_of_gauss (audit_fst u)) (reg_mom hf hG) _ hq, ?_, fun x k B M =>
      netSq_unbounded _ _ x k B M⟩
    have h := netSq_s2_ge (u := fun _ : Fin 1 => u) (v := 1) κ.T hK hb hf hG (gdHist (b := b) init lr) hq
    refine le_trans (le_of_eq ?_) h
    norm_num
  · intro ε hε
    obtain ⟨C, hC0, hC⟩ := (tanh_network_squared K T m 0 hK (max |lr| 1) 1 2 one_pos two_pos My).1 ε hε
    refine ⟨C, hC0, fun b hb u init hi h h1 h2 => ?_⟩
    have hP := isProb_audit u
    exact (hC b _ hb (hd b) (auditLaw u) (subGx_of_gauss (audit_fst u)) (reg_mom hf hG) (gdHist init lr) (gdHist_bdd init lr T hi)).2 h h1 h2
  · intro z α hz τ hτ η hη
    obtain ⟨N, hN⟩ := two_layer_tanh_squared_noise K T m hK lr 1 1 1 (v := 1) one_pos hz hτ hη
    exact ⟨N, fun b hb u init hi => hN b _ 1 hb (hd b) (fun _ => u) _ hf hG init hi⟩

end CVNet
