import PriceLean.BridgePop
/-! # The bridge learner: exact `D`, `C` and joint law -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

/-- `a u_p - τ² u_p mean_S u`. -/
noncomputable def uZ (K b : ℕ) (π : RPar) (u : Pt K b → ℝ) (p : Pt K b) : ℝ :=
  twoBody K b (fun x => π.a * x) (fun x y => π.τ ^ 2 * (x * y)) u p

lemma degen_uZ (π : RPar) : Degen (gaussianReal 0 1) (fun x => π.a * x) (fun x y => π.τ ^ 2 * (x * y)) where
  A2 := (memLp_id_gaussianReal 2).const_mul _
  A0 := by rw [integral_const_mul]; simp
  k2 := (memLp_tensor (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)).const_mul _
  symm x y := by ring
  k0 y := by rw [integral_const_mul, integral_mul_const]; simp

lemma uZ_eq (π : RPar) (u : Pt K b → ℝ) (p : Pt K b) : uZ K b π u p = π.a * u p + π.τ ^ 2 * quadV K b u p := by
  unfold uZ quadV twoBody
  rw [← Finset.mul_sum]; ring

lemma uZ_memLp (π : RPar) (p : Pt K b) : MemLp (fun u => uZ K b π u p) 2 (stdG (Pt K b)) := by
  simp only [uZ_eq]
  exact ((stdG_memLp p).const_mul _).add ((quadV_memLp p).const_mul _)

lemma uZ_mean (π : RPar) (p : Pt K b) : ∫ u, uZ K b π u p ∂stdG (Pt K b) = 0 := by
  simp only [uZ_eq]
  rw [integral_add (((stdG_memLp p).integrable one_le_two).const_mul _)
    (((quadV_memLp p).integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul, stdG_mean, quadV_mean]
  simp

lemma measurable_uZ (π : RPar) : Measurable (uZ K b π) := by
  refine Measurable.of_eval fun p => ?_
  unfold uZ twoBody; fun_prop

lemma uZ_k2 (π : RPar) : ∫ q : ℝ × ℝ, (π.τ ^ 2 * (q.1 * q.2)) ^ 2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = π.τ ^ 4 := by
  have : ∀ q : ℝ × ℝ, (π.τ ^ 2 * (q.1 * q.2)) ^ 2 = π.τ ^ 4 * (q.1 * q.2) ^ 2 := fun q => by ring
  simp only [this]
  rw [integral_const_mul, degen_mul_sq, mul_one]

lemma uZ_sq (hK : 2 ≤ K) (hb : 1 ≤ b) (π : RPar) (p : Pt K b) :
    ∫ u, uZ K b π u p * uZ K b π u p ∂stdG (Pt K b) = π.a ^ 2 + π.τ ^ 4 / (((K - 1) * b : ℕ) : ℝ) := by
  have h := (degen_uZ π).sq hK hb p
  rw [uZ_k2] at h
  have e : ∫ z, (π.a * z) ^ 2 ∂gaussianReal 0 1 = π.a ^ 2 := by
    simp only [mul_pow]; rw [integral_const_mul, integral_sq_gauss, mul_one]
  rw [e] at h
  simp only [pow_two (twoBody K b _ _ _ p)] at h
  exact h

lemma uZ_cross (π : RPar) {p q : Pt K b} (hpq : p.1 ≠ q.1) :
    ∫ u, uZ K b π u p * uZ K b π u q ∂stdG (Pt K b) = π.τ ^ 4 / (((K - 1) * b : ℕ) : ℝ) ^ 2 := by
  have h := (degen_uZ π).cross hpq
  rw [uZ_k2] at h
  exact h

section Pop
variable (hK : 2 ≤ K) (hb : 1 ≤ b) {s : ℕ} (hs : Odd s) (π : RPar) (hτ : π.τ ≠ 0) (hlam : 0 ≤ π.lam) {m : ℕ} (hm : 1 ≤ m)
include hK hb hs hτ hlam hm

lemma bresid (ω : Pt K b → Option (Option (Fin m)) → ℝ) (p : Pt K b) :
    resid (bridge s _) (bpop K b s π m) (fun p => rpoint (bpar K b s m π) m (ω p)) p
      = (kernX (brV K b s) π.lam m (fun q j => ω q (some (some j))) p + π.r0 * ω p (some none))
        + uZ K b π (fun q => ω q none) p := by
  unfold resid
  rw [btable hK hb hs π hτ hlam hm, bfold hK hb π hτ]
  unfold rbase rnuis uZ twoBody
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem bresid_mul (p q : Pt K b) :
    ∫ x, resid (bridge s _) (bpop K b s π m) x p * resid (bridge s _) (bpop K b s π m) x q ∂sampleLaw K b (bpop K b s π m)
      = π.lam ^ 2 * brS K b (brC K s) p q + (if p = q then π.r0 ^ 2 else 0)
        + ∫ u, uZ K b π u p * uZ K b π u q ∂stdG (Pt K b) := by
  have kn := kern_brV hK hb s
  have mr : ∀ p, Measurable fun x : Pt K b → ℝ × (Option (Fin m) → ℝ) =>
      resid (bridge s _) (bpop K b s π m) x p := fun p =>
    ((measurable_pi_apply p).comp (measurable_bridge_table s)).sub
      (measurable_foldRisk_gen hb (measurable_bridge_table s) p.1)
  have mR : Measurable fun (ω : Pt K b → Option (Option (Fin m)) → ℝ) p => rpoint (bpar K b s m π) m (ω p) :=
    Measurable.of_eval fun p => (measurable_rpoint _ m).comp (measurable_pi_apply p)
  have e0 : sampleLaw K b (bpop K b s π m) = (gaussCoord (Pt K b) (Option (Option (Fin m)))).map
      fun ω p => rpoint (bpar K b s m π) m (ω p) := sampleLaw_rpop _ m
  have mm : Measurable fun x : Pt K b → ℝ × (Option (Fin m) → ℝ) =>
      resid (bridge s _) (bpop K b s π m) x p * resid (bridge s _) (bpop K b s π m) x q := (mr p).mul (mr q)
  rw [e0, integral_map mR.aemeasurable mm.aestronglyMeasurable]
  simp only [bresid hK hb hs π hτ hlam hm]
  have sp := opt_split2 (ι := Pt K b) (κ := Fin m)
  have mX : ∀ p, Measurable fun t : Pt K b → Fin m → ℝ => kernX (brV K b s) π.lam m t p := fun p =>
    (measurable_pi_apply p).comp (measurable_genLaw kn.meas π.lam m)
  have mG : ∀ p, Measurable fun x : ((Pt K b → Fin m → ℝ) × (Pt K b → ℝ)) × (Pt K b → ℝ) =>
      (kernX (brV K b s) π.lam m x.1.1 p + π.r0 * x.1.2 p) + uZ K b π x.2 p := fun p =>
    (((mX p).comp (measurable_fst.comp measurable_fst)).add (by fun_prop)).add
      (((measurable_pi_apply p).comp (measurable_uZ π)).comp measurable_snd)
  have e1 := integral_map (μ := gaussCoord (Pt K b) (Option (Option (Fin m)))) sp.measurable.aemeasurable
    (f := fun x : ((Pt K b → Fin m → ℝ) × (Pt K b → ℝ)) × (Pt K b → ℝ) =>
      ((kernX (brV K b s) π.lam m x.1.1 p + π.r0 * x.1.2 p) + uZ K b π x.2 p)
      * ((kernX (brV K b s) π.lam m x.1.1 q + π.r0 * x.1.2 q) + uZ K b π x.2 q))
    ((mG p).mul (mG q)).aestronglyMeasurable
  rw [sp.map_eq] at e1
  refine e1.symm.trans ?_
  have X2 := fun p => kernX_memLp kn π.lam m p
  have X0 := fun p => kernX_mean kn π.lam m p
  have Y2 : ∀ p : Pt K b, MemLp (fun ξ : Pt K b → ℝ => π.r0 * ξ p) 2 (stdG (Pt K b)) := fun p => (stdG_memLp p).const_mul _
  have Y0 : ∀ p : Pt K b, ∫ ξ : Pt K b → ℝ, π.r0 * ξ p ∂stdG (Pt K b) = 0 := fun p => by
    rw [integral_const_mul, stdG_mean, mul_zero]
  have F2 : ∀ p, MemLp (fun x : (Pt K b → Fin m → ℝ) × (Pt K b → ℝ) =>
      kernX (brV K b s) π.lam m x.1 p + π.r0 * x.2 p) 2 ((gaussCoord (Pt K b) (Fin m)).prod (stdG (Pt K b))) := fun p =>
    ((X2 p).comp_fst _).add ((Y2 p).comp_snd _)
  have F0 : ∀ p, ∫ x : (Pt K b → Fin m → ℝ) × (Pt K b → ℝ), (kernX (brV K b s) π.lam m x.1 p + π.r0 * x.2 p)
      ∂((gaussCoord (Pt K b) (Fin m)).prod (stdG (Pt K b))) = 0 := fun p => by
    have i1 : Integrable (fun x : (Pt K b → Fin m → ℝ) × (Pt K b → ℝ) => kernX (brV K b s) π.lam m x.1 p)
      ((gaussCoord (Pt K b) (Fin m)).prod (stdG (Pt K b))) := ((X2 p).integrable one_le_two).comp_fst _
    have i2 : Integrable (fun x : (Pt K b → Fin m → ℝ) × (Pt K b → ℝ) => π.r0 * x.2 p)
      ((gaussCoord (Pt K b) (Fin m)).prod (stdG (Pt K b))) := ((Y2 p).integrable one_le_two).comp_snd _
    rw [integral_add i1 i2, integral_fun_fst (fun t => kernX (brV K b s) π.lam m t p),
      integral_fun_snd (fun ξ : Pt K b → ℝ => π.r0 * ξ p), X0, Y0]
    simp
  rw [two_sum (F2 p) (F2 q) (uZ_memLp π p) (uZ_memLp π q) (F0 p) (F0 q),
    two_sum (X2 p) (X2 q) (Y2 p) (Y2 q) (X0 p) (X0 q), kernX_mul kn π.lam hm]
  congr 2
  have : ∀ ξ : Pt K b → ℝ, π.r0 * ξ p * (π.r0 * ξ q) = π.r0 ^ 2 * (ξ p * ξ q) := fun ξ => by ring
  simp only [this]
  rw [integral_const_mul, stdG_mul]
  split_ifs <;> simp

theorem bpop_Dn : Dn K b (bridge s _) (bpop K b s π m)
    = π.r0 ^ 2 + π.a ^ 2 + (π.τ ^ 4 + π.lam ^ 2) / (((K - 1) * b : ℕ) : ℝ) := by
  have hn : (K : ℝ) * b ≠ 0 := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  unfold Dn
  simp only [pow_two (resid _ _ _ _), bresid_mul hK hb hs π hτ hlam hm, uZ_sq hK hb, brS, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_div_cancel_left₀ _ hn]
  ring

theorem bpop_Cn : Cn K b (bridge s _) (bpop K b s π m)
    = (π.τ ^ 4 + brC K s * π.lam ^ 2) / (((K - 1) * b : ℕ) : ℝ) := by
  have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := (bL_pos hK hb).ne'
  have hn : (K : ℝ) * b ≠ 0 := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  unfold Cn
  have e : ∀ p : Pt K b, (∑ q : Pt K b, if p.1 = q.1 then 0
      else ∫ x, resid (bridge s _) (bpop K b s π m) x p * resid (bridge s _) (bpop K b s π m) x q
        ∂sampleLaw K b (bpop K b s π m)) = (π.τ ^ 4 + brC K s * π.lam ^ 2) / (((K - 1) * b : ℕ) : ℝ) := by
    intro p
    have e1 : ∀ q : Pt K b, (if p.1 = q.1 then 0
        else ∫ x, resid (bridge s _) (bpop K b s π m) x p * resid (bridge s _) (bpop K b s π m) x q
          ∂sampleLaw K b (bpop K b s π m))
        = if q.1 ≠ p.1 then (π.τ ^ 4 + brC K s * π.lam ^ 2) / (((K - 1) * b : ℕ) : ℝ) ^ 2 else 0 := by
      intro q
      by_cases hq : p.1 = q.1
      · simp [hq]
      · have hne : ¬ p = q := fun h => hq (by rw [h])
        rw [ite_eq_right hq, ite_eq_left (fun hh => hq hh.symm), bresid_mul hK hb hs π hτ hlam hm, uZ_cross π hq]
        unfold brS
        simp only [hne, hq, ite_false]
        ring
    simp only [e1]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := card_outFold (b := b) p.1
    unfold outFold at this
    rw [this]
    field_simp
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_div_cancel_left₀ _ hn]

theorem bjoint_eq : jointLaw K b (bridge s _) (bpop K b s π m)
      = mixJoint π (smear π.r0 (genLaw (brV K b s) π.lam m)) fun u p => rbase K b π u p + rnuis K b π u p := by
  have ms : Measurable fun (u : Pt K b → ℝ) p => rbase K b π u p + rnuis K b π u p :=
    (measurable_rbase π).add (measurable_rnuis π)
  have mW := measurable_genLaw (measurable_brV (K := K) (b := b) s) π.lam m
  have mJ : Measurable fun x : Pt K b → ℝ × (Option (Fin m) → ℝ) =>
      (lossTable (bridge s _) x, Rbar (bridge s _) (bpop K b s π m) x) :=
    (measurable_bridge_table s).prodMk (measurable_Rbar_gen hb (measurable_bridge_table s))
  have mR : Measurable fun (ω : Pt K b → Option (Option (Fin m)) → ℝ) p => rpoint (bpar K b s m π) m (ω p) :=
    Measurable.of_eval fun p => (measurable_rpoint _ m).comp (measurable_pi_apply p)
  have sp := opt_split2 (ι := Pt K b) (κ := Fin m)
  have i := isProb_genLaw (measurable_brV (K := K) (b := b) s) π.lam m
  have e1 : smear π.r0 (genLaw (brV K b s) π.lam m) = ((gaussCoord (Pt K b) (Fin m)).prod (stdG (Pt K b))).map
      fun q p => π.lam * ((√(m : ℝ))⁻¹ * ∑ j, brV K b s (fun q' => q.1 q' j) p) + π.r0 * q.2 p := by
    unfold smear genLaw
    have := Measure.map_prod_map (gaussCoord (Pt K b) (Fin m)) (stdG (Pt K b)) mW measurable_id
    rw [Measure.map_id] at this
    rw [this, Measure.map_map (measurable_smear _) (mW.prodMap measurable_id)]
    rfl
  have mN : Measurable fun (q : (Pt K b → Fin m → ℝ) × (Pt K b → ℝ)) p =>
      π.lam * ((√(m : ℝ))⁻¹ * ∑ j, brV K b s (fun q' => q.1 q' j) p) + π.r0 * q.2 p :=
    (measurable_smear π.r0).comp (mW.prodMap measurable_id)
  have e0 : sampleLaw K b (bpop K b s π m) = (gaussCoord (Pt K b) (Option (Option (Fin m)))).map
      fun ω p => rpoint (bpar K b s m π) m (ω p) := sampleLaw_rpop _ m
  unfold jointLaw mixJoint
  rw [e0, Measure.map_map mJ mR, e1]
  have := Measure.map_prod_map ((gaussCoord (Pt K b) (Fin m)).prod (stdG (Pt K b))) (stdG (Pt K b)) mN measurable_id
  rw [Measure.map_id] at this
  rw [this, Measure.map_map (measurable_mix π ms) (mN.prodMap measurable_id), ← sp.map_eq,
    Measure.map_map ((measurable_mix π ms).comp (mN.prodMap measurable_id)) sp.measurable]
  congr 1
  funext ω
  refine Prod.ext (funext fun p => ?_) ?_
  · exact btable hK hb hs π hτ hlam hm ω p
  · exact bRbar hK hb π hτ ω

end Pop

end PriceOfTable
