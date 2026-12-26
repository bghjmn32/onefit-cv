import PriceLean.LimitPair
import PriceLean.BridgePrice
/-! # Ideal models: linear terms and a power kernel -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b m : ℕ}

/-- The loss table of the ideal model. -/
noncomputable def idTab (s : ℕ) (π : RPar) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (p : Pt K b) : ℝ :=
  rbase K b π (fun q => ω q none) p
    + (kernX (brV K b s) π.lam m (fun q j => ω q (some (some j))) p + π.r0 * ω p (some none))

/-- The fold risks of the ideal model. -/
noncomputable def idRk (π : RPar) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (k : Fin K) : ℝ :=
  π.θ - π.κ * ((∑ a ∈ outFold K b k, ω a none) / (((K - 1) * b : ℕ) : ℝ))

/-- A smooth family that is the ideal model at `ε = 0`. -/
structure NearId (s : ℕ) (π : RPar) (T : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Pt K b → ℝ)
    (R : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Fin K → ℝ) : Prop where
  tab : ∀ p, Tame fun ε ω => T ε ω p
  risk : ∀ k, Tame fun ε ω => R ε ω k
  tab0 : ∀ ω p, T 0 ω p = idTab s π ω p
  risk0 : ∀ ω k, R 0 ω k = idRk π ω k

variable {s : ℕ} {π : RPar} {T : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Pt K b → ℝ}
  {R : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Fin K → ℝ}

lemma idRk_mean (hK : 2 ≤ K) (hb : 1 ≤ b) (π : RPar) (ω : Pt K b → Option (Option (Fin m)) → ℝ) :
    (∑ k, idRk π ω k) / K = rtarget K b π fun q => ω q none := by
  have hK1 : (((K - 1 : ℕ) : ℝ)) ≠ 0 := by
    have : 0 < K - 1 := by omega
    exact_mod_cast this.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  unfold rtarget idRk
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_div, sum_outFold]
  push_cast
  field_simp

namespace NearId

lemma tar (h : NearId s π T R) : Tame fun ε ω => tarOf R ε ω :=
  (Tame.sum Finset.univ fun k => h.risk k).div_const (K : ℝ)

lemma tar0 (h : NearId s π T R) (hK : 2 ≤ K) (hb : 1 ≤ b) (ω : Pt K b → Option (Option (Fin m)) → ℝ) :
    tarOf R 0 ω = rtarget K b π fun q => ω q none := by
  unfold tarOf
  simp only [h.risk0]
  exact idRk_mean hK hb π ω

lemma smooth_c (h : NearId s π T R) :
    ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => lcS π R q.1 q.2 :=
  (h.tar.at_zero.smooth.sub h.tar.smooth).div_const _

lemma smooth_sh (h : NearId s π T R) :
    ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => lcSh π R q.1 q.2 := by
  refine contDiff_pi.2 fun p => contDiff_pi.2 fun c => ?_
  cases c with
  | none => exact (Tame.coord p none).smooth.add h.smooth_c
  | some c' => exact (Tame.coord p (some c')).smooth

lemma smooth_T (h : NearId s π T R) :
    ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => lcT π T R q.1 q.2 := by
  refine contDiff_pi.2 fun p => contDiff_pi.2 fun c => ?_
  cases c with
  | none => exact (Tame.coord p none).smooth.add h.smooth_c
  | some c' =>
    cases c' with
    | none =>
      have h1 : ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => T 0 (lcSh π R q.1 q.2) p :=
        ContDiff.comp (g := fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => T q.1 q.2 p)
          (f := fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => ((0 : ℝ), lcSh π R q.1 q.2))
          (h.tab p).smooth (contDiff_const.prodMk h.smooth_sh)
      show ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) =>
        q.2 p (some none) + (T q.1 q.2 p - T 0 (lcSh π R q.1 q.2) p) / π.r0
      exact (Tame.coord p (some none)).smooth.add (((h.tab p).smooth.sub h1).div_const _)
    | some j =>
      show ContDiff ℝ 1 fun q : ℝ × (Pt K b → Option (Option (Fin m)) → ℝ) => q.2 p (some (some j))
      exact (Tame.coord p (some (some j))).smooth

lemma tab_T (h : NearId s π T R) (hr : π.r0 ≠ 0) (ε : ℝ) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (p : Pt K b) :
    T 0 (lcT π T R ε ω) p = T ε ω p := by
  have e : T 0 (lcT π T R ε ω) p = T 0 (lcSh π R ε ω) p
      + π.r0 * (lcT π T R ε ω p (some none) - lcSh π R ε ω p (some none)) := by
    rw [h.tab0, h.tab0]
    have e1 : (fun q => lcT π T R ε ω q none) = fun q => lcSh π R ε ω q none := rfl
    have e2 : (fun (q : Pt K b) (j : Fin m) => lcT π T R ε ω q (some (some j)))
        = fun q j => lcSh π R ε ω q (some (some j)) := rfl
    unfold idTab
    rw [e1, e2]; ring
  rw [e]
  simp only [lcT]
  have : lcSh π R ε ω p (some none) = ω p (some none) := rfl
  rw [this]
  field_simp
  ring

lemma tar_T (h : NearId s π T R) (hK : 2 ≤ K) (hb : 1 ≤ b) (hκ : π.κ ≠ 0) (ε : ℝ)
    (ω : Pt K b → Option (Option (Fin m)) → ℝ) : tarOf R 0 (lcT π T R ε ω) = tarOf R ε ω := by
  have hn : (K : ℝ) * b ≠ 0 := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  have h0 := fun ω => h.tar0 hK hb ω
  have h1 : rtarget K b π (fun q => lcT π T R ε ω q none) = rtarget K b π (fun q => ω q none) - π.κ * lcS π R ε ω := by
    unfold rtarget
    simp only [lcT]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [h0, h1, ← h0, lcS]
  field_simp
  ring

lemma measurable_pair (h : NearId s π T R) (ε : ℝ) : Measurable fun ω : Pt K b → Option (Option (Fin m)) → ℝ =>
    ((T ε ω, tarOf R ε ω) : (Pt K b → ℝ) × ℝ) :=
  (Measurable.of_eval fun p => ((h.tab p).continuous ε).measurable).prodMk (h.tar.continuous ε).measurable

attribute [local irreducible] tarOf lcT in
theorem law_near (h : NearId s π T R) (hK : 2 ≤ K) (hb : 1 ≤ b) (hr : π.r0 ≠ 0) (hκ : π.κ ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), TVLe (lawOf T R ε) (lawOf T R 0) η := by
  have hp := perturb_gauss (ι := Pt K b) (κ := Option (Option (Fin m))) (T := lcT π T R) h.smooth_T lcT_zero hη
  refine hp.mono fun ε h1 => ?_
  have h' := h1.map (h.measurable_pair 0)
  have cT : Continuous (lcT π T R ε) :=
    h.smooth_T.continuous.comp (by fun_prop : Continuous fun ω : Pt K b → Option (Option (Fin m)) → ℝ => (ε, ω))
  rw [Measure.map_map (h.measurable_pair 0) cT.measurable] at h'
  have e : (fun ω : Pt K b → Option (Option (Fin m)) → ℝ => ((T 0 ω, tarOf R 0 ω) : (Pt K b → ℝ) × ℝ))
      ∘ lcT π T R ε = fun ω => (T ε ω, tarOf R ε ω) := by
    funext ω
    have k1 : T 0 (lcT π T R ε ω) = T ε ω := funext fun p => h.tab_T hr ε ω p
    have k2 : tarOf R 0 (lcT π T R ε ω) = tarOf R ε ω := h.tar_T hK hb hκ ε ω
    show (T 0 (lcT π T R ε ω), tarOf R 0 (lcT π T R ε ω)) = _
    rw [k1, k2]
  rw [e] at h'
  unfold lawOf
  exact h'

end NearId

theorem id_law (h : NearId s π T R) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    lawOf T R 0 = mixJoint π (smear π.r0 (genLaw (brV K b s) π.lam m)) (rbase K b π) := by
  have ms := measurable_rbase (K := K) (b := b) π
  have mW := measurable_genLaw (measurable_brV (K := K) (b := b) s) π.lam m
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
  unfold mixJoint lawOf
  rw [e1]
  have := Measure.map_prod_map ((gaussCoord (Pt K b) (Fin m)).prod (stdG (Pt K b))) (stdG (Pt K b)) mN measurable_id
  rw [Measure.map_id] at this
  rw [this, Measure.map_map (measurable_mix π ms) (mN.prodMap measurable_id), ← sp.map_eq,
    Measure.map_map ((measurable_mix π ms).comp (mN.prodMap measurable_id)) sp.measurable]
  congr 1
  funext ω
  refine Prod.ext (funext fun p => ?_) ?_
  · exact h.tab0 ω p
  · exact h.tar0 hK hb ω

lemma idJ (s : ℕ) (π : RPar) (ω : Pt K b → Option (Option (Fin m)) → ℝ) (p : Pt K b) : idTab s π ω p - idRk π ω p.1
    = (kernX (brV K b s) π.lam m (fun q j => ω q (some (some j))) p + π.r0 * ω p (some none)) + π.a * ω p none := by
  unfold idTab idRk rbase; ring

theorem idJJ (hK : 2 ≤ K) (hb : 1 ≤ b) (hm : 1 ≤ m) (s : ℕ) (π : RPar) (p q : Pt K b) :
    ∫ ω : Pt K b → Option (Option (Fin m)) → ℝ, (idTab s π ω p - idRk π ω p.1) * (idTab s π ω q - idRk π ω q.1)
        ∂gaussCoord (Pt K b) (Option (Option (Fin m)))
      = π.lam ^ 2 * brS K b (brC K s) p q + (if p = q then π.r0 ^ 2 else 0) + if p = q then π.a ^ 2 else 0 := by
  have kn := kern_brV hK hb s
  simp only [idJ]
  have sp := opt_split2 (ι := Pt K b) (κ := Fin m)
  have mX : ∀ p, Measurable fun t : Pt K b → Fin m → ℝ => kernX (brV K b s) π.lam m t p := fun p =>
    (measurable_pi_apply p).comp (measurable_genLaw kn.meas π.lam m)
  have mG : ∀ p, Measurable fun x : ((Pt K b → Fin m → ℝ) × (Pt K b → ℝ)) × (Pt K b → ℝ) =>
      (kernX (brV K b s) π.lam m x.1.1 p + π.r0 * x.1.2 p) + π.a * x.2 p := fun p =>
    (((mX p).comp (measurable_fst.comp measurable_fst)).add (by fun_prop)).add (by fun_prop)
  have e1 := integral_map (μ := gaussCoord (Pt K b) (Option (Option (Fin m)))) sp.measurable.aemeasurable
    (f := fun x : ((Pt K b → Fin m → ℝ) × (Pt K b → ℝ)) × (Pt K b → ℝ) =>
      ((kernX (brV K b s) π.lam m x.1.1 p + π.r0 * x.1.2 p) + π.a * x.2 p)
      * ((kernX (brV K b s) π.lam m x.1.1 q + π.r0 * x.1.2 q) + π.a * x.2 q))
    ((mG p).mul (mG q)).aestronglyMeasurable
  rw [sp.map_eq] at e1
  refine e1.symm.trans ?_
  have X2 := fun p => kernX_memLp kn π.lam m p
  have X0 := fun p => kernX_mean kn π.lam m p
  have Y2 : ∀ (c : ℝ) (p : Pt K b), MemLp (fun ξ : Pt K b → ℝ => c * ξ p) 2 (stdG (Pt K b)) := fun c p =>
    (stdG_memLp p).const_mul _
  have Y0 : ∀ (c : ℝ) (p : Pt K b), ∫ ξ : Pt K b → ℝ, c * ξ p ∂stdG (Pt K b) = 0 := fun c p => by
    rw [integral_const_mul, stdG_mean, mul_zero]
  have Y3 : ∀ c : ℝ, ∫ ξ : Pt K b → ℝ, c * ξ p * (c * ξ q) ∂stdG (Pt K b) = if p = q then c ^ 2 else 0 := fun c => by
    have : ∀ ξ : Pt K b → ℝ, c * ξ p * (c * ξ q) = c ^ 2 * (ξ p * ξ q) := fun ξ => by ring
    simp only [this]
    rw [integral_const_mul, stdG_mul]
    split_ifs <;> simp
  have F2 : ∀ p, MemLp (fun x : (Pt K b → Fin m → ℝ) × (Pt K b → ℝ) =>
      kernX (brV K b s) π.lam m x.1 p + π.r0 * x.2 p) 2 ((gaussCoord (Pt K b) (Fin m)).prod (stdG (Pt K b))) := fun p =>
    ((X2 p).comp_fst _).add ((Y2 _ p).comp_snd _)
  have F0 : ∀ p, ∫ x : (Pt K b → Fin m → ℝ) × (Pt K b → ℝ), (kernX (brV K b s) π.lam m x.1 p + π.r0 * x.2 p)
      ∂((gaussCoord (Pt K b) (Fin m)).prod (stdG (Pt K b))) = 0 := fun p => by
    have i1 : Integrable (fun x : (Pt K b → Fin m → ℝ) × (Pt K b → ℝ) => kernX (brV K b s) π.lam m x.1 p)
      ((gaussCoord (Pt K b) (Fin m)).prod (stdG (Pt K b))) := ((X2 p).integrable one_le_two).comp_fst _
    have i2 : Integrable (fun x : (Pt K b → Fin m → ℝ) × (Pt K b → ℝ) => π.r0 * x.2 p)
      ((gaussCoord (Pt K b) (Fin m)).prod (stdG (Pt K b))) := ((Y2 _ p).integrable one_le_two).comp_snd _
    rw [integral_add i1 i2, integral_fun_fst (fun t => kernX (brV K b s) π.lam m t p),
      integral_fun_snd (fun ξ : Pt K b → ℝ => π.r0 * ξ p), X0, Y0]
    simp
  rw [two_sum (F2 p) (F2 q) (Y2 _ p) (Y2 _ q) (F0 p) (F0 q),
    two_sum (X2 p) (X2 q) (Y2 _ p) (Y2 _ q) (X0 p) (X0 q), kernX_mul kn π.lam hm, Y3, Y3]

section Limit
variable {Z : Type*} [MeasurableSpace Z] {ℓ : Rule Z} {P : ℝ → Measure Z}
  {Φ : ℝ → (Pt K b → Option (Option (Fin m)) → ℝ) → Pt K b → Z} {c : ℝ → ℝ}

theorem idlim_Dn (hN : NearId s π T R) (hR : ∀ ε, 0 < ε → ε < 1 → Repr ℓ (P ε) (Φ ε) (c ε) (T ε) (R ε)) (hK : 2 ≤ K) (hb : 1 ≤ b)
    (hm : 1 ≤ m) : Tendsto (fun ε => Dn K b ℓ (P ε)) (𝓝[>] 0)
      (𝓝 (π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ) + π.r0 ^ 2 + π.a ^ 2)) := by
  have hn : (K : ℝ) * b ≠ 0 := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  have h : Tendsto (fun ε => (∑ p : Pt K b, ∫ ω, (T ε ω p - R ε ω p.1) * (T ε ω p - R ε ω p.1)
      ∂gaussCoord (Pt K b) (Option (Option (Fin m)))) / ((K : ℝ) * b)) (𝓝[>] 0)
      (𝓝 ((∑ p : Pt K b, ∫ ω, (T 0 ω p - R 0 ω p.1) * (T 0 ω p - R 0 ω p.1)
      ∂gaussCoord (Pt K b) (Option (Option (Fin m)))) / ((K : ℝ) * b))) := by
    refine (tendsto_finsetSum _ fun p _ => ?_).div_const _
    exact (((hN.tab p).sub (hN.risk p.1)).mul ((hN.tab p).sub (hN.risk p.1))).tendsto.mono_left nhdsWithin_le_nhds
  have e : (∑ p : Pt K b, ∫ ω, (T 0 ω p - R 0 ω p.1) * (T 0 ω p - R 0 ω p.1)
      ∂gaussCoord (Pt K b) (Option (Option (Fin m)))) / ((K : ℝ) * b)
      = π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ) + π.r0 ^ 2 + π.a ^ 2 := by
    simp only [hN.tab0, hN.risk0, idJJ hK hb hm, brS, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_div_cancel_left₀ _ hn]
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  exact ((hR ε hε.1 hε.2).Dn_eq hb).symm

theorem idlim_Cn (hN : NearId s π T R) (hR : ∀ ε, 0 < ε → ε < 1 → Repr ℓ (P ε) (Φ ε) (c ε) (T ε) (R ε)) (hK : 2 ≤ K) (hb : 1 ≤ b)
    (hm : 1 ≤ m) : Tendsto (fun ε => Cn K b ℓ (P ε)) (𝓝[>] 0)
      (𝓝 (brC K s * (π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ)))) := by
  have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := (bL_pos hK hb).ne'
  have hn : (K : ℝ) * b ≠ 0 := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  have h : Tendsto (fun ε => (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else
      ∫ ω, (T ε ω p - R ε ω p.1) * (T ε ω q - R ε ω q.1) ∂gaussCoord (Pt K b) (Option (Option (Fin m)))) / ((K : ℝ) * b))
      (𝓝[>] 0) (𝓝 ((∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else
      ∫ ω, (T 0 ω p - R 0 ω p.1) * (T 0 ω q - R 0 ω q.1) ∂gaussCoord (Pt K b) (Option (Option (Fin m)))) / ((K : ℝ) * b))) := by
    refine (tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => ?_).div_const _
    by_cases hpq : p.1 = q.1
    · simp only [hpq, ite_true]; exact tendsto_const_nhds
    · simp only [hpq, ite_false]
      exact (((hN.tab p).sub (hN.risk p.1)).mul ((hN.tab q).sub (hN.risk q.1))).tendsto.mono_left nhdsWithin_le_nhds
  have e : ∀ p : Pt K b, (∑ q : Pt K b, if p.1 = q.1 then 0 else
      ∫ ω, (T 0 ω p - R 0 ω p.1) * (T 0 ω q - R 0 ω q.1) ∂gaussCoord (Pt K b) (Option (Option (Fin m))))
      = brC K s * (π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ)) := by
    intro p
    have e1 : ∀ q : Pt K b, (if p.1 = q.1 then 0 else
        ∫ ω, (T 0 ω p - R 0 ω p.1) * (T 0 ω q - R 0 ω q.1) ∂gaussCoord (Pt K b) (Option (Option (Fin m))))
        = if q.1 ≠ p.1 then brC K s * π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ) ^ 2 else 0 := by
      intro q
      by_cases hq : p.1 = q.1
      · simp [hq]
      · have hne : ¬ p = q := fun h => hq (by rw [h])
        rw [ite_eq_right hq, ite_eq_left (fun hh => hq hh.symm)]
        simp only [hN.tab0, hN.risk0, idJJ hK hb hm, brS, hne, hq, ite_false]
        ring
    simp only [e1]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := card_outFold (b := b) p.1
    unfold outFold at this
    rw [this]
    field_simp
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_div_cancel_left₀ _ hn] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  exact ((hR ε hε.1 hε.2).Cn_eq hb).symm

end Limit

end PriceOfTable
