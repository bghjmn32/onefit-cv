import PriceLean.GenClt
/-! # The Gaussian reference world for a general kernel -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

attribute [local fun_prop] measurable_lin

section
variable {V : (Pt K b → ℝ) → Pt K b → ℝ} {S : Pt K b → Pt K b → ℝ} {κ : Type*} [Fintype κ]
  {gv : Pt K b → Pt K b → κ → ℝ}

/-- Joint law of (table, target) in the reference world. -/
noncomputable def gref (gv : Pt K b → Pt K b → κ → ℝ) (π : RPar) : Measure ((Pt K b → ℝ) × ℝ) :=
  mixJoint π (smear π.r0 (genLim gv π.lam)) (rbase K b π)

theorem gen_near (h : Kern V S) (hg : ∀ p q, ip (gv p) (gv q) = S p q) (π : RPar) (hr : 0 < π.r0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in atTop,
      TVLe (mixJoint π (smear π.r0 (genLaw V π.lam m)) fun u p => rbase K b π u p + rnuis K b π u p)
        (gref gv π) (π.τ ^ 2 * nuisM K b / π.r0 + ε) := by
  filter_upwards [smear_tendsto hr (gen_clt h hg π.lam) hε] with m hm
  have hm' : TVLe (smear π.r0 (genLaw V π.lam m)) (smear π.r0 (genLim gv π.lam)) ε := hm
  have i := isProb_genLaw h.meas π.lam m
  exact (nuis_step π hr _).trans (mix_noise π hm' (measurable_rbase π))

/-- Coefficients of entry `p` of the reference table. -/
noncomputable def gtv (gv : Pt K b → Pt K b → κ → ℝ) (π : RPar) (p : Pt K b) : Pt K b → Option (Option κ) → ℝ :=
  glue (xv K b π.a π.κ p) (fun q => if q = p then π.r0 else 0) (π.lam • gv p)

/-- Coefficients of the reference target. -/
noncomputable def gwv (κ : Type*) (π : RPar) : Pt K b → Option (Option κ) → ℝ :=
  glue (fun _ => -(π.κ / ((K : ℝ) * b))) (fun _ => 0) (fun _ _ => 0)

lemma lin_gtv (π : RPar) (p : Pt K b) (γ : Pt K b → Option (Option κ) → ℝ) :
    lin (gtv gv π p) γ = π.a * γ p none - π.κ * ((∑ q ∈ outFold K b p.1, γ q none) / (((K - 1) * b : ℕ) : ℝ))
      + π.r0 * γ p (some none) + π.lam * lin (gv p) fun p c => γ p (some (some c)) := by
  unfold gtv
  rw [lin_glue, lin_smul]
  congr 2
  · unfold xv
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    have : ∀ q : Pt K b, π.κ / (((K - 1) * b : ℕ) : ℝ) * (if q ∈ outFold K b p.1 then 1 else 0) * γ q none
        = π.κ / (((K - 1) * b : ℕ) : ℝ) * if q ∈ outFold K b p.1 then γ q none else 0 := fun q => by
      split_ifs <;> ring
    simp only [this]
    rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]; ring
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma lin_gwv (π : RPar) (γ : Pt K b → Option (Option κ) → ℝ) :
    lin (gwv κ π) γ = -(π.κ * ((∑ p, γ p none) / ((K : ℝ) * b))) := by
  unfold gwv
  rw [lin_glue]
  have : lin (fun (_ : Pt K b) (_ : κ) => (0 : ℝ)) (fun p c => γ p (some (some c))) = 0 := by simp [lin]
  rw [this, ← Finset.mul_sum]
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  ring

lemma gref_eq (π : RPar) : gref gv π = (gaussCoord (Pt K b) (Option (Option κ))).map
    fun γ => ((fun p => π.θ + lin (gtv gv π p) γ, π.θ + lin (gwv κ π) γ) : (Pt K b → ℝ) × ℝ) := by
  have sp := opt_split2 (ι := Pt K b) (κ := κ)
  have mW := measurable_genLim (K := K) (b := b) gv π.lam
  have e1 : smear π.r0 (genLim gv π.lam) = ((gaussCoord (Pt K b) κ).prod (stdG (Pt K b))).map
      fun q p => π.lam * lin (gv p) q.1 + π.r0 * q.2 p := by
    unfold smear genLim
    have := Measure.map_prod_map (gaussCoord (Pt K b) κ) (stdG (Pt K b)) mW measurable_id
    rw [Measure.map_id] at this
    rw [this, Measure.map_map (measurable_smear _) (mW.prodMap measurable_id)]
    rfl
  have mN : Measurable fun (q : (Pt K b → κ → ℝ) × (Pt K b → ℝ)) p =>
      π.lam * lin (gv p) q.1 + π.r0 * q.2 p := (measurable_smear π.r0).comp (mW.prodMap measurable_id)
  unfold gref mixJoint
  rw [e1]
  have := Measure.map_prod_map ((gaussCoord (Pt K b) κ).prod (stdG (Pt K b))) (stdG (Pt K b)) mN measurable_id
  rw [Measure.map_id] at this
  rw [this, Measure.map_map (measurable_mix π (measurable_rbase π)) (mN.prodMap measurable_id), ← sp.map_eq,
    Measure.map_map ((measurable_mix π (measurable_rbase π)).comp (mN.prodMap measurable_id)) sp.measurable]
  congr 1
  funext γ
  refine Prod.ext (funext fun p => ?_) ?_
  · show rbase K b π (fun q => γ q none) p + (π.lam * lin (gv p) (fun p c => γ p (some (some c)))
      + π.r0 * γ p (some none)) = π.θ + lin (gtv gv π p) γ
    rw [lin_gtv]; unfold rbase; ring
  · show rtarget K b π (fun q => γ q none) = π.θ + lin (gwv κ π) γ
    rw [lin_gwv]; unfold rtarget; ring

variable {c : ℝ}

lemma sum_brS (hK : 2 ≤ K) (hb : 1 ≤ b) (p : Pt K b) :
    ∑ q, brS K b c p q = (1 + c) / (((K - 1) * b : ℕ) : ℝ) := by
  have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := (bL_pos hK hb).ne'
  have e : ∀ q : Pt K b, brS K b c p q = (if p = q then 1 / (((K - 1) * b : ℕ) : ℝ) else 0)
      + if q ∈ outFold K b p.1 then c / (((K - 1) * b : ℕ) : ℝ) ^ 2 else 0 := by
    intro q
    unfold brS
    by_cases h : p = q
    · subst h; simp [notMem_outFold]
    · by_cases h' : p.1 = q.1
      · simp [h, h', outFold]
      · have h'' : ¬ q.1 = p.1 := fun hh => h' hh.symm
        simp [h, h', h'', outFold]
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_outFold,
    nsmul_eq_mul]
  simp only [Finset.mem_univ, ite_true]
  field_simp

lemma sum_xv (a κ : ℝ) (p q : Pt K b) : ∑ s, xv K b a κ p s * xv K b a κ q s
      = (if p = q then a ^ 2 else 0) - a * (κ / (((K - 1) * b : ℕ) : ℝ)) * (if p ∈ outFold K b q.1 then 1 else 0)
        - a * (κ / (((K - 1) * b : ℕ) : ℝ)) * (if q ∈ outFold K b p.1 then 1 else 0)
        + (κ / (((K - 1) * b : ℕ) : ℝ)) ^ 2 * ((outFold K b p.1 ∩ outFold K b q.1).card : ℝ) := by
  set L : ℝ := (((K - 1) * b : ℕ) : ℝ) with hL
  have t : ∀ s, xv K b a κ p s * xv K b a κ q s
      = (if s = p then (if p = q then a ^ 2 else 0) else 0)
        - (if s = p then a * (κ / L) * (if p ∈ outFold K b q.1 then 1 else 0) else 0)
        - (if s = q then a * (κ / L) * (if q ∈ outFold K b p.1 then 1 else 0) else 0)
        + (κ / L) ^ 2 * (if s ∈ outFold K b p.1 ∩ outFold K b q.1 then 1 else 0) := by
    intro s
    unfold xv
    simp only [Finset.mem_inter, ← hL]
    by_cases h1 : s = p
    · subst h1
      by_cases h2 : s = q
      · subst h2; simp only [ite_true, notMem_outFold, ite_false, and_self]; ring
      · simp only [ite_true, h2, notMem_outFold, ite_false, false_and]; ring
    · by_cases h2 : s = q
      · subst h2
        simp only [ite_true, h1, notMem_outFold, ite_false, and_false]; ring
      · simp only [h1, h2, ite_false]
        by_cases h3 : s ∈ outFold K b p.1 <;> by_cases h4 : s ∈ outFold K b q.1 <;>
          simp only [h3, h4, ite_true, ite_false, and_self, and_true, and_false] <;> ring
  simp only [t, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma ip_gtv (hg : ∀ p q, ip (gv p) (gv q) = brS K b c p q) (π : RPar) (p q : Pt K b) :
    ip (gtv gv π p) (gtv gv π q)
    = (if p = q then π.r0 ^ 2 + π.a ^ 2 + π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ) else 0)
      + (if p.1 = q.1 then 0 else (-2 * π.a * π.κ + c * (π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ))) / (((K - 1) * b : ℕ) : ℝ))
      + (π.κ / (((K - 1) * b : ℕ) : ℝ)) ^ 2 * ((outFold K b p.1 ∩ outFold K b q.1).card : ℝ) := by
  unfold gtv
  rw [ip_glue, ip_smul_left, ip_smul_right, hg, sum_xv]
  set L : ℝ := (((K - 1) * b : ℕ) : ℝ) with hL
  have e2 : ∑ s : Pt K b, (if s = p then π.r0 else 0) * (if s = q then π.r0 else 0) = if p = q then π.r0 ^ 2 else 0 := by
    by_cases h : p = q
    · subst h
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases h1 : s = p
      · subst h1; rw [ite_eq_right h, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  rw [e2]
  unfold brS
  rw [← hL]
  by_cases h : p = q
  · subst h
    simp only [ite_true, notMem_outFold, ite_false]
    ring
  · by_cases h' : p.1 = q.1
    · have m1 : p ∉ outFold K b q.1 := by simp [outFold, h']
      simp only [h, h', m1, notMem_outFold, ite_true, ite_false]; ring
    · have h'' : ¬ q.1 = p.1 := fun hh => h' hh.symm
      have m1 : p ∈ outFold K b q.1 := by simp [outFold, h']
      have m2 : q ∈ outFold K b p.1 := by simp [outFold, h'']
      simp only [h, h', m1, m2, ite_true, ite_false]
      ring

/-- Coefficients of the error `R̂ - R̄`. -/
noncomputable def gev (gv : Pt K b → Pt K b → κ → ℝ) (π : RPar) : Pt K b → Option (Option κ) → ℝ :=
  glue (fun _ => π.a / ((K : ℝ) * b)) (fun _ => π.r0 / ((K : ℝ) * b))
    ((π.lam / ((K : ℝ) * b)) • ∑ p, gv p)

lemma lin_gev (hK : 2 ≤ K) (hb : 1 ≤ b) (π : RPar) (γ : Pt K b → Option (Option κ) → ℝ) :
    lin (gev gv π) γ = (∑ p, lin (gtv gv π p) γ) / ((K : ℝ) * b) - lin (gwv κ π) γ := by
  have hK1 : (((K - 1 : ℕ) : ℝ)) ≠ 0 := by
    have : 0 < K - 1 := by omega
    exact_mod_cast this.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have d : ∑ p : Pt K b, ∑ q ∈ outFold K b p.1, γ q none = b * ∑ k : Fin K, ∑ q ∈ outFold K b k, γ q none := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_const]
  unfold gev
  rw [lin_glue, lin_smul, lin_sum, lin_gwv]
  simp only [lin_gtv, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  rw [d, sum_outFold]
  push_cast
  field_simp
  ring

lemma ip_gtv_gev (hK : 2 ≤ K) (hb : 1 ≤ b) (hg : ∀ p q, ip (gv p) (gv q) = brS K b c p q) (π : RPar) (p : Pt K b) :
    ip (gtv gv π p) (gev gv π)
    = (π.r0 ^ 2 + π.a ^ 2 + (1 + c) * (π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ)) - π.a * π.κ) / ((K : ℝ) * b) := by
  have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := (bL_pos hK hb).ne'
  unfold gtv gev
  rw [ip_glue, ip_smul_left, ip_smul_right, ip_sum_right]
  simp only [hg]
  rw [sum_brS hK hb]
  have e1 : ∑ q, xv K b π.a π.κ p q * (π.a / ((K : ℝ) * b)) = (π.a - π.κ) * (π.a / ((K : ℝ) * b)) := by
    rw [← Finset.sum_mul]
    congr 1
    unfold xv
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, card_outFold, nsmul_eq_mul, mul_one]
    simp only [Finset.mem_univ, ite_true]
    field_simp
  rw [e1]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

lemma ip_gev_gev (hK : 2 ≤ K) (hb : 1 ≤ b) (hg : ∀ p q, ip (gv p) (gv q) = brS K b c p q) (π : RPar) :
    ip (gev gv π) (gev gv π)
    = (π.r0 ^ 2 + π.a ^ 2 + (1 + c) * (π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ))) / ((K : ℝ) * b) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  unfold gev
  rw [ip_glue, ip_smul_left, ip_smul_right, ip_sum_left]
  simp only [ip_sum_right, hg, sum_brS hK hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fin]
  push_cast
  field_simp
  ring

/-- Law of the reference table. -/
noncomputable def kTable (gv : Pt K b → Pt K b → κ → ℝ) (π : RPar) : Measure (Pt K b → ℝ) :=
  (gaussCoord (Pt K b) (Option (Option κ))).map fun γ p => π.θ + lin (gtv gv π p) γ

lemma kTable_eq (π : RPar) : kTable gv π = ((gaussCoord (Pt K b) (Option (Option κ))).map
    fun γ p => lin (gtv gv π p) γ).map fun t p => π.θ + t p := by
  unfold kTable
  rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl

theorem kTable_same (hg : ∀ p q, ip (gv p) (gv q) = brS K b c p q) {π π' : RPar} (hθ : π.θ = π'.θ) (hκ : π.κ = π'.κ)
    (h1 : π.r0 ^ 2 + π.a ^ 2 + π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ)
      = π'.r0 ^ 2 + π'.a ^ 2 + π'.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ))
    (h2 : -2 * π.a * π.κ + c * (π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ))
      = -2 * π'.a * π'.κ + c * (π'.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ))) : kTable gv π = kTable gv π' := by
  rw [kTable_eq, kTable_eq, hθ, map_lin_eq_of_ip_eq (gtv gv π) (gtv gv π') fun p q => by
    rw [ip_gtv hg, ip_gtv hg, h1, h2, hκ]]

lemma gref_fst (π : RPar) : (gref gv π).map Prod.fst = kTable gv π := by
  rw [gref_eq, Measure.map_map measurable_fst (by fun_prop)]; rfl

theorem gref_hard (hK : 2 ≤ K) (hb : 1 ≤ b) (hg : ∀ p q, ip (gv p) (gv q) = brS K b c p q) (π : RPar)
    (h : π.r0 ^ 2 + π.a ^ 2 + (1 + c) * (π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ)) = π.a * π.κ) :
    gref gv π = gaussTarget (kTable gv π) Rhat (Real.toNNReal (π.a * π.κ / ((K : ℝ) * b))) := by
  have hn : (K : ℝ) * b ≠ 0 := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  have h0 : ∀ p, ip (gtv gv π p) ((-1 : ℝ) • gev gv π) = 0 := fun p => by
    rw [ip_smul_right, ip_gtv_gev hK hb hg, h, sub_self, zero_div, mul_zero]
  have H := map_lin_prod_eq (gtv gv π) ((-1 : ℝ) • gev gv π) h0
  rw [ip_smul_left, ip_smul_right, ip_gev_gev hK hb hg, h,
    show (-1 : ℝ) * (-1 * (π.a * π.κ / ((K : ℝ) * b))) = π.a * π.κ / ((K : ℝ) * b) by ring] at H
  set v := Real.toNNReal (π.a * π.κ / ((K : ℝ) * b))
  have m1 : Measurable fun (t : Pt K b → ℝ) p => π.θ + t p := by fun_prop
  have m2 : Measurable fun γ : Pt K b → Option (Option κ) → ℝ =>
      ((fun p => lin (gtv gv π p) γ, lin ((-1 : ℝ) • gev gv π) γ) : (Pt K b → ℝ) × ℝ) := by fun_prop
  have m3 : Measurable fun x : (Pt K b → ℝ) × ℝ => (((fun p => π.θ + x.1 p), x.2) : (Pt K b → ℝ) × ℝ) := by fun_prop
  have m4 := measurable_gaussShift (𝒯 := Pt K b → ℝ) (g := Rhat) measurable_Rhat
  unfold gaussTarget
  have e1 : (kTable gv π).prod (gaussianReal 0 v)
      = (((gaussCoord (Pt K b) (Option (Option κ))).map fun γ p => lin (gtv gv π p) γ).prod
          (gaussianReal 0 v)).map (fun x => ((fun p => π.θ + x.1 p), x.2)) := by
    rw [kTable_eq]
    have := Measure.map_prod_map ((gaussCoord (Pt K b) (Option (Option κ))).map fun γ p => lin (gtv gv π p) γ)
      (gaussianReal 0 v) m1 measurable_id
    rw [Measure.map_id] at this
    exact this
  rw [e1, ← H, Measure.map_map m3 m2, Measure.map_map m4 (m3.comp m2), gref_eq]
  congr 1
  funext γ
  refine Prod.ext rfl ?_
  show π.θ + lin (gwv κ π) γ = Rhat (fun p => π.θ + lin (gtv gv π p) γ) + lin ((-1 : ℝ) • gev gv π) γ
  rw [lin_smul, lin_gev hK hb]
  unfold Rhat
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem gref_err (hK : 2 ≤ K) (hb : 1 ≤ b) (hg : ∀ p q, ip (gv p) (gv q) = brS K b c p q) (π : RPar) :
    (gref gv π).map (fun q => Rhat q.1 - q.2) = gaussianReal 0 (Real.toNNReal
        ((π.r0 ^ 2 + π.a ^ 2 + (1 + c) * (π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ))) / ((K : ℝ) * b))) := by
  have hn : (K : ℝ) * b ≠ 0 := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  have H := map_lin_prod_eq (ι := Pt K b) (κ := Option (Option κ)) (τ := Fin 0) (fun _ => 0) (gev gv π)
    (fun t => t.elim0)
  have H2 := congrArg (Measure.map Prod.snd) H
  rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_snd_prod, ip_gev_gev hK hb hg] at H2
  have pm : IsProbabilityMeasure ((gaussCoord (Pt K b) (Option (Option κ))).map
      fun γ (t : Fin 0) => lin ((fun _ => 0 : Fin 0 → Pt K b → Option (Option κ) → ℝ) t) γ) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2 inferInstance
  rw [measure_univ, one_smul] at H2
  have mE : Measurable fun q : (Pt K b → ℝ) × ℝ => Rhat q.1 - q.2 :=
    (measurable_Rhat.comp measurable_fst).sub measurable_snd
  rw [gref_eq, Measure.map_map mE (by fun_prop), ← H2]
  congr 1
  funext γ
  show Rhat (fun p => π.θ + lin (gtv gv π p) γ) - (π.θ + lin (gwv κ π) γ) = lin (gev gv π) γ
  rw [lin_gev hK hb]
  unfold Rhat
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

instance (π : RPar) : IsProbabilityMeasure (kTable gv π) := by
  unfold kTable
  refine (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (Measurable.of_eval fun p => ?_))).2 inferInstance
  exact measurable_const.add (measurable_lin _)

end

end PriceOfTable
