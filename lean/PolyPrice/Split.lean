import PolyPrice.Mo
/-! # Three statements that make up the probabilistic core -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

section
variable {K b m r d : ℕ}

/-- Central term `x_p = a m^{-1/2} ∑_h g_p^h ∏_s ⟨w^{hs}, A_p^{hs}⟩` with `a² = 1/(r+1)`. -/
noncomputable def ctr (f : Fl K b m r d) (p : Pt K b) : ℝ :=
  (√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, f.2.1 h p * ∏ s, yy f h s p.1 p

/-- Leaf term `l_p = a m^{-1/2} ∑_{h,s} ⟨v^{hs}, evaluation features⟩`. -/
noncomputable def leaf (hd : Bool) (f : Fl K b m r d) (p : Pt K b) : ℝ :=
  (√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, ∑ s, dot (vv f h s p.1) (bev hd f (h, s) p)

/-- Average inside a fold. -/
noncomputable def fm (e : Pt K b → ℝ) (k : Fin K) : ℝ := (b : ℝ)⁻¹ * ∑ i, e (k, i)

/-- `ϱ = √(r/(r+1))`, the standard deviation of the leaf noise. -/
noncomputable def rr (r : ℕ) : ℝ := √((r : ℝ) / ((r : ℝ) + 1))

/-- The easy table with the leaf noise replaced by independent `ϱ N_p`. -/
noncomputable def tabE (tau lam kap : ℝ) (q : Fl K b m r d × (Pt K b → ℝ)) (p : Pt K b) : ℝ :=
  ctr q.1 p + rr r * q.2 p + tau * q.1.2.2.1 p + lam * tk p.1 (rh kap q.1)

/-- The hard table with the within-fold deviations of the leaf noise replaced by `ϱ (N_p - N̄)`;
the fold averages of the leaf term are kept. -/
noncomputable def tabH (tau lam kap : ℝ) (q : Fl K b m r d × (Pt K b → ℝ)) (p : Pt K b) : ℝ :=
  ctr q.1 p + fm (leaf true q.1) p.1 + rr r * (q.2 p - fm q.2 p.1) + tau * q.1.2.2.1 p
    + lam * tk p.1 (rh kap q.1)

lemma tab_eq (hd : Bool) (tau lam kap : ℝ) (f : Fl K b m r d) (p : Pt K b) :
    tab hd tau lam kap f p = ctr f p + leaf hd f p + tau * f.2.2.1 p + lam * tk p.1 (rh kap f) := by
  unfold tab ctr leaf
  rw [Finset.sum_add_distrib, mul_add]

lemma measurable_yy (h : Fin m) (s : Fin r) (k : Fin K) (p : Pt K b) :
    Measurable fun f : Fl K b m r d => yy f h s k p := by
  unfold yy dot wv; fun_prop

lemma measurable_vv (h : Fin m) (s : Fin r) (k : Fin K) (j : Fin d) :
    Measurable fun f : Fl K b m r d => vv f h s k j := by
  unfold vv
  have := fun (s' : Fin r) (a : Pt K b) => measurable_yy (d := d) h s' k a
  fun_prop

lemma measurable_ctr (p : Pt K b) : Measurable fun f : Fl K b m r d => ctr f p := by
  unfold ctr
  have := fun (h : Fin m) (s : Fin r) => measurable_yy (d := d) h s p.1 p
  fun_prop

lemma measurable_leaf (hd : Bool) (p : Pt K b) : Measurable fun f : Fl K b m r d => leaf hd f p := by
  unfold leaf dot
  have := fun (h : Fin m) (s : Fin r) (j : Fin d) => measurable_vv h s p.1 j (K := K) (b := b)
  cases hd <;> simp only [bev, ite_true, Bool.false_eq_true, ite_false] <;> fun_prop

lemma measurable_rhp (kap : ℝ) (p : Pt K b) : Measurable fun f : Fl K b m r d => rh kap f p := by
  unfold rh; fun_prop

lemma measurable_tkrh (kap : ℝ) (k : Fin K) : Measurable fun f : Fl K b m r d => tk k (rh kap f) := by
  unfold tk rh; fun_prop

lemma measurable_tgt (lam kap : ℝ) : Measurable fun f : Fl K b m r d => tgt lam kap f := by
  unfold tgt mn rh; fun_prop

lemma measurable_tab (hd : Bool) (tau lam kap : ℝ) :
    Measurable fun f : Fl K b m r d => tab hd tau lam kap f := by
  refine Measurable.of_eval fun p => ?_
  simp only [tab_eq]
  have h1 := measurable_ctr (m := m) (r := r) (d := d) p
  have h2 := measurable_leaf (m := m) (r := r) (d := d) hd p
  have h3 := measurable_tkrh (b := b) (m := m) (r := r) (d := d) kap p.1
  fun_prop

lemma measurable_tabE (tau lam kap : ℝ) :
    Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => tabE tau lam kap q := by
  refine Measurable.of_eval fun p => ?_
  unfold tabE
  have h1 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => ctr q.1 p := (measurable_ctr p).comp measurable_fst
  have h3 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => tk p.1 (rh kap q.1) :=
    (measurable_tkrh kap p.1).comp measurable_fst
  have h4 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => q.2 p := by fun_prop
  have h5 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => q.1.2.2.1 p := by fun_prop
  exact ((h1.add (h4.const_mul _)).add (h5.const_mul _)).add (h3.const_mul _)

lemma measurable_tabH (tau lam kap : ℝ) :
    Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => tabH tau lam kap q := by
  refine Measurable.of_eval fun p => ?_
  unfold tabH
  have h1 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => ctr q.1 p := (measurable_ctr p).comp measurable_fst
  have h2 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => fm (leaf true q.1) p.1 := by
    unfold fm
    exact (Finset.measurable_sum _ fun i _ => (measurable_leaf true ((p.1, i) : Pt K b)).comp measurable_fst).const_mul _
  have h3 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => tk p.1 (rh kap q.1) :=
    (measurable_tkrh kap p.1).comp measurable_fst
  have h4 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => q.2 p - fm q.2 p.1 := by unfold fm; fun_prop
  have h5 : Measurable fun q : Fl K b m r d × (Pt K b → ℝ) => q.1.2.2.1 p := by fun_prop
  exact (((h1.add h2).add (h4.const_mul _)).add (h5.const_mul _)).add (h3.const_mul _)

end

/-- Law of the reference table: the easy table with leaf noise of constant variance. -/
noncomputable def refQ (K b m r d : ℕ) (tau : ℝ) : Measure (Pt K b → ℝ) :=
  ((flM K b m r d).prod (gs (Pt K b))).map fun q => tabE tau (lamC K r tau) (kE K r tau) q

instance (K b m r d : ℕ) (tau : ℝ) : IsProbabilityMeasure (refQ K b m r d tau) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_tabE _ _ _).aemeasurable).2 inferInstance

/-- Exchanging the leaf noise on the easy side; the constant does not depend on `m b d` or `τ λ
κ`. -/
def LeafEasyStmt : Prop :=
  ∀ K r : ℕ, 2 ≤ K → 1 ≤ r → ∃ C : ℝ, 0 ≤ C ∧ ∀ (tau lam kap : ℝ) (m b d : ℕ), 1 ≤ m → 1 ≤ b → (K - 1) * b ≤ d →
    TVLe ((flM K b m r d).map fun f => tab false tau lam kap f)
      (((flM K b m r d).prod (gs (Pt K b))).map fun q => tabE tau lam kap q) (C / √m)

/-- Exchanging the leaf noise on the hard side: only the within-fold deviations change, the
target does not. -/
def LeafHardStmt : Prop :=
  ∀ K r : ℕ, 2 ≤ K → 1 ≤ r → ∃ C : ℝ, 0 ≤ C ∧ ∀ (tau lam kap : ℝ) (m b d : ℕ), 1 ≤ m → 1 ≤ b → (K - 1) * b ≤ d →
    TVLe ((flM K b m r d).map fun f => (tab true tau lam kap f, tgt lam kap f))
      (((flM K b m r d).prod (gs (Pt K b))).map fun q => (tabH tau lam kap q, tgt lam kap q.1)) (C / √m)

/-- Comparison of covariances: given `(A, β)` both sides are centred Gaussian, and the difference
of the covariances has mean zero and variance `O(1/m)`. -/
def CovStmt : Prop :=
  ∀ K r : ℕ, 2 ≤ K → 1 ≤ r → ∀ tau : ℝ, 0 < tau → tau ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ m b d : ℕ, 1 ≤ m → 1 ≤ b → (K - 1) * b ≤ d →
      TVLe (((flM K b m r d).prod (gs (Pt K b))).map fun q =>
          (tabH tau (lamC K r tau) (1 / 2) q, tgt (lamC K r tau) (1 / 2) q.1))
        (gaussTarget (refQ K b m r d tau) mn (Real.toNNReal ((1 + tau ^ 2 + cr K r) / ((K : ℝ) * b)))) (C / √m)

theorem core_of (h1 : LeafEasyStmt) (h2 : LeafHardStmt) (h3 : CovStmt) : CoreStmt := by
  intro K r hK hr tau ht ht1 ε hε
  obtain ⟨C1, hC1, H1⟩ := h1 K r hK hr
  obtain ⟨C2, hC2, H2⟩ := h2 K r hK hr
  obtain ⟨C3, hC3, H3⟩ := h3 K r hK hr tau ht ht1
  obtain ⟨m, hm⟩ := exists_nat_ge (((C1 + C2 + C3) / ε) ^ 2 + 1)
  have hm0 : (1 : ℝ) ≤ m := le_trans (by nlinarith [sq_nonneg ((C1 + C2 + C3) / ε)]) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm0
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hle : (C1 + C2 + C3) / √(m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hs, ← div_le_iff₀' hε]
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have e1 : C1 / √(m : ℝ) ≤ ε :=
    le_trans (div_le_div_of_nonneg_right (by linarith) hs.le) hle
  have e2 : C2 / √(m : ℝ) + C3 / √(m : ℝ) ≤ ε := by
    rw [← add_div]
    exact le_trans (div_le_div_of_nonneg_right (by linarith) hs.le) hle
  refine ⟨m, hm1, fun b d hb hd => ⟨refQ K b m r d tau, inferInstance, ?_, ?_⟩⟩
  · exact (H1 _ _ _ m b d hm1 hb hd).mono e1
  · exact ((H2 _ _ _ m b d hm1 hb hd).trans (H3 m b d hm1 hb hd)).mono e2

end PolyPrice
