import CVNet.Unbounded.Statistics
/-! # Existence of a moment envelope -/

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace CVNet
universe u v

section
variable {κ : Const}

theorem Dom.int_pow {ι : Inst.{u} κ → Type v} {X : (I : Inst.{u} κ) → ι I → I.Ω → ℝ} (h : Dom X 0) (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (i : ι I) (f : I.Ω → ℝ), Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ |X I i x|) →
      Integrable (fun x => f x ^ J) I.law ∧ ∫ x, f x ^ J ∂I.law ≤ C * I.n ^ ε := by
  obtain ⟨C, hC⟩ := h J ε hε
  refine ⟨C, C.coe_nonneg, fun I i f hf h0 hle => ?_⟩
  obtain ⟨W, hW, hb, hI⟩ := hC I i
  rw [mul_zero, add_zero] at hI
  have hn : 0 ≤ I.n ^ ε := Real.rpow_nonneg I.n_pos.le _
  have h1 : ∫⁻ x, ENNReal.ofReal (f x ^ J) ∂I.law ≤ ENNReal.ofReal (C * I.n ^ ε) := by
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    refine le_trans (lintegral_mono fun x => ?_) hI
    rw [ENNReal.ofReal_pow (h0 x)]
    exact pow_le_pow_left₀ (zero_le) ((ENNReal.ofReal_le_ofReal (hle x)).trans (hb x)) J
  have hm : AEStronglyMeasurable (fun x => f x ^ J) I.law := (hf.pow_const J).aestronglyMeasurable
  have h2 : Integrable (fun x => f x ^ J) I.law :=
    (lintegral_ofReal_ne_top_iff_integrable hm (ae_of_all _ fun x => pow_nonneg (h0 x) J)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
  refine ⟨h2, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => pow_nonneg (h0 x) J) hm]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg C.coe_nonneg hn) h1

/-- Pointwise upper bound for the loss: `C (1 + D ‖readout‖)^c`. -/
noncomputable def gro (C D : ℝ) (c : ℕ) (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω) (ζ : I.Z) : ℝ :=
  C * (1 + D * ‖I.S.read ζ (I.θ x k κ.T B)‖) ^ c

theorem gro_dom (C D : ℝ) (c : ℕ) : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Pt κ.K I.b)
    (fun I q x => gro C D c I q.1 q.2.1 x (x q.2.2)) 0 := by
  have h1 := p_dom.{u} (κ := κ) κ.T le_rfl
  have h2 := (((Dom.const 1).add (h1.grp_const_mul D)).pow c).cast (mul_zero _)
  exact h2.grp_const_mul C

/-- The first point of fold `k`. -/
def pt0 (I : Inst.{u} κ) (k : Fin κ.K) : Pt κ.K I.b := (k, ⟨0, lt_of_lt_of_le two_pos I.two_le_b⟩)

theorem measurable_gro (C D : ℝ) (c : ℕ) (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    Measurable (Function.uncurry fun (x : I.Ω) (ζ : I.Z) => gro C D c I k B x ζ) := by
  have h1 : Measurable fun p : I.Ω × I.Z => ‖I.S.read p.2 (I.θ p.1 k κ.T B)‖ :=
    (I.measurable_read.comp (measurable_snd.prodMk ((I.measurable_θ k κ.T B).comp measurable_fst))).norm
  exact (((h1.const_mul D).const_add 1).pow_const c).const_mul C

theorem gro_update (C D : ℝ) (c : ℕ) (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω) (z ζ : I.Z) :
    gro C D c I k B (Function.update x (pt0 I k) z) ζ = gro C D c I k B x ζ := by
  unfold gro; rw [I.θ_update x k κ.T B _ (Or.inl rfl) z]

theorem gro_new_dom (C D : ℝ) (c N : ℕ) (hN : 1 ≤ N) : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
    (fun I q x => ∫ ζ, |gro C D c I q.1 q.2 x ζ| ^ N ∂I.P) 0 := by
  have hd : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
      (fun I q x => gro C D c I q.1 q.2 x (x (pt0 I q.1))) 0 :=
    (gro_dom C D c).reindex (ι' := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b)) fun I q => (q.1, q.2, pt0 I q.1)
  have h : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
      (fun I q x => ∫ ζ, |gro C D c I q.1 q.2 x ζ| ^ N ∂I.P) (N * 0) :=
    Dom.newpoint (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b)) (fun I q => pt0 I q.1)
      (fun I q x ζ => gro C D c I q.1 q.2 x ζ) (fun I q => measurable_gro C D c I q.1 q.2)
      (fun I q x z ζ => gro_update C D c I q.1 q.2 x z ζ) hd N hN
  exact h.cast (mul_zero _)

theorem gro_int (C D : ℝ) (c N : ℕ) (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω) :
    Integrable (fun ζ : I.Z => |gro C D c I k B x ζ| ^ N) I.P := by
  have h1 : ScoreAux.AM I.P fun ζ : I.Z => ‖I.S.read ζ (I.θ x k κ.T B)‖ := I.am_read (I.θ x k κ.T B)
  have h2 : ScoreAux.AM I.P fun ζ : I.Z => gro C D c I k B x ζ := (((ScoreAux.AM.const 1).add (h1.const_mul D)).pow c).const_mul C
  exact h2.2 N

/-- At most one deleted point: `none ↦ ∅`, `some q ↦ {q}`. -/
def oB {α : Type*} (o : Option α) : Finset α := o.elim ∅ fun q => {q}

theorem oB_surj {α : Type*} {B : Finset α} (h : B.card ≤ 1) : ∃ o, oB o = B := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
  · exact ⟨none, (Finset.card_eq_zero.mp h).symm⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨some a, rfl⟩

theorem oB_card {α : Type*} (o : Option α) : (oB o).card ≤ 1 := by
  cases o <;> simp [oB]

theorem card_optP (I : Inst.{u} κ) : (Nat.card (Pt κ.K I.b × Option (Pt κ.K I.b)) : ℝ) ≤ 2 * I.n ^ 2 := by
  rw [Nat.card_prod, Nat.cast_mul, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option, Nat.cast_add, Nat.cast_one,
    CondsAux.card_pt I]
  nlinarith [I.one_le_n]

theorem env_majorant (C D : ℝ) (c N : ℕ) (hN : 1 ≤ N) : ∃ Y : (I : Inst.{u} κ) → Unit → I.Ω → ℝ, Dom Y 0 ∧
    (∀ I i x, 0 ≤ Y I i x) ∧
    (∀ (I : Inst.{u} κ) (p : Pt κ.K I.b) (o : Option (Pt κ.K I.b)) (x : I.Ω), |gro C D c I p.1 (oB o) x (x p)| ≤ Y I () x) ∧
    ∀ (I : Inst.{u} κ) (k : Fin κ.K) (o : Option (Pt κ.K I.b)) (x : I.Ω), ∫ ζ, |gro C D c I k (oB o) x ζ| ^ N ∂I.P ≤ Y I () x := by
  have e₁ : Dom (ι := fun I : Inst.{u} κ => Unit × (Pt κ.K I.b × Option (Pt κ.K I.b)))
      (fun I q x => gro C D c I q.2.1.1 (oB q.2.2) x (x q.2.1)) 0 :=
    (gro_dom C D c).reindex (ι' := fun I : Inst.{u} κ => Unit × (Pt κ.K I.b × Option (Pt κ.K I.b))) fun I q => (q.2.1.1, oB q.2.2, q.2.1)
  have e₂ : Dom (ι := fun I : Inst.{u} κ => Unit × (Pt κ.K I.b × Option (Pt κ.K I.b)))
      (fun I q x => ∫ ζ, |gro C D c I q.2.1.1 (oB q.2.2) x ζ| ^ N ∂I.P) 0 :=
    (gro_new_dom C D c N hN).reindex (ι' := fun I : Inst.{u} κ => Unit × (Pt κ.K I.b × Option (Pt κ.K I.b))) fun I q => (q.2.1.1, oB q.2.2)
  obtain ⟨Y₁, d₁, p₁, h₁⟩ := Dom.exists_max (κ := κ) (ι := fun _ => Unit) (F := fun I => Pt κ.K I.b × Option (Pt κ.K I.b)) 2 2 card_optP
    (X := fun I _ f x => gro C D c I f.1.1 (oB f.2) x (x f.1)) e₁
  obtain ⟨Y₂, d₂, p₂, h₂⟩ := Dom.exists_max (κ := κ) (ι := fun _ => Unit) (F := fun I => Pt κ.K I.b × Option (Pt κ.K I.b)) 2 2 card_optP
    (X := fun I _ f x => ∫ ζ, |gro C D c I f.1.1 (oB f.2) x ζ| ^ N ∂I.P) e₂
  refine ⟨fun I i x => Y₁ I i x + Y₂ I i x, d₁.add d₂, fun I i x => add_nonneg (p₁ I i x) (p₂ I i x), fun I p o x => ?_, fun I k o x => ?_⟩
  · exact (h₁ I () (p, o) x).trans (le_add_of_nonneg_right (p₂ I () x))
  · have h := h₂ I () (pt0 I k, o) x
    exact ((le_abs_self _).trans h).trans (le_add_of_nonneg_left (p₁ I () x))

end

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

theorem MSpec.read_pt_le (S : MSpec Z Θ E K b) (T : ℕ) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (ζ : Z) :
    ‖S.read ζ (S.pt x k B T)‖ ≤ 2 ^ T * ‖(S.toGD T (swt T) (swt_meas T)).read ζ ((S.toGD T (swt T) (swt_meas T)).par x k B T)‖ := by
  have h2 : (2 : ℝ) ^ T ≠ 0 := by positivity
  have h3 : (Blk.proj ((2 : ℝ) ^ T) (Fin.last T) : Blk (T + 1) E →L[ℝ] E)
      ((S.toGD T (swt T) (swt_meas T)).read ζ ((S.toGD T (swt T) (swt_meas T)).par x k B T)) = S.read ζ (S.pt x k B T) := by
    rw [S.toGD_par (swt_meas T) (swt_switch T) x k B le_rfl]
    show (2 : ℝ) ^ T • S.read ζ (((2 : ℝ) ^ T)⁻¹ • S.acc x k B T T) = _
    rw [map_smul, smul_smul, mul_inv_cancel₀ h2, one_smul]; rfl
  rw [← h3]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (Blk.norm_proj_le _ _).trans (le_of_eq (abs_of_pos (by positivity)))

end

namespace MInstP
variable {κ : ConstP} (I : MInstP.{u} κ)

/-- The bounded instance with cutoff level `1`; its training trajectories are those of `I`, which
transfers the moment bounds along the trajectory. -/
noncomputable def J1 : Inst.{u} κ.cut.multi := (I.cut 1 le_rfl).toInst

theorem one_le_n : 1 ≤ I.n := I.J1.one_le_n
theorem n_pos : 0 < I.n := lt_of_lt_of_le one_pos I.one_le_n

/-- Upper bound for the loss on the space of `I` itself. -/
noncomputable def gr (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) : ℝ := gro κ.C (2 ^ κ.T) κ.c I.J1 k B x ζ

theorem abs_phi_le (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) : |I.cv.φ x k B ζ| ≤ I.gr x k B ζ := by
  have hC := κ.one_le_C
  have h1 := I.hyp.score_le ζ (I.S.read ζ (I.S.pt x k B κ.T)) 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  have h2 := (I.S.cut 1).read_pt_le κ.T x k B ζ
  rw [MSpec.cut_pt] at h2
  refine h1.trans ?_
  unfold gr gro
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by linarith)
  exact add_le_add le_rfl h2

theorem gr_int (N : ℕ) (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) : Integrable (fun ζ : I.Z => |I.gr x k B ζ| ^ N) I.P :=
  gro_int κ.C (2 ^ κ.T) κ.c N I.J1 k B x

/-- Moment envelope: `1 +` the largest loss `+` the largest `N`-th moment at a new point. -/
noncomputable def Y (N : ℕ) (x : I.Ω) : ℝ :=
  1 + (⨆ f : Pt κ.K I.b × Option (Pt κ.K I.b), |I.cv.loss x f.1 (oB f.2)|)
    + ⨆ f : Pt κ.K I.b × Option (Pt κ.K I.b), ∫ ζ, |I.cv.φ x f.1.1 (oB f.2) ζ| ^ N ∂I.P

theorem measurable_new (N : ℕ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) : Measurable fun x : I.Ω => ∫ ζ, |I.cv.φ x k B ζ| ^ N ∂I.P := by
  have h : Measurable fun q : I.Ω × I.Z => |I.cv.φ q.1 k B q.2| ^ N := (I.cv.meas k B).abs.pow_const N
  exact (h.stronglyMeasurable.integral_prod_right' (ν := I.P)).measurable

theorem measurable_Y (N : ℕ) : Measurable (I.Y N) := by
  have h1 : Measurable fun x : I.Ω => ⨆ f : Pt κ.K I.b × Option (Pt κ.K I.b), |I.cv.loss x f.1 (oB f.2)| :=
    Measurable.iSup fun f => (I.cv.measurable_loss f.1 (oB f.2)).abs
  have h2 : Measurable fun x : I.Ω => ⨆ f : Pt κ.K I.b × Option (Pt κ.K I.b), ∫ ζ, |I.cv.φ x f.1.1 (oB f.2) ζ| ^ N ∂I.P :=
    Measurable.iSup fun f => I.measurable_new N f.1.1 (oB f.2)
  exact (measurable_const.add h1).add h2

/-- The first point of fold `k`. -/
def p0 (k : Fin κ.K) : Pt κ.K I.b := (k, ⟨0, lt_of_lt_of_le two_pos I.two_le_b⟩)

instance instNeF : Nonempty (Pt κ.K I.b × Option (Pt κ.K I.b)) := ⟨(I.p0 ⟨0, lt_of_lt_of_le two_pos κ.two_le_K⟩, none)⟩

theorem env (κ : ConstP) (N J : ℕ) (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 0 ≤ R ∧ ∀ I : MInstP.{u} κ,
    Env I.cv I.P N J (R * I.n ^ ε) (I.Y N) := by
  obtain ⟨G, dG, pG, hG1, hG2⟩ := env_majorant.{u} (κ := κ.cut.multi) κ.C (2 ^ κ.T) κ.c N hN
  have dG' : Dom (ι := fun _ : Inst.{u} κ.cut.multi => Unit) (fun I i x => 1 + 2 * G I i x) 0 :=
    (Dom.const 1).add (dG.grp_const_mul 2)
  obtain ⟨R, hR0, hR⟩ := dG'.int_pow J hε
  refine ⟨R, hR0, fun I => ?_⟩
  have hφm : ∀ (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)), Measurable fun ζ => I.cv.φ x k B ζ := fun x k B => Env.meas_phi I.cv x k B
  have hpw : ∀ (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z), |I.cv.φ x k B ζ| ^ N ≤ |I.gr x k B ζ| ^ N := fun x k B ζ =>
    pow_le_pow_left₀ (abs_nonneg _) ((I.abs_phi_le x k B ζ).trans (le_abs_self _)) N
  have hint : ∀ (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)), Integrable (fun ζ => |I.cv.φ x k B ζ| ^ N) I.P := fun x k B =>
    (I.gr_int N x k B).mono' ((hφm x k B).abs.pow_const N).aestronglyMeasurable (ae_of_all _ fun ζ => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpw x k B ζ)
  have g1 : ∀ (x : I.Ω) (f : Pt κ.K I.b × Option (Pt κ.K I.b)), |I.gr x f.1.1 (oB f.2) (x f.1)| ≤ G I.J1 () x := fun x f =>
    hG1 I.J1 f.1 f.2 x
  have g2 : ∀ (x : I.Ω) (f : Pt κ.K I.b × Option (Pt κ.K I.b)), ∫ ζ, |I.gr x f.1.1 (oB f.2) ζ| ^ N ∂I.P ≤ G I.J1 () x := fun x f =>
    hG2 I.J1 f.1.1 f.2 x
  have b1 : ∀ (x : I.Ω) (f : Pt κ.K I.b × Option (Pt κ.K I.b)), |I.cv.loss x f.1 (oB f.2)|
      ≤ ⨆ f : Pt κ.K I.b × Option (Pt κ.K I.b), |I.cv.loss x f.1 (oB f.2)| := fun x f =>
    le_ciSup (f := fun f : Pt κ.K I.b × Option (Pt κ.K I.b) => |I.cv.loss x f.1 (oB f.2)|) (Set.finite_range _).bddAbove f
  have b2 : ∀ (x : I.Ω) (f : Pt κ.K I.b × Option (Pt κ.K I.b)), ∫ ζ, |I.cv.φ x f.1.1 (oB f.2) ζ| ^ N ∂I.P
      ≤ ⨆ f : Pt κ.K I.b × Option (Pt κ.K I.b), ∫ ζ, |I.cv.φ x f.1.1 (oB f.2) ζ| ^ N ∂I.P := fun x f =>
    le_ciSup (f := fun f : Pt κ.K I.b × Option (Pt κ.K I.b) => ∫ ζ, |I.cv.φ x f.1.1 (oB f.2) ζ| ^ N ∂I.P) (Set.finite_range _).bddAbove f
  have p1 : ∀ x : I.Ω, 0 ≤ ⨆ f : Pt κ.K I.b × Option (Pt κ.K I.b), |I.cv.loss x f.1 (oB f.2)| := fun x => Real.iSup_nonneg fun f => abs_nonneg _
  have p2 : ∀ x : I.Ω, 0 ≤ ⨆ f : Pt κ.K I.b × Option (Pt κ.K I.b), ∫ ζ, |I.cv.φ x f.1.1 (oB f.2) ζ| ^ N ∂I.P := fun x =>
    Real.iSup_nonneg fun f => integral_nonneg fun ζ => by positivity
  have hY1 : ∀ x : I.Ω, 1 ≤ I.Y N x := fun x => by unfold Y; linarith [p1 x, p2 x]
  have hYle : ∀ x : I.Ω, I.Y N x ≤ |1 + 2 * G I.J1 () x| := by
    intro x
    refine le_trans ?_ (le_abs_self _)
    have h1 : (⨆ f : Pt κ.K I.b × Option (Pt κ.K I.b), |I.cv.loss x f.1 (oB f.2)|) ≤ G I.J1 () x :=
      ciSup_le fun f => ((I.abs_phi_le x f.1.1 (oB f.2) (x f.1)).trans (le_abs_self _)).trans (g1 x f)
    have h2 : (⨆ f : Pt κ.K I.b × Option (Pt κ.K I.b), ∫ ζ, |I.cv.φ x f.1.1 (oB f.2) ζ| ^ N ∂I.P) ≤ G I.J1 () x :=
      ciSup_le fun f => (integral_mono (hint x f.1.1 (oB f.2)) (I.gr_int N x f.1.1 (oB f.2)) (hpw x f.1.1 (oB f.2))).trans (g2 x f)
    unfold Y; linarith
  obtain ⟨i1, i2⟩ := hR I.J1 () (I.Y N) (I.measurable_Y N) (fun x => zero_le_one.trans (hY1 x)) hYle
  exact
    { meas := I.measurable_Y N
      one_le := hY1
      loss_le := fun x p B hB => by
        obtain ⟨o, rfl⟩ := oB_surj hB
        have := b1 x (p, o)
        unfold Y; linarith [p2 x]
      int := fun x k B _ => hint x k B
      risk_le := fun x k B hB => by
        obtain ⟨o, rfl⟩ := oB_surj hB
        have h3 : ∫ ζ, |I.cv.φ x k (oB o) ζ| ^ N ∂I.P ≤ _ := b2 x (I.p0 k, o)
        unfold Y; linarith [p1 x]
      intY := i1
      momY := i2 }

theorem isCut (m : ℝ) (hm : 1 ≤ m) : IsCut I.cv (I.cut m hm).cv m := ⟨hm, fun x k B ζ => I.cut_phi m hm x k B ζ⟩

end MInstP

end CVNet
