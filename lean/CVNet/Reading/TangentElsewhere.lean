import CVNet.Reading.TangentStability
import CVNet.Reading.DropSample
/-! # Foldwise reading: tangents read at other samples -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

/-- Index: fold `k`, source `j` outside the fold, removed set `G ∋ j`, and another sample `s ≠
j`. -/
structure RIx (I : Inst.{u} κ) where
  k : Fin κ.K
  j : Pt κ.K I.b
  G : Finset (Pt κ.K I.b)
  s : Pt κ.K I.b
  hj : j.1 ≠ k
  jG : j ∈ G
  sj : s ≠ j

theorem Inst.adj_read_le (I : Inst.{u} κ) (x : I.Ω) (s : Pt κ.K I.b) (e : I.E) :
    ‖(ContinuousLinearMap.adjoint (I.S.read (x s))) e‖ ≤ I.X x * ‖e‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ (I.X_nonneg x) (I.read_le x s)

/-- Difference forcing: the tangent of the original instance minus that of the instance without
`s` equals the tangent trajectory of the original instance with forcing `dfc`. -/
noncomputable def Inst.dfc (I : Inst.{u} κ) (s : Pt κ.K I.b) (x : I.Ω) (k : Fin κ.K) (G : Finset (Pt κ.K I.b))
    (j : Pt κ.K I.b) (u : ℕ) : I.Θ :=
  I.S.force x k u j - ((I.S.dropWt s).force x k u j
    + ((I.S.dropWt s).curv x k G u (I.tanD s x k G j u).1 - I.S.curv x k G u (I.tanD s x k G j u).1))

theorem Inst.tan_sub_tanD (I : Inst.{u} κ) (s : Pt κ.K I.b) (x : I.Ω) (k : Fin κ.K) (G : Finset (Pt κ.K I.b))
    (j : Pt κ.K I.b) (t : ℕ) :
    I.S.tan 1 x k G j t - I.tanD s x k G j t = I.S.tanF 1 x k G (I.dfc s x k G j) t := by
  have h1 := I.S.tanF_change (I.S.dropWt s) rfl rfl rfl rfl x k G G (fun u => (I.S.dropWt s).force x k u j) t
  have h2 : I.tanD s x k G j t = (I.S.dropWt s).tanF 1 x k G (fun u => (I.S.dropWt s).force x k u j) t := rfl
  rw [h2, h1]
  exact I.S.tanF_sub 1 x k G _ _ t

theorem Inst.dfc_le (I : Inst.{u} κ) {s : Pt κ.K I.b} (x : I.Ω) (k : Fin κ.K) {G : Finset (Pt κ.K I.b)}
    {j : Pt κ.K I.b} (jG : j ∈ G) (sj : s ≠ j) (u : ℕ) {ρ Q μ ν : ℝ} (hL : (I.step x k u).Loc ∅ (I.X x) ρ Q)
    (hμ0 : 0 ≤ μ) (hν0 : 0 ≤ ν) (hμ : ∀ r, s ≠ r → ‖I.S.read (x r) (del s (I.θ x k u) ∅)‖ ≤ μ)
    (hν : ∀ r, r ≠ j → ‖I.S.read (x r) (I.tanD s x k G j u).1‖ ≤ ν) :
    ‖I.dfc s x k G j u‖ ≤ (I.L)⁻¹ * (I.X x * (Q * μ)) + (I.L)⁻¹ * (I.X x * (Q * ν + √I.n * (Q * μ * ν))) := by
  have hQ := hL.Q_nonneg
  have hX := I.X_nonneg x
  have hL0 : 0 ≤ (I.L)⁻¹ := (inv_pos.2 I.L_pos).le
  have hp' : (I.S.dropWt s).par x k ∅ u = I.θ x k u (insert s ∅) := I.S.dropWt_par s x k ∅ u
  obtain ⟨V, hV⟩ : ∃ V, V = (I.tanD s x k G j u).1 := ⟨_, rfl⟩
  have hdel : ∀ r, I.S.read (x r) (I.θ x k u ∅) - I.S.read (x r) (I.θ x k u (insert s ∅))
      = I.S.read (x r) (del s (I.θ x k u) ∅) := fun r => (map_sub _ _ _).symm
  have e1 : I.S.force x k u j - (I.S.dropWt s).force x k u j = (I.L)⁻¹ • (ContinuousLinearMap.adjoint (I.S.read (x j)))
      ((I.step x k u).F j ((I.step x k u).p ∅ j) - (I.step x k u).F j ((I.step x k u).p (insert s ∅) j)) := by
    unfold GDSpec.force
    rw [GDSpec.dropWt_wt, ite_eq_right sj.symm, hp']
    rw [map_sub, smul_sub]
    congr 1 <;> · congr 1; exact (map_smul _ _ _).symm
  have b1 : ‖I.S.force x k u j - (I.S.dropWt s).force x k u j‖ ≤ (I.L)⁻¹ * (I.X x * (Q * μ)) := by
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hL0]
    refine mul_le_mul_of_nonneg_left ((I.adj_read_le x j _).trans (mul_le_mul_of_nonneg_left ?_ hX)) hL0
    refine (taylor_one _ (hL.smooth j) (hL.der j) (hL.rad₀ j) (hL.grp_rad₁ j s)).1.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hQ
    have : (I.step x k u).p ∅ j - (I.step x k u).p (insert s ∅) j = I.S.read (x j) (del s (I.θ x k u) ∅) := hdel j
    rw [this]
    exact hμ j sj
  obtain ⟨β, hβ⟩ : ∃ β : Pt κ.K I.b → I.E, ∀ r, β r = if r.1 ≠ k ∧ r ∉ G then
      (if r = s then -(I.hes x k u r (I.S.read (x r) V)) else
        (fderiv ℝ ((I.step x k u).F r) ((I.step x k u).p (insert s ∅) r)
          - fderiv ℝ ((I.step x k u).F r) ((I.step x k u).p ∅ r)) (I.S.read (x r) V)) else 0 := ⟨_, fun _ => rfl⟩
  have hF : ∀ r e, fderiv ℝ ((I.step x k u).F r) e = I.S.wt k u r • fderiv ℝ (I.S.grad (x r)) e := fun r e =>
    fderiv_const_smul (I.tang_grad_diff (x r) _) _
  have e2 : (I.S.dropWt s).curv x k G u V - I.S.curv x k G u V
      = (I.L)⁻¹ • ∑ r, (ContinuousLinearMap.adjoint (I.S.read (x r))) (β r) := by
    unfold GDSpec.curv GDSpec.trainPts
    rw [← smul_sub, ← sum_sub_distrib, sum_filter, hp']
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [hβ]
    by_cases h1 : r.1 ≠ k ∧ r ∉ G
    · rw [ite_eq_left h1, ite_eq_left h1, GDSpec.dropWt_wt]
      by_cases h2 : r = s
      · rw [ite_eq_left h2, ite_eq_left h2, zero_smul, zero_sub, map_neg, neg_inj]
        unfold Inst.hes
        rw [hF, smul_apply, map_smul]
        rfl
      · rw [ite_eq_right h2, ite_eq_right h2, hF, hF, sub_apply, smul_apply, smul_apply, map_sub, map_smul,
          map_smul]
        rfl
    · rw [ite_eq_right h1, ite_eq_right h1, map_zero]
  have hβle : ∀ r, ‖β r‖ ≤ (if r = s then Q * ν else 0) + Q * μ * ν := by
    intro r
    have n1 : 0 ≤ Q * μ * ν := by positivity
    have n2 : 0 ≤ Q * ν := by positivity
    have n3 : 0 ≤ if r = s then Q * ν else 0 := by split_ifs <;> positivity
    rw [hβ]
    by_cases h1 : r.1 ≠ k ∧ r ∉ G
    · have hrj : r ≠ j := fun h => h1.2 (h ▸ jG)
      have hrv := hν r hrj
      rw [← hV] at hrv
      rw [ite_eq_left h1]
      by_cases h2 : r = s
      · rw [ite_eq_left h2, ite_eq_left h2, norm_neg]
        refine le_add_of_le_of_nonneg ?_ n1
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (StepD.tang_loc_norms hL r).2 hrv (norm_nonneg _) hQ)
      · rw [ite_eq_right h2, ite_eq_right h2, zero_add]
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ hrv (norm_nonneg _) (by positivity))
        have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hL.rad₀ r)
        refine (grp_lips _ (hL.smooth r) (hL.der r) ((hL.rad₀ r).trans (by linarith))
          ((hL.grp_rad₁ r s).trans (by linarith))).2.1.trans (mul_le_mul_of_nonneg_left ?_ hQ)
        rw [norm_sub_rev]
        have : (I.step x k u).p ∅ r - (I.step x k u).p (insert s ∅) r = I.S.read (x r) (del s (I.θ x k u) ∅) := hdel r
        rw [this]
        exact hμ r (Ne.symm h2)
    · rw [ite_eq_right h1, norm_zero]; positivity
  have b2 : ‖(I.S.dropWt s).curv x k G u V - I.S.curv x k G u V‖
      ≤ (I.L)⁻¹ * (I.X x * (Q * ν + √I.n * (Q * μ * ν))) := by
    rw [e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hL0]
    refine mul_le_mul_of_nonneg_left ((hL.grp_adjLe β).trans (mul_le_mul_of_nonneg_left ?_ hX)) hL0
    refine (l2N_mono (fun r => norm_nonneg _) hβle).trans ((l2N_add_le _ _).trans (add_le_add ?_ ?_))
    · exact (l2N_single s (by positivity)).le
    · rw [l2N_const (by positivity), I.grp_card_pt]
  have e3 : I.dfc s x k G j u = (I.S.force x k u j - (I.S.dropWt s).force x k u j)
      - ((I.S.dropWt s).curv x k G u V - I.S.curv x k G u V) := by
    unfold Inst.dfc; rw [← hV]; abel
  rw [e3]
  exact (norm_sub_le _ _).trans (add_le_add b1 b2)

/-- Tangent index of a source outside the fold (`w = 1`, arbitrary removed set). -/
def tanIxAll (I : Inst.{u} κ) (k : Fin κ.K) (j : Pt κ.K I.b) (G : Finset (Pt κ.K I.b)) (hj : j.1 ≠ k) (jG : j ∈ G) :
    TanIx I where
  k := k
  j := j
  G := G
  h := I.b
  w := 1
  hj := hj
  jG := jG
  one_le := by have := I.two_le_b; omega
  h_le := le_rfl
  card_le := (card_le_univ G).trans (by simp [Fintype.card_prod])
  hw := by rw [sub_self, abs_zero]; positivity

theorem read_tan_dom (t : ℕ) : t ≤ κ.T → Dom (ι := fun I : Inst.{u} κ => RIx I)
    (fun I q x => ‖I.S.read (x q.s) (I.S.tan 1 x q.k q.G q.j t).1‖) (-1 / 2) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have hstep : ∀ u, ∃ g : (I : Inst.{u} κ) → RIx I → I.Ω → ℝ, (u < t → Dom g (-1)) ∧
        ∀ (I : Inst.{u} κ) (q : RIx I) (x : I.Ω), u < t → ‖I.dfc q.s x q.k q.G q.j u‖ ≤ g I q x := by
      intro u
      by_cases hu : u < t
      swap
      · exact ⟨fun _ _ _ => 0, fun h => absurd h hu, fun _ _ _ h => absurd h hu⟩
      obtain ⟨ρ, Q, dQ, hLoc⟩ := loc_dom.{u} (κ := κ) u (by omega)
      obtain ⟨μ, dμ, μ0, hμ⟩ := grp_mu1.{u} (κ := κ) u (by omega)
      have h1 : Dom (ι := fun I : Inst.{u} κ => {i : RIx I × Pt κ.K I.b // i.2 ≠ i.1.j})
          (fun I i x => ‖I.S.read (x i.1.2) (I.tanD i.1.1.s x i.1.1.k i.1.1.G i.1.1.j u).1‖) (-1 / 2) :=
        (ih u hu (by omega)).drop (ι' := fun I : Inst.{u} κ => {i : RIx I × Pt κ.K I.b // i.2 ≠ i.1.j})
          (fun I i => i.1.1.s) fun I i => ⟨i.1.1.k, i.1.1.j, i.1.1.G, i.1.2, i.1.1.hj, i.1.1.jG, i.2⟩
      have h2 : Dom (ι := fun I : Inst.{u} κ => RIx I × Pt κ.K I.b)
          (fun I i x => if i.2 = i.1.j then 0 else ‖I.S.read (x i.2) (I.tanD i.1.s x i.1.k i.1.G i.1.j u).1‖)
          (-1 / 2) := by
        refine CondsAux.dom_of_cases h1 fun I i => ?_
        by_cases hi : i.2 = i.1.j
        · exact Or.inl fun x => ite_eq_left hi
        · exact Or.inr ⟨⟨i, hi⟩, fun x => by rw [ite_eq_right hi]⟩
      obtain ⟨ν, dν, ν0, hν⟩ := Dom.exists_max (F := fun I : Inst.{u} κ => Pt κ.K I.b) 1 1 (fun I => CondsAux.card_le_one I)
        (X := fun I (q : RIx I) r x => if r = q.j then 0 else ‖I.S.read (x r) (I.tanD q.s x q.k q.G q.j u).1‖) h2
      have dQ' := dQ.reindex (ι' := fun I : Inst.{u} κ => RIx I) fun I q => (q.k, ∅)
      have dμ' := dμ.reindex (ι' := fun I : Inst.{u} κ => RIx I) fun I q => (q.k, ∅)
      have dX := X_dom'.{u} (κ := κ) (ι := fun I => RIx I)
      refine ⟨fun I q x => (I.L)⁻¹ * (I.X x * (Q I (q.k, ∅) x * μ I (q.k, ∅) x)) + (I.L)⁻¹ * (I.X x *
        (Q I (q.k, ∅) x * ν I q x + √I.n * (Q I (q.k, ∅) x * μ I (q.k, ∅) x * ν I q x))), fun _ => ?_, fun I q x _ => ?_⟩
      · have a1 := (Dom.grp_Linv.mul (dX.mul (dQ'.mul dμ'))).cast (show (-1 : ℝ) + (1 / 2 + (0 + -1 / 2)) = -1 by norm_num)
        have a2 := (dQ'.mul dν).cast (show (0 : ℝ) + -1 / 2 = -1 / 2 by norm_num)
        have a3 := (Dom.grp_sqrtn_dom.mul ((dQ'.mul dμ').mul dν)).cast
          (show (1 / 2 : ℝ) + (0 + -1 / 2 + -1 / 2) = -1 / 2 by norm_num)
        exact a1.add ((Dom.grp_Linv.mul (dX.mul (a2.add a3))).cast (by norm_num))
      · refine I.dfc_le x q.k q.jG q.sj u (hLoc I q.k ∅ x).2 (μ0 I _ x) (ν0 I q x)
          (fun r hr => hμ I (q.k, ∅) q.s r x hr) fun r hr => ?_
        have := hν I q r x
        rw [ite_eq_right hr, abs_of_nonneg (norm_nonneg _)] at this
        exact this
    choose g hg1 hg2 using hstep
    obtain ⟨P, dP, hP⟩ := tanF_stable.{u} (κ := κ) t ht
    have dP' := dP.reindex (ι' := fun I : Inst.{u} κ => RIx I) fun I q => q.k
    have dE := (dP'.mul (Dom.sum_range t hg1)).cast (show (0 : ℝ) + -1 = -1 by norm_num)
    have hE : ∀ (I : Inst.{u} κ) (q : RIx I) (x : I.Ω),
        ‖I.S.tan 1 x q.k q.G q.j t - I.tanD q.s x q.k q.G q.j t‖ ≤ P I q.k x * ∑ u ∈ range t, |g u I q x| := by
      intro I q x
      rw [I.tan_sub_tanD]
      refine ((hP I q.k x).2 q.G _).trans (mul_le_mul_of_nonneg_left ?_ (hP I q.k x).1)
      exact sum_le_sum fun u hu => (hg2 u I q x (mem_range.1 hu)).trans (le_abs_self _)
    have dT : Dom (ι := fun I : Inst.{u} κ => RIx I) (fun I q x => ‖(I.tanD q.s x q.k q.G q.j t).1‖) (-1 / 2) :=
      ((tan_dom.{u} (κ := κ) t ht).drop (ι' := fun I : Inst.{u} κ => RIx I) (fun I q => q.s)
        fun I q => tanIxAll (I.drop q.s) q.k q.j q.G q.hj q.jG).of_le (fun _ _ _ => norm_nonneg _)
          fun I q x => norm_fst_le _
    have dR := Dom.indep_one (ι := fun I : Inst.{u} κ => RIx I) (fun I q => q.s)
      (fun I q x => (I.tanD q.s x q.k q.G q.j t).1) (fun I q => (I.measurable_tanD q.s q.k q.G q.j t).fst)
      (fun I q x z => by rw [I.tanD_update q.s x q.k q.G q.sj.symm t z]) dT
    refine (dR.add ((X_dom'.mul dE).cast (show (1 / 2 : ℝ) + -1 = -1 / 2 by norm_num))).of_le
      (fun _ _ _ => norm_nonneg _) fun I q x => ?_
    have e : (I.S.tan 1 x q.k q.G q.j t).1 = (I.tanD q.s x q.k q.G q.j t).1
        + (I.S.tan 1 x q.k q.G q.j t - I.tanD q.s x q.k q.G q.j t).1 := by rw [Prod.fst_sub]; abel
    rw [e, map_add]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((I.read_le x _ _).trans ?_))
    exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (hE I q x)) (I.X_nonneg x)

end CVNet
