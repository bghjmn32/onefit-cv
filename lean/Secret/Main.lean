import Secret.Field
import PolyPrice.ReadSide
/-! # A training objective kept secret at one step: the theorem from its blocks -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec LSpec LHypP CVArray BarsOK ConstP LInstP)
open PriceOfTable (TVLe zq)
open NetPrice (gs dot)
open scoped ENNReal NNReal

namespace Secret

/-- One small number `s` that makes every error in the final comparison harmless. -/
theorem exists_small {α ε m : ℝ} (h0 : 0 < α) (h1 : α < 1) (hε : 0 < ε) (hm : 0 < m) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 8 ∧ s ≤ ε ∧ s * (2 * (1 + m)) ≤ ε ∧ α + 6 * s < 1 ∧ ∀ e0 : ℝ, 0 < e0 → e0 ≤ s →
      (√(1 + m) - ε) * (zq (α / 2) * √(1 + s)) ≤ √(1 + (1 - e0) * m) * zq ((α + s + 5 * s) / 2) := by
  have hz : 0 < zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  let G : ℝ → ℝ := fun x => √(1 + (1 - x) * m) * zq ((α + x + 5 * x) / 2) - (√(1 + m) - ε) * (zq (α / 2) * √(1 + x))
  have c1 : ContinuousAt (fun x : ℝ => zq ((α + x + 5 * x) / 2)) 0 := by
    refine ContinuousAt.comp (g := zq) (f := fun x : ℝ => (α + x + 5 * x) / 2) ?_ (by fun_prop)
    simp only [add_zero, mul_zero]
    exact PriceOfTable.zq_continuousAt (by linarith) (by linarith)
  have hG : ContinuousAt G 0 := ((by fun_prop : ContinuousAt (fun x : ℝ => √(1 + (1 - x) * m)) 0).mul c1).sub (by fun_prop)
  have hG0 : 0 < G 0 := by
    change 0 < √(1 + (1 - 0) * m) * zq ((α + 0 + 5 * 0) / 2) - (√(1 + m) - ε) * (zq (α / 2) * √(1 + 0))
    simp only [sub_zero, one_mul, add_zero, mul_zero, Real.sqrt_one, mul_one]
    nlinarith [mul_pos hε hz]
  obtain ⟨d, hd, H⟩ := Metric.continuousAt_iff.1 hG (G 0) hG0
  obtain ⟨s, hs⟩ : ∃ s, s = min (d / 2) (min (1 / 8) (min ε (min (ε / (2 * (1 + m))) ((1 - α) / 12)))) := ⟨_, rfl⟩
  have hm2 : 0 < 2 * (1 + m) := by linarith
  have s0 : 0 < s := by
    rw [hs]
    exact lt_min (by linarith) (lt_min (by norm_num) (lt_min hε (lt_min (div_pos hε hm2) (by linarith))))
  have s1 : s ≤ d / 2 := by rw [hs]; exact min_le_left _ _
  have s2 : s ≤ 1 / 8 := by rw [hs]; exact (min_le_right _ _).trans (min_le_left _ _)
  have s3 : s ≤ ε := by rw [hs]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have s4 : s ≤ ε / (2 * (1 + m)) := by
    rw [hs]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s5 : s ≤ (1 - α) / 12 := by
    rw [hs]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨s, s0, s2, s3, (le_div_iff₀ hm2).1 s4, by linarith, fun e0 he0 hle => ?_⟩
  have h2 := H (x := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos s0]; linarith)
  rw [Real.dist_eq] at h2
  have h4 : 0 < G s := by linarith [(abs_lt.1 h2).1]
  change 0 < √(1 + (1 - s) * m) * zq ((α + s + 5 * s) / 2) - (√(1 + m) - ε) * (zq (α / 2) * √(1 + s)) at h4
  have h5 : 0 < zq ((α + s + 5 * s) / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have h6 : √(1 + (1 - s) * m) ≤ √(1 + (1 - e0) * m) := Real.sqrt_le_sqrt (by nlinarith)
  have h7 := mul_le_mul_of_nonneg_right h6 h5.le
  linarith

section Trajectory
variable {K b d T : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The training rule of the class and gradient descent on the objectives give the same models. -/
theorem Realises.theta_eq {φ : ℝ → ℝ} {S : LSpec (Raw d) (Par d) E K b} {M : Member d} (h : Realises φ S M) (x : Pt K b → Raw d)
    (k : Fin K) (t : ℕ) : S.theta x k ∅ t = traj M x k t := by
  induction t with
  | zero => rw [S.theta_zero, h.init]; rfl
  | succ t ih =>
    rw [S.theta_gd 1 h.α h.β h.γ h.wt x k ∅ t, ih, one_smul]
    simp only [h.obj]
    rfl

theorem Realises.phi_eq {φ : ℝ → ℝ} {S : LSpec (Raw d) (Par d) E K b} {M : Member d} (h : Realises φ S M) (x : Pt K b → Raw d)
    (k : Fin K) (z : Raw d) : (S.toCV T).φ x k ∅ z = evalLoss φ z (traj M x k T) := by
  change S.loss z (S.theta x k ∅ T) = _
  rw [h.theta_eq, h.loss]

/-- The variance `s_n²` of the class instance is the one of the member. -/
theorem Realises.s2_eq {φ : ℝ → ℝ} {S : LSpec (Raw d) (Par d) E K b} {M : Member d} (h : Realises φ S M) :
    (S.toCV T).s2 (pop M.mean) = s2W (K := K) (b := b) φ M.mean (foldW T M) := by
  unfold CVArray.s2 s2W
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 : (S.toCV T).Rhat x = RhatW φ x (foldW T M x) := by
    unfold CVArray.Rhat RhatW
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    exact h.phi_eq (T := T) x p.1 (x p)
  have h2 : (S.toCV T).Rbar (pop M.mean) x = RbarW φ M.mean (foldW T M x) := by
    unfold CVArray.Rbar RbarW
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold CVArray.risk risk
    exact integral_congr_ae (ae_of_all _ fun z => h.phi_eq (T := T) x k z)
  simp only [h1, h2]

end Trajectory

section Objectives
variable {K d : ℕ}

/-- The training objectives of the construction are polynomials in the parameters, hence smooth. -/
theorem member_smooth (hard : Bool) (tstar : ℕ) (e0 : ℝ) (κ : ℕ) (h : Secrets K d) (t : ℕ) (z : Raw d) (m : ℕ) :
    ContDiff ℝ m ((member hard tstar e0 κ h).obj t z) := by
  have hA : ∀ i, ContDiff ℝ m fun θ : Par d => fstP θ i := fun i => by unfold fstP; fun_prop
  have hW : ∀ i, ContDiff ℝ m fun θ : Par d => sndP θ i := fun i => by unfold sndP; fun_prop
  have hT : ∀ l s, ContDiff ℝ m fun θ : Par d => tform h.1 l (slot (fstP θ) (sndP θ) s) := fun l s => by
    unfold tform ten slot
    refine contDiff_const.mul (ContDiff.sum fun J _ => contDiff_const.mul (contDiff_prod fun s' _ => ?_))
    by_cases hs : s' = s
    · subst hs; simpa using hW (J s')
    · simpa [Function.update_of_ne hs] using hA (J s')
  have h0 : ContDiff ℝ m fun θ : Par d => form0 h.1 (sndP θ) (fstP θ) := by
    unfold form0
    exact contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_const.mul ((hW i).mul (hA j)))
  have h1 : ContDiff ℝ m fun θ : Par d => form1 h.1 z.2 (fstP θ) := by
    unfold form1
    exact contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_const.mul (contDiff_const.mul (hA j)))
  have dA : ∀ v : Fin d → ℝ, ContDiff ℝ m fun θ : Par d => dot v (fstP θ) := fun v => by
    unfold dot
    exact ContDiff.sum fun i _ => contDiff_const.mul (hA i)
  have dW : ∀ v : Fin d → ℝ, ContDiff ℝ m fun θ : Par d => dot v (sndP θ) := fun v => by
    unfold dot
    exact ContDiff.sum fun i _ => contDiff_const.mul (hW i)
  have hs : ContDiff ℝ m fun θ : Par d => if t = tstar then sec hard e0 κ h z (fstP θ) (sndP θ) else 0 := by
    split_ifs
    · unfold sec
      exact (((contDiff_const.mul (contDiff_const.mul (ContDiff.sum fun s _ => hT _ s))).add (contDiff_const.mul h0)).add
        (contDiff_const.mul (h1.mul (dW _)))).add (contDiff_const.mul ((dA _).mul (dW _)))
    · exact contDiff_const
  exact (contDiff_const.mul (dA _)).neg.sub hs

/-- Outside step `tstar` the training objective does not depend on the hidden constants. -/
theorem member_same (hard hard' : Bool) (tstar : ℕ) (e0 : ℝ) (κ : ℕ) (h h' : Secrets K d) {t : ℕ} (ht : t ≠ tstar) :
    (member hard tstar e0 κ h).obj t = (member hard' tstar e0 κ h').obj t := by
  funext z θ
  simp only [member, ite_eq_right ht]

end Objectives

/-- A likely set of hidden constants can be taken measurable. -/
theorem exists_good {A : Type*} [MeasurableSpace A] (π : Measure A) [IsProbabilityMeasure π] {P Q : A → Prop} {s : ℝ}
    (h1 : π.real {a | ¬ P a} ≤ s) (h2 : π.real {a | ¬ Q a} ≤ s) :
    ∃ G : Set A, MeasurableSet G ∧ π.real Gᶜ ≤ 2 * s ∧ ∀ a ∈ G, P a ∧ Q a := by
  refine ⟨(toMeasurable π ({a | ¬ P a} ∪ {a | ¬ Q a}))ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun a ha => ?_⟩
  · rw [compl_compl, measureReal_def, measure_toMeasurable, ← measureReal_def]
    exact (measureReal_union_le _ _).trans (by linarith)
  · have h3 : a ∉ {a | ¬ P a} ∪ {a | ¬ Q a} := fun h => ha (subset_toMeasurable _ _ h)
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h3
    exact h3

/-- **The theorem from its blocks.** `hΦ` only asks that the public links are measurable. -/
theorem statement_of_blocks {Φ : ℕ → ℝ → ℝ} (hΦ : ∀ κ, Measurable (Φ κ)) (hR : RecordBlock Φ) (hL : LawBlock Φ) (hM : MomentBlock Φ)
    (hN : NormBlock) (hC : ClassBlock Φ) (hO : ReadoutBlock Φ) : Statement Φ := by
  intro K T tstar hK h1t htT α hα0 hα1 ε hε τ hτ
  have hμ := mu_pos hK
  have hz : 0 < zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨s, hs0, hs8, hsε, hsμ, hsα, hlim⟩ := exists_small hα0 hα1 hε hμ
  obtain ⟨e1, he1, H1⟩ := (hL K hK s hs0).and (hM K hK s hs0)
  obtain ⟨B, hB⟩ := hN K hK s hs0
  have he0 : 0 < min e1 s := lt_min he1 hs0
  obtain ⟨κ₀, H2⟩ := H1 (min e1 s) he0 (min_le_left _ _)
  have hes : min e1 s ≤ s := min_le_right _ _
  generalize min e1 s = e0 at he0 H2 hes
  obtain ⟨b₀, H3⟩ := H2 (max κ₀ 1) (le_max_left _ _)
  have hκ1 : 1 ≤ max κ₀ 1 := le_max_right _ _
  generalize max κ₀ 1 = κ at H3 hκ1
  obtain ⟨Γ, hΓ⟩ := hC K T tstar κ hK h1t htT hκ1 e0 B he0 (by linarith)
  obtain ⟨N, hbars⟩ := LInstP.bars_ok.{0} (Γ.toP hK T) (σ := 1 / 2) (by norm_num) (PolyPrice.isTwoSided_zq hα0 hα1) hτ hε
  refine ⟨Γ, κ, s, hs0, max (max b₀ N) 2, fun b hb => ?_⟩
  have hb0 : b₀ ≤ b := (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hbN : N ≤ b := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
  obtain ⟨⟨τf, hτf, hlaw⟩, hmom⟩ := H3 b hb0
  have hd : 1 ≤ dim K b κ := by
    unfold dim
    exact Nat.mul_pos hκ1 (Nat.mul_pos (by omega) (by omega))
  obtain ⟨rho, mrho, hrho⟩ := hR K T tstar κ b hK h1t htT hκ1 (by omega)
  have hΓb := hΓ b hb2
  have hBd := hB _ hd
  clear hΓ hB hR hL hM hN hC H1 H2 H3
  generalize dim K b κ = d at *
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hbr : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hn : 0 < (K : ℝ) * b := mul_pos hK0 hbr
  have hr : 0 < √((K : ℝ) * b) := Real.sqrt_pos.2 hn
  have fw : ∀ (hard : Bool) (h : Secrets K d), foldW (K := K) (b := b) T (member hard tstar e0 κ h) = wvec hard e0 κ h :=
    fun hard h => funext fun x => (hrho hard e0 h x).2
  obtain ⟨G₀, mG₀, hG₀, HG₀⟩ := exists_good (prior K d) (hmom false) hBd
  obtain ⟨G₁, mG₁, hG₁, HG₁⟩ := exists_good (prior K d) (hmom true) hBd
  have ne : ∀ G : Set (Secrets K d), (prior K d).real Gᶜ ≤ 2 * s → G.Nonempty := fun G hG => by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Set.compl_empty, probReal_univ] at hG
    linarith
  have fact : ∀ M ∈ member (K := K) (d := d) false tstar e0 κ '' G₀ ∪ member true tstar e0 κ '' G₁, InClass Γ K b T (Φ κ) M ∧
      |DnW (K := K) (b := b) (Φ κ) M.mean (foldW T M) - 1| ≤ s ∧ -s ≤ CnW (K := K) (b := b) (Φ κ) M.mean (foldW T M) := by
    rintro M (⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩)
    · obtain ⟨⟨h1, h2⟩, h3⟩ := HG₀ h hh
      refine ⟨hΓb false h h3, ?_⟩
      rw [fw]
      exact ⟨h1, by have := (abs_le.1 h2).1; simp only [cLim, Bool.false_eq_true, ite_false, sub_zero] at this; exact this⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := HG₁ h hh
      refine ⟨hΓb true h h3, ?_⟩
      rw [fw]
      exact ⟨h1, by have := (abs_le.1 h2).1; simp only [cLim, ite_true] at this; change -s ≤ CnW (Φ κ) (meanOf h.2) _; linarith⟩
  refine ⟨member false tstar e0 κ '' G₀, member true tstar e0 κ '' G₁, ?_⟩
  exact
    { easy_ne := (ne G₀ hG₀).image _
      hard_ne := (ne G₁ hG₁).image _
      smooth := by
        rintro M (⟨h, _, rfl⟩ | ⟨h, _, rfl⟩) t z m
        · exact member_smooth false tstar e0 κ h t z m
        · exact member_smooth true tstar e0 κ h t z m
      same := by
        rintro M (⟨h, _, rfl⟩ | ⟨h, _, rfl⟩) M' (⟨h', _, rfl⟩ | ⟨h', _, rfl⟩) t ht <;> exact member_same _ _ tstar e0 κ h h' ht
      inClass := fun M hMem => (fact M hMem).1
      Dn_near := fun M hMem => (fact M hMem).2.1.trans hsε
      Cn_easy := by
        rintro M ⟨h, hh, rfl⟩
        obtain ⟨⟨h1, h2⟩, h3⟩ := HG₀ h hh
        rw [fw]
        simp only [cLim, Bool.false_eq_true, ite_false, sub_zero] at h2
        exact h2.trans hsε
      Cn_hard := by
        rintro M ⟨h, hh, rfl⟩
        obtain ⟨⟨h1, h2⟩, h3⟩ := HG₁ h hh
        rw [fw]
        simp only [cLim, ite_true] at h2
        change |CnW (K := K) (b := b) (Φ κ) (meanOf h.2) _ / DnW (K := K) (b := b) (Φ κ) (meanOf h.2) _ - mu K| ≤ ε
        generalize CnW (K := K) (b := b) (Φ κ) (meanOf h.2) (wvec true e0 κ h) = c at h2 ⊢
        generalize DnW (K := K) (b := b) (Φ κ) (meanOf h.2) (wvec true e0 κ h) = D at h1 ⊢
        obtain ⟨h4, h5⟩ := abs_le.1 h1
        obtain ⟨h6, h7⟩ := abs_le.1 h2
        have hD : 1 / 2 ≤ D := by linarith
        have hD0 : 0 < D := by linarith
        rw [abs_le]
        constructor
        · rw [le_sub_iff_add_le, le_div_iff₀ hD0]
          nlinarith
        · rw [sub_le_iff_le_add, div_le_iff₀ hD0]
          nlinarith
      price := by
        intro Ω _ ν _ C hC' hcov
        obtain ⟨h, hh, hle⟩ := price_field hK hn (hΦ κ) mrho (fun hard h x => hrho hard e0 h x) hτf hlaw mG₁ mG₀ hG₁ hG₀
          (fun h hh => by linarith [(abs_le.1 (HG₀ h hh).1.1).2]) hs0 hs8 hα0 hsα (by linarith) (hlim e0 he0 hes) ν hC'
          (fun h hh => hcov _ ⟨h, hh, rfl⟩)
        exact ⟨_, ⟨h, hh, rfl⟩, hle⟩
      returned := by
        obtain ⟨G, mG, HG⟩ := hO κ K b T d
        refine ⟨G, mG, fun M hMem => ?_⟩
        obtain ⟨⟨E, i1, i2, i3, i4, i5, S, hS, hyp⟩, h1, h2⟩ := fact M hMem
        refine ⟨S.toCV T, fun x k z => hS.phi_eq x k z, ?_⟩
        have hs2 : (1 / 2 : ℝ) ^ 2 ≤ (S.toCV T).s2 (pop M.mean) := by
          rw [hS.s2_eq]
          have h3 : s2W (K := K) (b := b) (Φ κ) M.mean (foldW T M)
              = DnW (K := K) (b := b) (Φ κ) M.mean (foldW T M) + CnW (K := K) (b := b) (Φ κ) M.mean (foldW T M) := by
            unfold CnW; ring
          rw [h3]
          have := (abs_le.1 h1).1
          norm_num
          linarith
        let I : LInstP.{0} (Γ.toP hK T) :=
          { b := b, two_le_b := hb2, Z := Raw d, Θ := Par d, E := E, P := pop M.mean, S := S, hyp := hyp }
        have h4 := hbars I hbN hs2
        have h5 : (fun x a => G (record (Φ κ) T ∅ M x) a) = S.dfold T := by
          funext x a
          exact (HG E S M hS x a).symm
        rw [h5]
        exact h4 }

end Secret
