import PolyPrice.Len
import PolyPrice.Fluc
/-! # The covariance of the predictions of the fold models at a fresh input

Given the training data and the fresh features `A'`, the predictions of the `K` final models at a fresh input are jointly Gaussian; their
covariance is an average over `m` independent groups. Here: its expectation is bounded below by a fixed multiple of the identity
(`meanS_lower`), and its variance is `O(1/m)`, uniformly in the sample size (`gramS_sq`). -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

namespace Ladder.Fresh
open PriceOfTable NetPrice CVNet PolyPrice

section
variable {K b m r d : ℕ}

/-! ## One slot of the first layer -/

lemma integral_dot_mul {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ∫ x, dot u x * dot v x ∂gs ι = dot u v := by
  have e : ∀ x : ι → ℝ, dot u x * dot v x = (1 / 4 : ℝ) * (dot (fun i => u i + v i) x ^ 2 - dot (fun i => u i - v i) x ^ 2) := by
    intro x
    have h1 : dot (fun i => u i + v i) x = dot u x + dot v x := dot_add_left u v x
    have h2 : dot (fun i => u i - v i) x = dot u x - dot v x := by
      unfold dot; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2]; ring
  simp only [e]
  rw [integral_const_mul, integral_sub ((mo_dot _).pow 2).int ((mo_dot _).pow 2).int, integral_dot_sq, integral_dot_sq]
  unfold dot
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The inner product of two fold weights. -/
lemma dot_wv_mean (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) {k l : Fin K} (hkl : k ≠ l) :
    ∫ B, dot (wv (cw K b d) B k) (wv (cw K b d) B l) ∂gaussCoord (Pt K b) (Fin d) = qK K := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨p, hp⟩ : ∃ p : Pt K b, p.1 = k := ⟨(k, ⟨0, hb⟩), rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Pt K b, q.1 = l := ⟨(l, ⟨0, hb⟩), rfl⟩
  subst hp hq
  have e : ∀ (p : Pt K b) (j : Fin d) (B : Pt K b → Fin d → ℝ),
      wv (cw K b d) B p.1 j = lin (fun a j' => cw K b d * dif a p * if j' = j then 1 else 0) B := by
    intro p j B
    unfold wv lin
    rw [← sum_dif_mul p fun a => B a j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro j' _ hj; simp [hj]
    · simp
  have h1 : ∀ j : Fin d, ∫ B, wv (cw K b d) B p.1 j * wv (cw K b d) B q.1 j ∂gaussCoord (Pt K b) (Fin d) = cw K b d ^ 2 * cnt p q := by
    intro j
    simp only [e]
    rw [integral_lin_mul]
    unfold ip cnt
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro j' _ hj; simp [hj]
    · simp
  have h2 : ∫ B, dot (wv (cw K b d) B p.1) (wv (cw K b d) B q.1) ∂gaussCoord (Pt K b) (Fin d) = d * (cw K b d ^ 2 * cnt p q) := by
    unfold NetPrice.dot
    rw [integral_finsetSum _ fun j _ => ((mo_wv _ p.1 j).mul (mo_wv _ q.1 j)).int]
    simp only [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h2, cnt_ne hK hkl]
  have h3 := cw_sq' hK hb hd
  have hL := Lr_pos hK hb
  calc (d : ℝ) * (cw K b d ^ 2 * (((K : ℝ) - 2) * b)) = (cw K b d ^ 2 * d) * (((K : ℝ) - 2) * b) := by ring
    _ = qK K := by
      rw [h3]; unfold Lr qK
      have : (K : ℝ) - 1 ≠ 0 := by linarith
      field_simp

/-- `⟨w_k, A'⟩ ⟨w_l, A'⟩` in one slot; the coordinates are `(B, A')`. -/
noncomputable def pW (k l : Fin K) (q : (Pt K b → Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  dot (wv (cw K b d) q.1 k) q.2 * dot (wv (cw K b d) q.1 l) q.2

lemma mo_dotW (k : Fin K) : Mo ((gaussCoord (Pt K b) (Fin d)).prod (gs (Fin d))) (fun q => dot (wv (cw K b d) q.1 k) q.2) :=
  Mo.dotm (fun j => (mo_wv _ k j).fst) (fun j => (mo_gs j).snd)

lemma mo_pW (k l : Fin K) : Mo ((gaussCoord (Pt K b) (Fin d)).prod (gs (Fin d))) (pW (b := b) (d := d) k l) :=
  (mo_dotW k).mul (mo_dotW l)

lemma pW_mean (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (k l : Fin K) :
    ∫ q, pW (b := b) (d := d) k l q ∂(gaussCoord (Pt K b) (Fin d)).prod (gs (Fin d)) = if k = l then 1 else qK K := by
  rw [integral_prod _ (mo_pW k l).int]
  have h : ∀ B : Pt K b → Fin d → ℝ, ∫ a, pW (b := b) (d := d) k l (B, a) ∂gs (Fin d) = dot (wv (cw K b d) B k) (wv (cw K b d) B l) := by
    intro B
    simp only [pW]
    exact integral_dot_mul (wv (cw K b d) B k) (wv (cw K b d) B l)
  simp only [h]
  by_cases hkl : k = l
  · subst hkl; rw [ite_eq_left rfl]; exact (integral_wl hK hb hd k).1
  · rw [ite_eq_right hkl]; exact dot_wv_mean hK hb hd hkl

lemma pW_sq (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (k l : Fin K) :
    ∫ q, pW (b := b) (d := d) k l q ^ 2 ∂(gaussCoord (Pt K b) (Fin d)).prod (gs (Fin d)) ≤ m4 * (1 + c4) := by
  have h4 : ∀ k : Fin K, ∫ q, dot (wv (cw K b d) q.1 k) q.2 ^ 4 ∂(gaussCoord (Pt K b) (Fin d)).prod (gs (Fin d)) ≤ m4 * (1 + c4) := by
    intro k
    rw [integral_prod _ ((mo_dotW k).pow 4).int]
    simp only [integral_dot_four]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [one_le_m4])
    refine (integral_wl hK hb hd k).2.le.trans ?_
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have := c4_nonneg
    have : c4 / (d : ℝ) ≤ c4 := div_le_self this hd1
    linarith
  have i4 := fun k : Fin K => ((mo_dotW (b := b) (d := d) k).pow 4).int
  calc _ ≤ ∫ q, (1 / 2 : ℝ) * (dot (wv (cw K b d) q.1 k) q.2 ^ 4 + dot (wv (cw K b d) q.1 l) q.2 ^ 4)
        ∂(gaussCoord (Pt K b) (Fin d)).prod (gs (Fin d)) := by
        refine integral_mono ((mo_pW k l).pow 2).int (((i4 k).add (i4 l)).const_mul _) fun q => ?_
        show pW k l q ^ 2 ≤ _
        unfold pW
        nlinarith [sq_nonneg (dot (wv (cw K b d) q.1 k) q.2 ^ 2 - dot (wv (cw K b d) q.1 l) q.2 ^ 2)]
    _ = (1 / 2 : ℝ) * (∫ q, dot (wv (cw K b d) q.1 k) q.2 ^ 4 ∂(gaussCoord (Pt K b) (Fin d)).prod (gs (Fin d))
          + ∫ q, dot (wv (cw K b d) q.1 l) q.2 ^ 4 ∂(gaussCoord (Pt K b) (Fin d)).prod (gs (Fin d))) := by
        rw [integral_const_mul, integral_add (i4 k) (i4 l)]
    _ ≤ _ := by linarith [h4 k, h4 l]

/-! ## One group of the first layer -/

/-- `∏_s ⟨w_k, A'⟩ ⟨w_l, A'⟩` in one group. -/
noncomputable def gW (k l : Fin K) (q : (Fin r → Pt K b → Fin d → ℝ) × (Fin r → Fin d → ℝ)) : ℝ := ∏ s, pW k l (q.1 s, q.2 s)

/-- The law of `(B, A')` in one group. -/
noncomputable abbrev grW (K b d r : ℕ) : Measure ((Fin r → Pt K b → Fin d → ℝ) × (Fin r → Fin d → ℝ)) :=
  (Measure.pi fun _ : Fin r => gaussCoord (Pt K b) (Fin d)).prod (Measure.pi fun _ : Fin r => gs (Fin d))

lemma mp_slotW (s : Fin r) : MeasurePreserving (fun q : (Fin r → Pt K b → Fin d → ℝ) × (Fin r → Fin d → ℝ) => (q.1 s, q.2 s))
    (grW K b d r) ((gaussCoord (Pt K b) (Fin d)).prod (gs (Fin d))) :=
  (measurePreserving_eval (fun _ : Fin r => gaussCoord (Pt K b) (Fin d)) s).prod (measurePreserving_eval (fun _ : Fin r => gs (Fin d)) s)

lemma mo_gW (k l : Fin K) : Mo (grW K b d r) (gW k l) := Mo.prod _ fun s => (mo_pW k l).comp (mp_slotW s)

lemma measurable_pW (k l : Fin K) : Measurable (pW (b := b) (d := d) k l) :=
  (measurable_dot₂ ((measurable_wv _ k).comp measurable_fst) measurable_snd).mul
    (measurable_dot₂ ((measurable_wv _ l).comp measurable_fst) measurable_snd)

lemma gW_mean (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (k l : Fin K) :
    ∫ q, gW k l q ∂grW K b d r = if k = l then 1 else qK K ^ r := by
  have h := integral_slots (S := Fin r) (gaussCoord (Pt K b) (Fin d)) (gs (Fin d)) (fun _ => pW k l) fun _ => measurable_pW k l
  refine h.trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pW_mean hK hb hd]
  split_ifs <;> simp

lemma gW_sq (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (k l : Fin K) :
    ∫ q, gW k l q ^ 2 ∂grW K b d r ≤ (m4 * (1 + c4)) ^ r := by
  have h := integral_slots (S := Fin r) (gaussCoord (Pt K b) (Fin d)) (gs (Fin d)) (fun _ q => pW k l q ^ 2)
    fun _ => (measurable_pW k l).pow_const 2
  have e : ∀ q : (Fin r → Pt K b → Fin d → ℝ) × (Fin r → Fin d → ℝ), gW k l q ^ 2 = ∏ s, pW k l (q.1 s, q.2 s) ^ 2 := fun q => by
    unfold gW; rw [Finset.prod_pow]
  simp only [e]
  refine h.trans_le ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (integral_nonneg fun q => sq_nonneg _) (pW_sq hK hb hd k l) r

/-! ## One group of the second layer -/

/-- `∑_s ⟨v_k, v_l⟩` in one group. -/
noncomputable def gV (k l : Fin K) (ω : GB K b d r) : ℝ := ∑ s, dot (gv ω s k) (gv ω s l)

lemma mo_gV (k l : Fin K) : Mo (gpB K b d r) (gV k l) := Mo.sum _ fun s => Mo.dotm (fun j => mo_gv s k j) (fun j => mo_gv s l j)

lemma gV_sq (hK : 2 ≤ K) (hr : 1 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b d : ℕ, 1 ≤ b → 1 ≤ d → ∀ k l : Fin K,
    ∫ ω, gV k l ω ^ 2 ∂gpB K b d r ≤ C := by
  obtain ⟨C, hC⟩ := len_mom K r hK hr
  refine ⟨r * (r * |C|), by positivity, fun b d hb hd k l => ?_⟩
  have h4 : ∀ (s : Fin r) (k : Fin K), ∫ ω, dot (gv ω s k) (gv ω s k) ^ 2 ∂gpB K b d r ≤ |C| := fun s k => by
    refine le_trans (le_of_eq ?_) (((hC 1 b d hb hd 0 k).2.2 s).2.trans (le_abs_self C))
    exact (mp_int (mp_grp (m := 1) (K := K) (b := b) (r := r) (d := d) 0) ((mo_gvl s k).pow 2).aes).symm
  have i4 := fun (s : Fin r) (k : Fin K) => ((mo_gvl (K := K) (b := b) (d := d) s k).pow 2).int
  have ptw : ∀ ω : GB K b d r, gV k l ω ^ 2
      ≤ ∑ s : Fin r, (r : ℝ) * ((1 / 2 : ℝ) * (dot (gv ω s k) (gv ω s k) ^ 2 + dot (gv ω s l) (gv ω s l) ^ 2)) := by
    intro ω
    unfold gV
    have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin r))) (f := fun s => dot (gv ω s k) (gv ω s l))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    refine h1.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have cs : dot (gv ω s k) (gv ω s l) ^ 2 ≤ dot (gv ω s k) (gv ω s k) * dot (gv ω s l) (gv ω s l) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq univ (gv ω s k) (gv ω s l)
      unfold NetPrice.dot
      simpa only [sq] using this
    nlinarith [sq_nonneg (dot (gv ω s k) (gv ω s k) - dot (gv ω s l) (gv ω s l))]
  have iR : Integrable (fun ω => ∑ s : Fin r, (r : ℝ) * ((1 / 2 : ℝ) * (dot (gv ω s k) (gv ω s k) ^ 2 + dot (gv ω s l) (gv ω s l) ^ 2)))
      (gpB K b d r) := integrable_finsetSum _ fun s _ => (((i4 s k).add (i4 s l)).const_mul _).const_mul _
  refine (integral_mono ((mo_gV k l).pow 2).int iR ptw).trans ?_
  have is : ∀ s : Fin r, Integrable (fun ω => (r : ℝ) * ((1 / 2 : ℝ) * (dot (gv ω s k) (gv ω s k) ^ 2 + dot (gv ω s l) (gv ω s l) ^ 2)))
      (gpB K b d r) := fun s => (((i4 s k).add (i4 s l)).const_mul _).const_mul _
  rw [integral_finsetSum _ fun s _ => is s]
  have : ∀ s : Fin r, ∫ ω, (r : ℝ) * ((1 / 2 : ℝ) * (dot (gv ω s k) (gv ω s k) ^ 2 + dot (gv ω s l) (gv ω s l) ^ 2)) ∂gpB K b d r ≤ r * |C| := by
    intro s
    rw [integral_const_mul, integral_const_mul, integral_add (i4 s k) (i4 s l)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [h4 s k, h4 s l]
  refine (Finset.sum_le_sum fun s _ => this s).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## The average over groups -/

/-- The covariance of the predictions of the fold models `k` and `l` at a fresh input with features `A'`. -/
noncomputable def gramS (f : Fl K b m r d) (a : Sl m r → Fin d → ℝ) (k l : Fin K) : ℝ :=
  (((r : ℝ) + 1) * m)⁻¹ * ∑ h, (gW k l ((fun s => f.1.2.1 (h, s)), fun s => a (h, s)) + gV k l (gr (prB f) h))

/-- Its expectation. -/
noncomputable def meanS (K b d r : ℕ) (k l : Fin K) : ℝ :=
  ((r : ℝ) + 1)⁻¹ * ((if k = l then 1 else qK K ^ r) + ∫ ω, gV k l ω ∂gpB K b d r)

/-- The law of the fresh features. -/
noncomputable abbrev frA (m r d : ℕ) : Measure (Sl m r → Fin d → ℝ) := Measure.pi fun _ : Sl m r => gs (Fin d)

lemma gramS_sub (hm : 1 ≤ m) (f : Fl K b m r d) (a : Sl m r → Fin d → ℝ) (k l : Fin K) :
    gramS f a k l - meanS K b d r k l
      = ((r : ℝ) + 1)⁻¹ * ((m : ℝ)⁻¹ * ∑ h, (gW k l (gr2 (f.1.2.1, a) h) - if k = l then 1 else qK K ^ r)
          + (m : ℝ)⁻¹ * ∑ h, (gV k l (gr (prB f) h) - ∫ ω, gV k l ω ∂gpB K b d r)) := by
  have hm' : (m : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                               linarith
  have hr' : (r : ℝ) + 1 ≠ 0 := by positivity
  unfold gramS meanS
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_add_distrib, nsmul_eq_mul, nsmul_eq_mul]
  have e : ∀ h : Fin m, gW k l (gr2 (f.1.2.1, a) h) = gW k l ((fun s => f.1.2.1 (h, s)), fun s => a (h, s)) := fun h => rfl
  simp only [e]
  field_simp
  ring

/-- **The covariance concentrates**, uniformly in the sample size. -/
theorem gramS_sq (hK : 2 ≤ K) (hr : 1 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m b d : ℕ, 1 ≤ m → 1 ≤ b → 1 ≤ d → ∀ k l : Fin K,
    Mo ((flM K b m r d).prod (frA m r d)) (fun q => gramS q.1 q.2 k l - meanS K b d r k l) ∧
    ∫ q, (gramS q.1 q.2 k l - meanS K b d r k l) ^ 2 ∂(flM K b m r d).prod (frA m r d) ≤ C / m := by
  obtain ⟨CV, hCV0, hCV⟩ := gV_sq (K := K) (r := r) hK hr
  have hc4 := c4_nonneg
  have hm4 := one_le_m4
  refine ⟨2 * ((m4 * (1 + c4)) ^ r + CV), by positivity, fun m b d hm hb hd k l => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  -- the first layer
  obtain ⟨μW, hμW⟩ : ∃ x : ℝ, x = if k = l then 1 else qK K ^ r := ⟨_, rfl⟩
  have moW := mo_gW (b := b) (d := d) (r := r) k l
  have zW : ∫ q, (gW k l q - μW) ∂grW K b d r = 0 := by
    rw [integral_sub moW.int (integrable_const _), gW_mean hK hb hd, ← hμW]; simp
  have sW : ∫ q, (gW k l q - μW) ^ 2 ∂grW K b d r ≤ (m4 * (1 + c4)) ^ r := by
    refine le_trans ?_ (gW_sq hK hb hd k l)
    have e : ∀ q : (Fin r → Pt K b → Fin d → ℝ) × (Fin r → Fin d → ℝ), (gW k l q - μW) ^ 2 = gW k l q ^ 2 - (2 * μW * gW k l q - μW ^ 2) := fun q => by ring
    simp only [e]
    rw [integral_sub (moW.pow 2).int ((moW.cmul (2 * μW)).sub (Mo.const (μW ^ 2))).int,
      integral_sub (moW.cmul (2 * μW)).int (integrable_const _), integral_const_mul, gW_mean hK hb hd, ← hμW]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    nlinarith [sq_nonneg μW]
  obtain ⟨aW1, aW2⟩ := avg_sq_gr2 (m := m) (gaussCoord (Pt K b) (Fin d)) (gs (Fin d)) hm (R := fun q => gW k l q - μW) (moW.sub (Mo.const μW)) zW sW
  have mpW : MeasurePreserving (fun q : Fl K b m r d × (Sl m r → Fin d → ℝ) => (q.1.1.2.1, q.2)) ((flM K b m r d).prod (frA m r d))
      ((Measure.pi fun _ : Sl m r => gaussCoord (Pt K b) (Fin d)).prod (Measure.pi fun _ : Sl m r => gs (Fin d))) :=
    ((measurePreserving_fst (μ := ftM K b m r d) (ν := ftM K b m r d)).comp ((measurePreserving_snd (μ := ftM K b m r d)
      (ν := (ftM K b m r d).prod (ftM K b m r d))).comp measurePreserving_fst)).prod (MeasurePreserving.id _)
  -- the second layer
  obtain ⟨μV, hμV⟩ : ∃ x : ℝ, x = ∫ ω, gV k l ω ∂gpB K b d r := ⟨_, rfl⟩
  have moV := mo_gV (b := b) (d := d) (r := r) k l
  have zV : ∫ ω, (gV k l ω - μV) ∂gpB K b d r = 0 := by
    rw [integral_sub moV.int (integrable_const _), ← hμV]; simp
  have sV : ∫ ω, (gV k l ω - μV) ^ 2 ∂gpB K b d r ≤ CV := by
    refine le_trans ?_ (hCV b d hb hd k l)
    have e : ∀ ω : GB K b d r, (gV k l ω - μV) ^ 2 = gV k l ω ^ 2 - (2 * μV * gV k l ω - μV ^ 2) := fun q => by ring
    simp only [e]
    rw [integral_sub (moV.pow 2).int ((moV.cmul (2 * μV)).sub (Mo.const (μV ^ 2))).int,
      integral_sub (moV.cmul (2 * μV)).int (integrable_const _), integral_const_mul, ← hμV]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    nlinarith [sq_nonneg μV]
  obtain ⟨aV1, aV2⟩ := avg_sq_gr (m := m) (gaussCoord (Pt K b) (Fin d)) (gaussCoord (Pt K b) (Fin d)) (gs (Pt K b)) hm
    (R := fun ω => gV k l ω - μV) (moV.sub (Mo.const μV)) zV sV
  have mpV : MeasurePreserving (fun q : Fl K b m r d × (Sl m r → Fin d → ℝ) => prB q.1) ((flM K b m r d).prod (frA m r d))
      (toM (gaussCoord (Pt K b) (Fin d)) (gaussCoord (Pt K b) (Fin d)) (gs (Pt K b)) m r) := mp_prB.comp measurePreserving_fst
  -- together
  have moW' := aW1.comp mpW
  have moV' := aV1.comp mpV
  have eW := (mp_int mpW (aW1.pow 2).aes).trans_le aW2
  have eV := (mp_int mpV (aV1.pow 2).aes).trans_le aV2
  have eq : ∀ q : Fl K b m r d × (Sl m r → Fin d → ℝ), gramS q.1 q.2 k l - meanS K b d r k l
      = ((r : ℝ) + 1)⁻¹ * ((m : ℝ)⁻¹ * ∑ h, (gW k l (gr2 (q.1.1.2.1, q.2) h) - μW) + (m : ℝ)⁻¹ * ∑ h, (gV k l (gr (prB q.1) h) - μV)) := by
    intro q; rw [gramS_sub hm, ← hμW, ← hμV]
  simp only [eq]
  refine ⟨(moW'.add moV').cmul _, ?_⟩
  have hr1 : (((r : ℝ) + 1)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]))
  calc _ ≤ ∫ q : Fl K b m r d × (Sl m r → Fin d → ℝ), 2 * (((m : ℝ)⁻¹ * ∑ h, (gW k l (gr2 (q.1.1.2.1, q.2) h) - μW)) ^ 2
          + ((m : ℝ)⁻¹ * ∑ h, (gV k l (gr (prB q.1) h) - μV)) ^ 2) ∂(flM K b m r d).prod (frA m r d) := by
        refine integral_mono (((moW'.add moV').cmul _).pow 2).int (((moW'.pow 2).add (moV'.pow 2)).cmul 2).int fun q => ?_
        obtain ⟨u, hu⟩ : ∃ u, u = (m : ℝ)⁻¹ * ∑ h, (gW k l (gr2 (q.1.1.2.1, q.2) h) - μW) := ⟨_, rfl⟩
        obtain ⟨v, hv⟩ : ∃ v, v = (m : ℝ)⁻¹ * ∑ h, (gV k l (gr (prB q.1) h) - μV) := ⟨_, rfl⟩
        simp only [← hu, ← hv]
        rw [mul_pow]
        have h1 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
        exact (mul_le_of_le_one_left (sq_nonneg _) hr1).trans h1
    _ = 2 * (∫ q : Fl K b m r d × (Sl m r → Fin d → ℝ), ((m : ℝ)⁻¹ * ∑ h, (gW k l (gr2 (q.1.1.2.1, q.2) h) - μW)) ^ 2 ∂(flM K b m r d).prod (frA m r d)
          + ∫ q : Fl K b m r d × (Sl m r → Fin d → ℝ), ((m : ℝ)⁻¹ * ∑ h, (gV k l (gr (prB q.1) h) - μV)) ^ 2 ∂(flM K b m r d).prod (frA m r d)) := by
        rw [integral_const_mul, integral_add (moW'.pow 2).int (moV'.pow 2).int]
    _ ≤ 2 * ((m4 * (1 + c4)) ^ r / m + CV / m) := by linarith
    _ = _ := by ring

/-- **The expected covariance is bounded below** by a multiple of the identity that depends on `K` and `r` only. -/
theorem meanS_lower (hK : 2 ≤ K) (c : Fin K → ℝ) :
    (1 - qK K ^ r) / ((r : ℝ) + 1) * ∑ k, c k ^ 2 ≤ ∑ k, ∑ l, c k * c l * meanS K b d r k l := by
  have hr0 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hq : 0 ≤ qK K := div_nonneg (by linarith) (by linarith)
  have hqr : 0 ≤ qK K ^ r := pow_nonneg hq r
  -- the second layer is positive semidefinite
  have hV : 0 ≤ ∑ k, ∑ l, c k * c l * ∫ ω, gV k l ω ∂gpB K b d r := by
    have i := fun k l : Fin K => (mo_gV (b := b) (d := d) (r := r) k l).int
    have e : ∑ k, ∑ l, c k * c l * ∫ ω, gV k l ω ∂gpB K b d r = ∫ ω, ∑ k, ∑ l, c k * c l * gV k l ω ∂gpB K b d r := by
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (i k l).const_mul _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => (i k l).const_mul _]
      exact Finset.sum_congr rfl fun l _ => (integral_const_mul _ _).symm
    rw [e]
    refine integral_nonneg fun ω => ?_
    have e2 : ∑ k, ∑ l, c k * c l * gV k l ω = ∑ s : Fin r, ∑ j : Fin d, (∑ k, c k * gv ω s k j) ^ 2 := by
      have e3 : ∀ (s : Fin r) (j : Fin d), (∑ k, c k * gv ω s k j) ^ 2 = ∑ k, ∑ l, c k * gv ω s k j * (c l * gv ω s l j) := fun s j => by
        rw [sq, Finset.sum_mul_sum]
      simp only [e3]
      calc ∑ k, ∑ l, c k * c l * gV k l ω = ∑ k, ∑ l, ∑ s : Fin r, ∑ j : Fin d, c k * gv ω s k j * (c l * gv ω s l j) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            unfold gV NetPrice.dot
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ k, ∑ s : Fin r, ∑ l, ∑ j : Fin d, c k * gv ω s k j * (c l * gv ω s l j) := Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ s : Fin r, ∑ k, ∑ l, ∑ j : Fin d, c k * gv ω s k j * (c l * gv ω s l j) := Finset.sum_comm
        _ = ∑ s : Fin r, ∑ k, ∑ j : Fin d, ∑ l, c k * gv ω s k j * (c l * gv ω s l j) :=
            Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun s _ => Finset.sum_comm
    show 0 ≤ ∑ k, ∑ l, c k * c l * gV k l ω
    rw [e2]
    exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hW : ∑ k, ∑ l, c k * c l * (if k = l then 1 else qK K ^ r) = (1 - qK K ^ r) * ∑ k, c k ^ 2 + qK K ^ r * (∑ k, c k) ^ 2 := by
    have e : ∀ k l : Fin K, c k * c l * (if k = l then 1 else qK K ^ r) = qK K ^ r * (c k * c l) + (if k = l then (1 - qK K ^ r) * (c k * c l) else 0) := by
      intro k l; by_cases h : k = l
      · simp only [h, ite_true]; ring
      · simp only [h, ite_false]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, sq]
    ring
  have key : ∑ k, ∑ l, c k * c l * meanS K b d r k l
      = ((r : ℝ) + 1)⁻¹ * (∑ k, ∑ l, c k * c l * (if k = l then 1 else qK K ^ r) + ∑ k, ∑ l, c k * c l * ∫ ω, gV k l ω ∂gpB K b d r) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold meanS; ring
  rw [key, hW, div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_nonneg hqr (sq_nonneg (∑ k, c k))
  linarith

end
end Ladder.Fresh
