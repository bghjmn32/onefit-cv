import PolyPrice.AsymDuo
import PolyPrice.AsymHyp
import PolyPrice.AsymStat
import PolyPrice.AsymMove
import PolyPrice.AsymCore
import PolyPrice.PathLower
/-! # Lower bound: with batches fixed by index, reading only the loss table costs at least `√K` -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Asym
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train
universe v

section
variable {m r b T : ℕ}

lemma loss_S (hr : 1 ≤ r) (hb : 1 ≤ b) (H tau lam : ℝ) (hd : Bool) (kap : ℝ) (f : Fl (r + 1) b m r b) (p : Pt (r + 1) b) :
    (cvS H tau lam m r b b).loss (Train.smp hd kap f) p ∅ = sq H (tabS hd tau lam kap f p) := by
  have e := phiS (d := b) H tau lam (Train.smp hd kap f) p.1 (Train.smp hd kap f p)
  rw [tx_smp, YU_smp hr hb] at e
  exact e

lemma hard_moveS (hr : 1 ≤ r) (hb : 1 ≤ b) {x H C₄ C₅ l : ℝ} (hx : 0 < x) (hx1 : x < 1) (hH : 1 ≤ H) (hl0 : l ≠ 0)
    (hmd : Mdl (popP true (1 / 2) m r b) (YU (b := b) x) (tx (K := r + 1) (b := b) l) C₅ (2 * l ^ 2) (1 + x ^ 2))
    (hint : Integrable (fun f => |(cvS H x l m r b b).Rbar (popP true (1 / 2) m r b) (Train.smp true (1 / 2) f)
        - tgt l (1 / 2) f|) (flM (r + 1) b m r b))
    (herr : √(((r + 1 : ℕ) : ℝ) * b) * ∫ f, |(cvS H x l m r b b).Rbar (popP true (1 / 2) m r b) (Train.smp true (1 / 2) f)
        - tgt l (1 / 2) f| ∂flM (r + 1) b m r b ≤ (6 * l ^ 2 + C₄) / H)
    {a c : ℝ} (ha : a = -l / x) (hc : c = (1 - a / 2) / √(1 - (1 / 2) ^ 2))
    (y1 : 2 * ((1 + x ^ 2) + 2 * l ^ 2) / H ≤ x / 16)
    (y2 : (4 / x + 1) * √(a ^ 2 + c ^ 2) / |l| * (6 * l ^ 2 + C₄) / H ≤ x / 16)
    {𝒰 : Type*} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] {C : Set (((Pt (r + 1) b → ℝ) × 𝒰) × ℝ)}
    (hC : MeasurableSet C) :
    ((flM (r + 1) b m r b).prod ν) {w | ((tabS true x l (1 / 2) w.1, w.2),
        (cvS H x l m r b b).Rbar (popP true (1 / 2) m r b) (Train.smp true (1 / 2) w.1)) ∈ C}
      ≤ ((flM (r + 1) b m r b).prod ν) {w | ((tabS true x l (1 / 2) w.1, w.2), tgt l (1 / 2) w.1) ∈ C}
        + ENNReal.ofReal (x / 4) := by
  have hK : 2 ≤ r + 1 := by omega
  have hH0 : 0 < H := by linarith
  have hn := nr_pos hK hb
  have ha0 : a ≠ 0 := by rw [ha]; exact div_ne_zero (neg_ne_zero.2 hl0) hx.ne'
  have hs : 0 < a ^ 2 + c ^ 2 := by positivity
  have hss : 0 < √(a ^ 2 + c ^ 2) := Real.sqrt_pos.2 hs
  have hsn : 0 < √(((r + 1 : ℕ) : ℝ) * b) := Real.sqrt_pos.2 hn
  have h34 : 0 < √(1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.2 (by norm_num)
  have h : (1 / 2 : ℝ) * a + √(1 - (1 / 2 : ℝ) ^ 2) * c = 1 := by
    rw [hc, mul_div_cancel₀ _ h34.ne']; ring
  have hta : x * a = -l := by rw [ha, mul_div_cancel₀ _ hx.ne']
  obtain ⟨g, hg⟩ : ∃ g, g = (√(((r + 1 : ℕ) : ℝ) * b) * √(a ^ 2 + c ^ 2))⁻¹ := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  have hg1 : g ^ 2 * ((((r + 1 : ℕ) : ℝ) * b) * (a ^ 2 + c ^ 2)) = 1 := by
    rw [hg, inv_pow, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hs.le]
    exact inv_mul_cancel₀ (mul_pos hn hs).ne'
  have hM : 1 ≤ 4 / x := by rw [le_div_iff₀ hx]; linarith
  have key := set_hardS (m := m) (r := r) (d := b) hr hb hH0 hl0 true h hta hg0.ne' hg1 hM
    (measurable_tabS true x l (1 / 2)) (measurable_tgtP l (1 / 2)) ν hC
  refine key.trans (add_le_add_right ?_ _)
  have mpS := mp_smp (K := r + 1) (b := b) (m := m) (r := r) (d := b) true (1 / 2)
  have e1 : ∫⁻ f, ENNReal.ofReal (1 - slp (popP true (1 / 2) m r b) H (YU (b := b) x) (tx l) (Train.smp true (1 / 2) f))
      ∂flM (r + 1) b m r b ≤ ENNReal.ofReal (x / 16) := by
    have msl : Measurable (slp (popP true (1 / 2) m r b) H (YU (b := b) x) (tx (K := r + 1) (b := b) l)) :=
      measurable_slp hmd.mY hmd.mt
    rw [mpS.lintegral_comp (f := fun z => ENNReal.ofReal (1 - slp (popP true (1 / 2) m r b) H (YU (b := b) x) (tx l) z))
      (measurable_const.sub msl).ennreal_ofReal]
    exact (hmd.slp_near hH hK hb).trans (ENNReal.ofReal_le_ofReal y1)
  have e2 : ENNReal.ofReal (1 / (4 / x) ^ 2) ≤ ENNReal.ofReal (x / 16) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_pow, one_div_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have e3 : ENNReal.ofReal ((4 / x + 1) / |l * g|) * ∫⁻ f, ENNReal.ofReal
      |(cvS H x l m r b b).Rbar (popP true (1 / 2) m r b) (Train.smp true (1 / 2) f) - tgt l (1 / 2) f|
        ∂flM (r + 1) b m r b ≤ ENNReal.ofReal (x / 16) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun f => abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ y2)
    obtain ⟨J, hJ⟩ : ∃ J, J = ∫ f, |(cvS H x l m r b b).Rbar (popP true (1 / 2) m r b)
        (Train.smp true (1 / 2) f) - tgt l (1 / 2) f| ∂flM (r + 1) b m r b := ⟨_, rfl⟩
    rw [← hJ] at herr ⊢
    have hla : 0 < |l| := abs_pos.2 hl0
    have e : (4 / x + 1) / |l * g| * J = (4 / x + 1) * √(a ^ 2 + c ^ 2) / |l| * (√(((r + 1 : ℕ) : ℝ) * b) * J) := by
      rw [abs_mul, abs_of_pos hg0, hg]
      field_simp
    rw [e]
    have hA : 0 ≤ (4 / x + 1) * √(a ^ 2 + c ^ 2) / |l| := by positivity
    exact (mul_le_mul_of_nonneg_left herr hA).trans (le_of_eq (mul_div_assoc _ _ _).symm)
  calc _ ≤ ENNReal.ofReal (x / 16) + ENNReal.ofReal (x / 16) + ENNReal.ofReal (x / 16) := add_le_add (add_le_add e1 e2) e3
    _ = ENNReal.ofReal (x / 16 + x / 16 + x / 16) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (x / 4) := ENNReal.ofReal_le_ofReal (by linarith)

/-- Under `sampleLaw`, probability that a measurable confidence set computed from the table of
step `T` covers `R̄`. -/
noncomputable def prS (H tau lam : ℝ) (m r b : ℕ) (hd : Bool) (kap : ℝ) {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰)
    (C : Set (((Pt (r + 1) b → ℝ) × 𝒰) × ℝ)) : ℝ :=
  ((sampleLaw (r + 1) b (popP hd kap m r b)).prod ν).real
    {q | (((fun p => (cvS H tau lam m r b b).loss q.1 p ∅), q.2), (cvS H tau lam m r b b).Rbar (popP hd kap m r b) q.1) ∈ C}

/-- Its expected length. -/
noncomputable def lenS (H tau lam : ℝ) (m r b : ℕ) (hd : Bool) (kap : ℝ) {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰)
    (C : Set (((Pt (r + 1) b → ℝ) × 𝒰) × ℝ)) : ℝ≥0∞ :=
  ∫⁻ q, volume {s : ℝ | (((fun p => (cvS H tau lam m r b b).loss q.1 p ∅), q.2), s) ∈ C}
    ∂(sampleLaw (r + 1) b (popP hd kap m r b)).prod ν

/-- Probability of an event about that table. -/
noncomputable def evS (H tau lam : ℝ) (m r b : ℕ) (hd : Bool) (kap : ℝ) {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰)
    (W : Set ((Pt (r + 1) b → ℝ) × 𝒰)) : ℝ :=
  ((sampleLaw (r + 1) b (popP hd kap m r b)).prod ν).real {q | ((fun p => (cvS H tau lam m r b b).loss q.1 p ∅), q.2) ∈ W}

lemma lamS_ne {tau : ℝ} (ht : 0 < tau) (r : ℕ) : lamS r tau ≠ 0 := by
  unfold lamS
  have h1 : 0 < 1 + tau ^ 2 + (r : ℝ) := by positivity
  exact div_ne_zero (by nlinarith) ht.ne'

theorem lower_S (r : ℕ) (hr : 1 ≤ r) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ (m : ℕ) (H tau lam κE δ : ℝ), 0 < H ∧ κE ^ 2 ≤ 1 ∧ 0 < δ ∧ ∀ b : ℕ, 1 ≤ b →
      (|(cvS H tau lam m r b b).Dn (popP true (1 / 2) m r b) - 1| ≤ ε ∧ |(cvS H tau lam m r b b).Dn (popP false κE m r b) - 1| ≤ ε ∧
        |(cvS H tau lam m r b b).s2 (popP true (1 / 2) m r b) - (1 + (r : ℝ))| ≤ ε ∧
        |(cvS H tau lam m r b b).s2 (popP false κE m r b) - 1| ≤ ε) ∧
      (1 ≤ (cvS H tau lam m r b b).s2 (popP true (1 / 2) m r b) ∧ 1 ≤ (cvS H tau lam m r b b).s2 (popP false κE m r b) ∧
        1 ≤ (cvS H tau lam m r b b).Dn (popP false κE m r b) ∧
        |(cvS H tau lam m r b b).s2 (popP false κE m r b) - (cvS H tau lam m r b b).Dn (popP false κE m r b)| ≤ ε) ∧
      (cvS H tau lam m r b b).Dn (popP true (1 / 2) m r b) = (cvS H tau lam m r b b).Dn (popP false κE m r b) ∧
      (∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (C : Set (((Pt (r + 1) b → ℝ) × 𝒰) × ℝ)),
        MeasurableSet C → 1 - α - δ ≤ prS H tau lam m r b true (1 / 2) ν C →
          ENNReal.ofReal ((√(1 + (r : ℝ)) - ε)
              * (2 * zq (α / 2) * √((cvS H tau lam m r b b).Dn (popP false κE m r b) / (((r + 1 : ℕ) : ℝ) * b))))
            ≤ lenS H tau lam m r b false κE ν C) ∧
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (W : Set ((Pt (r + 1) b → ℝ) × 𝒰)),
        MeasurableSet W → |evS H tau lam m r b true (1 / 2) ν W - evS H tau lam m r b false κE ν W| ≤ ε := by
  have hK : 2 ≤ r + 1 := by omega
  have hc : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨x, hx, hx1, hxε, hαx, hF, hG⟩ := choose_x hα hα1 hc hε
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.le hx1.le
  have hx3 : x ^ 2 ≤ x := by nlinarith
  obtain ⟨l, hl⟩ : ∃ l, l = lamS r x := ⟨_, rfl⟩
  have hl0 : l ≠ 0 := hl ▸ lamS_ne hx r
  obtain ⟨m, hm, hcore⟩ := coreS r hr hx hx1.le (ε := x / 4) (by positivity)
  obtain ⟨C₄, hC0, hst⟩ := stat_S hr hm hx2 l
  obtain ⟨C₅, -, hmd⟩ := mdl_S (r := r) hr
  obtain ⟨hk0, hk1⟩ := kS_mem r x
  have hk2 : kS r x ^ 2 ≤ 1 := pow_le_one₀ hk0 (hk1.trans (by norm_num))
  rw [← hl] at hcore
  obtain ⟨a, ha⟩ : ∃ a, a = -l / x := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = (1 - a / 2) / √(1 - (1 / 2 : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨M₁, hM1⟩ : ∃ M, M = (1 + x ^ 2 + 32 * C₄) + (1 + x ^ 2 + (r : ℝ) + 32 * ((r + 1 : ℕ) : ℝ) * C₄) := ⟨_, rfl⟩
  obtain ⟨M₂, hM2⟩ : ∃ M, M = 2 * ((1 + x ^ 2) + 2 * l ^ 2) := ⟨_, rfl⟩
  obtain ⟨M₃, hM3⟩ : ∃ M, M = (4 / x + 1) * √(a ^ 2 + c ^ 2) / |l| * (6 * l ^ 2 + C₄) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = min (x ^ 2 / 16) (ε / 4) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hM10 : 0 ≤ M₁ := by rw [hM1]; positivity
  have hM20 : 0 ≤ M₂ := by rw [hM2]; positivity
  have hM30 : 0 ≤ M₃ := by rw [hM3]; positivity
  obtain ⟨H, hH1, hHy⟩ := exists_H (M := M₁ + M₂ + M₃) (by positivity) hy0
  have hH0 : 0 < H := by linarith
  have y0 : y ≤ x ^ 2 / 16 := hy ▸ min_le_left _ _
  have y1 : y ≤ x / 16 := by linarith
  have y3 : y ≤ ε / 4 := hy ▸ min_le_right _ _
  have hKC : 0 ≤ 32 * ((r + 1 : ℕ) : ℝ) * C₄ := by positivity
  have hxx := sq_nonneg x
  have sT : sS true r x = 1 + x ^ 2 + r := by unfold sS; rw [ite_eq_left rfl]
  have sF : sS false r x = 1 + x ^ 2 := by unfold sS; rw [ite_eq_right (by simp), add_zero]
  have b2 : (1 + x ^ 2 + 32 * C₄) / H ≤ y := (div_le_div_of_nonneg_right (by linarith) hH0.le).trans hHy
  have b3 : (1 + x ^ 2 + (r : ℝ) + 32 * ((r + 1 : ℕ) : ℝ) * C₄) / H ≤ y :=
    (div_le_div_of_nonneg_right (by linarith) hH0.le).trans hHy
  have b4 : (1 + x ^ 2 + 32 * ((r + 1 : ℕ) : ℝ) * C₄) / H ≤ y :=
    (div_le_div_of_nonneg_right (by linarith) hH0.le).trans hHy
  have b5 : 2 * ((1 + x ^ 2) + 2 * l ^ 2) / H ≤ x / 16 := by
    rw [← hM2]; exact ((div_le_div_of_nonneg_right (by linarith) hH0.le).trans hHy).trans y1
  have b6 : (4 / x + 1) * √(a ^ 2 + c ^ 2) / |l| * (6 * l ^ 2 + C₄) / H ≤ x / 16 := by
    rw [← hM3]; exact ((div_le_div_of_nonneg_right (by linarith) hH0.le).trans hHy).trans y1
  refine ⟨m, H, x, l, kS r x, x / 4, hH0, hk2, by positivity, fun b hb1 => ?_⟩
  obtain ⟨p1, p2, p3, p4⟩ := hst b hb1 true (1 / 2) (by norm_num) H hH1
  obtain ⟨q1, q2, -, -⟩ := hst b hb1 false (kS r x) hk2 H hH1
  rw [sT] at p1
  rw [sF] at q1
  have hn := nr_pos hK hb1
  have p1' := abs_le.1 (p1.trans b3)
  have p2' := abs_le.1 (p2.trans b2)
  have q1' := abs_le.1 (q1.trans b4)
  have q2' := abs_le.1 (q2.trans b2)
  have f5 : (cvS H x l m r b b).Dn (popP true (1 / 2) m r b) = (cvS H x l m r b b).Dn (popP false (kS r x) m r b) :=
    Dn_sameS H x l true false (by norm_num) hk2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, f5, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith [p2'.1, p2'.2]
  · rw [abs_le]; constructor <;> linarith [q2'.1, q2'.2]
  · rw [abs_le]; constructor <;> linarith [p1'.1, p1'.2]
  · rw [abs_le]; constructor <;> linarith [q1'.1, q1'.2]
  · linarith [p1'.1]
  · linarith [q1'.1]
  · linarith [q2'.1]
  · rw [abs_le]; constructor <;> linarith [q1'.1, q1'.2, q2'.1, q2'.2]
  · intro 𝒰 _ ν _ C hC hcov
    obtain ⟨Q, hQ, tvE, tvH⟩ := hcore b hb1
    have hV0 : 0 < (1 + x ^ 2 + (r : ℝ)) / (((r + 1 : ℕ) : ℝ) * b) := by positivity
    have mgn : Measurable (mn : (Pt (r + 1) b → ℝ) → ℝ) := by unfold mn; fun_prop
    have hcov' : 1 - (α + x / 4) ≤ prS H x l m r b true (1 / 2) ν C := by linarith
    have mC1 : MeasurableSet {w : ((Pt (r + 1) b → ℝ) × 𝒰) × ℝ | (((fun p => sq H (w.1.1 p)), w.1.2), w.2) ∈ C} :=
      (((((measurable_sqv H).comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk
        measurable_snd) : Measurable _) hC
    have hmove := hard_moveS hr hb1 hx hx1 hH1 hl0 (hmd m hm x l hx2 b hb1 true (1 / 2) (by norm_num)) p3 p4 ha hcd b5 b6 ν mC1
    have key := lower_move (mp_smp (K := r + 1) (b := b) (m := m) (r := r) (d := b) true (1 / 2))
      (mp_smp (K := r + 1) (b := b) (m := m) (r := r) (d := b) false (kS r x))
      (measurable_tblx (cvS H x l m r b b)) (measurable_tblx (cvS H x l m r b b))
      (measurable_Rbarx (cvS H x l m r b b) (popP true (1 / 2) m r b))
      (measurable_tabS true x l (1 / 2)) (measurable_tabS false x l (kS r x))
      (measurable_tgtP l (1 / 2)) (measurable_sqv H)
      (fun f => funext fun p => loss_S hr hb1 H x l true (1 / 2) f p)
      (fun f => funext fun p => loss_S hr hb1 H x l false (kS r x) f p)
      mgn (Real.toNNReal_pos.2 hV0).ne' tvE tvH ν (δ := x / 4) (by positivity) hC hmove hcov'
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
    rw [Real.coe_toNNReal _ hV0.le, show α + x / 4 + x / 4 + x / 4 + x / 4 = α + x by ring]
    have h := final_num hα hα1 hc hx hαx hF hG hn (D := (cvS H x l m r b b).Dn (popP false (kS r x) m r b))
      (V := 1 + x ^ 2 + (r : ℝ)) (by linarith [q2'.2]) (by linarith)
    have h0 : 0 ≤ 2 * (x / √(((r + 1 : ℕ) : ℝ) * b)) := by positivity
    linarith
  · intro 𝒰 _ ν _ W hW
    obtain ⟨Q, hQ, tvE, tvH⟩ := hcore b hb1
    have mgn : Measurable (mn : (Pt (r + 1) b → ℝ) → ℝ) := by unfold mn; fun_prop
    have key := alike_move (mp_smp (K := r + 1) (b := b) (m := m) (r := r) (d := b) true (1 / 2))
      (mp_smp (K := r + 1) (b := b) (m := m) (r := r) (d := b) false (kS r x))
      (measurable_tblx (cvS H x l m r b b)) (measurable_tblx (cvS H x l m r b b))
      (measurable_tabS true x l (1 / 2)) (measurable_tabS false x l (kS r x))
      (measurable_tgtP l (1 / 2)) (measurable_sqv H)
      (fun f => funext fun p => loss_S hr hb1 H x l true (1 / 2) f p)
      (fun f => funext fun p => loss_S hr hb1 H x l false (kS r x) f p)
      mgn tvE tvH ν hW
    exact key.trans (by linarith)

end
end PolyPrice.Asym
