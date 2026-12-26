import PolyPrice.PathHyp
/-! # The star-shaped training rule -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PolyPrice.Asym
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train

section
variable {r : ℕ}

/-- The fold used by the model `k` at step `t < r`: the folds in decreasing order, skipping the
held-out one. -/
def ord (k : Fin (r + 1)) (t : Fin r) : Fin (r + 1) := k.succAbove (Fin.rev t)

lemma ord_ne (k : Fin (r + 1)) (t : Fin r) : ord k t ≠ k := Fin.succAbove_ne k _

lemma sum_ord {M : Type*} [AddCommMonoid M] (k : Fin (r + 1)) (f : Fin (r + 1) → M) :
    ∑ t : Fin r, f (ord k t) = ∑ l ∈ univ.erase k, f l := by
  have h1 : ∑ t : Fin r, f (ord k t) = ∑ t : Fin r, f (k.succAbove t) :=
    Equiv.sum_comp Fin.revPerm fun t => f (k.succAbove t)
  rw [h1]
  have h2 : (univ : Finset (Fin (r + 1))).erase k = univ.map (Fin.succAboveEmb k) := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and]
    constructor
    · intro h; exact Fin.exists_succAbove_eq h
    · rintro ⟨z, rfl⟩; exact Fin.succAbove_ne k z
  rw [h2, Finset.sum_map]
  rfl

lemma ord_last {k : Fin (r + 1)} (hk : k ≠ 0) {t : Fin r} (ht : (t : ℕ) + 1 = r) : ord k t = 0 := by
  unfold ord
  have h0 : ((Fin.rev t : Fin r) : ℕ) = 0 := by rw [Fin.val_rev]; omega
  have h1 : (Fin.rev t).castSucc < k := by
    rw [Fin.lt_def, Fin.val_castSucc, h0]
    exact Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
  rw [Fin.succAbove_of_castSucc_lt _ _ h1]
  exact Fin.ext h0

/-- The step at which the leaf fold `s + 1` is used by the model `k` (for `k = s + 1` the value
`s` is a convention). -/
noncomputable def tim (k : Fin (r + 1)) (s : Fin r) : Fin r :=
  open Classical in if h : ∃ t, ord k t = s.succ then h.choose else s

lemma ord_tim {k : Fin (r + 1)} {s : Fin r} (h : s.succ ≠ k) : ord k (tim k s) = s.succ := by
  have h1 : ∃ t, ord k t = s.succ := by
    obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq h
    exact ⟨Fin.rev z, by unfold ord; rw [Fin.rev_rev]; exact hz⟩
  unfold tim
  rw [dite_eq_left h1]
  exact h1.choose_spec

lemma tim_lt {k : Fin (r + 1)} (hk : k ≠ 0) {s : Fin r} (h : s.succ ≠ k) : (tim k s : ℕ) + 1 < r := by
  by_contra hc
  have h1 : (tim k s : ℕ) + 1 = r := by have := (tim k s).2; omega
  have h2 := ord_tim h
  rw [ord_last hk h1] at h2
  exact Fin.succ_ne_zero s h2.symm

/-- The fold used at step `t`, periodic for `t ≥ r`. -/
def bat (k : Fin (r + 1)) (t : ℕ) : Fin (r + 1) := if h : t % r < r then ord k ⟨t % r, h⟩ else 0

lemma bat_lt (k : Fin (r + 1)) {t : ℕ} (ht : t < r) : bat k t = ord k ⟨t, ht⟩ := by
  have h1 : t % r = t := Nat.mod_eq_of_lt ht
  unfold bat
  rw [dite_eq_left (by rw [h1]; exact ht)]
  congr 1
  exact Fin.ext h1

lemma bat_ne (hr : 0 < r) (k : Fin (r + 1)) (t : ℕ) : bat k t ≠ k := by
  unfold bat
  rw [dite_eq_left (Nat.mod_lt _ hr)]
  exact ord_ne _ _

/-- Weight of the samples of fold `j`: `1 + j/M`, a function of the sample index only. -/
noncomputable def om (M : ℕ) (j : Fin (r + 1)) : ℝ := 1 + ((j : ℕ) : ℝ) / M

lemma one_le_om (M : ℕ) (j : Fin (r + 1)) : 1 ≤ om M j := by
  have h : (0 : ℝ) ≤ ((j : ℕ) : ℝ) / M := by positivity
  unfold om; linarith

lemma om_pos (M : ℕ) (j : Fin (r + 1)) : 0 < om M j := lt_of_lt_of_le one_pos (one_le_om M j)

lemma om_zero (M : ℕ) : om M (0 : Fin (r + 1)) = 1 := by simp [om]

lemma om_le (M : ℕ) (j : Fin (r + 1)) : om M j ≤ 1 + (r : ℝ) / M := by
  have h : ((j : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  have h2 : ((j : ℕ) : ℝ) / M ≤ (r : ℝ) / M := div_le_div_of_nonneg_right h (Nat.cast_nonneg M)
  unfold om; linarith

/-- Batch weights: step `t` uses only the fold `bat k t`, and each used sample carries its own
weight `om M (fold)`. The data are not read. -/
noncomputable def wtA (M b : ℕ) (k : Fin (r + 1)) (t : ℕ) (a : Pt (r + 1) b) : ℝ := if a.1 = bat k t then om M a.1 else 0

lemma wtA_eq {b : ℕ} (M : ℕ) (k : Fin (r + 1)) (t : ℕ) (a : Pt (r + 1) b) :
    wtA M b k t a = if a.1 = bat k t then om M (bat k t) else 0 := by
  unfold wtA
  by_cases h : a.1 = bat k t
  · rw [ite_eq_left h, ite_eq_left h, h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Integer reading of the clock at step `t`. -/
def code (M : ℕ) (k : Fin (r + 1)) (t : ℕ) : ℕ := ∑ u ∈ range t, (M + (bat k u : ℕ))

lemma code_succ {M : ℕ} (hM : 0 < M) (k : Fin (r + 1)) (t : ℕ) :
    ((code M k (t + 1) : ℕ) : ℝ) = (code M k t : ℕ) + M * om M (bat k t) := by
  have h : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold code om
  rw [Finset.sum_range_succ]
  push_cast
  field_simp

lemma code_eq (M : ℕ) (k : Fin (r + 1)) (t : ℕ) : code M k t = t * M + ∑ u ∈ range t, (bat k u : ℕ) := by
  unfold code
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma sum_bat_le (k : Fin (r + 1)) (t : ℕ) : ∑ u ∈ range t, (bat k u : ℕ) ≤ t * r := by
  refine (Finset.sum_le_sum fun u _ => Nat.lt_succ_iff.1 (bat k u).2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma bat_mono {k k' : Fin (r + 1)} (h : k ≤ k') (u : ℕ) : (bat k' u : ℕ) ≤ (bat k u : ℕ) := by
  unfold bat
  by_cases hu : u % r < r
  · rw [dite_eq_left hu, dite_eq_left hu]
    unfold ord
    obtain ⟨i, hi⟩ : ∃ i, i = Fin.rev (⟨u % r, hu⟩ : Fin r) := ⟨_, rfl⟩
    rw [← hi]
    by_cases h1 : i.castSucc < k
    · rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ (h1.trans_le h)]
    · rw [Fin.succAbove_of_le_castSucc k i (not_lt.1 h1)]
      by_cases h2 : i.castSucc < k'
      · rw [Fin.succAbove_of_castSucc_lt _ _ h2, Fin.val_castSucc, Fin.val_succ]; omega
      · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h2)]
  · rw [dite_eq_right hu, dite_eq_right hu]

lemma code_inj {M T : ℕ} (hM : T * r < M) {k k' : Fin (r + 1)} {t t' : ℕ} (ht : t ≤ T) (ht' : t' ≤ T)
    (h : code M k t = code M k' t') : t = t' ∧ ∀ u < t, bat k u = bat k' u := by
  have b1 : ∑ u ∈ range t, (bat k u : ℕ) < M := ((sum_bat_le k t).trans (Nat.mul_le_mul_right r ht)).trans_lt hM
  have b2 : ∑ u ∈ range t', (bat k' u : ℕ) < M := ((sum_bat_le k' t').trans (Nat.mul_le_mul_right r ht')).trans_lt hM
  have hM0 : 0 < M := by omega
  rw [code_eq, code_eq] at h
  have q : ∀ {t S : ℕ}, S < M → (t * M + S) / M = t := fun {t S} hS => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM0, Nat.div_eq_of_lt hS, Nat.zero_add]
  have e : t = t' := by rw [← q (t := t) b1, h, q b2]
  subst e
  have hs := Nat.add_left_cancel h
  refine ⟨rfl, fun u hu => ?_⟩
  have hu' : u ∈ range t := Finset.mem_range.2 hu
  rcases le_total k k' with hk | hk
  · exact Fin.ext ((Finset.sum_eq_sum_iff_of_le fun i _ => bat_mono hk i).1 hs.symm u hu').symm
  · exact Fin.ext ((Finset.sum_eq_sum_iff_of_le fun i _ => bat_mono hk i).1 hs u hu')

lemma bat_ext {k k' : Fin (r + 1)} (h : ∀ u < r, bat k u = bat k' u) : k = k' := by
  by_contra hne
  obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (show k ≠ k' from hne)
  have h1 : bat k' (Fin.rev z : Fin r) = k := by
    rw [bat_lt k' (Fin.rev z).2]
    show k'.succAbove (Fin.rev (Fin.rev z)) = k
    rw [Fin.rev_rev]; exact hz
  have hr : 0 < r := by have := z.2; omega
  exact bat_ne hr k _ ((h _ (Fin.rev z).2).trans h1)

/-- Recovers (fold, step) from the reading of the clock; the fold is determined only up to
agreement of the folds used so far. -/
noncomputable def dec (r M T n : ℕ) : Fin (r + 1) × ℕ :=
  open Classical in if h : ∃ q : Fin (r + 1) × ℕ, q.2 ≤ T ∧ code M q.1 q.2 = n then h.choose else (0, T + 1)

lemma dec_code {M T : ℕ} (hM : T * r < M) (k : Fin (r + 1)) {t : ℕ} (ht : t ≤ T) :
    (dec r M T (code M k t)).2 = t ∧ ∀ u < t, bat (dec r M T (code M k t)).1 u = bat k u := by
  have h : ∃ q : Fin (r + 1) × ℕ, q.2 ≤ T ∧ code M q.1 q.2 = code M k t := ⟨(k, t), ht, rfl⟩
  have e : dec r M T (code M k t) = h.choose := by unfold dec; rw [dite_eq_left h]
  obtain ⟨a1, a2⟩ := h.choose_spec
  rw [e]
  obtain ⟨c1, c2⟩ := code_inj hM a1 ht a2
  exact ⟨c1, fun u hu => c2 u (by omega)⟩

lemma dec_last {M T : ℕ} (hM : T * r < M) (hT : r ≤ T) (k : Fin (r + 1)) : dec r M T (code M k T) = (k, T) := by
  obtain ⟨c1, c2⟩ := dec_code hM k le_rfl
  exact Prod.ext (bat_ext fun u hu => c2 u (by omega)) c1

/-- The folds used before step `t` (filled with 0 from step `t` on). -/
def hist (k : Fin (r + 1)) (t : ℕ) : ℕ → Fin (r + 1) := fun u => if u < t then bat k u else 0

lemma hist_lt (k : Fin (r + 1)) {t u : ℕ} (h : u < t) : hist k t u = bat k u := ite_eq_left h

lemma hist_dec {M T : ℕ} (hM : T * r < M) (k : Fin (r + 1)) {t : ℕ} (ht : t ≤ T) :
    hist (dec r M T (code M k t)).1 (dec r M T (code M k t)).2 = hist k t := by
  obtain ⟨c1, c2⟩ := dec_code hM k ht
  rw [c1]
  funext u
  unfold hist
  by_cases h : u < t
  · rw [ite_eq_left h, ite_eq_left h]; exact c2 u h
  · rw [ite_eq_right h, ite_eq_right h]

/-- Strict upper bound for the readings of the clock. -/
def Nc (r M T : ℕ) : ℕ := T * M + T * r + 1

lemma code_lt (M : ℕ) (k : Fin (r + 1)) {t T : ℕ} (ht : t ≤ T) : code M k t < Nc r M T := by
  have h1 := sum_bat_le k t
  have h2 : t * r ≤ T * r := Nat.mul_le_mul_right r ht
  have h3 : t * M ≤ T * M := Nat.mul_le_mul_right M ht
  rw [code_eq]
  unfold Nc
  omega

/-- The step at which the leaf fold `s + 1` was used, as a function of the sequence `β` of used
folds. -/
noncomputable def pos (β : ℕ → Fin (r + 1)) (t : ℕ) (s : Fin r) : Fin r :=
  open Classical in if h : ∃ u : Fin r, (u : ℕ) < t ∧ β u = s.succ then h.choose else s

lemma pos_hist {k : Fin (r + 1)} {t : ℕ} {s : Fin r} (h : ∃ u : Fin r, (u : ℕ) < t ∧ ord k u = s.succ) :
    (pos (hist k t) t s : ℕ) < t ∧ ord k (pos (hist k t) t s) = s.succ := by
  have hh : ∀ u : Fin r, (u : ℕ) < t → hist k t u = ord k u := fun u hu => by rw [hist_lt k hu, bat_lt k u.2]
  have h1 : ∃ u : Fin r, (u : ℕ) < t ∧ hist k t u = s.succ := by
    obtain ⟨u, a, c⟩ := h
    exact ⟨u, a, by rw [hh u a]; exact c⟩
  have e : pos (hist k t) t s = h1.choose := by unfold pos; rw [dite_eq_left h1]
  obtain ⟨a, c⟩ := h1.choose_spec
  rw [e]
  exact ⟨a, by rw [← hh _ a]; exact c⟩

/-- The block of slot `s` written at time `t`. -/
def ix (s t : Fin r) : Fin (r * r) := finProdFinEquiv (s, t)
/-- Slot of a block. -/
def sl (j : Fin (r * r)) : Fin r := (finProdFinEquiv.symm j).1
/-- Writing time of a block. -/
def tm (j : Fin (r * r)) : Fin r := (finProdFinEquiv.symm j).2

@[simp] lemma sl_ix (s t : Fin r) : sl (ix s t) = s := by simp [sl, ix]
@[simp] lemma tm_ix (s t : Fin r) : tm (ix s t) = t := by simp [tm, ix]
lemma ix_eta (j : Fin (r * r)) : ix (sl j) (tm j) = j := finProdFinEquiv.apply_symm_apply j

end

section
variable {ι : Type*} [Fintype ι]

/-- Selects the `n`-th function according to the reading of the clock, and subtracts `ρ c` so
that the clock advances. -/
noncomputable def progLoss (N : ℕ) (Ψ : ℕ → EuclideanSpace ℝ ι → ℝ) (ρ : ℝ) (e : Xl ι) : ℝ :=
  ∑ n ∈ range N, gate n (clk e) * Ψ n (drp e) - ρ * clk e

lemma temperate_progLoss (N : ℕ) {Ψ : ℕ → EuclideanSpace ℝ ι → ℝ} (h : ∀ n, (Ψ n).HasTemperateGrowth) (ρ : ℝ) :
    (progLoss N Ψ ρ).HasTemperateGrowth := by
  unfold progLoss
  refine Function.HasTemperateGrowth.fun_sub (Function.HasTemperateGrowth.sum fun n _ => ?_)
    ((Function.HasTemperateGrowth.const _).fun_mul (clk (ι := ι)).hasTemperateGrowth)
  exact ((temperate_gate n).comp (clk (ι := ι)).hasTemperateGrowth).fun_mul ((h n).comp (drp (ι := ι)).hasTemperateGrowth)

lemma inner_progLoss {N : ℕ} {Ψ : ℕ → EuclideanSpace ℝ ι → ℝ} (h : ∀ n, (Ψ n).HasTemperateGrowth) (ρ : ℝ) {n : ℕ}
    (hn : n < N) (e : EuclideanSpace ℝ ι) (u : Xl ι) :
    inner ℝ (gradient (progLoss N Ψ ρ) (app e n)) u = inner ℝ (gradient (Ψ n) e) (drp u) - ρ * clk u := by
  have h1 : (progLoss N Ψ ρ) =ᶠ[𝓝 (app e (n : ℝ))] fun y => Ψ n (drp y) - ρ * clk y := by
    have hc : Tendsto (clk : Xl ι → ℝ) (𝓝 (app e (n : ℝ))) (𝓝 (n : ℝ)) := (clk (ι := ι)).continuous.continuousAt
    have hg : ∀ᶠ c : ℝ in 𝓝 (n : ℝ), ∀ t ∈ range N, gate t c = if n = t then 1 else 0 :=
      (Filter.eventually_all_finset _).2 fun t _ => gate_near t n
    refine (hc.eventually hg).mono fun y hy => ?_
    show ∑ t ∈ range N, gate t (clk y) * Ψ t (drp y) - ρ * clk y = _
    rw [Finset.sum_congr rfl fun t ht => by rw [hy t ht]]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hn)]
  have h2 : HasFDerivAt (fun y : Xl ι => Ψ n (drp y) - ρ * clk y)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (gradient (Ψ n) e)).comp (drp (ι := ι)) - ρ • clk) (app e (n : ℝ)) := by
    have a : HasFDerivAt (Ψ n) (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (gradient (Ψ n) e)) (drp (app e (n : ℝ))) :=
      (((h n).1.differentiable (by simp)) e).hasGradientAt.hasFDerivAt
    exact (a.comp _ (drp (ι := ι)).hasFDerivAt).fun_sub ((clk (ι := ι)).hasFDerivAt.const_mul ρ)
  have h3 : HasFDerivAt (progLoss N Ψ ρ) (InnerProductSpace.toDual ℝ (Xl ι) (gradient (progLoss N Ψ ρ) (app e (n : ℝ))))
      (app e (n : ℝ)) :=
    ((((temperate_progLoss N h ρ).1.differentiable (by simp)) _).hasGradientAt).hasFDerivAt
  have h4 := congrArg (fun L : Xl ι →L[ℝ] ℝ => L u) (h3.unique (h2.congr_of_eventuallyEq h1))
  simp only [InnerProductSpace.toDual_apply_apply] at h4
  rw [h4]
  rfl

end

/-- Readout indices: the original ones, and for every step the two readings `ρ·l_u` and `l_u` of
its own label block. -/
abbrev Oy (m r : ℕ) := Ox m (r * r) ⊕ (Fin r ⊕ Fin r)
/-- Readout space (without the clock), whose dimension does not depend on the sample size. -/
abbrev Ey (m r : ℕ) := EuclideanSpace ℝ (Oy m r)
/-- Readout space. -/
abbrev Ez (m r : ℕ) := Xl (Oy m r)

lemma temp_proj {ι : Type*} [Fintype ι] (o : ι) : (fun e : EuclideanSpace ℝ ι => e.ofLp o).HasTemperateGrowth :=
  (EuclideanSpace.proj o : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasTemperateGrowth

section
variable {m r : ℕ}

/-- A class of readout polynomials: `-∑ α e_{Bw} - ∑ γ e_{gq} e_{Av} ∏_{s'} (c_{s'} e_{Aw}) - ∑ β
e_{ρl}`; the product runs over the slots other than that of the block, and slot `s'` reads the
block written at step `π s'`. -/
noncomputable def PsiG (α : Sl m (r * r) → ℝ) (β : Fin r → ℝ) (γ : Sl m (r * r) → ℝ) (c : Fin r → ℝ) (π : Fin r → Fin r)
    (e : Ey m r) : ℝ :=
  -(∑ i, α i * e.ofLp (.inl (oBw i))) - ∑ i : Sl m (r * r), γ i * (e.ofLp (.inl (oGq i.1)) * e.ofLp (.inl (oAv i))
      * ∏ s' ∈ univ.erase (sl i.2), (c s' * e.ofLp (.inl (oAw (i.1, ix s' (π s')))))) - ∑ u, β u * e.ofLp (.inr (.inl u))

lemma temperate_PsiG (α : Sl m (r * r) → ℝ) (β : Fin r → ℝ) (γ : Sl m (r * r) → ℝ) (c : Fin r → ℝ) (π : Fin r → Fin r) :
    (PsiG α β γ c π).HasTemperateGrowth := by
  unfold PsiG
  refine Function.HasTemperateGrowth.fun_sub (Function.HasTemperateGrowth.fun_sub ?_ ?_) ?_
  · exact (Function.HasTemperateGrowth.sum fun i _ =>
      (Function.HasTemperateGrowth.const _).fun_mul (temp_proj (Sum.inl (oBw i) : Oy m r))).fun_neg
  · exact Function.HasTemperateGrowth.sum fun i _ => (Function.HasTemperateGrowth.const _).fun_mul
      (((temp_proj _).fun_mul (temp_proj _)).fun_mul (temperate_prod _ fun s' =>
        (Function.HasTemperateGrowth.const _).fun_mul (temp_proj _)))
  · exact Function.HasTemperateGrowth.sum fun u _ =>
      (Function.HasTemperateGrowth.const _).fun_mul (temp_proj (Sum.inr (Sum.inl u) : Oy m r))

lemma inner_gradG (α : Sl m (r * r) → ℝ) (β : Fin r → ℝ) (γ : Sl m (r * r) → ℝ) (c : Fin r → ℝ) (π : Fin r → Fin r) {e : Ey m r}
    (h0 : ∀ i, γ i = 0 ∨ e.ofLp (.inl (oAv i)) = 0) (u : Ey m r) :
    inner ℝ (gradient (PsiG α β γ c π) e) u = -(∑ i, α i * u.ofLp (.inl (oBw i)))
      - ∑ i : Sl m (r * r), γ i * (e.ofLp (.inl (oGq i.1))
        * (∏ s' ∈ univ.erase (sl i.2), (c s' * e.ofLp (.inl (oAw (i.1, ix s' (π s'))))))) * u.ofLp (.inl (oAv i))
      - ∑ w, β w * u.ofLp (.inr (.inl w)) := by
  have hc : ∀ o : Oy m r, HasFDerivAt (fun e : Ey m r => e.ofLp o) (EuclideanSpace.proj o : Ey m r →L[ℝ] ℝ) e :=
    fun o => (EuclideanSpace.proj o : Ey m r →L[ℝ] ℝ).hasFDerivAt
  have hP : ∀ i : Sl m (r * r), DifferentiableAt ℝ (fun e : Ey m r => ∏ s' ∈ univ.erase (sl i.2),
      (c s' * e.ofLp (.inl (oAw (i.1, ix s' (π s')))))) e :=
    fun i => (temperate_prod _ fun s' => (Function.HasTemperateGrowth.const _).fun_mul
      (temp_proj (Sum.inl (oAw (i.1, ix s' (π s'))) : Oy m r))).1.differentiable (by simp) e
  have h1 : HasFDerivAt (PsiG α β γ c π) (-(∑ i, α i • (EuclideanSpace.proj (.inl (oBw i)) : Ey m r →L[ℝ] ℝ))
      - ∑ i : Sl m (r * r), γ i • ((e.ofLp (.inl (oGq i.1)) * e.ofLp (.inl (oAv i))) • fderiv ℝ (fun e : Ey m r =>
          ∏ s' ∈ univ.erase (sl i.2), (c s' * e.ofLp (.inl (oAw (i.1, ix s' (π s')))))) e
          + (∏ s' ∈ univ.erase (sl i.2), (c s' * e.ofLp (.inl (oAw (i.1, ix s' (π s')))))) •
          (e.ofLp (.inl (oGq i.1)) • (EuclideanSpace.proj (.inl (oAv i)) : Ey m r →L[ℝ] ℝ)
            + e.ofLp (.inl (oAv i)) • (EuclideanSpace.proj (.inl (oGq i.1)) : Ey m r →L[ℝ] ℝ)))
      - ∑ w, β w • (EuclideanSpace.proj (.inr (.inl w)) : Ey m r →L[ℝ] ℝ)) e :=
    ((HasFDerivAt.fun_sum fun i _ => (hc (.inl (oBw i))).const_mul (α i)).fun_neg.fun_sub (HasFDerivAt.fun_sum fun i _ =>
      (((hc (.inl (oGq i.1))).mul (hc (.inl (oAv i)))).mul (hP i).hasFDerivAt).const_mul (γ i))).fun_sub
      (HasFDerivAt.fun_sum fun w _ => (hc (.inr (.inl w))).const_mul (β w))
  have h2 := (((temperate_PsiG α β γ c π).1.differentiable (by simp)) e).hasGradientAt.hasFDerivAt.unique h1
  have h3 := congrArg (fun L : Ey m r →L[ℝ] ℝ => L u) h2
  simp only [InnerProductSpace.toDual_apply_apply] at h3
  rw [h3]
  simp only [smul_add, sub_apply, neg_apply, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, add_apply,
    sub_left_inj, sub_right_inj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h0 i with h | h <;> rw [h] <;> ring

/-- Which `w` blocks step `t` writes: the column reserved for this step, in all slots. -/
noncomputable def alA (m : ℕ) {r : ℕ} (t : ℕ) (i : Sl m (r * r)) : ℝ := if (tm i.2 : ℕ) = t then r else 0
/-- Which label block step `t` writes: the one reserved for this step. -/
noncomputable def beA {r : ℕ} (t : ℕ) (u : Fin r) : ℝ := if (u : ℕ) = t then 1 else 0
/-- Which slot of `v` is written at step `r - 1`: the one of the leaf fold not used yet. -/
noncomputable def gaA (m : ℕ) {r : ℕ} (β : ℕ → Fin (r + 1)) (t : ℕ) (i : Sl m (r * r)) : ℝ :=
  open Classical in if t + 1 = r ∧ (∀ u < t, β u ≠ (sl i.2).succ) ∧ (tm i.2 : ℕ) = 0 then r else 0

/-- The program at step `t` when the folds `β` have been used so far. -/
noncomputable def PsiH (m M : ℕ) {r : ℕ} (β : ℕ → Fin (r + 1)) (t : ℕ) : Ey m r → ℝ :=
  PsiG (alA m t) (beA t) (gaA m β t) (fun s => (om M s.succ)⁻¹) (pos β t)

/-- The program for the clock reading `n`. -/
noncomputable def prog (m r M T n : ℕ) : Ey m r → ℝ :=
  PsiH m M (hist (dec r M T n).1 (dec r M T n).2) (dec r M T n).2

lemma temperate_prog (m r M T n : ℕ) : (prog m r M T n).HasTemperateGrowth := temperate_PsiG _ _ _ _ _

lemma prog_code {M T : ℕ} (hM : T * r < M) (k : Fin (r + 1)) {t : ℕ} (ht : t ≤ T) :
    prog m r M T (code M k t) = PsiH m M (hist k t) t := by
  unfold prog
  rw [hist_dec hM k ht, (dec_code hM k ht).1]

/-- Training loss: the same function for every sample, every step and every fold. -/
noncomputable def PsiA (m r M T : ℕ) : Ez m r → ℝ := progLoss (Nc r M T) (prog m r M T) ((r : ℝ) * M)

lemma temperate_PsiA (m r M T : ℕ) : (PsiA m r M T).HasTemperateGrowth := temperate_progLoss _ (temperate_prog m r M T) _

/-- Gradient of the training loss with respect to the readout. -/
noncomputable def gradA (m r M T : ℕ) (e : Ez m r) : Ez m r := gradient (PsiA m r M T) e

lemma hasGradientAt_PsiA (m r M T : ℕ) (e : Ez m r) : HasGradientAt (PsiA m r M T) (gradA m r M T e) e :=
  ((temperate_PsiA m r M T).1.differentiable (by simp) e).hasGradientAt

lemma temperate_gradA (m r M T : ℕ) : (gradA m r M T).HasTemperateGrowth := tg_temperate_gradient (temperate_PsiA m r M T)

lemma inner_gradA {M T : ℕ} (hM : T * r < M) (k : Fin (r + 1)) {t : ℕ} (ht : t ≤ T) {e : Ey m r}
    (h0 : t + 1 = r → ∀ i, e.ofLp (.inl (oAv i)) = 0) (u : Ez m r) :
    inner ℝ (gradA m r M T (app e (code M k t : ℕ))) u = -(∑ i, alA m t i * (drp u).ofLp (.inl (oBw i)))
      - ∑ i : Sl m (r * r), gaA m (hist k t) t i * (e.ofLp (.inl (oGq i.1))
        * (∏ s' ∈ univ.erase (sl i.2), ((om M s'.succ)⁻¹ * e.ofLp (.inl (oAw (i.1, ix s' (pos (hist k t) t s')))))))
          * (drp u).ofLp (.inl (oAv i))
      - ∑ w, beA t w * (drp u).ofLp (.inr (.inl w)) - r * M * clk u := by
  unfold gradA PsiA
  rw [inner_progLoss (temperate_prog m r M T) _ (code_lt M k ht), prog_code hM k ht]
  unfold PsiH
  rw [inner_gradG]
  intro i
  by_cases h : t + 1 = r
  · exact Or.inr (h0 h i)
  · left; unfold gaA; rw [ite_eq_right]; rintro ⟨h', -⟩; exact h h'

end

end PolyPrice.Asym
