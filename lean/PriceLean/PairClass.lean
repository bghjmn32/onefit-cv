import PriceLean.TwoClassPair
import PriceLean.RidgeKnown
/-! # Classes of learners and populations: the price is at least `√2` -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

/-- A family of learning rules, one for every fold size `b` and every feature index set `ι`. -/
abbrev LearnerFam : Type 1 := ∀ (_ : ℕ) (ι : Type) [Fintype ι], Rule (ℝ × (ι → ℝ))

/-- A class of populations, possibly with an error parameter `η`. -/
abbrev PopFam : Type 1 := ∀ (_ : ℝ) (ι : Type) [Fintype ι], Measure (ℝ × (ι → ℝ)) → Prop

/-- Relaxing the error keeps a population in the class. -/
def PopFam.Mono (𝒬 : PopFam) : Prop :=
  ∀ (η η' : ℝ) (ι : Type) (_ : Fintype ι) (P : Measure (ℝ × (ι → ℝ))), η ≤ η' → 𝒬 η ι P → 𝒬 η' ι P

/-- A sequence of populations in the class: for every `η > 0` the errors are eventually at most
`η`. -/
def PopFam.Seq (𝒬 : PopFam) {ι : ℕ → Type} [∀ m, Fintype (ι m)] (P : ∀ m, Measure (ℝ × (ι m → ℝ))) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, 𝒬 η (ι m) (P m)

/-- Asymptotic validity on the subclass "learner from `𝓛`, population from `𝒬`": for every
sequence of problems in it the lower limit of the coverage is at least `1-α`. Fold size, feature
index set and population may vary with `m`. -/
def TableOnly.ValidOn {K : ℕ} (M : TableOnly K) (𝓛 : LearnerFam) (𝒬 : PopFam) (α : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (P : ∀ m, Measure (ℝ × (ι m → ℝ))), PopFam.Seq 𝒬 P →
    InClass K b (fun m => 𝓛 (b m) (ι m)) P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      1 - α - η ≤ coverage K (b m) (𝓛 (b m) (ι m)) (P m) (M.law (b m)) (M.region (b m))

/-- For every sequence of problems in this subclass, the upper limit of expected width divided by
the textbook width `2z_{α/2}√(D_n/n)` is at most `Λ`. -/
def TableOnly.CostLeOn {K : ℕ} (M : TableOnly K) (𝓛 : LearnerFam) (𝒬 : PopFam) (α Λ : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (P : ∀ m, Measure (ℝ × (ι m → ℝ))), PopFam.Seq 𝒬 P →
    InClass K b (fun m => 𝓛 (b m) (ι m)) P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      meanWidth K (b m) (𝓛 (b m) (ι m)) (P m) (M.law (b m)) (M.region (b m))
        ≤ ENNReal.ofReal ((Λ + η) * plainWidth ((K : ℝ) * b m) α (Dn K (b m) (𝓛 (b m) (ι m)) (P m)))

/-- For every fold size and every `η`, `𝒬 η` contains a hard pair with error `η`. -/
def HasPairs (K : ℕ) (𝓛 : LearnerFam) (𝒬 : PopFam) : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∀ η : ℝ, 0 < η → ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), 𝒬 η _ P₀ ∧ 𝒬 η _ P₁ ∧
    LearnerPair K b (𝓛 b (Option (Fin m))) η P₀ P₁

section Fam
variable {K : ℕ} {𝓛 : LearnerFam} {𝒬 : PopFam}

theorem fam_sequences (hK : 2 ≤ K) (hm : 𝒬.Mono) (h : HasPairs K 𝓛 𝒬) :
    ∃ (d : ℕ → ℕ) (P₀ P₁ : ∀ m, Measure (ℝ × (Option (Fin (d m)) → ℝ))),
      PopFam.Seq 𝒬 P₀ ∧ PopFam.Seq 𝒬 P₁ ∧
      InClass K (fun m => m + 2) (fun m => 𝓛 (m + 2) (Option (Fin (d m)))) P₀ ∧
      InClass K (fun m => m + 2) (fun m => 𝓛 (m + 2) (Option (Fin (d m)))) P₁ ∧
      (∀ m : ℕ, LearnerPair K (m + 2) (𝓛 (m + 2) (Option (Fin (d m)))) (1 / ((m : ℝ) + 4)) (P₀ m) (P₁ m)) ∧
      ∀ t : ℝ, 0 < t →
        Tendsto (fun m => usualCover K (m + 2) (𝓛 (m + 2) (Option (Fin (d m)))) (P₀ m) t) atTop (𝓝 (2 * Phi t - 1)) ∧
        Tendsto (fun m => usualCover K (m + 2) (𝓛 (m + 2) (Option (Fin (d m)))) (P₁ m) t) atTop
          (𝓝 (2 * Phi (t / √2) - 1)) := by
  set η : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 4) with hη
  have η0 : ∀ m, 0 < η m := fun m => by simp only [hη]; positivity
  have η1 : ∀ m, η m ≤ 1 / 4 := fun m =>
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have lim : Tendsto η atTop (𝓝 0) :=
    squeeze_zero (fun m => (η0 m).le)
      (fun m => one_div_le_one_div_of_le (by positivity) (by linarith : (m : ℝ) + 1 ≤ m + 4))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have size : Tendsto (fun m : ℕ => m + 2) atTop atTop := tendsto_add_atTop_nat 2
  choose d P₀ P₁ G0 G1 H using fun m : ℕ => h (m + 2) (by omega) (η m) (η0 m)
  have c0 : InClass K (fun m => m + 2) (fun m => 𝓛 (m + 2) (Option (Fin (d m)))) P₀ :=
    inClass_of_close (by omega) (fun m => (H m).prob₀) size (fun m => by omega) (fun m => (H m).meas) (fun m => (H m).sq₀)
      (c := 0) le_rfl lim η1 (fun m => (H m).D₀) (fun m => by rw [sub_zero]; exact (H m).C₀)
      (fun m => by rw [add_zero]; exact (H m).err₀) (fun m => (H m).dhat₀)
  have c1 : InClass K (fun m => m + 2) (fun m => 𝓛 (m + 2) (Option (Fin (d m)))) P₁ :=
    inClass_of_close (by omega) (fun m => (H m).prob₁) size (fun m => by omega) (fun m => (H m).meas) (fun m => (H m).sq₁)
      (c := 1) zero_le_one lim η1 (fun m => (H m).D₁) (fun m => (H m).C₁)
      (fun m => by rw [one_add_one_eq_two]; exact (H m).err₁) (fun m => (H m).dhat₁)
  have tD0 := tendsto_of_near (fun m => (H m).D₀) lim
  have tD1 := tendsto_of_near (fun m => (H m).D₁) lim
  have tC0 : Tendsto (fun m => Cn K (m + 2) (𝓛 (m + 2) (Option (Fin (d m)))) (P₀ m)) atTop (𝓝 0) :=
    tendsto_of_near (fun m => by rw [sub_zero]; exact (H m).C₀) lim
  have tC1 := tendsto_of_near (fun m => (H m).C₁) lim
  have sq : ∀ P : ∀ m, Measure (ℝ × (Option (Fin (d m)) → ℝ)), (∀ m, 𝒬 (η m) _ (P m)) → PopFam.Seq 𝒬 P := fun P hP e he => by
    filter_upwards [lim.eventually (gt_mem_nhds he)] with m h1
    exact hm _ _ _ _ _ h1.le (hP m)
  refine ⟨d, P₀, P₁, sq P₀ G0, sq P₁ G1, c0, c1, H, fun t ht => ⟨?_, ?_⟩⟩
  · have v := (tD0.add tC0).div tD0 one_ne_zero
    rw [add_zero, div_one] at v
    simpa using usual_tendsto (by omega) c0 one_pos v ht
  · have v := (tD1.add tC1).div tD1 one_ne_zero
    rw [one_add_one_eq_two, div_one] at v
    exact usual_tendsto (by omega) c1 two_pos v ht

theorem fam_class_lower (hK : 2 ≤ K) (hm : 𝒬.Mono) (h : HasPairs K 𝓛 𝒬) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (M : TableOnly K) {Λ : ℝ}
    (hV : M.ValidOn 𝓛 𝒬 α) (hC : M.CostLeOn 𝓛 𝒬 α Λ) : √2 ≤ Λ := by
  obtain ⟨d, P₀, P₁, G0, G1, c0, c1, H, -⟩ := fam_sequences hK hm h
  have lim : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 4)) atTop (𝓝 0) :=
    squeeze_zero (fun m => by positivity)
      (fun m => one_div_le_one_div_of_le (by positivity) (by linarith : (m : ℝ) + 1 ≤ m + 4))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have k := cost_lower_of_pair hK c0 c1 one_pos (fun m : ℕ => by positivity) lim (fun m => (H m).table)
    (fun m => by rw [one_add_one_eq_two]; exact (H m).hard) (tendsto_of_near (fun m => (H m).D₀) lim) hα hα1 M
    (fun e he => hV _ _ (fun _ => inferInstance) P₁ G1 c1 e he)
    (fun e he => hC _ _ (fun _ => inferInstance) P₀ G0 c0 e he)
  rwa [one_add_one_eq_two] at k

lemma TableOnly.Valid.on {M : TableOnly K} {α : ℝ} (h : M.Valid α) (𝓛 : LearnerFam) (𝒬 : PopFam) : M.ValidOn 𝓛 𝒬 α :=
  fun b ι _ P _ hc => h b (fun m => ℝ × (ι m → ℝ)) (fun _ => inferInstance) (fun m => 𝓛 (b m) (ι m)) P hc

lemma TableOnly.CostLe.on {M : TableOnly K} {α Λ : ℝ} (h : M.CostLe α Λ) (𝓛 : LearnerFam) (𝒬 : PopFam) :
    M.CostLeOn 𝓛 𝒬 α Λ :=
  fun b ι _ P _ hc => h b (fun m => ℝ × (ι m → ℝ)) (fun _ => inferInstance) (fun m => 𝓛 (b m) (ι m)) P hc

lemma sqrt_muLim (hK : K = 2 ∨ K = 3) : √(1 + muLim K) = √2 := by
  rcases hK with rfl | rfl
  · rw [muLim_two, one_add_one_eq_two]
  · rw [muLim_three, one_add_one_eq_two]

theorem fam_class_exact (hK : K = 2 ∨ K = 3) (hm : 𝒬.Mono) (h : HasPairs K 𝓛 𝒬) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    IsLeast {Λ : ℝ | ∃ M : TableOnly K, M.ValidOn 𝓛 𝒬 α ∧ M.CostLeOn 𝓛 𝒬 α Λ} √2 := by
  have hK2 : 2 ≤ K := by omega
  have c := widened_cost hK2 hα hα1
  rw [sqrt_muLim hK] at c
  exact ⟨⟨_, (widened_valid hK2 hα hα1).on 𝓛 𝒬, c.on 𝓛 𝒬⟩, fun Λ ⟨M, hV, hC⟩ => fam_class_lower hK2 hm h hα hα1 M hV hC⟩

/-- The worst asymptotic coverage of the textbook interval `R̂ ± z_{α/2}√(D̂/n)` on the subclass
is exactly `v`: the lower limit is at least `v` for every sequence, and there is a sequence with
limit `v`. -/
def UsualWorst (K : ℕ) (𝓛 : LearnerFam) (𝒬 : PopFam) (α v : ℝ) : Prop :=
  (∀ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (P : ∀ m, Measure (ℝ × (ι m → ℝ))), PopFam.Seq 𝒬 P →
    InClass K b (fun m => 𝓛 (b m) (ι m)) P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      v - η ≤ usualCover K (b m) (𝓛 (b m) (ι m)) (P m) (zq (α / 2))) ∧
  ∃ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (P : ∀ m, Measure (ℝ × (ι m → ℝ))), PopFam.Seq 𝒬 P ∧
    InClass K b (fun m => 𝓛 (b m) (ι m)) P ∧
    Tendsto (fun m => usualCover K (b m) (𝓛 (b m) (ι m)) (P m) (zq (α / 2))) atTop (𝓝 v)

theorem fam_usual_worst (hK : K = 2 ∨ K = 3) (hm : 𝒬.Mono) (h : HasPairs K 𝓛 𝒬) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    UsualWorst K 𝓛 𝒬 α (2 * Phi (zq (α / 2) / √2) - 1) := by
  have hK2 : 2 ≤ K := by omega
  constructor
  · intro b ι _ P _ hc η hη
    have k := (usual_worst hK2 hα hα1).1 b (fun m => ℝ × (ι m → ℝ)) (fun _ => inferInstance)
      (fun m => 𝓛 (b m) (ι m)) P hc η hη
    rwa [sqrt_muLim hK] at k
  · obtain ⟨d, P₀, P₁, -, G1, -, c1, -, U⟩ := fam_sequences hK2 hm h
    exact ⟨_, _, fun _ => inferInstance, P₁, G1, c1, (U _ (zq_pos_iff.2 ⟨by linarith, by linarith⟩)).2⟩

end Fam

/-- All Gaussian laws. -/
def gaussPop : PopFam := fun _ _ _ P => IsGaussian P

lemma gaussPop_mono : gaussPop.Mono := fun _ _ _ _ _ _ h => h

/-- Balanced two-class Gaussian mixtures: one class is a Gaussian law `P`, the other is `P` with
every point negated, with weight one half each; the label almost takes only the values `±A`, with
error `η`. Label and features all have mean 0 (`mix_mean_zero`). -/
def mixPop : PopFam := fun η _ _ Q => (∃ P, IsGaussian P ∧ Q = twoClass P) ∧ LabelPM η Q

lemma mixPop_mono : mixPop.Mono := by
  rintro η η' ι _ Q h ⟨⟨P, G, rfl⟩, A, hA, hl⟩
  have : IsProbabilityMeasure P := by have := G; infer_instance
  refine ⟨⟨P, G, rfl⟩, A, hA, le_trans (measureReal_mono fun z hz => ?_) (hl.trans h)⟩
  exact h.trans_lt hz

/-- Ridge regression: at fold size `b` the objective is `mean ½(y-⟨x,w⟩)² + (lam b/2)|w|²`. -/
noncomputable def ridgeFam (lam : ℕ → ℝ) : LearnerFam := fun b ι _ =>
  letI : DecidableEq ι := Classical.decEq ι
  sqRidge ι (lam b)

/-- Gradient descent: at fold size `b` the step size is `h b`, the weight decay `lam b` and the
number of steps `t b`. -/
noncomputable def gdFam (h lam : ℕ → ℝ) (t : ℕ → ℕ) : LearnerFam := fun b ι _ => gdRule ι (h b) (lam b) (t b)

/-- Positive step size, `h·lam < 2`, and at least one step. For `lam = 0` (no weight decay) the
second condition holds automatically. -/
def GdOk (h lam : ℕ → ℝ) (t : ℕ → ℕ) : Prop := ∀ b, 1 ≤ b → 0 < h b ∧ h b * lam b < 2 ∧ 1 ≤ t b

lemma gdOk_plain {h : ℝ} (hh : 0 < h) {t : ℕ} (ht : 1 ≤ t) : GdOk (fun _ => h) (fun _ => 0) (fun _ => t) := fun _ _ =>
  ⟨hh, by simp, ht⟩

section Inst
variable {K : ℕ}

lemma ridgeFam_eq (lam : ℕ → ℝ) (b m : ℕ) : ridgeFam lam b (Option (Fin m)) = sqRidge (Option (Fin m)) (lam b) := by
  have e : (Classical.decEq (Option (Fin m)) : DecidableEq (Option (Fin m)))
      = (inferInstance : DecidableEq (Option (Fin m))) := Subsingleton.elim _ _
  show @sqRidge (Option (Fin m)) _ (Classical.decEq _) (lam b) = _
  rw [e]

theorem ridgeFam_pairs (hK : 2 ≤ K) {lam : ℕ → ℝ} (hl : ∀ b, 1 ≤ b → 0 < lam b) :
    HasPairs K (ridgeFam lam) gaussPop ∧ HasPairs K (ridgeFam lam) mixPop := by
  constructor
  · intro b hb η hη
    obtain ⟨m, P₀, P₁, G0, G1, H⟩ := linear_pair hK hb (ridge_limit (hl b hb)) hη
    exact ⟨m, P₀, P₁, G0, G1, by rw [ridgeFam_eq]; exact H⟩
  · intro b hb η hη
    obtain ⟨m, P₀, P₁, ⟨G0, G1⟩, ⟨L0, L1⟩, H⟩ := ridge_twoClass_pair hK hb (hl b hb) hη
    exact ⟨m, _, _, ⟨⟨P₀, G0, rfl⟩, L0⟩, ⟨⟨P₁, G1, rfl⟩, L1⟩, by rw [ridgeFam_eq]; exact H⟩

theorem gdFam_pairs (hK : 2 ≤ K) {h lam : ℕ → ℝ} {t : ℕ → ℕ} (H : GdOk h lam t) :
    HasPairs K (gdFam h lam t) gaussPop ∧ HasPairs K (gdFam h lam t) mixPop := by
  constructor
  · intro b hb η hη
    exact gd_pair hK hb (H b hb).1 (H b hb).2.1 (H b hb).2.2 hη
  · intro b hb η hη
    obtain ⟨m, P₀, P₁, ⟨G0, G1⟩, ⟨L0, L1⟩, k⟩ := gd_twoClass_pair hK hb (H b hb).1 (H b hb).2.1 (H b hb).2.2 hη
    exact ⟨m, _, _, ⟨⟨P₀, G0, rfl⟩, L0⟩, ⟨⟨P₁, G1, rfl⟩, L1⟩, k⟩

variable {α : ℝ}

theorem mix_ridge_lower (hK : 2 ≤ K) {lam : ℕ → ℝ} (hl : ∀ b, 1 ≤ b → 0 < lam b) (hα : 0 < α) (hα1 : α < 1) (M : TableOnly K)
    {Λ : ℝ} (hV : M.ValidOn (ridgeFam lam) mixPop α) (hC : M.CostLeOn (ridgeFam lam) mixPop α Λ) : √2 ≤ Λ :=
  fam_class_lower hK mixPop_mono (ridgeFam_pairs hK hl).2 hα hα1 M hV hC

theorem mix_gd_lower (hK : 2 ≤ K) {h lam : ℕ → ℝ} {t : ℕ → ℕ} (H : GdOk h lam t) (hα : 0 < α) (hα1 : α < 1) (M : TableOnly K)
    {Λ : ℝ} (hV : M.ValidOn (gdFam h lam t) mixPop α) (hC : M.CostLeOn (gdFam h lam t) mixPop α Λ) : √2 ≤ Λ :=
  fam_class_lower hK mixPop_mono (gdFam_pairs hK H).2 hα hα1 M hV hC

theorem mix_ridge_exact (hK : K = 2 ∨ K = 3) {lam : ℕ → ℝ} (hl : ∀ b, 1 ≤ b → 0 < lam b) (hα : 0 < α) (hα1 : α < 1) :
    IsLeast {Λ : ℝ | ∃ M : TableOnly K, M.ValidOn (ridgeFam lam) mixPop α ∧ M.CostLeOn (ridgeFam lam) mixPop α Λ} √2 :=
  fam_class_exact hK mixPop_mono (ridgeFam_pairs (by omega) hl).2 hα hα1

theorem mix_gd_exact (hK : K = 2 ∨ K = 3) {h lam : ℕ → ℝ} {t : ℕ → ℕ} (H : GdOk h lam t) (hα : 0 < α) (hα1 : α < 1) :
    IsLeast {Λ : ℝ | ∃ M : TableOnly K, M.ValidOn (gdFam h lam t) mixPop α ∧ M.CostLeOn (gdFam h lam t) mixPop α Λ} √2 :=
  fam_class_exact hK mixPop_mono (gdFam_pairs (by omega) H).2 hα hα1

theorem mix_ridge_usual_worst (hK : K = 2 ∨ K = 3) {lam : ℕ → ℝ} (hl : ∀ b, 1 ≤ b → 0 < lam b) (hα : 0 < α) (hα1 : α < 1) :
    UsualWorst K (ridgeFam lam) mixPop α (2 * Phi (zq (α / 2) / √2) - 1) :=
  fam_usual_worst hK mixPop_mono (ridgeFam_pairs (by omega) hl).2 hα hα1

theorem mix_gd_usual_worst (hK : K = 2 ∨ K = 3) {h lam : ℕ → ℝ} {t : ℕ → ℕ} (H : GdOk h lam t) (hα : 0 < α) (hα1 : α < 1) :
    UsualWorst K (gdFam h lam t) mixPop α (2 * Phi (zq (α / 2) / √2) - 1) :=
  fam_usual_worst hK mixPop_mono (gdFam_pairs (by omega) H).2 hα hα1

end Inst

end PriceOfTable
