import PriceLean.MirrorPrice
import PriceLean.PairClass
/-! # Classes of learners and populations: general cross-fold covariance -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

/-- For every fold size and every `η`, `𝒬 η` contains a hard pair with error `η` whose cross-fold
covariances are 0 and `q`. -/
def HasPairsQ (K : ℕ) (𝓛 : LearnerFam) (𝒬 : PopFam) (q : ℝ) : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∀ η : ℝ, 0 < η → ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), 𝒬 η _ P₀ ∧ 𝒬 η _ P₁ ∧
    PairQ K b (𝓛 b (Option (Fin m))) q η P₀ P₁

section Fam
variable {K : ℕ} {𝓛 : LearnerFam} {𝒬 : PopFam} {q : ℝ}

theorem famQ_sequences (hK : 2 ≤ K) (hm : 𝒬.Mono) (hq : 0 ≤ q) (h : HasPairsQ K 𝓛 𝒬 q) :
    ∃ (d : ℕ → ℕ) (P₀ P₁ : ∀ m, Measure (ℝ × (Option (Fin (d m)) → ℝ))),
      PopFam.Seq 𝒬 P₀ ∧ PopFam.Seq 𝒬 P₁ ∧
      InClass K (fun m => m + 2) (fun m => 𝓛 (m + 2) (Option (Fin (d m)))) P₀ ∧
      InClass K (fun m => m + 2) (fun m => 𝓛 (m + 2) (Option (Fin (d m)))) P₁ ∧
      (∀ m : ℕ, PairQ K (m + 2) (𝓛 (m + 2) (Option (Fin (d m)))) q (1 / ((m : ℝ) + 4)) (P₀ m) (P₁ m)) ∧
      ∀ t : ℝ, 0 < t →
        Tendsto (fun m => usualCover K (m + 2) (𝓛 (m + 2) (Option (Fin (d m)))) (P₀ m) t) atTop (𝓝 (2 * Phi t - 1)) ∧
        Tendsto (fun m => usualCover K (m + 2) (𝓛 (m + 2) (Option (Fin (d m)))) (P₁ m) t) atTop
          (𝓝 (2 * Phi (t / √(1 + q)) - 1)) := by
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
      (c := q) hq lim η1 (fun m => (H m).D₁) (fun m => (H m).C₁) (fun m => (H m).err₁) (fun m => (H m).dhat₁)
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
    rw [div_one] at v
    exact usual_tendsto (by omega) c1 (by linarith) v ht

theorem famQ_class_lower (hK : 2 ≤ K) (hm : 𝒬.Mono) (hq : 0 < q) (h : HasPairsQ K 𝓛 𝒬 q) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (M : TableOnly K) {Λ : ℝ} (hV : M.ValidOn 𝓛 𝒬 α) (hC : M.CostLeOn 𝓛 𝒬 α Λ) : √(1 + q) ≤ Λ := by
  obtain ⟨d, P₀, P₁, G0, G1, c0, c1, H, -⟩ := famQ_sequences hK hm hq.le h
  have lim : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 4)) atTop (𝓝 0) :=
    squeeze_zero (fun m => by positivity)
      (fun m => one_div_le_one_div_of_le (by positivity) (by linarith : (m : ℝ) + 1 ≤ m + 4))
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact cost_lower_of_pair hK c0 c1 hq (fun m : ℕ => by positivity) lim (fun m => (H m).table)
    (fun m => (H m).hard) (tendsto_of_near (fun m => (H m).D₀) lim) hα hα1 M
    (fun e he => hV _ _ (fun _ => inferInstance) P₁ G1 c1 e he)
    (fun e he => hC _ _ (fun _ => inferInstance) P₀ G0 c0 e he)

theorem famQ_bracket (hK : 2 ≤ K) (hm : 𝒬.Mono) (hq : 0 < q) (h : HasPairsQ K 𝓛 𝒬 q) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (∀ Λ : ℝ, (∃ M : TableOnly K, M.ValidOn 𝓛 𝒬 α ∧ M.CostLeOn 𝓛 𝒬 α Λ) → √(1 + q) ≤ Λ) ∧
      ∃ M : TableOnly K, M.ValidOn 𝓛 𝒬 α ∧ M.CostLeOn 𝓛 𝒬 α √(1 + muLim K) :=
  ⟨fun _ ⟨M, hV, hC⟩ => famQ_class_lower hK hm hq h hα hα1 M hV hC,
    ⟨_, (widened_valid hK hα hα1).on 𝓛 𝒬, (widened_cost hK hα hα1).on 𝓛 𝒬⟩⟩

theorem famQ_usual (hK : 2 ≤ K) (hm : 𝒬.Mono) (hq : 0 ≤ q) (h : HasPairsQ K 𝓛 𝒬 q) {t : ℝ} (ht : 0 < t) :
    ∃ (b : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ m, Fintype (ι m)) (P : ∀ m, Measure (ℝ × (ι m → ℝ))), PopFam.Seq 𝒬 P ∧
      InClass K b (fun m => 𝓛 (b m) (ι m)) P ∧
      Tendsto (fun m => usualCover K (b m) (𝓛 (b m) (ι m)) (P m) t) atTop (𝓝 (2 * Phi (t / √(1 + q)) - 1)) := by
  obtain ⟨d, P₀, P₁, -, G1, -, c1, -, U⟩ := famQ_sequences hK hm hq h
  exact ⟨_, _, fun _ => inferInstance, P₁, G1, c1, (U t ht).2⟩

end Fam

/-- Mirror descent with potential exponent `q = (s+1)/s`; at fold size `b` the step size is `h b`
and the number of steps `t b`. -/
noncomputable def mirrorFam (s : ℕ) (h : ℕ → ℝ) (t : ℕ → ℕ) : LearnerFam := fun b ι _ => mdRule ι s (h b) (t b)

theorem mirrorFam_pairs {K : ℕ} (hK : 2 ≤ K) {s : ℕ} (hs : Odd s) {h : ℕ → ℝ} {t : ℕ → ℕ} (H : ∀ b, 1 ≤ b → 0 < h b ∧ 1 ≤ t b) :
    HasPairsQ K (mirrorFam s h t) mixPop (brC K s) := by
  intro b hb η hη
  obtain ⟨m, P₀, P₁, ⟨G0, G1⟩, ⟨L0, L1⟩, -, k⟩ := mirror_twoClass_pair hK hb hs (H b hb).1 (H b hb).2 hη
  exact ⟨m, _, _, ⟨⟨P₀, G0, rfl⟩, L0⟩, ⟨⟨P₁, G1, rfl⟩, L1⟩, k⟩

theorem mix_mirror_bracket {K : ℕ} (hK : 2 ≤ K) {s : ℕ} (hs : Odd s) {h : ℕ → ℝ} {t : ℕ → ℕ}
    (H : ∀ b, 1 ≤ b → 0 < h b ∧ 1 ≤ t b) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (∀ Λ : ℝ, (∃ M : TableOnly K, M.ValidOn (mirrorFam s h t) mixPop α ∧ M.CostLeOn (mirrorFam s h t) mixPop α Λ) →
        √(1 + brC K s) ≤ Λ) ∧
      ∃ M : TableOnly K, M.ValidOn (mirrorFam s h t) mixPop α ∧ M.CostLeOn (mirrorFam s h t) mixPop α √(1 + muLim K) :=
  famQ_bracket hK mixPop_mono (brC_pos hK hs) (mirrorFam_pairs hK hs H) hα hα1

end PriceOfTable
