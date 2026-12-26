import CVNet.TwoFolds.KeepTwo
/-! # Two folds suffice for a pair fixed in advance -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

theorem ChatPair_eq_chatW (I : Inst.{u} κ) (q : FIx I) (k l : Fin κ.K) (x : I.Ω) :
    I.S.ChatPair κ.T q.h k l x q.a = chatW I q (fun m m' => (κ.K : ℝ) * ((κ.K : ℝ) - 1) * unitW k l m m') x := by
  unfold GDSpec.ChatPair chatW unitW
  rw [sum_eq_single k, sum_eq_single l]
  · simp only [ite_true]
    ring
  · intro m' _ hm'; simp [hm']
  · intro h; exact absurd (mem_univ _) h
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (mem_univ _) h

theorem ChatPairRad_eq_W (I : Inst.{u} κ) (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (k l : Fin κ.K) (ξ : Pt κ.K I.b → Bool)
    (x : I.Ω) : I.S.ChatPairRad κ.T h k l x a ξ
      = I.S.ChatFoldW (fun m m' => (κ.K : ℝ) * ((κ.K : ℝ) - 1) * unitW k l m m') κ.T h x a (fun _ => ξ) := by
  unfold GDSpec.ChatPairRad GDSpec.ChatFoldW unitW
  rw [sum_eq_single k, sum_eq_single l]
  · simp only [ite_true]
    ring
  · intro m' _ hm'; simp [hm']
  · intro h; exact absurd (mem_univ _) h
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (mem_univ _) h

theorem am_ChatPair {I : Inst.{u} κ} (q : FIx I) (k l : Fin κ.K) :
    AM I.law fun x : I.Ω => I.S.ChatPair κ.T q.h k l x q.a := by
  simp only [ChatPair_eq_chatW]
  exact am_chatW q _

theorem am_ChatPairRad {I : Inst.{u} κ} (q : FIx I) (k l : Fin κ.K) (ξ : Pt κ.K I.b → Bool) :
    AM I.law fun x : I.Ω => I.S.ChatPairRad κ.T q.h k l x q.a ξ := by
  simp only [ChatPairRad_eq_W]
  exact am_ChatFoldW q _ _

/-- Reading of the fold pair `{k,l}` alone, without signs: `2b²/(h² n) ∑_{i∈A_k} ∑_{j∈A_l} Δ̇_ij
Δ̇_ji`. -/
noncomputable def pairRead (I : Inst.{u} κ) (h : ℕ) (k l : Fin κ.K) (a : Fin κ.K → Finset (Fin I.b)) (x : I.Ω) : ℝ :=
  2 * ((I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b))) *
    ∑ i ∈ a k, ∑ j ∈ a l, I.S.dcen κ.T x a (k, i) (l, j) * I.S.dcen κ.T x a (l, j) (k, i)

/-- Reading of the fold pair `{k,l}` alone, with one sign per source of fold `l`. -/
noncomputable def pairReadRad (I : Inst.{u} κ) (h : ℕ) (k l : Fin κ.K) (a : Fin κ.K → Finset (Fin I.b))
    (ξ : Pt κ.K I.b → Bool) (x : I.Ω) : ℝ :=
  2 * ((I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b))) *
    ∑ i ∈ a k, (∑ j ∈ a l, sg (ξ (l, j)) * I.S.dcen κ.T x a (k, i) (l, j))
      * (∑ j ∈ a l, sg (ξ (l, j)) * I.S.dcen κ.T x a (l, j) (k, i))

theorem ChatPair_eq (I : Inst.{u} κ) (h : ℕ) (k l : Fin κ.K) (a : Fin κ.K → Finset (Fin I.b)) (x : I.Ω) :
    I.S.ChatPair κ.T h k l x a = (κ.K : ℝ) * ((κ.K : ℝ) - 1) / 2 * pairRead I h k l a x := by
  unfold GDSpec.ChatPair pairRead; ring

theorem ChatPairRad_eq (I : Inst.{u} κ) (h : ℕ) (k l : Fin κ.K) (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool)
    (x : I.Ω) : I.S.ChatPairRad κ.T h k l x a ξ = (κ.K : ℝ) * ((κ.K : ℝ) - 1) / 2 * pairReadRad I h k l a ξ x := by
  unfold GDSpec.ChatPairRad pairReadRad; ring

theorem chatW_two (I : Inst.{u} κ) {k l : Fin κ.K} (hkl : k ≠ l) (q : FIx I) (x : I.Ω)
    (h0 : ∀ i j : Pt κ.K I.b, ¬(i.1 = k ∨ i.1 = l) → I.S.dcen κ.T x q.a i j = 0) :
    chatW I q (fun m m' => 2 * unitW k l m m') x = I.S.ChatFold κ.T q.h x q.a := by
  have e := GDSpec.pair_sum hkl q.a (I.S.dcen κ.T x q.a) (I.S.dcen κ.T x q.a) (fun _ _ _ => rfl) h0
  unfold GDSpec.ChatFold chatW unitW
  rw [e, sum_eq_single k, sum_eq_single l]
  · simp only [ite_true, mul_one]
  · intro m' _ hm'; simp [hm']
  · intro h; exact absurd (mem_univ _) h
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (mem_univ _) h

theorem only_chatW (I : Inst.{u} κ) {k l : Fin κ.K} (hkl : k ≠ l) (q : FIx (I.only k l)) (x : (I.only k l).Ω) :
    chatW (I.only k l) q (fun m m' => 2 * unitW k l m m') x = (I.only k l).S.ChatFold κ.T q.h x q.a :=
  chatW_two (I.only k l) hkl q x fun _ j hi => I.S.only_dcen_zero κ.T x q.a hi j

theorem only_transfer (I : Inst.{u} κ) {k l : Fin κ.K} (hkl : k ≠ l) (h : ℕ) (c r : ℝ)
    (H : srcMean h (fun a => ∫ x, |(I.only k l).S.ChatFold κ.T h x a - c| ∂(I.only k l).law) ≤ r) :
    srcMean h (fun a => ∫ x, |pairRead I h k l a x - c| ∂I.law) ≤ r := by
  have e : pairRead I h k l = fun a x => (I.only k l).S.ChatFold κ.T h x a :=
    funext fun a => funext fun x => (I.S.only_ChatFold hkl κ.T h x a).symm
  rw [e]
  exact H

theorem only_transfer_rad (I : Inst.{u} κ) (k l : Fin κ.K) (h : ℕ) (c r : ℝ)
    (H : srcMean h (fun a => signMean fun ξ =>
      ∫ x, |(I.only k l).S.ChatFoldW (fun m m' => 2 * unitW k l m m') κ.T h x a (fun _ => ξ) - c| ∂(I.only k l).law) ≤ r) :
    srcMean h (fun a => signMean fun ξ => ∫ x, |pairReadRad I h k l a ξ x - c| ∂I.law) ≤ r := by
  have e : pairReadRad I h k l
      = fun a ξ x => (I.only k l).S.ChatFoldW (fun m m' => 2 * unitW k l m m') κ.T h x a (fun _ => ξ) :=
    funext fun a => funext fun ξ => funext fun x => (I.S.only_ChatFoldW k l κ.T h x a ξ).symm
  rw [e]
  exact H

end Reading

open Reading ScoreAux Pooled

theorem pair_reading (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (k l : Fin κ.K), k ≠ l →
    ∀ h : ℕ, 1 ≤ h → h ≤ I.b →
      srcMean h (fun a => ∫ x, |pairRead I h k l a x - I.cv.Cpair I.P k l| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => signMean fun ξ => ∫ x, |pairReadRad I h k l a ξ x - I.cv.Cpair I.P k l| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := fold_L1_all.{u} κ hε
  obtain ⟨C₂, hC₂0, hC₂⟩ := one_add.{u} κ hε
  refine ⟨C₁ + C₂, by positivity, fun I k l hkl h hh hb => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hN : 0 ≤ I.n ^ ε := Real.rpow_nonneg hn.le _
  have p1 : 0 ≤ (h : ℝ) / I.n := by positivity
  have p2 : 0 ≤ 1 / √(h : ℝ) := by positivity
  have p3 : 0 ≤ 1 / √(I.n) := by positivity
  have hn' : (I.only k l).n = I.n := rfl
  have h1 := (hC₁ (I.only k l) h hh hb).1
  rw [I.only_Cn hkl, hn'] at h1
  have a1 := only_transfer I hkl h _ _ h1
  have h2 : srcMean h (fun a => ∫ x, |((0 : ℝ) + (I.only k l).S.ChatFold κ.T h x a) - I.cv.Cpair I.P k l| ∂(I.only k l).law)
      ≤ C₁ * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) := by simpa only [zero_add] using h1
  have hc : ∀ m m' : Fin κ.K, |2 * unitW k l m m'| ≤ 2 := fun m m' => by unfold unitW; split_ifs <;> norm_num
  have h3 := hC₂ (I.only k l) h (fun _ => 0) (I.cv.Cpair I.P k l) _ hh hb (AM.const (P := (I.only k l).law) 0) h2 _ hc
    fun q x => only_chatW I hkl q x
  rw [hn'] at h3
  simp only [zero_add] at h3
  have a2 := only_transfer_rad I k l h _ _ h3
  have p4 : C₂ * I.n ^ ε * (1 / √(h : ℝ)) ≤ C₂ * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have p5 : 0 ≤ C₂ * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) := by positivity
  have e : (C₁ + C₂) * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
      = C₁ * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
        + C₂ * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) := by ring
  rw [e]
  exact ⟨a1.trans (by linarith), a2.trans (by linarith)⟩

end CVNet
