import EchoFit.CoreTables
/-! # From the difference of the two group means to the centred sum -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit

variable [Tuning] {A₁ : ℕ}

variable {b h K : ℕ} {ℓ A₀ τ ω : ℝ} {φ χ : Finset (Fin b) → Fin b → ℝ}

omit [Tuning] in
theorem mean_diff_eq (hb : 0 < b) {G : Finset (Fin b)} (h0 : G ≠ ∅) (h1 : G ≠ univ) (t : Fin b → ℝ) (s : ℝ) :
    (∑ j ∈ G, t j) / (G.card : ℝ) - (∑ j ∈ Gᶜ, t j) / (Gᶜ.card : ℝ)
      = (b : ℝ) / (G.card * ((b : ℝ) - G.card))
        * (∑ j, dev (s / b) G j * t j - ((G.card : ℝ) - s) / b * ∑ j, t j) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hN : (G.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_of_ne_empty h0)).ne'
  have hlt : G.card < b := by simpa using (Finset.card_lt_iff_ne_univ G).mpr h1
  have hN' : (b : ℝ) - G.card ≠ 0 := by
    have : (G.card : ℝ) < b := by exact_mod_cast hlt
    linarith
  have hc : (Gᶜ.card : ℝ) = b - G.card := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hlt.le]
  have h2 := Finset.sum_add_sum_compl G t
  have h3 : ∑ j, dev (s / b) G j * t j = ∑ j ∈ G, t j - s / b * ∑ j, t j := by
    unfold dev
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.mul_sum]
  rw [h3, hc, ← h2]
  field_simp
  ring

/-- Normalisation carried by the actual group means. -/
noncomputable def rho (b : ℕ) (N : ℝ) : ℝ := (b : ℝ) ^ 2 / (((b : ℝ) - 1) * (N * ((b : ℝ) - N)))

/-- Normalisation of the centred sum. -/
noncomputable def kap (b h : ℕ) : ℝ := 1 / ((h : ℝ) * (1 - (h : ℝ) / b))

theorem reading_eq (hb : 0 < b) {G : Finset (Fin b)} (h0 : G ≠ ∅) (h1 : G ≠ univ) (H : Finset (Fin b)) :
    reading K h φ χ τ ω G H = 2 * ((K : ℝ) - 1) * rho b G.card * (ω * (1 / cap h (wgt τ ω (resp φ G)))
      * (∑ j, dev ((h : ℝ) / b) G j * (χ ∅ j - χ H j) - ((G.card : ℝ) - h) / b * ∑ j, (χ ∅ j - χ H j))) := by
  unfold reading
  rw [show (if G = ∅ ∨ G = univ then (0 : ℝ) else
      ω * (2 * ((K : ℝ) - 1) / cap h (wgt τ ω (resp φ G))) * ((b : ℝ) / ((b : ℝ) - 1))
      * ((∑ j ∈ G, (χ ∅ j - χ H j)) / (G.card : ℝ) - (∑ j ∈ Gᶜ, (χ ∅ j - χ H j)) / (Gᶜ.card : ℝ)))
      = ω * (2 * ((K : ℝ) - 1) / cap h (wgt τ ω (resp φ G))) * ((b : ℝ) / ((b : ℝ) - 1))
      * ((∑ j ∈ G, (χ ∅ j - χ H j)) / (G.card : ℝ) - (∑ j ∈ Gᶜ, (χ ∅ j - χ H j)) / (Gᶜ.card : ℝ)) by simp [h0, h1],
    mean_diff_eq hb h0 h1 _ (h : ℝ)]
  have e : rho b G.card = (b : ℝ) / ((b : ℝ) - 1) * ((b : ℝ) / (G.card * ((b : ℝ) - G.card))) := by
    unfold rho; rw [div_mul_div_comm, sq]
  rw [e]; ring

section Ratio
variable (S : Scale A₁ b h ℓ) {N : ℝ}
include S

theorem kap_nonneg : 0 ≤ kap b h := by
  have := S.ratio_le; have := S.h_pos
  unfold kap; refine div_nonneg zero_le_one (mul_nonneg S.h_pos.le (by linarith))

theorem kap_le : kap b h ≤ 2 / h := by
  have h1 := S.ratio_le; have h2 := S.h_pos
  unfold kap
  rw [div_le_div_iff₀ (mul_pos h2 (by linarith)) h2]
  nlinarith

theorem rho_facts (h1 : (h : ℝ) ≤ 4 * N) (h2 : N ≤ 2 * h) : 0 ≤ rho b N ∧ rho b N ≤ 16 / h := by
  have hh := S.h_pos; have hb := S.b_ge; have hb0 := S.b_pos
  have h3 : (2 : ℝ) * h < b / 2 := by linarith [S.few, S.h_ge]
  have hN : 0 < N := by linarith
  have p1 : (b : ℝ) / 2 ≤ b - 1 := by linarith
  have p2 : (b : ℝ) / 2 ≤ b - N := by linarith
  have p3 : (h : ℝ) / 4 * (b / 2) ≤ N * (b - N) := mul_le_mul (by linarith) p2 (by linarith) hN.le
  have p4 : (b : ℝ) / 2 * ((h : ℝ) / 4 * (b / 2)) ≤ (b - 1) * (N * (b - N)) :=
    mul_le_mul p1 p3 (by positivity) (by linarith)
  have p5 : 0 < ((b : ℝ) - 1) * (N * (b - N)) := lt_of_lt_of_le (by positivity) p4
  unfold rho
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ p5 hh]
  nlinarith

/-- The two normalisations agree up to `|N - h| / h`. -/
theorem gam_facts (h1 : (h : ℝ) ≤ 4 * N) (h2 : N ≤ 2 * h) :
    ∃ g : ℝ, rho b N = g * kap b h ∧ 0 ≤ g ∧ g ≤ 16 ∧ |g - 1| ≤ 16 * |N - h| / h + 2 / b := by
  have hh := S.h_pos; have hb := S.b_ge; have hb0 := S.b_pos
  obtain ⟨r0, r1⟩ := rho_facts S h1 h2
  have hr := S.ratio_le; have hr0 := S.ratio_nonneg
  have h3 : (2 : ℝ) * h < b / 2 := by linarith [S.few, S.h_ge]
  have hN : 0 < N := by linarith
  have hbN : 0 < (b : ℝ) - N := by linarith
  have hb1 : 0 < (b : ℝ) - 1 := by linarith
  have hk : 0 < (h : ℝ) * (1 - (h : ℝ) / b) := mul_pos hh (by linarith)
  have hle : (h : ℝ) * (1 - (h : ℝ) / b) ≤ h := by nlinarith
  refine ⟨rho b N * ((h : ℝ) * (1 - (h : ℝ) / b)), ?_, mul_nonneg r0 hk.le, ?_, ?_⟩
  · unfold kap; rw [mul_one_div, mul_div_assoc, div_self hk.ne', mul_one]
  · exact (mul_le_mul r1 hle hk.le (by positivity)).trans (le_of_eq (div_mul_cancel₀ _ hh.ne'))
  · have e : rho b N * ((h : ℝ) * (1 - (h : ℝ) / b)) - 1
        = (h - N) * ((b - h - N) / b) * rho b N + 1 / ((b : ℝ) - 1) := by
      unfold rho; field_simp; ring
    rw [e]
    have q1 : |((b : ℝ) - h - N) / b| ≤ 1 := by
      rw [abs_div, abs_of_pos hb0, div_le_one hb0, abs_le]; constructor <;> linarith
    have q2 : |(h - N) * ((b - h - N) / b) * rho b N| ≤ |N - h| * 1 * (16 / h) := by
      rw [abs_mul, abs_mul, abs_sub_comm, abs_of_nonneg r0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left q1 (abs_nonneg _)) r1 r0 (by positivity)
    have q3 : |1 / ((b : ℝ) - 1)| ≤ 2 / b := by
      rw [abs_of_pos (by positivity), div_le_div_iff₀ hb1 hb0]; linarith
    refine (abs_add_le _ _).trans ((add_le_add q2 q3).trans (le_of_eq (by ring)))

end Ratio

/-- **Decomposition of the error of the reading**, for a first group of the typical size. -/
theorem reading_sub_le (S : Scale A₁ b h ℓ) (hK : 1 ≤ K) (hω : ω = 1 ∨ ω = -1) {G : Finset (Fin b)}
    (h1 : (h : ℝ) ≤ 4 * G.card) (h2 : (G.card : ℝ) ≤ 2 * h) (H : Finset (Fin b)) {c : ℝ}
    (hc : c = cap h (wgt τ ω (resp φ G))) (hc0 : 0 < c) :
    |reading K h φ χ τ ω G H - pairForm K φ χ| ≤ ((K : ℝ) - 1) * (
      16 * |2 * kap b h * (ω * ((∑ j, dev ((h : ℝ) / b) G j * (χ ∅ j - χ H j)) / c))
          - (∑ r, ∑ j, d1 χ ∅ r j * XT φ r j) / b|
      + (16 * |(G.card : ℝ) - h| / h + 2 / b) * |(∑ r, ∑ j, d1 χ ∅ r j * XT φ r j) / b|
      + 32 / h * (1 / c) * (|(G.card : ℝ) - h| / b) * |∑ j, (χ ∅ j - χ H j)|) := by
  have hh := S.h_pos; have hb0 := S.b_pos
  have hK' : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hG0 : G ≠ ∅ := by
    rintro rfl; simp at h1; exact S.h_pos'.ne' h1
  have hG1 : G ≠ univ := by
    rintro rfl
    rw [Finset.card_univ, Fintype.card_fin] at h2
    have : ((2 * h : ℕ) : ℝ) < b := by exact_mod_cast S.two_h_lt
    push_cast at this; linarith
  obtain ⟨g, e1, g0, g1, g2⟩ := gam_facts S h1 h2
  obtain ⟨r0, r1⟩ := rho_facts S h1 h2
  rw [reading_eq S.pos hG0 hG1, pairForm_eq, ← hc]
  set A := ∑ j, dev ((h : ℝ) / b) G j * (χ ∅ j - χ H j)
  set T := ∑ j, (χ ∅ j - χ H j)
  set Q := (∑ r, ∑ j, d1 χ ∅ r j * XT φ r j) / b
  set N : ℝ := (G.card : ℝ)
  have e2 : 2 * ((K : ℝ) - 1) * rho b N * (ω * (1 / c) * (A - (N - h) / b * T)) - ((K : ℝ) - 1) * Q
      = ((K : ℝ) - 1) * (g * (2 * kap b h * (ω * (A / c)) - Q) + (g - 1) * Q
          - 2 * rho b N * (1 / c) * ((N - h) / b) * (ω * T)) := by
    have : rho b N * (ω * (1 / c) * A) = g * (kap b h * (ω * (A / c))) := by rw [e1]; ring
    linear_combination (2 * ((K : ℝ) - 1)) * this
  rw [e2, abs_mul, abs_of_nonneg hK']
  refine mul_le_mul_of_nonneg_left ?_ hK'
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul, abs_of_nonneg g0]; exact mul_le_mul_of_nonneg_right g1 (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right g2 (abs_nonneg _)
  · have hci : 0 ≤ 1 / c := by positivity
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_sign_mul hω, abs_of_nonneg r0, abs_of_nonneg hci, abs_div, abs_of_pos hb0,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h5 : 2 * rho b N ≤ 32 / h := by
      calc 2 * rho b N ≤ 2 * (16 / h) := by linarith
        _ = _ := by ring
    gcongr

/-- The centred sum of the second fit against the trace form: sampling noise, error of the first-order prediction, and
the two statistics of the first fit. -/
theorem centred_sub_le (S : Scale A₁ b h ℓ) (hω : ω = 1 ∨ ω = -1) (G H : Finset (Fin b)) {c Q : ℝ} {p : Fin b → ℝ}
    (hc : c = cap h (wgt τ ω (resp φ G))) (hp : p = prob h (wgt τ ω (resp φ G))) :
    |2 * kap b h * (ω * ((∑ j, dev ((h : ℝ) / b) G j * (χ ∅ j - χ H j)) / c)) - Q|
      ≤ 4 / h * |(∑ j, dev ((h : ℝ) / b) G j * (χ ∅ j - χ H j)) / c
            - Ex p (fun H' => ∑ j, dev ((h : ℝ) / b) G j * (χ ∅ j - χ H' j)) / c|
        + 4 / h * |meanErr h φ χ τ ω G|
        + |(∑ r, resp φ G r * ∑ j, dev ((h : ℝ) / b) G j * d1 χ ∅ r j) / ((h : ℝ) * (1 - (h : ℝ) / b)) - Q|
        + |(∑ r, psi τ (resp φ G r) * ∑ j, dev ((h : ℝ) / b) G j * d1 χ ∅ r j) / ((h : ℝ) * (1 - (h : ℝ) / b))| := by
  have k0 := kap_nonneg S
  have k1 : 2 * kap b h ≤ 4 / h := by
    have := kap_le S
    calc 2 * kap b h ≤ 2 * (2 / h) := by linarith
      _ = _ := by ring
  set v : Fin b → ℝ := fun r => ∑ j, dev ((h : ℝ) / b) G j * d1 χ ∅ r j with hv
  set A := (∑ j, dev ((h : ℝ) / b) G j * (χ ∅ j - χ H j)) / c
  set E := Ex p (fun H' => ∑ j, dev ((h : ℝ) / b) G j * (χ ∅ j - χ H' j)) / c with hE
  have e1 : E = meanErr h φ χ τ ω G + ∑ r, wgt τ ω (resp φ G) r * v r := by
    simp only [meanErr, hE, ← hc, ← hp, hv]; ring
  have e2 : 2 * (ω * ∑ r, wgt τ ω (resp φ G) r * v r) = ∑ r, resp φ G r * v r + ω * ∑ r, psi τ (resp φ G r) * v r := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have := sign_mul_wgt (τ := τ) (u := resp φ G) hω r
    linear_combination (2 * v r) * this
  have e3 : ∀ x : ℝ, x / ((h : ℝ) * (1 - (h : ℝ) / b)) = kap b h * x := fun x => by unfold kap; ring
  rw [e3, e3]
  have e4 : 2 * kap b h * (ω * A) - Q = 2 * kap b h * (ω * (A - E)) + 2 * kap b h * (ω * meanErr h φ χ τ ω G)
      + (kap b h * ∑ r, resp φ G r * v r - Q) + ω * (kap b h * ∑ r, psi τ (resp φ G r) * v r) := by
    rw [e1]; linear_combination (kap b h) * e2
  rw [e4]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ?_ ?_)) le_rfl)) (abs_sign_mul hω _).le)
  · rw [abs_mul, abs_sign_mul hω, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right k1 (abs_nonneg _)
  · rw [abs_mul, abs_sign_mul hω, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right k1 (abs_nonneg _)

end EchoFit
