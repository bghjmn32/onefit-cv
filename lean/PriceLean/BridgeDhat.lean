import PriceLean.BridgeRef
import PriceLean.RefDhat
/-! # The exact law of `D̂` on the reference table of a general kernel -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ} {κ : Type*} [Fintype κ] {gv : Pt K b → Pt K b → κ → ℝ} {c : ℝ}

lemma gref_wdev (hb : 1 ≤ b) (hg : ∀ p q, ip (gv p) (gv q) = brS K b c p q) (π : RPar) {D : ℝ} (hD : 0 < D)
    (h : π.r0 ^ 2 + π.a ^ 2 + π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ) = D) :
    (kTable gv π).map wdev = (stdTable K b).map fun g => wdev fun p => √D * g p := by
  classical
  let u : Pt K b → Unit → Pt K b → ℝ := fun p => √D • unitVec () p
  obtain ⟨F, hF⟩ : ∃ F : Fin K → Fin K → ℝ, ∀ k l, F k l
      = (if k = l then 0 else (-2 * π.a * π.κ + c * (π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ))) / (((K - 1) * b : ℕ) : ℝ))
        + (π.κ / (((K - 1) * b : ℕ) : ℝ)) ^ 2 * ((outFold K b k ∩ outFold K b l).card : ℝ) := ⟨_, fun _ _ => rfl⟩
  have h1 : ∀ p q, ip (gtv gv π p) (gtv gv π q) = D * (if p = q then 1 else 0) + F p.1 q.1 := fun p q => by
    rw [ip_gtv hg, hF, h]
    by_cases hpq : p = q
    · subst hpq; simp only [ite_true]; ring
    · simp only [hpq, ite_false]; ring
  have h2 : ∀ p q, ip (u p) (u q) = D * (if p = q then 1 else 0)
      + (0 : Fin K → Fin K → ℝ) p.1 q.1 := fun p q => by
    simp only [u, ip_smul_left, ip_smul_right, ip_unitVec_left, unitVec, ← mul_assoc,
      Real.mul_self_sqrt hD.le]
    simp
  have E := map_lin_eq_of_ip_eq (wV (gtv gv π)) (wV u) fun p q => by
    rw [ip_wV (F := F) hb h1, ip_wV (F := 0) hb h2]
  have mA : Measurable fun (γ : Pt K b → Option (Option κ) → ℝ) (p : Pt K b) => π.θ + lin (gtv gv π p) γ :=
    Measurable.of_eval fun p => measurable_const.add (measurable_lin _)
  have e1 : (kTable gv π).map wdev
      = (gaussCoord (Pt K b) (Option (Option κ))).map (fun γ p => lin (wV (gtv gv π) p) γ) := by
    unfold kTable
    rw [Measure.map_map measurable_wdev mA]
    congr 1; funext γ; exact wdev_lin hb π.θ _ γ
  have mG : Measurable fun g : Pt K b → ℝ => wdev fun p => √D * g p :=
    measurable_wdev.comp (by fun_prop)
  have law : (gaussCoord Unit (Pt K b)).map (fun γ => γ ()) = stdTable K b :=
    (measurePreserving_eval (fun _ : Unit => Measure.pi fun _ : Pt K b => gaussianReal 0 1) ()).map_eq
  rw [e1, E, ← law, Measure.map_map mG (measurable_pi_apply ())]
  congr 1; funext γ
  have := wdev_lin hb 0 u γ
  simp only [zero_add] at this
  rw [← this]
  show wdev (fun p => lin (u p) γ) = wdev fun p => √D * γ () p
  congr 1; funext p
  simp only [u, lin_smul, lin_unitVec]

theorem gref_Dhat_law (hb : 1 ≤ b) (hg : ∀ p q, ip (gv p) (gv q) = brS K b c p q) (π : RPar) {D : ℝ} (hD : 0 < D)
    (h : π.r0 ^ 2 + π.a ^ 2 + π.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ) = D) :
    (kTable gv π).map Dhat = (stdTable K b).map fun g => D * Dhat g := by
  have e1 : (Dhat : (Pt K b → ℝ) → ℝ) = ofW ∘ wdev := funext Dhat_eq_ofW
  have mG : Measurable fun g : Pt K b → ℝ => wdev fun p => √D * g p :=
    measurable_wdev.comp (by fun_prop)
  conv_lhs => rw [e1]
  rw [← Measure.map_map measurable_ofW measurable_wdev, gref_wdev hb hg π hD h,
    Measure.map_map measurable_ofW mG]
  congr 1; funext g
  show ofW (wdev fun p => √D * g p) = D * Dhat g
  rw [← Dhat_eq_ofW, Dhat_scale, Real.sq_sqrt hD.le]

end PriceOfTable
