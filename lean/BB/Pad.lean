import BB.Protocol
/-! # The one-time pad -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable.BB

/-- A label: one key for every page (a page is a set of identifiers). -/
abbrev Lab (N : ℕ) (G : Type*) := Finset (Fin N) → G
/-- Output of the model: a page number and a ciphertext. -/
abbrev Out (N : ℕ) (G : Type*) := Finset (Fin N) × G
/-- The code book of the population: one label for every identifier. -/
abbrev Book (N : ℕ) (G : Type*) := Fin N → Lab N G

section Defs
variable {N : ℕ} {G : Type*} [AddCommGroup G]

/-- The public evaluation loss: decrypts with the same page of the label. -/
def evLoss (dec : G → ℝ) (o : Out N G) (y : Lab N G) : ℝ := dec (o.2 - y o.1)

/-- The set of identifiers in the training sample. -/
def ids (S : Multiset (Fin N × Lab N G)) : Finset (Fin N) := (S.map Prod.fst).toFinset

/-- The actual loss: equal to `θ` at training points and given by the hidden table elsewhere. -/
def hid (θ : ℝ) (Λ : Finset (Fin N) → Fin N → ℝ) (A : Finset (Fin N)) (x : Fin N) : ℝ :=
  if x ∈ A then θ else Λ A x

/-- The black-box rule: the model trained on `S` outputs, at the input `x`, the page number and
the sum of the key on this page and the encoded loss. It depends on `S` only through the set of
identifiers. -/
def padRule (enc : ℝ → G) (θ : ℝ) (Λ : Finset (Fin N) → Fin N → ℝ) (Y : Book N G) :
    BBRule (Fin N) (Lab N G) (Out N G) :=
  fun S x => (ids S, Y x (ids S) + enc (hid θ Λ (ids S) x))

/-- The population: the identifier is uniform among `N`, and the label is the corresponding row
of the code book. -/
noncomputable def padPop [MeasurableSpace G] (Y : Book N G) : Measure (Fin N × Lab N G) :=
  (uniformOn univ : Measure (Fin N)).map fun x => (x, Y x)

variable {K b : ℕ}

/-- The data belonging to the identifiers `i`. -/
def dat (i : Pt K b → Fin N) (Y : Book N G) : Pt K b → Fin N × Lab N G := fun p => (i p, Y (i p))

/-- The set of training identifiers of model `k`, which is also the page it uses. -/
def page (i : Pt K b → Fin N) (k : Fin K) : Finset (Fin N) := (outFold K b k).image i

/-- The loss table when the identifiers are `i`. -/
def tab (θ : ℝ) (Λ : Finset (Fin N) → Fin N → ℝ) (i : Pt K b → Fin N) : Pt K b → ℝ :=
  fun p => hid θ Λ (page i p.1) (i p)

/-- The risk of fold `k` when the identifiers are `i`. -/
noncomputable def risk (θ : ℝ) (Λ : Finset (Fin N) → Fin N → ℝ) (i : Pt K b → Fin N) (k : Fin K) : ℝ :=
  (N : ℝ)⁻¹ * ∑ x, hid θ Λ (page i k) x

/-- The additional term in the ciphertext of the decoding function: the encoded `θ` at training
points, the encoded loss table at held-out points, 0 elsewhere. -/
noncomputable def ext' (enc : ℝ → G) (θ : ℝ) (i : Pt K b → Fin N) (t : Pt K b → ℝ) (k : Fin K)
    (x : Fin N) : G :=
  open Classical in
  if x ∈ page i k then enc θ else if h : ∃ p, i p = x then enc (t h.choose) else 0

/-- The decoding function: assembles the whole observation from the identifiers, the loss table
`t` and a code book `Z`. It does not contain the hidden table. -/
noncomputable def dcd (enc : ℝ → G) (θ : ℝ) (i : Pt K b → Fin N) (t : Pt K b → ℝ) (Z : Book N G) :
    ObsSpace K b (Fin N) (Lab N G) (Out N G) :=
  (dat i Z, fun k x => (page i k, Z x (page i k) + ext' enc θ i t k x),
    fun x => (Finset.univ.image i, Z x (Finset.univ.image i)
      + if x ∈ Finset.univ.image i then enc θ else 0))

/-- The translation: for identifiers that were not drawn, the encoded hidden loss is added to the
key on every page; identifiers that were drawn are left unchanged. -/
noncomputable def shft (enc : ℝ → G) (Λ : Finset (Fin N) → Fin N → ℝ) (i : Pt K b → Fin N) : Book N G :=
  open Classical in
  fun x A => if ∃ p, i p = x then 0 else enc (Λ A x)

end Defs

section Algebra
variable {N K b : ℕ} {G : Type*} [AddCommGroup G]

omit [AddCommGroup G] in
lemma ids_trainSet' (d : Pt K b → Fin N × Lab N G) (k : Fin K) :
    ids (trainSet d k) = page (fun p => (d p).1) k := by
  unfold ids trainSet page
  rw [Multiset.map_map]; rfl

omit [AddCommGroup G] in
lemma ids_trainSet (i : Pt K b → Fin N) (Y : Book N G) (k : Fin K) :
    ids (trainSet (dat i Y) k) = page i k := ids_trainSet' _ k

omit [AddCommGroup G] in
lemma ids_fullSet (d : Pt K b → Fin N × Lab N G) :
    ids (fullSet d) = Finset.univ.image fun p => (d p).1 := by
  unfold ids fullSet
  rw [Multiset.map_map]; rfl

lemma lossOf_pad {enc : ℝ → G} {dec : G → ℝ} (hed : ∀ r, dec (enc r) = r) (θ : ℝ)
    (Λ : Finset (Fin N) → Fin N → ℝ) (Y : Book N G) (S : Multiset (Fin N × Lab N G)) (x : Fin N) :
    lossOf (padRule enc θ Λ Y) (evLoss dec) S (x, Y x) = hid θ Λ (ids S) x := by
  simp [lossOf, padRule, evLoss, hed]

lemma lossTable_pad {enc : ℝ → G} {dec : G → ℝ} (hed : ∀ r, dec (enc r) = r) (θ : ℝ)
    (Λ : Finset (Fin N) → Fin N → ℝ) (Y : Book N G) (i : Pt K b → Fin N) :
    lossTable (lossOf (padRule enc θ Λ Y) (evLoss dec)) (dat i Y) = tab θ Λ i := by
  funext p
  unfold lossTable
  rw [show dat i Y p = (i p, Y (i p)) from rfl, lossOf_pad hed, ids_trainSet]; rfl

theorem obs_eq_dcd (enc : ℝ → G) (θ : ℝ) (Λ : Finset (Fin N) → Fin N → ℝ) (Y : Book N G)
    (i : Pt K b → Fin N) :
    obs (padRule enc θ Λ Y) (dat i Y) = dcd enc θ i (tab θ Λ i) (shft enc Λ i + Y) := by
  classical
  have h0 : ∀ p A, (shft enc Λ i + Y) (i p) A = Y (i p) A := fun p A => by
    simp only [Pi.add_apply, shft]
    rw [ite_eq_left ⟨p, rfl⟩, zero_add]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext p
    refine Prod.ext rfl ?_
    funext A
    exact (h0 p A).symm
  · funext k x
    show padRule enc θ Λ Y (trainSet (dat i Y) k) x = _
    unfold padRule dcd
    rw [ids_trainSet]
    refine Prod.ext rfl ?_
    show Y x (page i k) + enc (hid θ Λ (page i k) x)
      = (shft enc Λ i + Y) x (page i k) + ext' enc θ i (tab θ Λ i) k x
    by_cases hx : x ∈ page i k
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hx
      rw [h0]; simp [ext', hid, hx]
    · by_cases h : ∃ p, i p = x
      · have hp := h.choose_spec
        have hk : h.choose.1 = k := by
          by_contra hne
          exact hx (hp ▸ Finset.mem_image_of_mem i (by simpa [outFold] using hne))
        have e : (shft enc Λ i + Y) x (page i k) = Y x (page i k) := by
          rw [← hp]; exact h0 _ _
        rw [e]
        simp only [ext', ite_eq_right hx, dite_eq_left h, tab, hk, hp]
      · simp only [ext', ite_eq_right hx, dite_eq_right h, add_zero, Pi.add_apply, shft, ite_eq_right h, hid]
        rw [add_comm]
  · funext x
    show padRule enc θ Λ Y (fullSet (dat i Y)) x = _
    unfold padRule dcd
    rw [show ids (fullSet (dat i Y)) = Finset.univ.image i from ids_fullSet _]
    refine Prod.ext rfl ?_
    show Y x (Finset.univ.image i) + enc (hid θ Λ (Finset.univ.image i) x)
      = (shft enc Λ i + Y) x (Finset.univ.image i) + if x ∈ Finset.univ.image i then enc θ else 0
    by_cases hx : x ∈ Finset.univ.image i
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hx
      rw [h0]; simp [hid]
    · have h : ¬ ∃ p, i p = x := fun ⟨p, hp⟩ =>
        hx (hp ▸ Finset.mem_image_of_mem i (Finset.mem_univ p))
      simp only [ite_eq_right hx, add_zero, Pi.add_apply, shft, ite_eq_right h, hid]
      rw [add_comm]

lemma tblOf_dcd {enc : ℝ → G} {dec : G → ℝ} (hed : ∀ r, dec (enc r) = r) (θ : ℝ)
    {i : Pt K b → Fin N} (hi : Function.Injective i) (t : Pt K b → ℝ) (Z : Book N G) :
    tblOf (evLoss dec) (dcd enc θ i t Z) = t := by
  classical
  funext p
  have hx : i p ∉ page i p.1 := fun h => by
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h
    rw [hi e] at hq
    simp [outFold] at hq
  have h : ∃ q, i q = i p := ⟨p, rfl⟩
  have hc : h.choose = p := hi h.choose_spec
  have e2 : ext' enc θ i t p.1 (i p) = enc (t p) := by
    unfold ext'
    rw [ite_eq_right hx, dite_eq_left h, hc]
  show dec ((Z (i p) (page i p.1) + ext' enc θ i t p.1 (i p)) - Z (i p) (page i p.1)) = t p
  rw [add_sub_cancel_left, e2, hed]

end Algebra

section Law
variable {N K b : ℕ} {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  {Γ : Type*} [MeasurableSpace Γ]

/-- Law of the code book: all keys are independent with law `m`. -/
noncomputable def bookLaw (N : ℕ) (m : Measure G) : Measure (Book N G) :=
  Measure.pi fun _ => Measure.pi fun _ => m

instance (m : Measure G) [IsProbabilityMeasure m] : IsProbabilityMeasure (bookLaw N m) := by
  unfold bookLaw; infer_instance

lemma measurable_dcd {enc : ℝ → G} (henc : Measurable enc) (θ : ℝ) (i : Pt K b → Fin N) :
    Measurable fun q : (Pt K b → ℝ) × Book N G => dcd enc θ i q.1 q.2 := by
  classical
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · refine Measurable.of_eval fun p => measurable_const.prodMk ?_
    fun_prop
  · refine Measurable.of_eval fun k => Measurable.of_eval fun x => measurable_const.prodMk ?_
    refine Measurable.add (by fun_prop) ?_
    unfold ext'
    by_cases hx : x ∈ page i k
    · simp only [ite_eq_left hx]; exact measurable_const
    · by_cases h : ∃ p, i p = x
      · simp only [ite_eq_right hx, dite_eq_left h]; fun_prop
      · simp only [ite_eq_right hx, dite_eq_right h]; exact measurable_const
  · refine Measurable.of_eval fun x => measurable_const.prodMk ?_
    exact Measurable.add (by fun_prop) measurable_const

omit [MeasurableAdd₂ G] in
lemma measurable_shft {enc : ℝ → G} (henc : Measurable enc) {Λ : Γ → Finset (Fin N) → Fin N → ℝ}
    (hΛ : ∀ A x, Measurable fun γ => Λ γ A x) (i : Pt K b → Fin N) :
    Measurable fun γ => shft enc (Λ γ) i := by
  classical
  refine Measurable.of_eval fun x => Measurable.of_eval fun A => ?_
  unfold shft
  by_cases h : ∃ p, i p = x
  · simp only [ite_eq_left h]; exact measurable_const
  · simp only [ite_eq_right h]; exact henc.comp (hΛ A x)

lemma shear_mp (m : Measure G) [IsProbabilityMeasure m] [m.IsAddLeftInvariant]
    (ρ : Measure Γ) [IsProbabilityMeasure ρ] {s : Γ → Book N G} (hs : Measurable s) :
    MeasurePreserving (fun ω : Γ × Book N G => (ω.1, s ω.1 + ω.2))
      (ρ.prod (bookLaw N m)) (ρ.prod (bookLaw N m)) := by
  have hinv : (bookLaw N m).IsAddLeftInvariant := by unfold bookLaw; infer_instance
  refine (MeasurePreserving.id ρ).skew_product (g := fun γ Y => s γ + Y) ?_
    (ae_of_all _ fun γ => map_add_left_eq_self (bookLaw N m) (s γ))
  exact (hs.comp measurable_fst).add measurable_snd

/-- The one-time pad: for every tuple of identifiers, (hidden quantity, observation of the
analyst) has the same law as (hidden quantity, decoding function applied to the loss table and an
independent uniform code book). The code book on the right is independent of the hidden quantity,
so given the loss table the observation carries no further information on it. -/
theorem one_time_pad (m : Measure G) [IsProbabilityMeasure m] [m.IsAddLeftInvariant]
    (ρ : Measure Γ) [IsProbabilityMeasure ρ] {enc : ℝ → G} (henc : Measurable enc) (θ : ℝ)
    {Λ : Γ → Finset (Fin N) → Fin N → ℝ} (hΛ : ∀ A x, Measurable fun γ => Λ γ A x)
    (i : Pt K b → Fin N) :
    (ρ.prod (bookLaw N m)).map (fun ω => (ω.1, obs (padRule enc θ (Λ ω.1) ω.2) (dat i ω.2)))
      = (ρ.prod (bookLaw N m)).map (fun ω => (ω.1, dcd enc θ i (tab θ (Λ ω.1) i) ω.2)) := by
  have mt : Measurable fun γ => tab θ (Λ γ) i := by
    refine Measurable.of_eval fun p => ?_
    unfold tab hid
    by_cases h : i p ∈ page i p.1
    · simp only [ite_eq_left h]; exact measurable_const
    · simp only [ite_eq_right h]; exact hΛ _ _
  have mF : Measurable fun ω : Γ × Book N G => (ω.1, dcd enc θ i (tab θ (Λ ω.1) i) ω.2) :=
    measurable_fst.prodMk ((measurable_dcd henc θ i).comp
      ((mt.comp measurable_fst).prodMk measurable_snd))
  have mp := shear_mp m ρ (measurable_shft henc hΛ i)
  conv_rhs => rw [← mp.map_eq]
  rw [Measure.map_map mF mp.measurable]
  congr 1
  funext ω
  exact Prod.ext rfl (obs_eq_dcd enc θ (Λ ω.1) ω.2 i)

end Law
end PriceOfTable.BB
