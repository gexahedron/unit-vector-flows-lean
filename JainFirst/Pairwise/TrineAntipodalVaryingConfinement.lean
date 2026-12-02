module

public import JainFirst.Pairwise.TrineVaryingConfinement
public import JainFirst.Pairwise.TrineAntiInvariantData
public import JainFirst.Pairwise.TrineFirstEnergyWindow

/-! # Varying trine data with the symmetric boundary reference

The confinement theorem accepts the actual globally anti-invariant
structure as its fixed boundary value. When a convergent sequence retains
the local model, its first relative energy window is eventually exhausted
by the two actual semicircle translation classes. No index or regularity
hypothesis is used for this geometric exhaustion.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped Manifold ContDiff OnePoint

namespace JainFirst.Pairwise.TrineAmbient

open Floer JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The trine confinement theorem with any fixed tame boundary reference. -/
theorem varyingTrine_uniform_confinement_of_tame
    {J₀ : SmoothAlmostComplexStructure I₃ TrineProduct}
    (hJ₀ : trineProductForm.Tames J₀)
    {P : OnePoint ℕ → StripData trineProductForm}
    (hends : ∀ p x, (P p).complexStructure.tangentEndomorphism (0, x) =
        J₀.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = J₀.toEndomorphism x)
    (hlow : HalfChartDataConvergeWithin trineProductForm (stripLowerJ P) stripZero (stripLowerKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin trineProductForm (stripUpperJ P) stripZero (stripUpperKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hzero : ∀ t x, (P ∞).hamiltonian (t, x) = 0)
    {U : Set TrineProduct} (hU : IsOpen U) (hinter : globalTrine ∩ globalEquators ⊆ U) :
    ∃ η > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (x y : HamiltonianChord (P n) globalTrine globalEquators)
        (u : Strip (P n) x y),
        u.energy < η → MapsTo (stripMap u.map) Floer.closedStrip U := by
  obtain ⟨V, hV, hVU⟩ := isEmbedding_globalEuclideanEmbedding.isInducing.isOpen_iff.1 hU
  have htrine : (range (Subtype.val : TrineLevel → TrineProduct)).Nonempty := by
    rw [range_globalTrineEmbedding]
    exact ⟨globalArcEndPoint false false, (globalArcEndPoint_boundaries false false).1⟩
  have htorus : (range globalTorusParam).Nonempty := by
    rw [range_globalTorusParam]
    exact ⟨globalArcEndPoint false false, (globalArcEndPoint_boundaries false false).2⟩
  have hsub : globalEuclideanEmbedding ''
      (range (Subtype.val : TrineLevel → TrineProduct) ∩ range globalTorusParam) ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    have hpU : p ∈ U := hinter (by
      simpa only [range_globalTrineEmbedding, range_globalTorusParam] using hp)
    rw [← hVU] at hpU
    exact hpU
  obtain ⟨η, hη, hev⟩ := exists_uniform_convergent_strip_confinement
    ambientForm_nondegenerate contMDiff_globalEuclideanEmbedding
    isEmbedding_globalEuclideanEmbedding hJ₀
    isLagrangianEmbedding_trineLevel globalTorusParam_lagrangian htrine htorus
    hends hlow hupp hzero hV hsub
  rw [range_globalTrineEmbedding, range_globalTorusParam] at hev
  have heNat := OnePoint.tendsto_coe_infty.eventually hev
  simp only [Filter.coclosedCompact_eq_cocompact, Filter.cocompact_eq_cofinite,
    Nat.cofinite_eq_atTop] at heNat
  refine ⟨η, hη, ?_⟩
  filter_upwards [heNat] with n hn
  intro x y u hE z hz
  have h := hn x y u hE hz
  change stripMap u.map z ∈ globalEuclideanEmbedding ⁻¹' V at h
  rwa [hVU] at h

/-- Vanishing-energy confinement with the actual globally anti-invariant
reference at both strip boundaries. -/
theorem antipodalVaryingTrine_vanishingEnergy_confinement
    {P : OnePoint ℕ → StripData trineProductForm}
    (hends : ∀ p x, (P p).complexStructure.tangentEndomorphism (0, x) =
        antipodalStructure.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = antipodalStructure.toEndomorphism x)
    (hlow : HalfChartDataConvergeWithin trineProductForm (stripLowerJ P) stripZero (stripLowerKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin trineProductForm (stripUpperJ P) stripZero (stripUpperKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hzero : ∀ t x, (P ∞).hamiltonian (t, x) = 0)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    {U : Set TrineProduct} (hU : IsOpen U) (hinter : globalTrine ∩ globalEquators ⊆ U) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (x y : HamiltonianChord (P n) globalTrine globalEquators)
        (u : Strip (P n) x y),
        u.energy ≤ a n → MapsTo (stripMap u.map) Floer.closedStrip U := by
  obtain ⟨η, hη, hev⟩ := varyingTrine_uniform_confinement_of_tame
    antipodalStructure_compatible.tames hends hlow hupp hzero hU hinter
  have hs : ∀ᶠ n in atTop, a n < η := (tendsto_order.1 ha).2 η hη
  filter_upwards [hev, hs] with n hn hns
  intro x y u hE
  exact hn x y u (hE.trans_lt hns)

/-- The complete compactified strip lies in one actual scalar model. -/
theorem antipodalVaryingTrine_compactified_model_confinement
    {P : OnePoint ℕ → StripData trineProductForm}
    (hends : ∀ p x, (P p).complexStructure.tangentEndomorphism (0, x) =
        antipodalStructure.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = antipodalStructure.toEndomorphism x)
    (hlow : HalfChartDataConvergeWithin trineProductForm (stripLowerJ P) stripZero (stripLowerKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin trineProductForm (stripUpperJ P) stripZero (stripUpperKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hzero : ∀ t x, (P ∞).hamiltonian (t, x) = 0)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (x y : HamiltonianChord (P n) globalTrine globalEquators)
        (u : Strip (P n) x y),
        u.energy ≤ a n →
          ((∀ z, u.map z ∈ localModelTube) ∨
            (∀ z, u.map z ∈ swapLast '' (localModelTube : Set TrineProduct))) := by
  filter_upwards [antipodalVaryingTrine_vanishingEnergy_confinement hends hlow hupp hzero ha
    nestedModelNeighborhood.isOpen globalIntersection_subset_nestedModelNeighborhood] with n hn
  intro x y u hE
  exact nativeStrip_compactified_model u (hn x y u hE)

/-- The structure agreement on the closed model region includes the actual
clean intersection, as required to construct the prescribed native arcs. -/
theorem trineClosedModel_structure_on_intersection (D : StripData trineProductForm)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ closedModelNeighborhood, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) w = globalStructure p w) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ globalTrine ∩ globalEquators, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) w = globalStructure p w := by
  intro t ht p hp w
  exact hJ t ht p (interior_subset (globalIntersection_subset_interior_closedModelNeighborhood hp)) w

/-- Every sufficiently late nonstationary strip with linearly bounded energy
is a translate of one of the four displayed native arcs, uniformly over all
strips for that datum. -/
theorem antipodalVaryingTrine_linearEnergy_arc_classification
    {P : OnePoint ℕ → StripData trineProductForm}
    (hends : ∀ p x, (P p).complexStructure.tangentEndomorphism (0, x) =
        antipodalStructure.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = antipodalStructure.toEndomorphism x)
    (hlow : HalfChartDataConvergeWithin trineProductForm (stripLowerJ P) stripZero (stripLowerKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin trineProductForm (stripUpperJ P) stripZero (stripUpperKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hzero : ∀ t x, (P ∞).hamiltonian (t, x) = 0)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (hH : ∀ (n : ℕ) t x, (P n).hamiltonian (t, x) = globalHamiltonian (ε n) x)
    (hJ : ∀ (n : ℕ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ closedModelNeighborhood, ∀ w : TangentSpace I₃ p,
      (P n).complexStructure.tangentEndomorphism (t, p) w = globalStructure p w)
    (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (x y : HamiltonianChord (P n) globalTrine globalEquators)
        (u : Strip (P n) x y),
        u.Nonstationary → u.energy ≤ C * ε n →
        ∃ (other negative : Bool) (a : ℝ), ∀ (s : ℝ) (t : ChordInterval),
          u.map (stripParameter s, t) =
            globalArcMap other negative (ε n) (hε n) (stripParameter (s + a), t) := by
  have hscale : Tendsto (fun n => C * ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul C
  have hconf := antipodalVaryingTrine_vanishingEnergy_confinement hends hlow hupp hzero hscale
    (nestedModelNeighborhood.isOpen.inter isOpen_interior)
    (fun p hp => ⟨globalIntersection_subset_nestedModelNeighborhood hp,
      globalIntersection_subset_interior_closedModelNeighborhood hp⟩)
  have hsmall : ∀ᶠ n in atTop, ε n < 1 := (tendsto_order.1 hlim).2 1 (by norm_num)
  filter_upwards [hconf, hsmall] with n hn hns
  intro x y u hu hE
  have hU := hn x y u hE
  apply nativeStrip_exists_arc_translate_of_model (ε n) (hε n)
    (by nlinarith [hε n]) (hH n) u hu
  · exact nativeStrip_compactified_model u (fun z hz => (hU hz).1)
  · intro z hz w
    exact hJ n z.2 (Ioo_subset_Icc_self hz) (stripMap u.map z)
      (interior_subset (hU (Ioo_subset_Icc_self hz)).2) w

/-- Uniform exhaustion of the entire first relative energy window for a
convergent sequence retaining the actual local models. -/
theorem antipodalVaryingTrine_firstEnergy_arc_exhaustion
    {P : OnePoint ℕ → StripData trineProductForm}
    (hends : ∀ p x, (P p).complexStructure.tangentEndomorphism (0, x) =
        antipodalStructure.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = antipodalStructure.toEndomorphism x)
    (hlow : HalfChartDataConvergeWithin trineProductForm (stripLowerJ P) stripZero (stripLowerKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin trineProductForm (stripUpperJ P) stripZero (stripUpperKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hzero : ∀ t x, (P ∞).hamiltonian (t, x) = 0)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (hH : ∀ (n : ℕ) t x, (P n).hamiltonian (t, x) = globalHamiltonian (ε n) x)
    (hJ : ∀ (n : ℕ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ closedModelNeighborhood, ∀ w : TangentSpace I₃ p,
      (P n).complexStructure.tangentEndomorphism (t, p) w = globalStructure p w) :
    ∀ᶠ n : ℕ in atTop, ∀ other : Bool,
      ∀ q : StripModuli (prescribedArcChord (P n) (ε n) (hH n) other true)
        (prescribedArcChord (P n) (ε n) (hH n) other false),
        q.energy < 2 * Real.pi → ∃ negative : Bool,
          q = prescribedArcClass (P n) (ε n) (hH n)
            (trineClosedModel_structure_on_intersection (P n) (hJ n)) other negative (hε n) := by
  have hclass := antipodalVaryingTrine_linearEnergy_arc_classification
    hends hlow hupp hzero hε hlim hH hJ 2
  have hsmall : ∀ᶠ n in atTop, ε n < Real.pi := (tendsto_order.1 hlim).2 _ Real.pi_pos
  filter_upwards [hclass, hsmall] with n hn hπ
  intro other q
  induction q using Quotient.inductionOn with
  | h u =>
    intro hE
    have he := prescribedStripModuli_energy_eq_of_lt_two_pi (P n) (ε n) (hH n)
      (hε n) hπ other (Quotient.mk _ u) hE
    obtain ⟨other', negative, a, ha⟩ := hn _ _ u.val u.property he.le
    have hends' := nativeStrip_endpoints_of_arc_translate (ε n) (hε n) u.val other' negative a ha
    have hp : globalArcEndPoint other true = globalArcEndPoint other' true := hends'.1 chordStart
    have hpair : (other, true) = (other', true) := globalArcEndPoint_injective hp
    have ho : other = other' := congrArg Prod.fst hpair
    subst other'
    exact ⟨negative, Quotient.sound ⟨a, ha⟩⟩

/-- The actual first-window quotient is eventually a two-element type,
with the two elements given by the prescribed semicircles. -/
theorem antipodalVaryingTrine_firstEnergy_moduli_equiv
    {P : OnePoint ℕ → StripData trineProductForm}
    (hends : ∀ p x, (P p).complexStructure.tangentEndomorphism (0, x) =
        antipodalStructure.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = antipodalStructure.toEndomorphism x)
    (hlow : HalfChartDataConvergeWithin trineProductForm (stripLowerJ P) stripZero (stripLowerKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin trineProductForm (stripUpperJ P) stripZero (stripUpperKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hzero : ∀ t x, (P ∞).hamiltonian (t, x) = 0)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (hH : ∀ (n : ℕ) t x, (P n).hamiltonian (t, x) = globalHamiltonian (ε n) x)
    (hJ : ∀ (n : ℕ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ closedModelNeighborhood, ∀ w : TangentSpace I₃ p,
      (P n).complexStructure.tangentEndomorphism (t, p) w = globalStructure p w) :
    ∀ᶠ n : ℕ in atTop, ∀ other : Bool,
      Nonempty (Bool ≃ TrineFirstEnergyModuli (P n) (ε n) (hH n) other) := by
  have hexhaust := antipodalVaryingTrine_firstEnergy_arc_exhaustion
    hends hlow hupp hzero hε hlim hH hJ
  have hsmall : ∀ᶠ n in atTop, ε n < Real.pi := (tendsto_order.1 hlim).2 _ Real.pi_pos
  filter_upwards [hexhaust, hsmall] with n hn hπ
  intro other
  let hlocal := trineClosedModel_structure_on_intersection (P n) (hJ n)
  let f : Bool → TrineFirstEnergyModuli (P n) (ε n) (hH n) other := fun negative =>
    ⟨prescribedArcClass (P n) (ε n) (hH n) hlocal other negative (hε n), by
      rw [prescribedArcClass_energy]
      linarith⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro negative negative' he
    exact prescribedArcClass_injective (P n) (ε n) (hH n) hlocal other (hε n)
      (congrArg Subtype.val he)
  · intro q
    obtain ⟨negative, he⟩ := hn other q.val q.property
    exact ⟨negative, Subtype.ext he.symm⟩

/-- In particular, every sufficiently late datum has exactly two classes
in each directed same-circle first energy window. -/
theorem antipodalVaryingTrine_firstEnergy_moduli_card
    {P : OnePoint ℕ → StripData trineProductForm}
    (hends : ∀ p x, (P p).complexStructure.tangentEndomorphism (0, x) =
        antipodalStructure.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = antipodalStructure.toEndomorphism x)
    (hlow : HalfChartDataConvergeWithin trineProductForm (stripLowerJ P) stripZero (stripLowerKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin trineProductForm (stripUpperJ P) stripZero (stripUpperKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hzero : ∀ t x, (P ∞).hamiltonian (t, x) = 0)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (hH : ∀ (n : ℕ) t x, (P n).hamiltonian (t, x) = globalHamiltonian (ε n) x)
    (hJ : ∀ (n : ℕ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ closedModelNeighborhood, ∀ w : TangentSpace I₃ p,
      (P n).complexStructure.tangentEndomorphism (t, p) w = globalStructure p w) :
    ∀ᶠ n : ℕ in atTop, ∀ other : Bool,
      Nat.card (TrineFirstEnergyModuli (P n) (ε n) (hH n) other) = 2 := by
  filter_upwards [antipodalVaryingTrine_firstEnergy_moduli_equiv
    hends hlow hupp hzero hε hlim hH hJ] with n hn
  intro other
  obtain ⟨e⟩ := hn other
  simpa only [Nat.card_eq_fintype_card, Fintype.card_bool] using (Nat.card_congr e).symm

end JainFirst.Pairwise.TrineAmbient
