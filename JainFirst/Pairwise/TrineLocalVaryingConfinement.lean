module

public import JainFirst.Pairwise.TrineVaryingConfinement
public import JainFirst.Pairwise.TrineLocalModelNeighborhood

/-! Varying Floer data are confined to the actual smaller model neighborhood,
where the structure, uncut Hamiltonian and boundary branch agree. -/

public noncomputable section

set_option autoImplicit false

open Filter Function Set TauCeti Topology
open scoped Manifold ContDiff OnePoint

namespace JainFirst.Pairwise.TrineAmbient

open Floer JainFirst.Unconditional.Extraction.SmallEnergy

/-- Small-energy strips for a convergent varying family lie in a single one
of the two smaller tubes. The geometric neighborhood is constructed, rather
than supplied as an additional hypothesis. -/
theorem varyingTrine_localModel_confinement
    {P : OnePoint ℕ → StripData trineProductForm}
    (hends : ∀ p x, (P p).complexStructure.tangentEndomorphism (0, x) =
        globalStructure.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = globalStructure.toEndomorphism x)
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
          MapsTo (stripMap u.map) closedStrip localModelTube ∨
          MapsTo (stripMap u.map) closedStrip
            (swapLast '' (localModelTube : Set TrineProduct)) := by
  filter_upwards [varyingTrine_vanishingEnergy_confinement hends hlow hupp hzero ha
    localModelNeighborhood.isOpen globalIntersection_subset_localModelNeighborhood] with n hn
  intro x y u hE
  have hc := convex_closedStrip.isPreconnected.image (stripMap u.map) u.smooth.continuousOn
  simpa only [mapsTo_iff_image_subset, Diffeomorph.coe_toHomeomorph] using
    hc.subset_or_subset localModelTube.isOpen
      (swapLast.toHomeomorph.isOpenMap _ localModelTube.isOpen)
      localModelTube_disjoint_swap (hn x y u hE).image_subset

end JainFirst.Pairwise.TrineAmbient
