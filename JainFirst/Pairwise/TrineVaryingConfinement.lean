module

public import JainFirst.Floer.StripConvergentConfinement
public import JainFirst.Pairwise.TrineGlobalConfinement

/-! Varying Floer data with the actual trine and equator boundary embeddings.
The regularity of such a family remains separate from its confinement. -/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped Manifold ContDiff OnePoint

namespace JainFirst.Pairwise.TrineAmbient

open Floer JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

/-- Confinement for arbitrary convergent native Floer data on the actual
trine-product target with its literal Lagrangian boundaries. -/
theorem varyingTrine_uniform_confinement
    {P : OnePoint ℕ → StripData trineProductForm}
    (hends : ∀ p x, (P p).complexStructure.tangentEndomorphism (0, x) =
        globalStructure.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = globalStructure.toEndomorphism x)
    (hlow : HalfChartDataConvergeWithin trineProductForm (stripLowerJ P) stripZero (stripLowerKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin trineProductForm (stripUpperJ P) stripZero (stripUpperKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hzero : ∀ t x, (P ∞).hamiltonian (t, x) = 0)
    {U : Set TrineProduct} (hU : IsOpen U) (hinter : globalTrine ∩ globalEquators ⊆ U) :
    ∃ η > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (x y : HamiltonianChord (P n) globalTrine globalEquators)
        (u : Strip (P n) x y),
        u.energy < η → MapsTo (stripMap u.map) closedStrip U := by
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
    isEmbedding_globalEuclideanEmbedding globalStructure_compatible.tames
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

/-- Any energy upper bound tending to zero is eventually below the single
confinement threshold. The strips themselves need not form a selected sequence. -/
theorem varyingTrine_vanishingEnergy_confinement
    {P : OnePoint ℕ → StripData trineProductForm}
    (hends : ∀ p x, (P p).complexStructure.tangentEndomorphism (0, x) =
        globalStructure.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = globalStructure.toEndomorphism x)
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
        u.energy ≤ a n → MapsTo (stripMap u.map) closedStrip U := by
  obtain ⟨η, hη, hev⟩ := varyingTrine_uniform_confinement hends hlow hupp hzero hU hinter
  have hs : ∀ᶠ n in atTop, a n < η := (tendsto_order.1 ha).2 η hη
  filter_upwards [hev, hs] with n hn hns
  intro x y u hE
  exact hn x y u (hE.trans_lt hns)

/-- The tube decomposition depends only on continuity of a strip and therefore
also holds when the almost-complex structure varies. -/
theorem varyingTrineStrip_one_model_tube {D : StripData trineProductForm}
    {x y : HamiltonianChord D globalTrine globalEquators} (u : Strip D x y)
    (h : MapsTo (stripMap u.map) closedStrip
      ((globalTube : Set TrineProduct) ∪ swapLast '' (globalTube : Set TrineProduct))) :
    MapsTo (stripMap u.map) closedStrip globalTube ∨
      MapsTo (stripMap u.map) closedStrip (swapLast '' (globalTube : Set TrineProduct)) := by
  have hc := convex_closedStrip.isPreconnected.image (stripMap u.map) u.smooth.continuousOn
  simpa only [mapsTo_iff_image_subset, Diffeomorph.coe_toHomeomorph] using
    hc.subset_or_subset globalTube.isOpen
      (swapLast.toHomeomorph.isOpenMap _ globalTube.isOpen) globalTube_disjoint_swap h.image_subset

end JainFirst.Pairwise.TrineAmbient
