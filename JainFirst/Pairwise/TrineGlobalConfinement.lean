module

public import JainFirst.Floer.StripUniformConfinement
public import JainFirst.Pairwise.TrineGlobalIntersection
public import JainFirst.Pairwise.TrineGlobalControlledFamily

/-! Uniform confinement for the already defined global vertex datum, with
its literal Lagrangian boundaries, ambient inclusion and scaled Hamiltonian. -/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped Manifold ContDiff OnePoint

namespace JainFirst.Pairwise.TrineAmbient

open Floer

/-- The actual global family confines every sufficiently small-energy strip
to an arbitrary open neighbourhood of its literal boundary intersection.
All manifold, embedding, tame and chart-control inputs are proved. -/
theorem globalData_uniform_confinement {ε : OnePoint ℕ → ℝ}
    (hε : Tendsto (fun n : ℕ ↦ ε n) atTop (𝓝 (ε ∞))) (hε0 : ε ∞ = 0)
    {U : Set TrineProduct} (hU : IsOpen U) (hinter : globalTrine ∩ globalEquators ⊆ U) :
    ∃ η > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (x y : HamiltonianChord (globalData (ε n)) globalTrine globalEquators)
        (u : Strip (globalData (ε n)) x y),
        u.energy < η → MapsTo (stripMap u.map) closedStrip U := by
  obtain ⟨V, hV, hVU⟩ := isEmbedding_globalEuclideanEmbedding.isInducing.isOpen_iff.1 hU
  have hε' : Tendsto ε (𝓝 (∞ : OnePoint ℕ)) (𝓝 0) := by
    have hc := (OnePoint.continuous_iff_from_nat ε).2 hε
    rw [← hε0]
    exact hc.continuousAt
  have htrine : (range (Subtype.val : TrineLevel → TrineProduct)).Nonempty := by
    rw [range_globalTrineEmbedding]
    exact ⟨globalArcEndPoint false false,(globalArcEndPoint_boundaries false false).1⟩
  have htorus : (range globalTorusParam).Nonempty := by
    rw [range_globalTorusParam]
    exact ⟨globalArcEndPoint false false,(globalArcEndPoint_boundaries false false).2⟩
  have hsub : globalEuclideanEmbedding ''
      (range (Subtype.val : TrineLevel → TrineProduct) ∩ range globalTorusParam) ⊆ V := by
    rintro _ ⟨p,hp,rfl⟩
    have hpU : p ∈ U := hinter (by
      simpa only [range_globalTrineEmbedding,range_globalTorusParam] using hp)
    rw [← hVU] at hpU
    exact hpU
  obtain ⟨η,hη,hev⟩ := exists_uniform_scaled_strip_confinement
    ambientForm_nondegenerate contMDiff_globalEuclideanEmbedding
    isEmbedding_globalEuclideanEmbedding globalStructure_compatible.tames
    isLagrangianEmbedding_trineLevel globalTorusParam_lagrangian htrine htorus
    (P := fun p ↦ globalData (ε p)) (contMDiff_globalHamiltonian 1) hε'
    (fun p t x ↦ ContinuousLinearMap.ext (globalData_structure (ε p) t x))
    (fun p t x ↦ globalHamiltonian_linear (ε p) x)
    (globalData_lower_chartConverge hε Metric.isOpen_ball)
    (globalData_upper_chartConverge hε Metric.isOpen_ball) hV hsub
  rw [range_globalTrineEmbedding,range_globalTorusParam] at hev
  have heNat := OnePoint.tendsto_coe_infty.eventually hev
  simp only [Filter.coclosedCompact_eq_cocompact,Filter.cocompact_eq_cofinite,
    Nat.cofinite_eq_atTop] at heNat
  refine ⟨η,hη,?_⟩
  filter_upwards [heNat] with n hn
  intro x y u hE z hz
  have h := hn x y u hE hz
  change stripMap u.map z ∈ globalEuclideanEmbedding ⁻¹' V at h
  rwa [hVU] at h

/-- A concrete positive sequence of Hamiltonians has the same confinement
property, with no supplied convergence certificate. -/
theorem reciprocal_globalData_uniform_confinement
    {U : Set TrineProduct} (hU : IsOpen U) (hinter : globalTrine ∩ globalEquators ⊆ U) :
    ∃ η > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (x y : HamiltonianChord (globalData (reciprocalParameter n)) globalTrine globalEquators)
        (u : Strip (globalData (reciprocalParameter n)) x y),
        u.energy < η → MapsTo (stripMap u.map) closedStrip U :=
  globalData_uniform_confinement reciprocalParameter_tendsto reciprocalParameter_infty hU hinter

/-- In particular, every strip whose energy is bounded by a fixed multiple
of the actual Hamiltonian scale is eventually confined. -/
theorem reciprocal_globalData_scaledEnergy_confinement (C : ℝ)
    {U : Set TrineProduct} (hU : IsOpen U) (hinter : globalTrine ∩ globalEquators ⊆ U) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (x y : HamiltonianChord (globalData (reciprocalParameter n)) globalTrine globalEquators)
        (u : Strip (globalData (reciprocalParameter n)) x y),
        u.energy ≤ C * reciprocalParameter n → MapsTo (stripMap u.map) closedStrip U := by
  obtain ⟨η,hη,hev⟩ := reciprocal_globalData_uniform_confinement hU hinter
  have hc : Tendsto (fun n : ℕ ↦ C * reciprocalParameter n) atTop (𝓝 0) := by
    simpa only [reciprocalParameter_infty,mul_zero] using reciprocalParameter_tendsto.const_mul C
  have hs : ∀ᶠ n : ℕ in atTop, C * reciprocalParameter n < η :=
    (tendsto_order.1 hc).2 η hη
  filter_upwards [hev,hs] with n hn hns
  intro x y u hE
  exact hn x y u (hE.trans_lt hns)

/-- The actual antipodally invariant model neighbourhood contains all strips
of energy at most a fixed multiple of the reciprocal Hamiltonian scale,
for sufficiently large indices. No containment hypothesis is supplied. -/
theorem reciprocal_globalData_model_confinement (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (x y : HamiltonianChord (globalData (reciprocalParameter n)) globalTrine globalEquators)
        (u : Strip (globalData (reciprocalParameter n)) x y),
        u.energy ≤ C * reciprocalParameter n →
          MapsTo (stripMap u.map) closedStrip antipodalModelNeighborhood :=
  reciprocal_globalData_scaledEnergy_confinement C antipodalModelNeighborhood.isOpen
    globalIntersection_subset_antipodalModelNeighborhood

/-- Connectedness of an actual strip separates the two disjoint model tubes. -/
theorem globalStrip_one_model_tube {ε : ℝ}
    {x y : HamiltonianChord (globalData ε) globalTrine globalEquators}
    (u : Strip (globalData ε) x y)
    (h : MapsTo (stripMap u.map) closedStrip
      ((globalTube : Set TrineProduct) ∪ swapLast '' (globalTube : Set TrineProduct))) :
    MapsTo (stripMap u.map) closedStrip globalTube ∨
      MapsTo (stripMap u.map) closedStrip (swapLast '' (globalTube : Set TrineProduct)) := by
  have hc := JainFirst.Unconditional.Extraction.SmallEnergy.convex_closedStrip.isPreconnected.image
    (stripMap u.map) u.smooth.continuousOn
  simpa only [mapsTo_iff_image_subset,Diffeomorph.coe_toHomeomorph] using hc.subset_or_subset globalTube.isOpen
    (swapLast.toHomeomorph.isOpenMap _ globalTube.isOpen) globalTube_disjoint_swap h.image_subset

/-- Each sufficiently small-energy strip of the concrete sequence lies in one
of the two actual local models, so the local scalar equations apply on a
single component. -/
theorem reciprocal_globalData_singleTube_confinement (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (x y : HamiltonianChord (globalData (reciprocalParameter n)) globalTrine globalEquators)
        (u : Strip (globalData (reciprocalParameter n)) x y),
        u.energy ≤ C * reciprocalParameter n →
          MapsTo (stripMap u.map) closedStrip globalTube ∨
            MapsTo (stripMap u.map) closedStrip (swapLast '' (globalTube : Set TrineProduct)) := by
  have hU := globalTube.isOpen.union (swapLast.toHomeomorph.isOpenMap _ globalTube.isOpen)
  filter_upwards [reciprocal_globalData_scaledEnergy_confinement C hU
    globalIntersection_subset_globalTubes] with n hn
  intro x y u hE
  exact globalStrip_one_model_tube u (hn x y u hE)

end JainFirst.Pairwise.TrineAmbient
