module

public import JainFirst.Unconditional.NativeStripConvergence.GaugeData
public import JainFirst.Unconditional.NativeStripConvergence.ReparamConvergence
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import JainFirst.Floer.V4.Cards.NodesDomains

/-!
# Lane `native_strip_convergence`, R1: from the quotient class to the chain building

`FullConverges u ⟦B⟧` only provides some parametrized representative `c` of the class of the
chain building `B = stripChainBuilding D J hU y v` with `ParametrizedConverges u c`. The class
is the equivalence closure of `BuildingReparametrizes`. This file reads the convergence on the
chain building itself:

* `ReparamRelation.lean`: observable reparametrization data `ReparamData` (relabelling fixing the
  root, induced edge bijection, a sphere automorphism on each component transporting source,
  map, sides, ends, end points and links; equal energy and class), produced by every
  `BuildingReparametrizes` and closed under inverse and composition, hence relating any two
  representatives of one class;
* `ReparamConvergence.lean`: native convergence without the equation clause (`ObsConverges`) is
  transported along such data, with the gauges `ρ v` followed by the gauges of the corresponding
  component; so `FullConverges u ⟦B⟧ → ObsConverges u B`;
* here: `ObsConverges u B` gives Agent G's gauge data `ChainGaugeData y v u` (which uses neither
  the equation clause nor the node clauses), and the final reading
  `chainGaugeData_of_fullConverges`.

The relabelling of a chain is not used as a forced map: the transport works for any rooted
relabelling, and the chain's own clauses are then specialized.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeStripConvergence

open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

/-- Observable native convergence to the chain building gives the gauge data. -/
theorem chainGaugeData_of_obsConverges (hU : UnaryComponentStable D J) {N : ℕ}
    (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0))
    (h : ObsConverges D J ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) u
      (stripChainBuilding D J hU y v)) :
    ChainGaugeData (I := I) y v u := by
  obtain ⟨r, h1, -, -, -, h5, h6, h7, h8, h10, h11⟩ := h
  refine ⟨r, ⟨fun i ↦ ?_, fun i K hK hKS ↦ ?_, fun i j K hK hKS ↦ ?_, fun e ↦ ?_, fun e ↦ ?_,
    ?_, h10, h11⟩⟩
  · have h1i := h1 i
    rwa [buildingLocus_stripChain] at h1i
  · exact h5 i K hK (by rw [smoothBuildingLocus_stripChain]; exact hKS)
  · have hKS' : K ⊆ smoothBuildingLocus D J (stripChainBuilding D J hU y v) i := by
      rw [smoothBuildingLocus_stripChain]
      exact fun w hw ↦ PolygonDomain.side_subset_surface _ j (hKS hw)
    exact h8 i (Floer.FloerGeometry.sideLabels ![a, b] j) K hK hKS'
      (fun w hw ↦ ⟨w, ⟨j, rfl, hKS hw⟩, rfl⟩)
  · obtain ⟨p, q, hp, hq, hc, -⟩ := h6 e 1 0 rfl
    obtain rfl := chain_endPoint_one hp
    obtain rfl := chain_endPoint_zero hq
    exact hc
  · obtain ⟨p, q, hp, hq, -, hc⟩ := h6 e 1 0 rfl
    obtain rfl := chain_endPoint_one hp
    obtain rfl := chain_endPoint_zero hq
    exact hc
  · obtain ⟨ext, hinj, hends, hcov, hlim, -⟩ := h7
    refine ⟨ext, hinj, hends, fun w k hk hfree ↦ ?_, fun i hi ↦ ?_⟩
    · refine hcov w k ([(y w.castSucc).val, (y w.succ).val] : List C(ChordInterval, M))[k]
        ?_ ?_
      · exact List.getElem?_eq_getElem (by change k < 2; exact hk)
      · intro e k' l' hl
        cases hl
        exact hfree e
    · exact hlim i _ (dite_eq_left hi)

/-- **R1. From the quotient class to the chain building.** A sequence of unary configurations
that converges natively (`FullConverges`) to the class of the chain building of the levels `v`
has the gauge data of Agent G on the chain building itself: gauges of the literal levels with
smooth convergence in every sphere chart, domain containment, labelled sides, collapse across
every chord break, the external ends, energy convergence and the eventual class. -/
theorem chainGaugeData_of_fullConverges (hU : UnaryComponentStable D J) {N : ℕ}
    (y : Fin (N + 2) → D.Generators a b) (v : ChainLevels D y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0))
    (h : FullConverges D J ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) u
      (Quotient.mk _ (stripChainBuilding D J hU y v))) :
    ChainGaugeData (I := I) y v u :=
  chainGaugeData_of_obsConverges hU y v u (obsConverges_of_fullConverges h)

end JainFirst.Unconditional.NativeStripConvergence
