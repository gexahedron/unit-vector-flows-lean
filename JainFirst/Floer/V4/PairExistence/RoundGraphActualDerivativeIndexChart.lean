module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialIndex
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSectionChart
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-!
# Actual native section derivatives and their moving-plane operators

The existing spatial construction supplies a realized nonlinear section at the
original strip. This adapter retains that literal section chart and identifies
its actual Fréchet derivative's index with the round moving-plane operator.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "L" X:max => V2.decoratedLabels G X
local notation "B" X:max => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "pair₀" => roundGraphHeightPairData G φ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual Fréchet derivative of a fully realized native section has the
integer index of the actual round moving-boundary operator in its certified
product frame. The interval is chosen uniformly before the relative data. -/
theorem exists_roundGraphRelativePair_uniform_actualDerivativeIndexChart :
    ∃ ε > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) (sphereProductForm D))
      (_ : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair)
      (X Y : Option V2.Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output) (δ : ℝ), 0 < δ → δ < ε →
      let u₀ := HeightGraphStripMap.ofStrip G X Y u
      let w := heightGraphStripStraightenedMap G X Y φ u₀
      ∃ (T : StripProductTransport w)
        (c : StripSectionChart (pair X Y) input output 4 δ),
        (∀ d, SphereStripCertifiedTails (stripSphereCoordinate w d) (T.coords d).matrix) ∧
        c.planes = roundGraphSpatialPlanes G φ u₀ T ∧
        c.SectionRealized (pair X Y) input output (B X) (B Y) ∧
        0 ∈ c.core ∧ c.map 0 = u.map ∧ c.sectionMap 0 = 0 ∧
        DifferentiableAt ℝ c.sectionMap 0 ∧ (fderiv ℝ c.sectionMap 0).IsFredholm ∧
        (fderiv ℝ c.sectionMap 0).index =
          (stripConstantPrincipal (StripProductTransport.modelStructure (u := w)) δ
            (roundGraphSpatialPlanes G φ u₀ T) 4).index ∧
        (stripConstantPrincipal (StripProductTransport.modelStructure (u := w)) δ
          (roundGraphSpatialPlanes G φ u₀ T) 4).IsFredholm := by
  obtain ⟨ε, hε, hCharts⟩ :=
    exists_roundGraphRelativePair_uniform_index_spatialSectionCharts_with_round_fredholm G φ
  refine ⟨ε, hε, fun pair hH hRound X Y input output u δ hδ hδε ↦ ?_⟩
  obtain ⟨T, hCert, bg, _, S, U, hU, hG, hF, _, _, hMap, _, hRealized, hFD,
      hFred, hIndex, hRoundFred⟩ :=
    hCharts pair hH hRound X Y input output u δ hδ hδε
  let u₀ := HeightGraphStripMap.ofStrip G X Y u
  let g := roundGraphSpatialPrincipal G φ u₀ (pair X Y).complexStructure
  let f := roundGraphSpatialZerothResidual G φ u₀ (pair X Y).complexStructure
  let c := S.spatialSectionChart bg U hU g f hG hF (pair X Y) input output
  refine ⟨T, c, hCert, rfl, hRealized, S.zero_mem_core, hMap,
    S.spatialSection_zero bg U hU g f hG hF, hFD.differentiableAt, ?_, ?_, hRoundFred⟩
  · rw [hFD.fderiv]
    exact hFred
  · rw [hFD.fderiv]
    exact hIndex

end JainFirst.Floer.V4
