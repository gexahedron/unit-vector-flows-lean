module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialBoundaryParity
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialIndex
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Strips

/-! Full-state native strip index parity for the selected geometric grading. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1800
set_option maxHeartbeats 8200000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "L" X:max => V2.decoratedLabels G X
local notation "B" X:max => graphBranes G φ (V2.decoration X)
local notation "pair₀" => roundGraphHeightPairData G φ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The literal `PairIndexParityAcceptance` for the chosen actual relative
height chords follows at every strip from the genuine full-state derivative.
One small weight interval works before the relative pair is selected. -/
theorem exists_roundGraphRelativePair_uniform_spatialIndexParityAcceptance :
    ∃ ε > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) σ)
      (hH : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair)
      (δ : ℝ), 0 < δ → δ < ε → ∀ X Y : Option V2.Label,
      PairIndexParityAcceptance (pair X Y) (L₀ := L X) (L₁ := L Y) (B X) (B Y) 4 δ
        (roundGraphRelativeChordGeometricDegree G φ X Y (pair X Y) (hH X Y)) := by
  obtain ⟨ε₀, hε₀, hCharts⟩ := exists_roundGraphRelativePair_uniform_index_spatialSectionCharts_with_round_fredholm G φ
  obtain ⟨ε₁, hε₁, hParity⟩ := exists_roundGraphRelativePair_uniform_spatialBoundaryParity G φ
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun pair hH hRound δ hδ hδε X Y input output u ↦ ?_⟩
  obtain ⟨T, hCert, bg, hBg, S, U, hU, hG, hF, hDomain, hTube, hMap, hEnd,
      hRealized, hFD, hFred, hIndex, hRoundFred⟩ :=
    hCharts pair hH hRound X Y input output u δ hδ (hδε.trans_le (min_le_left _ _))
  let A := pair X Y
  let u₀ := HeightGraphStripMap.ofStrip G X Y u
  let g := roundGraphSpatialPrincipal G φ u₀ A.complexStructure
  let f := roundGraphSpatialZerothResidual G φ u₀ A.complexStructure
  let c := S.spatialSectionChart bg U hU g f hG hF A input output
  refine ⟨c, hRealized, 0, S.zero_mem_core, hMap, S.spatialSection_zero bg U hU g f hG hF, ?_⟩
  have h := hParity pair hH hRound X Y input output u T hCert δ hδ.le
    (hδε.trans_le (min_le_right _ _)) hRoundFred
  have hf : fderiv ℝ c.sectionMap 0 = S.spatialLinearization bg U hU g f hG hF := hFD.fderiv
  rw [hf, hIndex]
  exact h

end JainFirst.Floer.V4

