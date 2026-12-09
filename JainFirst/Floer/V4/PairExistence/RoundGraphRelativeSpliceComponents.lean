module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeCenteredRegularity
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeDirectionalRegularity
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialFeatureL2
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSectionChart

/-! The two directional models can be chosen on the exact centered
physical component tubes, with the original pair and original weight. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Lab" => Option V2.Label
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "σ" => sphereProductForm D
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- One interval can be imposed before selecting the relative family,
and applies to both signs of the unchanged positive native weight. -/
theorem exists_roundGraphRelative_regularSpliceComponent :
    ∃ ε > (0 : ℝ), ∀ (collars : Lab → Lab → Set Mₛ)
      (family : ∀ X Y, RoundGraphRelativeHilbertPair G φ X Y (collars X Y))
      (a : HilbertParameters) (_ : RoundGraphChordGraphNeighborhoods G (fun X Y ↦ (family X Y).data a))
      (X Y : Lab)
      (input output : HamiltonianChord ((family X Y).data a) (L X) (L Y))
      (u : Strip ((family X Y).data a) input output) (δ : ℝ), 0 < δ → δ < ε →
      RoundGraphRelativeStripRegular G φ (family X Y) a u δ →
      let A := (family X Y).data a
      let v := HeightGraphStripMap.ofStrip G X Y u
      let w := heightGraphStripStraightenedMap G X Y φ v
      ∃ T : StripProductTransport w,
        (∀ d, SphereStripCertifiedTails (stripSphereCoordinate w d) (T.coords d).matrix) ∧
        MemLp (fun z ↦ fderivWithin ℝ (roundGraphSpatialFeatureMap G φ v T) closedStrip z (1,0)) 2 ν ∧
        ∃ b : Point →ᵇ Jets,
          (∀ z ∈ closedStrip, b z = roundGraphSpatialJetAt G φ v T z) ∧
          let planes := roundGraphSpatialPlanes G φ v T
          let g := roundGraphSpatialPrincipal G φ v A.complexStructure
          let f := roundGraphSpatialZerothResidual G φ v A.complexStructure
          ∃ (S : SpatialStripTube Iₛ (M := Mₛ) δ planes) (U : Set Jets) (hU : IsOpen U)
            (hG : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 S.radius))
            (hF : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 S.radius)),
            b ∈ boundedCompositionDomain U ∧
            S.compactTube = roundGraphSpatialCompactTube G φ v T ∧
            S.map 0 = u.map ∧
            ∀ d : ℝ, |d| ≤ δ →
              let C := stripDirectionalSymbol (S.spatialCentreJetCoefficient b U hU g f hG hF) d
              ∃ Q : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 planes 4,
                (stripJetOperator 0 planes 4 C).comp Q = ContinuousLinearMap.id ℝ _ := by
  obtain ⟨ε,hε,hD⟩ := exists_roundGraphRelativePair_uniform_directional_rightInverse G φ
  refine ⟨ε,hε,fun collars family a hRound X Y input output u δ hδ hδε r ↦ ?_⟩
  let P (X Y : Lab) := (family X Y).data a
  have hH (X Y : Lab) : (P X Y).hamiltonian =
      (roundGraphHeightPairData G φ X Y).hamiltonian := (family X Y).sameHamiltonian a
  obtain ⟨T,hCert,b,hJet,S,U,hU,hG,hF,hBg,hTube,hMap,_,hReal,_⟩ :=
    exists_roundGraphRelativePair_spatialSectionCharts G φ P hH hRound X Y input output u δ hδ
  let v := HeightGraphStripMap.ofStrip G X Y u
  let planes := roundGraphSpatialPlanes G φ v T
  have hTrace : ∀ (side : Bool) (s : ℝ)
      (x : TangentSpace Iₛ (stripMap (S.map 0) (s,if side then 1 else 0))),
      S.frame 0 (s,if side then 1 else 0) x ∈ planes side s ↔
        (B (if side then Y else X)).TangentAt (stripMap (S.map 0) (s,if side then 1 else 0)) x := by
    rcases hReal with ⟨_,_,_,_,_,_,_,_,_,_,hLower,hUpper,_,_,_⟩
    intro side s x
    cases side
    · exact hLower 0 S.zero_mem_core s x
    · exact hUpper 0 S.zero_mem_core s x
  have hOnto := r.centered_derivative_onto G φ T S hδ.le hTube hMap hTrace b hJet U hU hG hF hBg
  have h₂ := memLp_roundGraphRelativeSpatialFeature_longitudinal_two G φ P hH hRound X Y input output u T hCert
  refine ⟨T,hCert,h₂,b,hJet,S,U,hU,hG,hF,hBg,hTube,hMap,fun d hd ↦ ?_⟩
  exact (hD P hH hRound X Y input output u δ d hd (hd.trans_lt hδε)
    T hCert b hJet S U hU hG hF hBg hTube hMap hOnto).2

end JainFirst.Floer.V4
