module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialIndexParity
public import JainFirst.Floer.V4.PairExistence.RoundGraphRegularCoherentData
import all JainFirst.Native.SliceBlockGeometry

/-! The analytically regular strips and coherent polygons use one selected pair family and its geometric grading. -/

public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1800
set_option maxHeartbeats 6800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "F" => sphereProductForm D
local notation "J₀" => potentialProductStructure D
local notation "Label" => Option V2.Label
local notation "L" X:max => V2.decoratedLabels G X
local notation "B" X:max => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "pair₀" => roundGraphHeightPairData G φ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The one actual selected height family has native pair regularity and the
correct actual strip index on the very same weight and geometric grading
used for the coherent harmonic polygon perturbations. -/
theorem exists_roundGraphRelative_geometricGradedCoherentData {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      ∃ (pair : Label → Label → StripData (I := Iₛ) F)
        (hH : ∀ X Y, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
        (gap : ∀ X Y, HamiltonianChord (pair X Y) (L X) (L Y) → ℝ),
        RoundGraphChordGraphNeighborhoods G pair ∧
        (∀ X Y, PairRegularityAcceptance (pair X Y) (L₀ := L X) (L₁ := L Y)
          (sphereProductForm_isSymplectic D).isNondegenerate
          (B X) (B Y) 4 δ (chordFlow (pair X Y) 0) (gap X Y)) ∧
        let degree := fun X Y ↦ roundGraphRelativeChordGeometricDegree G φ X Y (pair X Y) (hH X Y)
        (∀ X Y, PairIndexParityAcceptance (pair X Y) (L₀ := L X) (L₁ := L Y)
          (B X) (B Y) 4 δ (degree X Y)) ∧
        NativeInterface.V2.Coherent
          (blockFloerGeometry pair J₀ (Native.Slice.Block.productStructure_compatible D) degree)
          (affineNormalizedCenteredAtlas Label)
          (affineNormalizedCenteredCornerTransition Label) (fun _ ↦ J₀) := by
  obtain ⟨εP, hεP, hParity⟩ := exists_roundGraphRelativePair_uniform_spatialIndexParityAcceptance G φ
  obtain ⟨δ, hδ, hSmall, collars, hInterior, family, hRoundAll, a, gap, hReg⟩ :=
    exists_roundGraphRelative_pairRegularityAcceptance G φ (lt_min hε hεP)
  let pair := fun X Y ↦ (family X Y).data a
  let hH (X Y : Label) : (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian := (family X Y).sameHamiltonian a
  let degree := fun X Y ↦ roundGraphRelativeChordGeometricDegree G φ X Y (pair X Y) (hH X Y)
  have hRound : RoundGraphChordGraphNeighborhoods G pair := hRoundAll a
  refine ⟨δ, hδ, hSmall.trans_le (min_le_left _ _), pair, hH, gap, hRound, hReg,
    hParity pair hH hRound δ hδ (hSmall.trans_le (min_le_right _ _)), ?_⟩
  exact blockFloerGeometry_realizedCoherent pair
    J₀ (Native.Slice.Block.productStructure_compatible D) degree
    (fun X Y x ↦ (family X Y).endTime_round G φ a (Or.inl rfl) x)
    (fun X Y x ↦ (family X Y).endTime_round G φ a (Or.inr rfl) x)

end JainFirst.Floer.V4

