module

public import JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.View
public import JainFirst.Floer.StripQuotientClass
import all JainFirst.Floer.SignedSquareClassCore

/-! The original autonomous strip and its continuation coefficient view have
the same integral class under the installed moving-to-common label map.
The equality is on the same square and both complete physical chord paths. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalAutonomousContinuationWeights

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Pairwise.NativeCylindricalBroken.Characters
open JainFirst.Pairwise.CylindricalGraphBraneAttachment
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

/-- Changing only the presentation of the two labels and of the same square
commutes with the signed integral class, including both side signs. -/
private theorem cast_signedSquareClass_eq_of_map_eq
    {M O : Type} [TopologicalSpace M] {L L' : O → Set M} (hL : L = L')
    (a b : O) {F F' : C(ChordInterval × ChordInterval,M)} (hF : F = F')
    (h₀ : ∀ z, F (z,0) ∈ L a) (h₁ : ∀ z, F (z,1) ∈ L b)
    (h₀' : ∀ z, F' (z,0) ∈ L' a) (h₁' : ∀ z, F' (z,1) ∈ L' b) :
    cast (congrArg (fun U : O → Set M ↦ ↥(PolygonClass (TopCat.of M) U)) hL)
      (signedSquareClass L a b F h₀ h₁) = signedSquareClass L' a b F' h₀' h₁' := by
  cases hL
  cases hF
  rfl

section OriginalEndpoint

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  (s : Finset E) (a : Dart E → Vec3) (prof : ℝ → ℝ)

local notation "Target" => CylindricalTarget edge
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)
local notation "Img" => movingCoefficientHeightImage hRef upper hUpper a
local notation "Common" => commonLabels G edge Img hR s
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "Uphys" => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "Ucoeff" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Lphys" => cobordismFixedBoundaryLower prof
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "EndLabels" => movingLabels G edge Img hR s prof

/-- The continuation class in the installed common labels is the image of
the original autonomous strip class under the already used matrix-weight
inclusion, not a class constructed from another representative. -/
theorem autonomousCoefficientClass_eq_movingClassMap
    {B : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
    {x y : HamiltonianChord B
      (cobordismFixedBoundaryLower prof (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
      (cobordismFixedBoundaryUpper hR (remainingStage edge s))}
    (u : Strip B x y) :
    installedMovingCoefficientClass G edge hRef upper hUpper hR s a
      (autonomousCoefficientView G edge hRef upper hUpper hR s a prof u) =
    movingClassMap G edge Img hR s prof u.polygonClass := by
  let v := autonomousCoefficientView G edge hRef upper hUpper hR s a prof u
  let U := stripLabels Low Ucoeff
  let hC : Common = U := commonLabels_eq_nativeSupports G edge hRef upper hUpper a hR s
  let hf := movingLabels_mapsTo G edge Img hR s prof
  let hTy := congrArg (fun L : Bool → Set Target ↦ ↥(PolygonClass (TopCat.of Target) L)) hC
  have hLeft : cast hTy (installedMovingCoefficientClass G edge hRef upper hUpper hR s a v) =
      signedSquareClass U false true v.map v.atLower v.atUpper :=
    installedMovingCoefficientClass_readback G edge hRef upper hUpper hR s a v
  have hOriginal : u.polygonClass = signedSquareClass EndLabels false true u.map u.atLower u.atUpper :=
    u.polygonClass_eq_signedSquareClass
  have hRaw :
      movingClassMap G edge Img hR s prof u.polygonClass =
        signedSquareClass Common false true u.map
          (fun z ↦ hf false (u.atLower z)) (fun z ↦ hf true (u.atUpper z)) :=
    (congrArg (fun c : PolygonClass (TopCat.of Target) EndLabels ↦
      movingClassMap G edge Img hR s prof c) hOriginal).trans
      (signedSquareClass_map EndLabels Common false true u.map u.atLower u.atUpper
        (𝟙 (TopCat.of Target)) id hf)
  have hm : u.map = v.map :=
    (autonomousCoefficientView_map G edge hRef upper hUpper hR s a prof u).symm
  apply (cast_inj hTy).1
  change cast hTy (installedMovingCoefficientClass G edge hRef upper hUpper hR s a v) =
    cast hTy (movingClassMap G edge Img hR s prof u.polygonClass)
  rw [hLeft, hRaw]
  exact (cast_signedSquareClass_eq_of_map_eq hC false true hm
    (fun z ↦ hf false (u.atLower z)) (fun z ↦ hf true (u.atUpper z)) v.atLower v.atUpper).symm

end OriginalEndpoint

end JainFirst.Unconditional.CylindricalAutonomousContinuationWeights

/-- info: 'JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.autonomousCoefficientClass_eq_movingClassMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.autonomousCoefficientClass_eq_movingClassMap
