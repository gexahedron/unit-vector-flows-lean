module

public import JainFirst.Unconditional.MovingTotalHomotopy.Sew
public import JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Evaluation
public import JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientRetracts

/-! Evaluation depends only on the physical square once the labels have been installed. -/

@[expose] public noncomputable section

open Filter Topology AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingTotalHomotopy

open JainFirst.Unconditional.CylindricalAutonomousContinuationWeights
  JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients
open JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalBroken.Characters
open JainFirst.Pairwise.CylindricalGraphBraneAttachment
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E K : Type} [Fintype E] [DecidableEq E] [Field K]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  (s : Finset E) (a : Dart E → Vec3)

local notation "Target" => CylindricalTarget edge
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)
local notation "Img" => movingCoefficientHeightImage hRef upper hUpper a
local notation "P₀" => originalHeightData hRef upper hUpper a (∅,false)
local notation "ImgHt" => chordTimeOneHomotopic P₀ (sphereProductForm_isSymplectic (Dart E))
local notation "hSmall" => Fact.out (p := R < 1 / 8)
local notation "Common" => commonLabels G edge Img hR s
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "Ucoeff" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "CI" => ChordInterval
local notation "Sq" => CI × CI
local notation "Weight" f:max => installedContinuationWeight G φ edge hRef upper hUpper hR s a f
local notation "piece" D:max i:max o:max => ContinuationStrip D
  (fun _ ↦ Low) (fun _ ↦ Ucoeff) i o


theorem weight_of_equal_map (f : E → Kˣ)
    {D D' : Floer.ContinuationData Form} {i o : C(CI,Target)}
    (z : piece D i o) (u : piece D' i o) (h : z.map = u.map) :
    (Weight f) z = (Weight f) u := by
  have he : z.polygonClass = u.polygonClass := by
    rw [continuation_polygonClass_eq_signedSquareClass z,continuation_polygonClass_eq_signedSquareClass u]
    cases z
    cases u
    cases h
    rfl
  unfold installedContinuationWeight installedMovingCoefficientClass
  rw [he]

end JainFirst.Unconditional.MovingTotalHomotopy
