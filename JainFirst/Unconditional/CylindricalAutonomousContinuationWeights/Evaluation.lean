module

public import JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Class

/-! The autonomous continuation view and the named cylindrical complex use
the same installed relative evaluation, its original inverse-circulation
sign, and the same units at every edge. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalAutonomousContinuationWeights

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

/-- Specialize the installed cylindrical character on a class already
written in the fixed common coefficient labels. -/
def installedClassWeight (f : E → Kˣ)
    (c : PolygonClass (TopCat.of (CylindricalTarget edge))
      (commonLabels G edge (movingCoefficientHeightImage hRef upper hUpper a) hR s)) : Kˣ :=
  circulationCharacter f
    (Multiplicative.ofAdd (-(cylindricalPolygonDegrees G φ edge Img ImgHt hR hSmall s c)))

/-- The native weight of an actual continuation map viewed in the very same
fixed coefficient labels; no new character or independently normalized ends. -/
def installedContinuationWeight (f : E → Kˣ)
    {A : Floer.ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
    {i o : C(ChordInterval, CylindricalTarget edge)}
    (_u : ContinuationStrip A
      (fun _ ↦ movingCoefficientLower G edge hRef upper hUpper a)
      (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)) i o) : Kˣ :=
  installedClassWeight G φ edge hRef upper hUpper hR s a f
    (installedMovingCoefficientClass G edge hRef upper hUpper hR s a _u)

variable (prof : ℝ → ℝ)

local notation "Lphys" => cobordismFixedBoundaryLower prof
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "Uphys" => cobordismFixedBoundaryUpper hR (remainingStage edge s)

/-- The exact weight of the autonomous strip in its continuation reading is
the already named end-complex weight on that same native strip. Weight sign,
support inclusion, full paths, and coefficient units are all unchanged. -/
theorem autonomousContinuationWeight_eq_movingWeight (f : E → Kˣ)
    {B : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
    {x y : HamiltonianChord B
      (cobordismFixedBoundaryLower prof (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
      (cobordismFixedBoundaryUpper hR (remainingStage edge s))}
    (u : Strip B x y) :
    installedContinuationWeight G φ edge hRef upper hUpper hR s a f
      (autonomousCoefficientView G edge hRef upper hUpper hR s a prof u) =
    movingWeight G φ edge Img ImgHt hR hSmall s prof f u.polygonClass := by
  let W := installedClassWeight G φ edge hRef upper hUpper hR s a f
  calc
    _ = W (movingClassMap G edge Img hR s prof u.polygonClass) :=
      congrArg W (autonomousCoefficientClass_eq_movingClassMap G edge hRef upper hUpper hR s a prof u)
    _ = _ := rfl

end JainFirst.Unconditional.CylindricalAutonomousContinuationWeights

/-- info: 'JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.autonomousContinuationWeight_eq_movingWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.autonomousContinuationWeight_eq_movingWeight
