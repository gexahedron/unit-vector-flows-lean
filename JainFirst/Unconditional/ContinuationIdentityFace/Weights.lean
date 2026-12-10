module

public import JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Evaluation
public import JainFirst.Floer.HamiltonianStationaryClassCore
public import JainFirst.Native.StationaryStripNeighborhood

/-!
# The original coefficient of the stationary identity solution

The autonomous continuation reading retains the literal strip map, its full
endpoint paths and the installed common cylindrical coefficient labels. A
stationary strip has zero in the full integral labelled class group, so its
image under the already installed label map is zero and its original
inverse-circulation character is one. No area calculation, alternate
normalization or replacement character is used.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationIdentityFace

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Pairwise.NativeCylindricalBroken.Characters
open JainFirst.Pairwise.CylindricalGraphBraneAttachment
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels
open JainFirst.Unconditional.CylindricalAutonomousContinuationWeights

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

variable {V E K : Type} [Fintype E] [DecidableEq E] [Field K]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  (s : Finset E) (a : Dart E → Vec3) (prof : ℝ → ℝ)

local notation "Img" => movingCoefficientHeightImage hRef upper hUpper a
local notation "P₀" => originalHeightData hRef upper hUpper a (∅,false)
local notation "ImgHt" => chordTimeOneHomotopic P₀ (sphereProductForm_isSymplectic (Dart E))
local notation "hSmall" => Fact.out (p := R < 1 / 8)

variable {B : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {x y : HamiltonianChord B
    (cobordismFixedBoundaryLower prof
      (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
    (cobordismFixedBoundaryUpper hR (remainingStage edge s))}

/-- The stationary physical strip represents zero in the exact common
coefficient labels used by the continuation maps. -/
theorem stationary_autonomousCoefficientClass_eq_zero
    (u : Strip B x y) (hu : ¬ u.Nonstationary) :
    installedMovingCoefficientClass G edge hRef upper hUpper hR s a
      (autonomousCoefficientView G edge hRef upper hUpper hR s a prof u) = 0 := by
  rw [autonomousCoefficientClass_eq_movingClassMap G edge hRef upper hUpper hR s a prof u,
    stationaryStrip_polygonClass_zero u (stationaryStrip_of_not_nonstationary B u hu), map_zero]

/-- The original cylindrical complex assigns coefficient one to its
stationary strip, with the original inverse-circulation convention. -/
theorem stationary_movingWeight_eq_one (f : E → Kˣ)
    (u : Strip B x y) (hu : ¬ u.Nonstationary) :
    movingWeight G φ edge Img ImgHt hR hSmall s prof f u.polygonClass = 1 := by
  rw [stationaryStrip_polygonClass_zero u (stationaryStrip_of_not_nonstationary B u hu)]
  simp only [movingWeight, map_zero, ofAdd_zero, map_one]

/-- The native continuation coefficient of the stationary identity
solution is one for the same installed character and full endpoint paths. -/
theorem stationary_installedContinuationWeight_eq_one (f : E → Kˣ)
    (u : Strip B x y) (hu : ¬ u.Nonstationary) :
    installedContinuationWeight G φ edge hRef upper hUpper hR s a f
      (autonomousCoefficientView G edge hRef upper hUpper hR s a prof u) = 1 := by
  rw [autonomousContinuationWeight_eq_movingWeight G φ edge hRef upper hUpper hR s a prof f u]
  exact stationary_movingWeight_eq_one G φ edge hRef upper hUpper hR s a prof f u hu

end JainFirst.Unconditional.ContinuationIdentityFace

/-- info: 'JainFirst.Unconditional.ContinuationIdentityFace.stationary_autonomousCoefficientClass_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationIdentityFace.stationary_autonomousCoefficientClass_eq_zero

/-- info: 'JainFirst.Unconditional.ContinuationIdentityFace.stationary_movingWeight_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationIdentityFace.stationary_movingWeight_eq_one

/-- info: 'JainFirst.Unconditional.ContinuationIdentityFace.stationary_installedContinuationWeight_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationIdentityFace.stationary_installedContinuationWeight_eq_one
