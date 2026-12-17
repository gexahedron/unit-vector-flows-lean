module

public import JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Evaluation
public import JainFirst.Unconditional.CylindricalAlignedMembers.Construction

/-! Literal incoming and outgoing cylindrical test profiles of the same
retained member. The two displayed right hand sides are the definitions of
the original end-block weights, with no change to the shared evaluation. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalAutonomousContinuationWeights

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients
open JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalBroken.Characters
open JainFirst.Pairwise.CylindricalGraphBraneAttachment
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E K : Type} [Fintype V] [Fintype E] [DecidableEq E] [Field K]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) (p : HilbertParameters) (s : Finset E)
  (b : HilbertParameters) (f : E → Kˣ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Out" => (WB).outgoingProfile
local notation "In" => (WB).incomingProfile
local notation "Moved" => compactSupport edge (originalMovedLower G hRef upper hUpper a)
local notation "High" => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "Img" => movingCoefficientHeightImage hRef upper hUpper a
local notation "P₀" => originalHeightData hRef upper hUpper a (∅,false)
local notation "ImgHt" => chordTimeOneHomotopic P₀ (sphereProductForm_isSymplectic (Dart E))
local notation "hSm" => Fact.out (p := R < 1 / 8)

/-- The literal outgoing test curve uses the same signed weight before and
after regarding its original solution as an autonomous continuation strip. -/
theorem retained_outgoing_autonomous_continuation_weight
    {x y : HamiltonianChord (retainedData hQ W p s b) (cobordismFixedBoundaryLower Out Moved) High} (u : Strip (retainedData hQ W p s b) x y) :
    installedContinuationWeight G φ edge hRef upper hUpper hR s a f
      (autonomousCoefficientView G edge hRef upper hUpper hR s a Out u) =
    movingWeight G φ edge Img ImgHt hR hSm s Out f u.polygonClass :=
  autonomousContinuationWeight_eq_movingWeight G φ edge hRef upper hUpper hR s a Out f u

/-- The literal incoming test curve uses the same signed weight before and
after regarding its original solution as an autonomous continuation strip. -/
theorem retained_incoming_autonomous_continuation_weight
    {x y : HamiltonianChord (retainedData hQ W p s b) (cobordismFixedBoundaryLower In Moved) High} (u : Strip (retainedData hQ W p s b) x y) :
    installedContinuationWeight G φ edge hRef upper hUpper hR s a f
      (autonomousCoefficientView G edge hRef upper hUpper hR s a In u) =
    movingWeight G φ edge Img ImgHt hR hSm s In f u.polygonClass :=
  autonomousContinuationWeight_eq_movingWeight G φ edge hRef upper hUpper hR s a In f u

end JainFirst.Unconditional.CylindricalAutonomousContinuationWeights

/-- info: 'JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.retained_outgoing_autonomous_continuation_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.retained_outgoing_autonomous_continuation_weight

/-- info: 'JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.retained_incoming_autonomous_continuation_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.retained_incoming_autonomous_continuation_weight
