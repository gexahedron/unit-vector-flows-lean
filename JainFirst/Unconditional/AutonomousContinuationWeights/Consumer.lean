module

public import JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Retained
public import JainFirst.Unconditional.CylindricalEndBlocks.Characters

/-! Independent expanded consumers of the original autonomous-continuation
weight action. The statements name the original retained member, both exact
buffered test profiles, complete chord paths, and the actual end-block weight.
They impose no isolation, index, regularity, or finiteness premise. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.AutonomousContinuationWeights.Consumer

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Unconditional.CylindricalAutonomousContinuationWeights
open JainFirst.Unconditional.CylindricalEndBlocks

set_option autoImplicit false
set_option Elab.async false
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

/-- Every original outgoing strip has its literal autonomous continuation map,
complete ordered chord paths, and the coefficient used by the original native
end-block matrix. The theorem covers every stage, including each proper stage. -/
theorem original_retained_outgoing_weight
    {x y : HamiltonianChord (retainedData hQ W p s b)
      (cobordismFixedBoundaryLower
        (NativeCylindricalAdmissible.bufferedWindow W).outgoingProfile
        (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
      (cobordismFixedBoundaryUpper hR (remainingStage edge s))}
    (u : Strip (retainedData hQ W p s b) x y) :
    let v := autonomousCoefficientView G edge hRef upper hUpper hR s a
      (NativeCylindricalAdmissible.bufferedWindow W).outgoingProfile u
    v.map = u.toContinuation.map ∧
      (∀ t, v.map (chordStart, t) = y.val t ∧
        v.map (chordFinish, t) = x.val t) ∧
      installedContinuationWeight G φ edge hRef upper hUpper hR s a f v =
        retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
          (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s
          (NativeCylindricalAdmissible.bufferedWindow W).outgoingProfile f u.polygonClass := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t
    exact ⟨u.atOutput t, u.atInput t⟩
  · exact retained_outgoing_autonomous_continuation_weight hQ W p s b f u

/-- The incoming test curve uses exactly the same retained member and units;
its autonomous continuation reading agrees with the original native matrix
coefficient on every strip and both complete endpoint paths. -/
theorem original_retained_incoming_weight
    {x y : HamiltonianChord (retainedData hQ W p s b)
      (cobordismFixedBoundaryLower
        (NativeCylindricalAdmissible.bufferedWindow W).incomingProfile
        (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
      (cobordismFixedBoundaryUpper hR (remainingStage edge s))}
    (u : Strip (retainedData hQ W p s b) x y) :
    let v := autonomousCoefficientView G edge hRef upper hUpper hR s a
      (NativeCylindricalAdmissible.bufferedWindow W).incomingProfile u
    v.map = u.toContinuation.map ∧
      (∀ t, v.map (chordStart, t) = y.val t ∧
        v.map (chordFinish, t) = x.val t) ∧
      installedContinuationWeight G φ edge hRef upper hUpper hR s a f v =
        retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
          (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s
          (NativeCylindricalAdmissible.bufferedWindow W).incomingProfile f u.polygonClass := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t
    exact ⟨u.atOutput t, u.atInput t⟩
  · exact retained_incoming_autonomous_continuation_weight hQ W p s b f u

end JainFirst.Unconditional.AutonomousContinuationWeights.Consumer

/-- info: 'JainFirst.Unconditional.AutonomousContinuationWeights.Consumer.original_retained_outgoing_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.AutonomousContinuationWeights.Consumer.original_retained_outgoing_weight

/-- info: 'JainFirst.Unconditional.AutonomousContinuationWeights.Consumer.original_retained_incoming_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.AutonomousContinuationWeights.Consumer.original_retained_incoming_weight
