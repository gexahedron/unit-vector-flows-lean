module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube

/-! The primary compact-square feature's literal pointwise projections.
No continuation section, face selection, or scaled coefficient is
needed to expose the original time, position, and matrix components. -/

@[expose] public noncomputable section

open Function Matrix Set TauCeti WithLp
open scoped Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 500000

variable {V E : Type} [Fintype E] {G : Graph V E} {s : Finset E}

/-- The three components of the original compact-domain feature, before
specializing the physical strip coordinates or selecting its face. -/
theorem native_primary_square_feature_physical_components
    (u : MixedStageCompatibleCoreMap G s) (readAxes : Dart E → Vec3)
    (T : StripProductTransport (u.straightened readAxes)) (q : ChordInterval × ChordInterval) :
    mixedStageCompatibleCoreSpatialFeatures G readAxes u T q =
      ((q.2 : ℝ), (fun d ↦ ofLp (u.straightened readAxes q d : Vec3)), T.matrixMap q) := by
  unfold mixedStageCompatibleCoreSpatialFeatures
  rfl

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.native_primary_square_feature_physical_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.native_primary_square_feature_physical_components
