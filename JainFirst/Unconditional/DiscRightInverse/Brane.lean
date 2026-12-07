module

public import JainFirst.NativeInterface.V2.Application
public import JainFirst.Pairwise.StageBraneGeometry
public import JainFirst.Native.NativeDiscFacePreglueMap
public import JainFirst.Pairwise.MixedStageEndWeights
import all JainFirst.Pairwise.StageBraneGeometry

/-!
# The brane of the side of a disc face (lane `disc_right_inverse`, shared by D and S)

A disc face of a member `P` at a stage `s` is a chord `z` of `P.data s`, a side `upper` and an
element of the Maslov-two evaluation fibre at the endpoint of `z` on that side
(`OrdinaryFaceCarrier`, `JainFirst/Unconditional/DiscResidual/Faces.lean`). The published
intrinsic endpoint sections read the disc evaluation in the brane

* lower side (`upper = false`, time `0`): `graphBranes G φ Floer.V2.Label.vertex`
  (`exists_graphVertexNativeFibreEndpointSection_intrinsic`);
* upper side (`upper = true`, time `1`): `nativeStageBrane s`
  (`exists_graphStageNativeFibreEndpointSection_intrinsic`).

`faceBrane G φ s upper` is literally that brane; both the disc evaluation and the node evaluation
of the stationary strip take values in its model space `(faceBrane G φ s upper).modelSpace`.
Its support is the boundary label of the side and its embedding is injective, so the base point
over the endpoint of a chord is unique (`faceBrane_embedding_injective`).
-/

@[expose] public noncomputable section

open Function Manifold Set

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.NativeDiscFacePreglue

set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The brane presentation of the side `upper` of a disc face at the stage `s`. -/
def faceBrane (s : Finset E) :
    Bool → BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)
  | false => graphBranes G φ Floer.V2.Label.vertex
  | true => nativeStageBrane s

theorem faceBrane_false (s : Finset E) :
    faceBrane G φ s false = graphBranes G φ Floer.V2.Label.vertex := rfl

theorem faceBrane_true (s : Finset E) : faceBrane G φ s true = nativeStageBrane s := rfl

/-- The support of the face brane is the boundary label of the side. -/
theorem faceBrane_support (s : Finset E) (upper : Bool) :
    (faceBrane G φ s upper).support = sideBrane G.vertexConstraint (edgeStage s) upper := by
  cases upper
  · exact graphBranes_support G φ Floer.V2.Label.vertex
  · exact nativeStageBrane_support s

/-- The embedding of the face brane is injective. -/
theorem faceBrane_embedding_injective (s : Finset E) (upper : Bool) :
    Injective (faceBrane G φ s upper).embedding := by
  cases upper
  · exact (graphBranes_embedded G φ Floer.V2.Label.vertex).2.1.injective
  · exact injective_nativeStageParam s

/-- Two base points over the same physical point coincide. -/
theorem faceBrane_basePoint_unique (s : Finset E) (upper : Bool)
    {y y' : (faceBrane G φ s upper).carrier}
    (h : (faceBrane G φ s upper).embedding y = (faceBrane G φ s upper).embedding y') : y = y' :=
  faceBrane_embedding_injective G φ s upper h

end JainFirst.Unconditional.DiscRightInverse
