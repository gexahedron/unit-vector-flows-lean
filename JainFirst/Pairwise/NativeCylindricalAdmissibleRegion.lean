module

public import JainFirst.Pairwise.NativeCylindricalAdmissibleFreeRegion
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
import all JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame

/-! The exact full native ambient inclusion is closed despite its
unbounded planar factor.  This supplies the remaining geometric input
to the supported Hilbert-family constructor. -/

@[expose] public noncomputable section

open Function Set TauCeti Topology
open scoped Topology ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalAdmissible

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (D : Type) [Fintype D]

/-- The actual ambient inclusion is a closed embedding.  The unbounded
planar factor is the identity and every remaining factor is compact. -/
theorem fullAmbientInclusion_isClosedEmbedding :
    IsClosedEmbedding (cobordismFixedBoundary_fullAmbientInclusion D) := by
  let i := cobordismFixedBoundary_sphereInclusion
  let pair := cobordismFixedBoundary_prodAmbient i i
  let rest := cobordismFixedBoundary_sphereProductInclusion D
  have hp : IsClosedEmbedding pair :=
    pair.contMDiff.continuous.isClosedEmbedding pair.isEmbedding.injective
  have hr : IsClosedEmbedding rest :=
    rest.contMDiff.continuous.isClosedEmbedding rest.isEmbedding.injective
  have hid : IsClosedEmbedding (id : ℂ → ℂ) := IsClosedEmbedding.id
  have h := (hid.prodMap hp).prodMap hr
  have he : ⇑(cobordismFixedBoundary_fullAmbientInclusion D) =
      Prod.map (Prod.map id pair) rest := by
    funext x
    simp only [cobordismFixedBoundary_fullAmbientInclusion,
      cobordismFixedBoundary_prodAmbient_apply, SmoothEmbedding.coe_id,
      Prod.map_apply', pair, rest, i]
  rw [he]
  exact h

end JainFirst.Pairwise.NativeCylindricalAdmissible
