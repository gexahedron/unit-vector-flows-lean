module

public import JainFirst.Pairwise.NativeCylindricalFactorLower
public import JainFirst.Pairwise.NativeCylindricalFactorLowerPeriods
public import JainFirst.Pairwise.NativeCylindricalFactorRemaining
public import JainFirst.Pairwise.NativeCylindricalFactorRemainingPeriods
public import JainFirst.Unconditional.CrossBlock.Energy.LowerFactor
public import JainFirst.Unconditional.CrossBlock.Energy.UpperFactor
public import JainFirst.Unconditional.CrossBlock.Mass.BubbleCostUpper
import all JainFirst.Unconditional.CrossBlock.Energy.LowerFactor
import all JainFirst.Unconditional.CrossBlock.Energy.UpperFactor
import all JainFirst.Unconditional.CrossBlock.Mass.BubbleCostUpper
import all JainFirst.Pairwise.CylindricalGraphBraneAttachmentLower
import all JainFirst.Pairwise.CylindricalGraphBraneAttachmentRemaining
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# The four existing cylindrical factor contracts on their original branes

The geometric calibrations fit the literal existing energy and bubble-mass
interfaces. This file checks the actual named contracts, without a new
factor, class, coordinate convention, area normalization, Maslov agreement,
or numerical period premise. Analytic family selection and regularity are
not asserted by these geometric contracts.
-/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalFactor

open Floer Floer.V4 NativeCylindricalReindex CylindricalGraphBraneAttachment
open JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

/-- The existing lower Maslov--area premise is proved for its exact original
moved lower embedding, original Hamiltonian flow and selected edge. -/
theorem movedLower_existingFactorMaslovArea (P : StripData (sphereProductForm (Dart E))) :
    LowerFactorMaslovArea (RemainingDart edge) (movedLowerEmbedding G φ edge P)
      (by
        simpa only [movedLowerEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using
          (movedLowerParam_isLagrangian G φ edge P).isLagrangianMap) :=
  movedLower_factorMaslovArea G φ edge P

include G φ in
/-- The existing remaining Maslov--area premise is proved using the full
stage of the same original graph, without a graph on the remaining edges. -/
theorem remaining_existingFactorMaslovArea (s : Finset E) :
    RestFactorMaslovArea (RemainingDart edge) (remainingEmbedding edge s)
      (remainingEmbedding_lagrangian edge s).isLagrangianMap :=
  remaining_factorMaslovArea G φ edge s

/-- The existing lower period premise includes the original physical source
integral on every smooth disc of the same moved lower support. -/
theorem movedLower_existingFactorEvenPeriods (P : StripData (sphereProductForm (Dart E))) :
    FactorEvenPeriods (compactModel edge) (compactForm edge)
      (range (movedLowerEmbedding G φ edge P)) :=
  movedLower_factorEvenPeriods G φ edge P

/-- The existing remaining period premise is proved for every original
smooth disc and full relative class of the untouched factor. -/
theorem remaining_existingFactorEvenPeriods (s : Finset E) :
    FactorEvenPeriods (sphereProductModel (RemainingDart edge))
      (sphereProductForm (RemainingDart edge)) (range (remainingEmbedding edge s)) :=
  remaining_factorEvenPeriods edge s

end JainFirst.Pairwise.NativeCylindricalFactor
