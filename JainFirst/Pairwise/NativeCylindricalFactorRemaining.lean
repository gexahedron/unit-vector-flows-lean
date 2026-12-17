module

public import JainFirst.Pairwise.NativeCylindricalFactorRemainingArea
public import JainFirst.Pairwise.NativeCylindricalFactorRemainingWinding
import all JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
import all JainFirst.DeterminantSquareBundle
import all JainFirst.DeterminantSquareSection

/-!
# Maslov--area calibration of the actual untouched cylindrical factor

The original full graph stage at `insert edge s` supplies the calibration.
Freeze its selected antidiagonal sphere, retain every remaining original
coordinate and class, and use the actual tangent-determinant restriction.
This constructs the exact `RestFactorMaslovArea` required by the cylindrical
factor reduction, without a new graph, a Maslov agreement hypothesis or a
monotonicity premise.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalFactor

open Floer Floer.V4 NativeCylindricalReindex CylindricalGraphBraneAttachment
open JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

include G φ in
/-- Full relative Maslov--area calibration for the actual remaining stage
of the same original graph and selected edge. -/
theorem remaining_factorMaslovArea (s : Finset E) :
    FactorMaslovArea (F := RemainingDart edge → ℂ) (sphereProductForm (RemainingDart edge))
      ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (RemainingDart edge)).isClosed)
      ⟨potentialSphereCoordinates (RemainingDart edge), (potentialSphereCoordinates (RemainingDart edge)).continuous⟩
      (remainingEmbedding edge s) (remainingEmbedding_pullback_zero edge s) := by
  intro R₀ h₀ hReal sec hsec hnz hray b
  let p : UnitSphere := equatorBraneParam 1
  have ha := remainingStageSlice_area edge s p b
  have hm := remainingStageSlice_maslov edge G φ s p h₀ hReal sec hsec hnz hray b
  have hfull := NativeGraphStage.relativeArea_eq_pi_mul_maslov G φ (insert edge s)
    (TopPair.singularHomologyMap (remainingStageSlicePairMap edge s p)
      (ModuleCat.of ℤ ℤ) 2 b)
  rw [ha, hm] at hfull
  exact hfull

end JainFirst.Pairwise.NativeCylindricalFactor
