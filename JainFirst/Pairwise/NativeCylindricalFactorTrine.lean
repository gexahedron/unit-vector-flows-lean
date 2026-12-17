module

public import JainFirst.Pairwise.NativeCylindricalFactorAbsolute
public import JainFirst.Pairwise.NativeCylindricalFactorLowerTopology
public import JainFirst.Pairwise.GraphVertexNativeMaslov
public import JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea
import all JainFirst.Pairwise.NativeGraphVertexActualArea
import all JainFirst.Pairwise.NativeVertexAreaSupport
import all JainFirst.Pairwise.MixedStageDiscClassDifference
import all JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea
import all JainFirst.Unconditional.CrossBlock.Energy.FactorWinding
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame

/-!
# Monotonicity of actual embedded trine products

Every Lagrangian embedding of the original trine-product carrier in the
original graph sphere product has monotonicity constant `π`. The proof uses
the actual exponent-two first homology of the carrier, the original ambient
integration pairing and the native squared tangent determinant core. It
applies in particular after the prescribed Hamiltonian flow, without
identifying a transported numerical Maslov function by fiat.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalFactor

open Floer Floer.V4 GraphCoefficients GraphCoefficients.NativeVertexArea
open GraphCoefficients.NativeVertexSupport JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Ambient" => (D → UnitSphere)
local notation "I" => sphereProductModel D
local notation "IV" => nativeVertexModel V
local notation "Core" => squaredDeterminantCore (sphereProductComplexTangentCore D)

include G φ in
/-- The area--winding identity for every actual continuous squared-determinant
section nonzero on an embedded trine product. Its boundary ray need not be
supplied: doubled ambient lifts already determine its relative integer. -/
theorem trineProduct_area_eq_winding
    (β : SmoothEmbedding IV I ∞ (V → TrineLevel) Ambient)
    (hvan : mpullback IV I β (sphereProductForm D).val = 0)
    (sec : ∀ p : Ambient, (Core).Fiber p)
    (hsec : Continuous fun p ↦ (⟨p, sec p⟩ : (Core).TotalSpace))
    (hnz : ∀ p : range β, sec p.val ≠ 0)
    (b : DiscClass (M := Ambient) (range β)) :
    factorArea (sphereProductForm D)
      ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic D).isClosed) β hvan b =
        Real.pi * (complexLineSectionWinding (determinantSquareSectionPairMap
          (P := TopPair.ofSubset (X := TopCat.of Ambient) (range β)) (C := Core) sec hsec hnz) b : ℝ) := by
  let := factorCharts β
  let := factor_isManifold β
  let := factor_sigmaCompact β
  let := nativeVertexSupportCharts G φ
  let := nativeVertexSupport_isManifold G φ
  let := nativeVertexSupport_sigmaCompactSpace G φ
  apply area_eq_pi_winding_of_double_lifts (X := TopCat.of Ambient) Core (range β)
    (factorArea (sphereProductForm D)
      ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic D).isClosed) β hvan)
    sec hsec hnz (embeddedTrineProduct_relative_double_lifts β.isSmoothEmbedding.isEmbedding)
  intro a
  have ha := relativeArea_absolute_agreement
    (factor_contMDiff_val β) Topology.IsEmbedding.subtypeVal
    (vertex_support_inclusion_smooth G φ) Topology.IsEmbedding.subtypeVal
    (sphereProductForm D)
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic D).isClosed)
    (factor_pullback_zero β (sphereProductForm D) hvan) (vertex_support_form_zero G φ) a
  have hw := complexLineSectionWinding_absolute_agreement (X := TopCat.of Ambient) Core (range β) G.vertexConstraint
    sec (mixedStageDeterminantSquareSection G φ none) hsec
    (continuous_mixedStageDeterminantSquareSection G φ none) hnz
    (mixedStageDeterminantSquareSection_ne_zero G φ none) a
  change factorArea (sphereProductForm D)
      ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic D).isClosed) β hvan
        ((TopPair.ofSubset (X := TopCat.of Ambient) (range β)).singularHomologyπ Zₘ 2 a) = _
  change factorArea (sphereProductForm D)
      ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic D).isClosed) β hvan
        ((TopPair.ofSubset (X := TopCat.of Ambient) (range β)).singularHomologyπ Zₘ 2 a) =
      nativeVertexSupportArea G φ ((vertexPair G).singularHomologyπ Zₘ 2 a) at ha
  rw [ha, hw, nativeVertexSupportArea_eq_two_pi_mul_sum_vertexDegrees]
  change (2 * Real.pi) * ((∑ e : E, vertexDegrees G φ
      ((vertexPair G).singularHomologyπ Zₘ 2 a) e : ℤ) : ℝ) =
    Real.pi * (mixedStageDiscMaslov G φ none ((vertexPair G).singularHomologyπ Zₘ 2 a) : ℝ)
  rw [mixedStageDiscMaslov_none_eq_two_sum_vertexDegrees]
  push_cast
  ring

include G φ in
/-- Full relative area--Maslov calibration for every actual embedded
trine-product carrier in the original round graph ambient. Neither a
numerical grading nor a Maslov-transport assertion is assumed. -/
theorem trineProduct_factorMaslovArea
    (β : SmoothEmbedding IV I ∞ (V → TrineLevel) Ambient)
    (hvan : mpullback IV I β (sphereProductForm D).val = 0) :
    FactorMaslovArea (F := D → ℂ) (sphereProductForm D)
      ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic D).isClosed)
      ⟨potentialSphereCoordinates D, (potentialSphereCoordinates D).continuous⟩ β hvan := by
  intro _R₀ _h₀ _hReal sec hsec hnz _hray b
  exact trineProduct_area_eq_winding G φ β hvan sec hsec hnz b

end JainFirst.Pairwise.NativeCylindricalFactor
