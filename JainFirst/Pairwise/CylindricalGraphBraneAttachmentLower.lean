module

public import JainFirst.Pairwise.NativeCylindricalGraphSelectedHeight
public import JainFirst.Pairwise.NativeVertexAreaSupport
public import JainFirst.Pairwise.MixedStageFinalFrameEndCharts
public import JainFirst.Pairwise.MixedStageCobordismRelativeProductLagrangians
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# The original moved vertex brane on every cylindrical test graph

The compact lower factor is the same original vertex parametrization, moved
by the actual Hamiltonian time-one flow and then read in the constructed
selected-edge coordinates.  Its native Lagrangian and proper-embedding
properties are proved.  Its full product with any smooth planar graph is
exactly the existing lower label, with no supplied support identification.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.CylindricalGraphBraneAttachment

open Floer Floer.V4 NativeCylindricalGraph NativeCylindricalReindex
  GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  (P : StripData (sphereProductForm (Dart E)))

local notation "IV" => nativeVertexModel V
local notation "IC" => compactModel edge
local notation "RD" => RemainingDart edge
local notation "IA" =>
  (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "A" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "hC" =>
  (SmoothTwoForm.IsNondegenerate.prod
    (SmoothTwoForm.IsNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate
      isSymplectic_sphereAreaForm.isNondegenerate)
    (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic RD)))
local notation "hA" =>
  (SmoothTwoForm.IsSymplectic.isNondegenerate
    (SmoothTwoForm.IsSymplectic.prod GraphTrace.cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)))

/-- No point or parameter is reselected: the full original forward flow is used. -/
def movedLowerParam : (V → TrineLevel) → Compact edge :=
  coordinates edge ∘ (chordFlow P 0 1 ∘ vertexBraneParam G φ)

theorem movedLowerParam_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding IV IC ∞ (movedLowerParam G φ edge P) :=
  (coordinateDiffeomorph edge).isSmoothEmbedding_comp (by simp)
    (chordFlowForward_lagrangianEmbedding P (sphereProductForm_isSymplectic (Dart E))
      (nativeVertexParam_isLagrangianEmbedding G φ) 1).isSmoothEmbedding

/-- The complete compact factor, for the actual regrouped product form. -/
theorem movedLowerParam_isLagrangian :
    (hC).IsLagrangianEmbedding IV (movedLowerParam G φ edge P) := by
  apply (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding
    (movedLowerParam_isSmoothEmbedding G φ edge P)).mpr
  exact (SmoothTwoForm.IsNondegenerate.isLagrangianMap_diffeomorph_comp_iff
    (hσ₂ := hC) (coordinateDiffeomorph edge) (coordinates_mpullback edge)).mpr
    (chordFlowForward_lagrangianEmbedding P (sphereProductForm_isSymplectic (Dart E))
      (nativeVertexParam_isLagrangianEmbedding G φ) 1).isLagrangianMap

omit [Fintype V] in
/-- Exact range in the existing original lower-label convention. -/
theorem movedLowerParam_range :
    range (movedLowerParam G φ edge P) =
      compactSupport edge (chordFinalLower P G.vertexConstraint) := by
  rw [movedLowerParam, range_comp, range_comp, range_vertexBraneParam]
  exact image_coordinates_support edge _

def movedLowerEmbedding : SmoothEmbedding IV IC ∞ (V → TrineLevel) (Compact edge) :=
  SmoothEmbedding.ofIsSmoothEmbedding _ (movedLowerParam_isSmoothEmbedding G φ edge P)

@[simp] theorem movedLowerEmbedding_apply (p : V → TrineLevel) :
    movedLowerEmbedding G φ edge P p = movedLowerParam G φ edge P p :=
  SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ _

theorem movedLowerEmbedding_isProperMap :
    IsProperMap (movedLowerEmbedding G φ edge P) :=
  (movedLowerEmbedding G φ edge P).contMDiff.continuous.isProperMap

theorem movedLowerEmbedding_range_isClosed :
    IsClosed (range (movedLowerEmbedding G φ edge P)) :=
  (isCompact_range (movedLowerEmbedding G φ edge P).contMDiff.continuous).isClosed

variable {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)

/-- The actual smooth noncompact lower boundary, with the original vertex carrier. -/
def lowerEmbedding :
    SmoothEmbedding (𝓘(ℝ).prod IV) IA ∞ (ℝ × (V → TrineLevel)) A :=
  cobordismFixedBoundaryLowerEmbedding hprofile (movedLowerEmbedding G φ edge P)

@[simp] theorem lowerEmbedding_apply (p : ℝ × (V → TrineLevel)) :
    lowerEmbedding G φ edge P hprofile p =
      ((cobordismFixedPlanarParam profile p.1,
        (movedLowerParam G φ edge P p.2).1),
        (movedLowerParam G φ edge P p.2).2) :=
  cobordismFixedBoundaryLowerEmbedding_apply hprofile (movedLowerEmbedding G φ edge P) p

/-- Equality to the label used by the original cylindrical equation. -/
theorem lowerEmbedding_range :
    range (lowerEmbedding G φ edge P hprofile) =
      cobordismFixedBoundaryLower profile
        (compactSupport edge (chordFinalLower P G.vertexConstraint)) := by
  rw [lowerEmbedding, cobordismFixedBoundaryLowerEmbedding_range]
  change cobordismFixedBoundaryLower profile (range (movedLowerParam G φ edge P)) = _
  rw [movedLowerParam_range]

theorem lowerEmbedding_isLagrangian :
    (hA).IsLagrangianEmbedding (𝓘(ℝ).prod IV) (lowerEmbedding G φ edge P hprofile) :=
  mixedStageCobordismRelativeLowerEmbedding_isLagrangian RD hprofile
    (movedLowerEmbedding G φ edge P) (movedLowerParam_isLagrangian G φ edge P).isLagrangianMap

/-- The horizontal coordinate is proper because the entire vertex factor is compact. -/
theorem lowerEmbedding_isProperMap :
    IsProperMap (lowerEmbedding G φ edge P hprofile) := by
  have hfst : (fun z : A ↦ z.1.1.re) ∘ lowerEmbedding G φ edge P hprofile =
      (Prod.fst : ℝ × (V → TrineLevel) → ℝ) := by
    funext p
    rw [Function.comp_apply, lowerEmbedding_apply]
    rfl
  apply isProperMap_of_comp_of_t2
    (lowerEmbedding G φ edge P hprofile).contMDiff.continuous
    (Complex.continuous_re.comp (continuous_fst.comp continuous_fst))
  change IsProperMap ((fun z : A ↦ z.1.1.re) ∘ lowerEmbedding G φ edge P hprofile)
  rw [hfst]
  exact isProperMap_fst_of_compactSpace

end JainFirst.Pairwise.CylindricalGraphBraneAttachment
