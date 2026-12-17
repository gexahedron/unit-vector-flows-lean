module

public import JainFirst.Native.BlockC2RelativeNaturality
public import JainFirst.Native.BlockC2AreaAtlas
public import JainFirst.Native.BlockGDiscCoordinates
public import JainFirst.RelativeMonotonicity
public import JainFirst.Native.BlockCSpheres
import all JainFirst.TrineRelativeArea
import all JainFirst.Native.BlockGDiscCoordinates
import all JainFirst.Native.BlockCSpheres
import all JainFirst.Native.BlockF2Branes
import all JainFirst.Native.BlockC2RelativeNaturality
import all JainFirst.Native.BlockC2AreaAtlas

/-!
# Relative-area normalization on the literal upper block support

Regrouping the three sphere factors preserves the actual symplectic form.
Relative integration is natural under the corresponding smooth square of
support inclusions. Consequently the common-atlas upper relative-area pairing
is exactly pi times the upper Maslov pairing already used by the corner fibres.
No strip Fredholm-index identification enters this comparison.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open JainFirst.TiltedTorus
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The actual regrouping map preserves the product symplectic form. -/
theorem triangleCoordinates_pullback_form :
    SmoothForm.mpullback Native.BlockG.triangleCoordinates
      Native.BlockG.triangleCoordinates.contMDiff trineProductForm =
        sphereProductForm (Fin 3) := by
  apply SmoothBundleForm.ext_eval₂
  intro p v w
  rw [SmoothForm.eval₂_mpullback]
  exact nestedCoordinates_preserves_form p v w

private theorem upper_square :
    Native.BlockG.triangleCoordinates ∘
        (Subtype.val : ↥(trine : Set (Fin 3 → UnitSphere)) → (Fin 3 → UnitSphere)) =
      (Subtype.val : TrineLevel → TrineProduct) ∘ upperSupportDiffeomorph := by
  funext p
  have h := congrArg Native.BlockG.triangleCoordinates (upperSupportDiffeomorph_val p)
  change (upperSupportDiffeomorph p).val = Native.BlockG.triangleCoordinates p.val at h
  exact h.symm

private theorem upper_inclusion_smooth :
    letI := upperSupportCharts
    ContMDiff UpperModel vertexModel ∞
      (Subtype.val : ↥(trine : Set (Fin 3 → UnitSphere)) → (Fin 3 → UnitSphere)) := by
  let := upperSupportCharts
  exact upperSupport_lagrangian.isSmoothEmbedding.contMDiff

private theorem upper_form_zero :
    letI := upperSupportCharts
    mpullback UpperModel vertexModel
      (Subtype.val : ↥(trine : Set (Fin 3 → UnitSphere)) → (Fin 3 → UnitSphere))
      (sphereProductForm (Fin 3)).val = 0 := by
  let := upperSupportCharts
  exact mpullback_eq_zero_of_isLagrangianEmbedding' blockNondegenerate upperSupport_lagrangian

/-- Actual relative integration on the upper support with its common block atlas. -/
def blockUpperRelativeArea : DiscClass (M := Fin 3 → UnitSphere) trine →ₗ[ℤ] ℝ := by
  letI := upperSupportCharts
  letI := upperSupport_isManifold
  letI := upperSupport_compactSpace
  exact (relativeArea upper_inclusion_smooth Topology.IsEmbedding.subtypeVal
    (sphereProductForm (Fin 3))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Fin 3)).isClosed)
    upper_form_zero).hom

/-- Relative integration in the literal block coordinates equals the original trine pairing. -/
theorem block_upper_relativeArea_eq_trine
    (B : DiscClass (M := Fin 3 → UnitSphere) trine) :
    blockUpperRelativeArea B = trineRelativeArea (Native.BlockG.triangleClassEquiv B) := by
  let := upperSupportCharts
  let := upperSupport_isManifold
  let := upperSupport_compactSpace
  have hform : mpullback vertexModel triangleModel Native.BlockG.triangleCoordinates
      trineProductForm.val = (sphereProductForm (Fin 3)).val := by
    simpa only [SmoothForm.coe_mpullback] using
      congrArg (fun f : SmoothTwoForm vertexModel (Fin 3 → UnitSphere) ↦ f.val)
        triangleCoordinates_pullback_form
  have h := relativeArea_naturality upper_inclusion_smooth Topology.IsEmbedding.subtypeVal
    contMDiff_trineLevel_val Topology.IsEmbedding.subtypeVal
    Native.BlockG.triangleCoordinates.contMDiff upperSupportDiffeomorph.contMDiff upper_square
    (sphereProductForm (Fin 3))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Fin 3)).isClosed)
    upper_form_zero trineProductForm
    ((SmoothForm.isClosed_def _).mp isSymplectic_trineProductForm.isClosed)
    mpullback_trineProductForm_trineLevel hform
  have hpair : continuousRelativePairMap upper_inclusion_smooth Topology.IsEmbedding.subtypeVal
        contMDiff_trineLevel_val Topology.IsEmbedding.subtypeVal
        Native.BlockG.triangleCoordinates.contMDiff upperSupportDiffeomorph.contMDiff
        upper_square = Native.BlockG.trianglePairMap :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  rw [hpair] at h
  exact (ConcreteCategory.congr_hom h B).symm

/-- The exact upper Maslov map has monotonicity constant pi on every integral disc class. -/
theorem block_upper_relativeArea_eq_pi_mul_maslov
    (B : DiscClass (M := Fin 3 → UnitSphere) trine) :
    blockUpperRelativeArea B = Real.pi * (Native.BlockG.upperMaslov B : ℝ) := by
  rw [block_upper_relativeArea_eq_trine, trineRelativeArea_eq_pi_mul_maslov]
  rfl

end JainFirst.Native.Slice.Block
