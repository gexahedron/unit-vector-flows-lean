module

public import JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
public import JainFirst.NativeInterface.V2.AffineBodyRadiiCornerCompression
public import JainFirst.NativeInterface.V2.AffineReparametrizedAtlasOverlap
public import JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineBodyRadiiCornerCompression
import all JainFirst.NativeInterface.V2.AffineReparametrizedAtlasOverlap
import all JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-! The exact affine transition on the shared harmonic centered atlas. -/

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

private def affineCenteredCornerFamily (O : Type) : AffineReparametrizedPatchFamily O where
  patch T hT v := T.affineNormalizedCenteredSewingPatch hT v
  reparam T hT := T.affineBodySignedReparametrizationWith hT (T.affineHarmonicBodyEndRadii hT)
      (T.affineHarmonicBodyEndRadii_input_contDiff hT) (T.affineHarmonicBodyEndRadii_output_contDiff hT)
  parent_eq T hT v p _ := by
    rw [T.affineNormalizedCenteredSewingPatch_parent hT v p,
      T.affineBodySignedReparametrizationWith_apply]

private theorem affineCenteredCornerFamily_atlas (O : Type) :
    (affineCenteredCornerFamily O).atlas = affineNormalizedCenteredAtlas O := by
  unfold AffineReparametrizedPatchFamily.atlas affineCenteredCornerFamily affineNormalizedCenteredAtlas
    affineNormalizedCenteredAtlasWith harmonicCenteredRadiiProfile
  rfl

/-- The existing normalized-parent graph transition on the centered atlas. -/
abbrev affineNormalizedCenteredCornerTransition (O : Type) :=
  affineNormalizedBodyCornerTransition O

theorem affineNormalizedCenteredCornerTransition_eq {O : Type} {q b n m : ℕ}
    (A B : SewingPatch O q b n m)
    (hA : A ∈ affineNormalizedCenteredAtlas O q b n m) (hB : B ∈ affineNormalizedCenteredAtlas O q b n m)
    (p p' : SewingParameters q b) (hp : SewingPositive p) (hp' : SewingPositive p')
    (h : A.parentDomain p = B.parentDomain p') :
    affineNormalizedCenteredCornerTransition O q b n m A B p = p' := by
  rw [← affineCenteredCornerFamily_atlas O] at hA hB
  exact (affineCenteredCornerFamily O).cornerTransition_eq A B hA hB p p' hp hp' h

/-- The actual harmonic centered atlas has smooth corner transitions,
including between presentations with different edge counts. -/
theorem affineNormalizedCenteredAtlas_cornerOverlap (O : Type) :
    CornerOverlapRealization (affineNormalizedCenteredAtlas O) (affineNormalizedCenteredCornerTransition O) := by
  rw [← affineCenteredCornerFamily_atlas O]
  exact (affineCenteredCornerFamily O).cornerOverlap

/-- The same transition also agrees with the actual positive disc
embeddings on the centered patch overlaps. -/
theorem affineNormalizedCenteredAtlas_overlap_withCorners (O : Type) :
    PlumbingOverlapRealization (affineNormalizedCenteredAtlas O) (affineNormalizedCenteredCornerTransition O) := by
  have H := affineNormalizedCenteredAtlas_realization O
  rw [← affineCenteredCornerFamily_atlas O] at H ⊢
  exact (affineCenteredCornerFamily O).positiveOverlap H

end JainFirst.NativeInterface.V2
