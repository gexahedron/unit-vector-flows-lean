module

public import JainFirst.NativeInterface.V2.AffineCornerReparametrization
public import JainFirst.Floer.AffineCompressedBodyParameters
import all JainFirst.Floer.AffineCompressedBodyParameters
import all JainFirst.Floer.AffineMovingSewingCompression
import all JainFirst.NativeInterface.V2.AffineCornerReparametrization
import all JainFirst.NativeInterface.V2.AffineRelativeReadback
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-! The actual moving-body compression supplies the signed reparametrization
used by the same corner transition in physical sewing coordinates. -/

open Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

variable {O : Type}

/-- The realized moving-body compression, including its smooth signed
inverse on the actual open physical range. -/
@[expose] def affineBodySignedReparametrization (T : DomainTree O) (hT : T.Valid) :
    SignedSewingReparametrization T.edges T.bodyCount where
  chart := T.affineBodyCompressionChart hT
  source_univ := by
    unfold affineBodyCompressionChart movingAffineCompressionPartialHomeomorph
    rfl
  forward_smooth := by
    have h : (T.affineBodyCompressionChart hT : SewingParameters T.edges T.bodyCount →
        SewingParameters T.edges T.bodyCount) = T.affineBodyCompressedParameters hT :=
      funext (T.affineBodyCompressionChart_apply hT)
    rw [h]
    exact T.affineBodyCompressedParameters_contDiff hT
  inverse_smooth := by
    change ContDiffOn ℝ ∞ (recoverMovingAffineSewingParameters (T.affineBodyCompression hT))
      (signedMovingAffineCompressionRange (T.affineBodyCompression hT))
    exact recoverMovingAffineSewingParameters_contDiffOn (T.affineBodyCompression hT)
      (T.affineBodyCompression_mem_Ioo hT) (T.affineBodyCompression_contDiff hT)
  positive_iff p := by
    rw [T.affineBodyCompressionChart_apply hT p]
    exact forall_congr' (fun e ↦ T.affineBodyCompressedParameters_pos_iff hT p e)
  nonnegative_iff p := by
    rw [T.affineBodyCompressionChart_apply hT p]
    exact forall_congr' (fun e ↦ T.affineBodyCompressedParameters_nonneg_iff hT p e)

theorem affineBodySignedReparametrization_apply (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) :
    (T.affineBodySignedReparametrization hT).chart p = T.affineBodyCompressedParameters hT p := by
  unfold affineBodySignedReparametrization
  exact T.affineBodyCompressionChart_apply hT p

end JainFirst.NativeInterface.V2.DomainTree

