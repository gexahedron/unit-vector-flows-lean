module

public import JainFirst.NativeInterface.V2.AffineCornerReparametrization
public import JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineMovingSewingCompression
import all JainFirst.NativeInterface.V2.AffineCornerReparametrization
import all JainFirst.NativeInterface.V2.AffineRelativeReadback
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-! The signed change of coordinates for any actual smooth family of
separated affine end radii. -/

open Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

variable {O : Type} (T : DomainTree O) (hT : T.Valid)
  (R : T.AffineBodyRadii hT)
  (hInput : ∀ (v : Fin (T.edges + 1)) (i : Fin (T.arity v)),
    ContDiff ℝ ∞ (fun u ↦ (R u v).input i))
  (hOutput : ∀ v : Fin (T.edges + 1), ContDiff ℝ ∞ (fun u ↦ (R u v).output))

local notation "Param" => SewingParameters T.edges T.bodyCount

/-- The actual chart for the supplied moving radii, with its smooth inverse
on the open signed physical image. -/
@[expose] def affineBodySignedReparametrizationWith :
    SignedSewingReparametrization T.edges T.bodyCount where
  chart := T.affineBodyCompressionChartWith hT R hInput hOutput
  source_univ := by
    unfold affineBodyCompressionChartWith movingAffineCompressionPartialHomeomorph
    rfl
  forward_smooth := by
    have h : (T.affineBodyCompressionChartWith hT R hInput hOutput : Param → Param) =
        T.affineBodyCompressedParametersWith hT R :=
      funext (T.affineBodyCompressionChartWith_apply hT R hInput hOutput)
    rw [h]
    exact T.affineBodyCompressedParametersWith_contDiff hT R hInput hOutput
  inverse_smooth := by
    change ContDiffOn ℝ ∞ (recoverMovingAffineSewingParameters (T.affineBodyCompressionWith hT R))
      (signedMovingAffineCompressionRange (T.affineBodyCompressionWith hT R))
    exact recoverMovingAffineSewingParameters_contDiffOn (T.affineBodyCompressionWith hT R)
      (T.affineBodyCompressionWith_mem_Ioo hT R) (T.affineBodyCompressionWith_contDiff hT R hInput hOutput)
  positive_iff p := by
    rw [T.affineBodyCompressionChartWith_apply hT R hInput hOutput p]
    exact forall_congr' (fun e ↦ T.affineBodyCompressedParametersWith_pos_iff hT R p e)
  nonnegative_iff p := by
    rw [T.affineBodyCompressionChartWith_apply hT R hInput hOutput p]
    exact forall_congr' (fun e ↦ T.affineBodyCompressedParametersWith_nonneg_iff hT R p e)

theorem affineBodySignedReparametrizationWith_apply (p : Param) :
    (T.affineBodySignedReparametrizationWith hT R hInput hOutput).chart p =
      T.affineBodyCompressedParametersWith hT R p := by
  unfold affineBodySignedReparametrizationWith
  exact T.affineBodyCompressionChartWith_apply hT R hInput hOutput p

end JainFirst.NativeInterface.V2.DomainTree
