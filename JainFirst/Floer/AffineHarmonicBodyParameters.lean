module

public import JainFirst.Floer.AffineBodyCompressionWithRadii
public import JainFirst.Floer.AffineHarmonicEndRadii
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts

/-! The shared harmonic nearest-neighbor profile for actual moving affine bodies. -/

public noncomputable section

open scoped ContDiff

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

/-- The homogeneous radii whose input values use the two neighboring marks. -/
def affineHarmonicBodyEndRadii : T.AffineBodyRadii hT :=
  fun u v ↦ harmonicAffineEndRadii (T.bodyDomains hT u v) (hT.1 v)

theorem affineHarmonicBodyEndRadii_input_contDiff
    (v : Fin (T.edges + 1)) (i : Fin (T.arity v)) :
    ContDiff ℝ ∞ (fun u ↦ (T.affineHarmonicBodyEndRadii hT u v).input i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  simpa only [affineHarmonicBodyEndRadii] using
    harmonicAffineEndRadii_input_contDiffAt (hT.1 v) ((T.bodyDomains_angle_contDiff hT v).contDiffAt (x := u)) i

theorem affineHarmonicBodyEndRadii_output_contDiff (v : Fin (T.edges + 1)) :
    ContDiff ℝ ∞ (fun u ↦ (T.affineHarmonicBodyEndRadii hT u v).output) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  simpa only [affineHarmonicBodyEndRadii] using
    harmonicAffineEndRadii_output_contDiffAt (hT.1 v) ((T.bodyDomains_angle_contDiff hT v).contDiffAt (x := u))

abbrev affineHarmonicBodyCompressedParameters : SewingParameters T.edges T.bodyCount →
    SewingParameters T.edges T.bodyCount :=
  T.affineBodyCompressedParametersWith hT (T.affineHarmonicBodyEndRadii hT)

abbrev affineHarmonicBodyCompressionChart :
    OpenPartialHomeomorph (SewingParameters T.edges T.bodyCount) (SewingParameters T.edges T.bodyCount) :=
  T.affineBodyCompressionChartWith hT (T.affineHarmonicBodyEndRadii hT)
    (T.affineHarmonicBodyEndRadii_input_contDiff hT) (T.affineHarmonicBodyEndRadii_output_contDiff hT)

end JainFirst.NativeInterface.V2.DomainTree
