module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffSource
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalMeasuredJets
import all JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData

/-! The cutoff acts on the same measured source, by transport through the
specified equivalence of the retained row. Its value is not reweighted;
the two product-rule corrections have exactly the already prescribed
physical conformal factor. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer NativeInterface.V2 TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
  {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M} {centre : C(Sq, M)}
  {δ : ℝ} {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes
local notation "μa" => faceConformalMeasure side node ε
local notation "a" => faceSourceFactor side node ε

def measuredCutoffSource (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ C) :
    X →L[ℝ] X :=
  Q.sourceEquiv.toContinuousLinearMap.comp
    ((DiscSpliceCutoff.source δ Q.native.chart.planes χ hχ hC).comp
      Q.sourceEquiv.symm.toContinuousLinearMap)

/-- Exact value and both derivative slots for the scalar cutoff in the
same physical measure of the same selected source row. -/
theorem measuredCutoffSource_ae (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ C) (b : X) :
    (Q.measuredJets (Q.measuredCutoffSource χ hχ hC b) : Point → E × E × E)
      =ᵐ[μa] fun z ↦
        (χ z • ((Q.measuredJets b) z).1,
         χ z • ((Q.measuredJets b) z).2.1 + (a z * fderiv ℝ χ z (1,0)) • ((Q.measuredJets b) z).1,
         χ z • ((Q.measuredJets b) z).2.2 + (a z * fderiv ℝ χ z (0,1)) • ((Q.measuredJets b) z).1) := by
  let v := Q.sourceEquiv.symm b
  let w := DiscSpliceCutoff.source δ Q.native.chart.planes χ hχ hC v
  have hAC : μa ≪ μ := by
    rw [faceConformalMeasure_exact side node Q.scale_pos]
    exact withDensity_absolutelyContinuous _ _
  have hv := faceConformalMeasuredJetReadback_ae side node Q.scale_pos δ Q.native.chart.planes v
  change (Q.measuredJets (Q.sourceEquiv (Q.sourceEquiv.symm b)) : Point → E × E × E) =ᵐ[μa] _ at hv
  rw [Q.sourceEquiv.apply_symm_apply b] at hv
  have hw := faceConformalMeasuredJetReadback_ae side node Q.scale_pos δ Q.native.chart.planes w
  change (Q.measuredJets (Q.measuredCutoffSource χ hχ hC b) : Point → E × E × E) =ᵐ[μa] _ at hw
  have hcut := (DiscSpliceCutoff.source_ae δ Q.native.chart.planes χ hχ hC v).filter_mono hAC.ae_le
  filter_upwards [hv,hw,hcut] with z hz hwz hcutz
  rw [hwz,hz,show w.val z = _ from hcutz]
  simp only [smul_add,smul_smul,mul_comm (a z) (χ z)]

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.measuredCutoffSource_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.measuredCutoffSource_ae
