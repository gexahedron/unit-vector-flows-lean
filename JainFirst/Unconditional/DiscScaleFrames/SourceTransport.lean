module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators

/-!
# Source identifications in the actual measured disc-face completions

The native gauge acts on all three original weak jet slots.  Conjugating
that exact map by the two already retained conformal encodings gives an
equivalence of the actual measured sources.  Neither chart, trace plane,
weight, nor physical section is selected again.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscScaleFrames

open Floer NativeInterface.V2 DiscNonlinear DiscNonlinear.TrineFace
open Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Pt" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval
local notation "ν" => (volume.restrict Floer.openStrip : Measure Pt)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre₀ centre : C(Sq,M)}
  {δ ε₀ ε node : ℝ} {side : Bool}
  (Q₀ : ConformalRetainedDiscSection A x lower upper centre₀ δ side node ε₀)
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

/-- The measured source map is the original native gauge, with the exact
retained source encodings on its two sides. -/
def sourceTransport
    (g : WeightedSourceGauge Q₀.native.chart.planes Q.native.chart.planes)
    (hδ : 0 ≤ δ) :
    FaceConformalW1p side node ε₀ δ Q₀.native.chart.planes ≃L[ℝ]
      FaceConformalW1p side node ε δ Q.native.chart.planes :=
  (Q₀.sourceEquiv.symm.trans (g.sourceEquiv δ hδ 4)).trans Q.sourceEquiv

/-- Exact readback in the native source, before any value or equation is read. -/
theorem sourceTransport_native
    (g : WeightedSourceGauge Q₀.native.chart.planes Q.native.chart.planes)
    (hδ : 0 ≤ δ)
    (v : FaceConformalW1p side node ε₀ δ Q₀.native.chart.planes) :
    Q.sourceEquiv.symm (sourceTransport Q₀ Q g hδ v) =
      g.sourceEquiv δ hδ 4 (Q₀.sourceEquiv.symm v) := by
  simp only [sourceTransport, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The reverse identification also uses the inverse of that same gauge. -/
theorem sourceTransport_inverse_native
    (g : WeightedSourceGauge Q₀.native.chart.planes Q.native.chart.planes)
    (hδ : 0 ≤ δ)
    (v : FaceConformalW1p side node ε δ Q.native.chart.planes) :
    Q₀.sourceEquiv.symm ((sourceTransport Q₀ Q g hδ).symm v) =
      (g.sourceEquiv δ hδ 4).symm (Q.sourceEquiv.symm v) := by
  change Q₀.sourceEquiv.symm
    (Q₀.sourceEquiv ((g.sourceEquiv δ hδ 4).symm (Q.sourceEquiv.symm v))) = _
  exact Q₀.sourceEquiv.symm_apply_apply _

/-- At the reference parameter the actual measured source map is the identity. -/
theorem sourceTransport_base
    (g : WeightedSourceGauge Q.native.chart.planes Q.native.chart.planes)
    (hg : g.forward.toFun = fun _ ↦ 1) (hδ : 0 ≤ δ) :
    sourceTransport Q Q g hδ =
      ContinuousLinearEquiv.refl ℝ (FaceConformalW1p side node ε δ Q.native.chart.planes) := by
  apply ContinuousLinearEquiv.ext
  funext v
  simp only [sourceTransport, ContinuousLinearEquiv.trans_apply,
    g.sourceEquiv_eq_refl hg δ hδ 4, ContinuousLinearEquiv.refl_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The complete measured first jet is the literal diagonal encoding of
the native gauge product rule, including both derivative slots. -/
theorem sourceTransport_jet_ae
    (g : WeightedSourceGauge Q₀.native.chart.planes Q.native.chart.planes)
    (hδ : 0 ≤ δ)
    (v : FaceConformalW1p side node ε₀ δ Q₀.native.chart.planes) :
    ((sourceTransport Q₀ Q g hδ v).val : Pt → E × E × E) =ᵐ[ν]
      fun z ↦ faceJetDiagonal (faceSqrtFactor side node ε z)
        (g.forward.toFun z ((Q₀.sourceEquiv.symm v).val z).1,
          g.forward.toFun z ((Q₀.sourceEquiv.symm v).val z).2.1 +
            fderiv ℝ g.forward.toFun z (1,0) ((Q₀.sourceEquiv.symm v).val z).1,
          g.forward.toFun z ((Q₀.sourceEquiv.symm v).val z).2.2 +
            fderiv ℝ g.forward.toFun z (0,1) ((Q₀.sourceEquiv.symm v).val z).1) := by
  let w := g.sourceEquiv δ hδ 4 (Q₀.sourceEquiv.symm v)
  have hConformal := faceConformalSourceEquiv_ae side node Q.scale_pos δ Q.native.chart.planes w
  have hGauge := g.sourceEquiv_jet_ae δ hδ 4 (Q₀.sourceEquiv.symm v)
  change ((Q.sourceEquiv w).val : Pt → E × E × E) =ᵐ[ν] _
  filter_upwards [hConformal,hGauge] with z hC hG
  exact hC.trans (congrArg (faceJetDiagonal (faceSqrtFactor side node ε z)) hG)

end JainFirst.Unconditional.DiscScaleFrames

/-- info: 'JainFirst.Unconditional.DiscScaleFrames.sourceTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscScaleFrames.sourceTransport

/-- info: 'JainFirst.Unconditional.DiscScaleFrames.sourceTransport_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscScaleFrames.sourceTransport_native

/-- info: 'JainFirst.Unconditional.DiscScaleFrames.sourceTransport_inverse_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscScaleFrames.sourceTransport_inverse_native

/-- info: 'JainFirst.Unconditional.DiscScaleFrames.sourceTransport_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscScaleFrames.sourceTransport_base

/-- info: 'JainFirst.Unconditional.DiscScaleFrames.sourceTransport_jet_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscScaleFrames.sourceTransport_jet_ae
