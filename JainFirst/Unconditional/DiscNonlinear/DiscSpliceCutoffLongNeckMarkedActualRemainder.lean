module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedFixedScaleCompletion
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredRemainderFromCoefficients

/-! Instantiate the existing value-dependent measured remainder estimate in
the marked completion of the very same original face equation. The actual
coefficient laws are used a.e. in the new measure. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue TrineFace
open JainFirst.StripGluing JainFirst.StripGluing.Nonlinear

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Undo the two actual density encodings on all three marked slots, in
their inherited measure, without differentiating a multiplied state. -/
def markedInsertionMeasuredJetReadback (side : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) :
    MarkedInsertionW1p side node ε δ planes →ₗᵢ[ℝ]
      Lp (E × E × E) 4 (markedInsertionMeasure side node ε) where
  toLinearMap :=
    (markedDensityIsometry (E := E × E × E) side node hε).symm.toLinearEquiv.toLinearMap.comp
      ((faceConformalLpIsometry (E := E × E × E) side node hε).symm.toLinearEquiv.toLinearMap.comp
        (MarkedInsertionW1p side node ε δ planes).subtype)
  norm_map' u := by
    let a := faceConformalLpIsometry (E := E × E × E) side node hε
    let k := markedDensityIsometry (E := E × E × E) side node hε
    change ‖k.symm (a.symm u.val)‖ = ‖u.val‖
    rw [k.symm.norm_map,a.symm.norm_map]

variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Sq,M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}

variable (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes
local notation "Xₘ" => MarkedInsertionW1p side node ε δ Q.native.chart.planes
local notation "μa" => faceConformalMeasure side node ε
local notation "μₘ" => markedInsertionMeasure side node ε
local notation "Jₘ" => markedInsertionMeasuredJetReadback side node Q.scale_pos δ Q.native.chart.planes
local notation "U" => markedInsertionSourceEquiv side node Q.scale_pos δ Q.native.chart.planes

/-- Each component is the same old actual jet as a function a.e. in the
marked measure. Its new norm is supplied by the two true isometries. -/
theorem markedInsertionMeasuredJetReadback_ae (b : X) :
    (Jₘ (U b) : Point → E × E × E) =ᵐ[μₘ]
      (Q.measuredJets b : Point → E × E × E) := by
  let a := faceConformalLpIsometry (E := E × E × E) side node Q.scale_pos
  let k := markedDensityIsometry (E := E × E × E) side node Q.scale_pos
  let e := markedFlatEquiv (E := E × E × E) side node Q.scale_pos
  let V := markedInsertionTargetEquiv (E := E × E × E) side node Q.scale_pos
  have he : e b.val =ᵐ[ν] fun p ↦ markedInsertionWeight side node ε p • b.val p :=
    faceTargetLpEquiv_ae
      (markedInsertionWeight_continuous side node Q.scale_pos)
      (markedInsertionWeight_lower_pos Q.scale_pos)
      (fun p ↦ (markedInsertionWeight_bounds side node Q.scale_pos p).1)
      (fun p ↦ (markedInsertionWeight_bounds side node Q.scale_pos p).2) b.val
  have hu : (U b).val = e b.val :=
    Lp.ext ((markedInsertionSourceEquiv_ae side node Q.scale_pos δ Q.native.chart.planes b).trans
      he.symm)
  have heq : Jₘ (U b) = V (Q.measuredJets b) := by
    change k.symm (a.symm (U b).val) = k.symm (a.symm (e (a (a.symm b.val))))
    rw [hu,a.apply_symm_apply]
  rw [heq]
  exact markedInsertionTargetEquiv_ae side node Q.scale_pos (Q.measuredJets b)

/-- The marked inequality for the original measured row uses exactly the
same pointwise Lipschitz and factored coefficient hypotheses as the old
estimate. No source-norm smallness or uniform old/new norm equivalence is
used. The marked derivative is the literal conjugate proved at zero. -/
theorem norm_markedInsertionRemainder_sub_le_of_actualQJets
    (g h : Point → E → E →L[ℝ] E) (B : Set Point) (hB : ∀ᵐ z ∂μa, z ∈ B)
    {r K : ℝ} (hK : 0 ≤ K)
    (hLip : ∀ z ∈ B, ∀ u ∈ ball (0 : E) r, ∀ v ∈ ball (0 : E) r,
      ‖g z u - g z v‖ ≤ K * ‖u-v‖ ∧ ‖h z u - h z v‖ ≤ K * ‖u-v‖)
    (hEq : ∀ b : X, b ∈ Q.region → (Q.equation b : Point → E) =ᵐ[μa] fun z ↦
      Q.equation 0 z + (Q.measuredJets b z).2.1 +
        g z (Q.readValue b z) (Q.measuredJets b z).2.2 +
        h z (Q.readValue b z) (Q.measuredJets b z).1)
    (hD : ∀ b : X, (Q.derivative b : Point → E) =ᵐ[μa] fun z ↦
      (Q.measuredJets b z).2.1 + g z 0 (Q.measuredJets b z).2.2 +
        h z 0 (Q.measuredJets b z).1)
    (u v : Xₘ) (hu : (U).symm u ∈ Q.region) (hv : (U).symm v ∈ Q.region)
    (hSmallU : ∀ z ∈ B, Q.readValue ((U).symm u) z ∈ ball (0 : E) r)
    (hSmallV : ∀ z ∈ B, Q.readValue ((U).symm v) z ∈ ball (0 : E) r) :
    let V := markedInsertionTargetEquiv (E := E) side node Q.scale_pos
    let Dₘ := V.toContinuousLinearMap.comp (Q.derivative.comp (U).symm.toContinuousLinearMap)
    let Rₘ := Q.physicalValue.comp (U).symm.toContinuousLinearMap
    ‖remainder (markedInsertionEquation Q) Dₘ u -
      remainder (markedInsertionEquation Q) Dₘ v‖ ≤
      2 * K * ((‖Rₘ u‖ + ‖Rₘ v‖) * ‖u-v‖ + ‖Rₘ (u-v)‖ * (‖u‖ + ‖v‖)) := by
  let V := markedInsertionTargetEquiv (E := E) side node Q.scale_pos
  let Fₘ := markedInsertionEquation Q
  let Dₘ := V.toContinuousLinearMap.comp (Q.derivative.comp (U).symm.toContinuousLinearMap)
  let Rₘ := Q.physicalValue.comp (U).symm.toContinuousLinearMap
  let R₀ := Q.native.tube.fullBoundedValue.comp Q.sourceEquiv.symm.toContinuousLinearMap
  let R := R₀.comp (U).symm.toContinuousLinearMap
  let Ω := (U).symm ⁻¹' Q.region
  have hAC : μₘ ≪ μa := withDensity_absolutelyContinuous _ _
  have hR (b : Xₘ) (z : Point) : R b z = Q.readValue ((U).symm b) z := rfl
  have hNorm (b : Xₘ) : ‖R b‖ = ‖Rₘ b‖ := by
    change ‖Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm ((U).symm b))‖ =
      ‖Q.native.tube.value (Q.sourceEquiv.symm ((U).symm b))‖
    exact Q.native.tube.norm_fullBoundedValue (Q.sourceEquiv.symm ((U).symm b))
  have hJ (b : Xₘ) : (Jₘ b : Point → E × E × E) =ᵐ[μₘ]
      (Q.measuredJets ((U).symm b) : Point → E × E × E) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      markedInsertionMeasuredJetReadback_ae Q ((U).symm b)
  have hF (b : Xₘ) : (Fₘ b : Point → E) =ᵐ[μₘ]
      (Q.equation ((U).symm b) : Point → E) :=
    markedInsertionTargetEquiv_ae side node Q.scale_pos (Q.equation ((U).symm b))
  have hF₀ : (Fₘ 0 : Point → E) =ᵐ[μₘ] (Q.equation 0 : Point → E) := by
    simpa only [map_zero] using hF 0
  have hDₘ (b : Xₘ) : (Dₘ b : Point → E) =ᵐ[μₘ]
      (Q.derivative ((U).symm b) : Point → E) :=
    markedInsertionTargetEquiv_ae side node Q.scale_pos (Q.derivative ((U).symm b))
  have hEq' (b : Xₘ) (hb : b ∈ Ω) : (Fₘ b : Point → E) =ᵐ[μₘ] fun z ↦
      Fₘ 0 z + (Jₘ b z).2.1 + g z (R b z) (Jₘ b z).2.2 + h z (R b z) (Jₘ b z).1 := by
    filter_upwards [hF b,hF₀,hJ b,(hEq ((U).symm b) hb).filter_mono hAC.ae_le]
      with z hf hz₀ hj hd
    rw [hf,hz₀,hj,hR]
    exact hd
  have hD' (b : Xₘ) : (Dₘ b : Point → E) =ᵐ[μₘ] fun z ↦
      (Jₘ b z).2.1 + g z 0 (Jₘ b z).2.2 + h z 0 (Jₘ b z).1 := by
    filter_upwards [hDₘ b,hJ b,(hD ((U).symm b)).filter_mono hAC.ae_le] with z hf hj hd
    rw [hf,hj]
    exact hd
  have hMain := norm_measured_remainder_sub_le_of_actual_jets Jₘ R Fₘ Dₘ
    g h B (hB.filter_mono hAC.ae_le) hK Ω hLip hEq' hD' u v hu hv
    (fun z hz ↦ by simpa only [hR] using hSmallU z hz)
    (fun z hz ↦ by simpa only [hR] using hSmallV z hz)
  change ‖remainder Fₘ Dₘ u - remainder Fₘ Dₘ v‖ ≤
    2 * K * ((‖Rₘ u‖ + ‖Rₘ v‖) * ‖u-v‖ + ‖Rₘ (u-v)‖ * (‖u‖ + ‖v‖))
  simpa only [hNorm] using hMain

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedInsertionMeasuredJetReadback_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedInsertionMeasuredJetReadback_ae

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.norm_markedInsertionRemainder_sub_le_of_actualQJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.norm_markedInsertionRemainder_sub_le_of_actualQJets
