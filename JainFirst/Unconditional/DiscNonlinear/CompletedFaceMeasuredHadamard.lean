module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredEquation
public import JainFirst.Analysis.LocalHadamardFactor
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredValueReadback

/-! The actual completed conformal equation factors its lower-order
difference through exactly the measured value slot, with the retained
exponential weight cancelling only on that slot. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer Floer.V4 NativeInterface.V2 TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Sq, M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}

variable (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes
local notation "μa" => faceConformalMeasure side node ε

/-- For the supplied same-measure physical formula, its actual offset
cancels and the Hadamard factor acts on the genuine weighted value slot. -/
theorem equation_ae_factored_actual_coefficients
    (bg : Point → Z) (U : Set Z) (_hU : IsOpen U) (hBg : ∀ᵐ z ∂μa, bg z ∈ U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 Q.native.tube.radius))
    (hEq : ∀ b ∈ Q.region, (Q.equation b : Point → E) =ᵐ[μa] fun z ↦
      (Q.measuredJets b z).2.1 + G (bg z,Q.readValue b z) (Q.measuredJets b z).2.2 +
        Real.exp (δ * |z.1|) • F (bg z,Q.readValue b z))
    {b : X} (hb : b ∈ Q.region) :
    (Q.equation b : Point → E) =ᵐ[μa] fun z ↦
      Q.equation 0 z + (Q.measuredJets b z).2.1 +
        G (bg z,Q.readValue b z) (Q.measuredJets b z).2.2 +
        fiberHadamardFactor F (bg z,Q.readValue b z) (Q.measuredJets b z).1 := by
  have hJ0 : (Q.measuredJets (0 : X) : Point → E × E × E) =ᵐ[μa] 0 := by
    have hz : Q.measuredJets (0 : X) = 0 := by
      change (faceConformalLpIsometry (E := E × E × E) side node Q.scale_pos).symm 0 = 0
      exact map_zero _
    rw [hz]
    exact Lp.coeFn_zero _ _ _
  have hR00 : Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm (0:X)) = 0 := by
    rw [Q.sourceEquiv.symm.map_zero,Q.native.tube.fullBoundedValue.map_zero]
  have hR0 (z : Point) : Q.readValue 0 z = 0 :=
    congrArg (fun v : Point →ᵇ E ↦ v z) hR00
  have hReg : Q.sourceEquiv.symm b ∈ Q.native.tube.region := by
    rw [Q.native.region_eq]
    exact hb
  filter_upwards [hBg,hEq b hb,hEq 0 Q.zero_mem_region,hJ0,Q.readValue_ae_measured_value_slot b]
    with z hgz hz h00 hj₀ hVal
  let v := Q.readValue b z
  have hV : v ∈ ball (0 : E) Q.native.tube.radius := by
    change Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b) z ∈ _
    rw [Q.native.tube.fullBoundedValue_apply]
    exact Q.native.tube.value_ball hReg _
  have hj : Q.measuredJets (0 : X) z = (0 : E × E × E) := hj₀
  have hs : (Q.measuredJets (0 : X) z).2.1 = 0 :=
    congrArg (fun j : E × E × E ↦ j.2.1) hj
  have ht : (Q.measuredJets (0 : X) z).2.2 = 0 :=
    congrArg (fun j : E × E × E ↦ j.2.2) hj
  have hZero : Q.equation 0 z = Real.exp (δ*|z.1|) • F (bg z,0) := by
    rw [hR0 z,hs,ht] at h00
    simpa only [map_zero,zero_add] using h00
  have hFactor := sub_eq_fiberHadamardFactor_apply isOpen_ball (convex_ball _ _)
    (mem_ball_self Q.native.tube.radius_pos) hF hgz hV
  have hMul : Real.exp (δ*|z.1|) * Real.exp (-δ*|z.1|) = 1 := by
    rw [← Real.exp_add,show δ*|z.1| + -δ*|z.1| = 0 from by ring,Real.exp_zero]
  have hRead : fiberHadamardFactor F (bg z,v) (Q.measuredJets b z).1 =
      Real.exp (δ*|z.1|) • (F (bg z,v) - F (bg z,0)) := by
    rw [hFactor]
    change v = _ at hVal
    rw [hVal,map_smul,smul_smul,hMul,one_smul]
  change Q.equation b z = Q.equation 0 z + _ + _ +
    fiberHadamardFactor F (bg z,v) (Q.measuredJets b z).1
  rw [hz,hRead,hZero,smul_sub]
  abel

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.equation_ae_factored_actual_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.equation_ae_factored_actual_coefficients
