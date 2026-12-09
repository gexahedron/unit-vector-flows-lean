module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredOperator
public import JainFirst.Unconditional.DiscResidual.Profile
public import JainFirst.Unconditional.DiscResidual.Tame
import all JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData

/-! Exact original measured centre residual and its L4 profile estimate
on one supplied native row. The physical reference remains off-shell. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue TrineFace DiscResidual

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Sq, M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}

variable (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)
local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)

/-- The measured offset at zero is the actual realized physical
residual of the prescribed centre on the original datum. -/
def ActualCentreReadout : Prop :=
    Q.map 0 = centre ∧
    (Q.equation 0 : Point → E) =ᵐ[faceConformalMeasure side node ε] fun z ↦
      faceSourceFactor side node ε z • (Real.exp (δ*|z.1|) •
        Q.frame 0 z (stripResidual A (Q.map 0) z))

theorem equation_centre_actual_readback : Q.ActualCentreReadout :=
  ⟨Q.map_centre,Q.equation_core_ae_actual_physical Q.zero_mem_core⟩

/-- Quantitative control of the literal same measured centre value.
All weighted coefficients are read in the native frame of this row;
the pointwise profile is that of its actual prescribed centre. -/
theorem norm_equation_centre_le_actual_weighted_profile
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hε₁ : ε ≤ 1)
    (hFrame : ∀ z ∈ Floer.openStrip,
      ‖Q.frame 0 z (stripResidual A (Q.map 0) z)‖ ≤ B*residualNorm A (Q.map 0) z)
    (hProfile : ∀ z ∈ Floer.openStrip,
      residualNorm A centre z ≤ C*profile ε (sideCoordinate side node z)) :
    ‖Q.equation 0‖ ≤ (B*C)*profileLpConst*Real.exp (δ*(|node|+1/4))*Real.sqrt ε := by
  let e := Q.native.chart.sectionMap 0
  have hδ : 0 ≤ δ := Q.native.realized.2.2.2.1.le
  obtain ⟨_,_,_,_,_,_,_,_,_,hPhys,_⟩ := Q.native.realized
  have he : (e : Point → E) =ᵐ[ν] fun z ↦
      Real.exp (δ*|z.1|) • Q.frame 0 z (stripResidual A (Q.map 0) z) := by
    have hZero : Q.sourceEquiv.symm (0:X) = 0 := map_zero _
    change (e : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ*|z.1|) •
      Q.native.chart.frame (Q.sourceEquiv.symm (0:X)) z
        (stripResidual A (Q.native.chart.map (Q.sourceEquiv.symm (0:X))) z)
    rw [hZero]
    exact (hPhys 0 Q.native.zero_core).2
  have hbound : ∀ᵐ z ∂ν,
      ‖e z‖ ≤ (B*C)*Real.exp (δ*|z.1|)*profile ε (sideCoordinate side node z) := by
    filter_upwards [he,Floer.openStrip_ae] with z hez hz
    have hP : residualNorm A (Q.map 0) z ≤ C*profile ε (sideCoordinate side node z) := by
      rw [Q.map_centre]
      exact hProfile z hz
    rw [hez,norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (δ*|z.1|)*(B*residualNorm A (Q.map 0) z) :=
        mul_le_mul_of_nonneg_left (hFrame z hz) (Real.exp_nonneg _)
      _ ≤ Real.exp (δ*|z.1|)*(B*(C*profile ε (sideCoordinate side node z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP hB) (Real.exp_nonneg _)
      _ = _ := by ring
  obtain ⟨e',he',hNorm⟩ := exists_stripLp_of_le_weighted_profile side node
    (Lp.memLp e).aestronglyMeasurable (mul_nonneg hB hC) hδ Q.scale_pos hε₁ hbound
  have hEq : e' = e := Lp.ext he'
  rw [hEq] at hNorm
  exact Q.equation_zero_norm_le_native.trans hNorm

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.equation_centre_actual_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.equation_centre_actual_readback

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_equation_centre_le_actual_weighted_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_equation_centre_le_actual_weighted_profile
