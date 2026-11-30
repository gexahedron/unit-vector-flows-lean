module

public import JainFirst.NativeInterface.PolygonAffineJointDerivative
import all JainFirst.NativeInterface.PolygonAffineParameterSection

/-! The two derivatives of the same completed affine polygon section
give its actual joint derivative, at any Hamiltonian parameter. -/

public noncomputable section

open Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 1000000

variable {n : ℕ} (S : SobolevData) (d : Domain n)
  {V P Z Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Fin (n + 1) → ℂ → Submodule ℝ V)
  (background : BoundedContinuousFunction ↥d.surface Z)
  (read : (↥(PolygonW1p S d F p)) →L[ℝ] BoundedContinuousFunction ↥d.surface Z)
  (window : Lp ℝ p (polygonSurfaceMeasure S d))

local notation "W" => (Subtype (fun w : Lp (V × V × V) p S.measure ↦ w ∈ PolygonW1p S d F p))
local notation "X" => (W × P)
local notation "Target" => (PolygonLp (V := V) S p)

theorem polygonAffineParameterSection_add_right
    {C : P × Z → Y →L[ℝ] (ℝ →L[ℝ] V)} {U : Set (P × Z)}
    (hC : ContinuousOn C U) (base : X → Target) (r a : Y) (b : X) :
    polygonAffineParameterSection S d p F background read window hC base (r+a,b) =
      polygonAffineParameterSection S d p F background read window hC base (r,b) +
        polygonParameterOperator S d p F background read window C U hC b a := by
  unfold polygonAffineParameterSection
  rw [map_add,add_assoc]

theorem surjective_fderiv_polygonAffineParameterSection_joint
    {C : P × Z → Y →L[ℝ] (ℝ →L[ℝ] V)} {U : Set (P × Z)}
    (hU : IsOpen U) (hC : ContDiffOn ℝ ∞ C U) (base : X → Target)
    (r : Y) (b : X) (hb : b ∈ polygonSpatialRegion S d p F background read U)
    (hBase : DifferentiableAt ℝ base b) :
    let K := polygonParameterOperator S d p F background read window C U hC.continuousOn
    let sectionMap := polygonAffineParameterSection S d p F background read window hC.continuousOn base
    Surjective ((fderiv ℝ (fun b' ↦ sectionMap (r,b')) b).coprod (K b)) →
      Surjective (fderiv ℝ sectionMap (r,b)) := by
  dsimp only
  let K := polygonParameterOperator S d p F background read window C U hC.continuousOn
  let sectionMap := polygonAffineParameterSection S d p F background read window hC.continuousOn base
  let L := fderiv ℝ base b + (fderiv ℝ K b).flip r
  have hKb : DifferentiableAt ℝ K b :=
    ((contDiffOn_polygonParameterOperator S d p F background read window hU hC b hb).contDiffAt
      ((isOpen_polygonSpatialRegion S d p F background read hU).mem_nhds hb)).differentiableAt (by simp)
  have hPartial : HasFDerivAt (fun b' ↦ sectionMap (r,b')) L b :=
    hBase.hasFDerivAt.add (hKb.hasFDerivAt.clm_apply (hasFDerivAt_const r b)) |>.congr_fderiv (by simp [L])
  have hJoint := hasFDerivAt_polygonAffineParameterSection_joint S d p F background read window
    hU hC base r b hb hBase.hasFDerivAt
  intro h y
  obtain ⟨v,hv⟩ := h y
  refine ⟨(v.2,v.1),?_⟩
  change ((fderiv ℝ (fun b' ↦ sectionMap (r,b')) b).coprod (K b)) v = y at hv
  rw [hPartial.fderiv] at hv
  rw [hJoint.fderiv]
  exact hv

end JainFirst.NativeInterface
