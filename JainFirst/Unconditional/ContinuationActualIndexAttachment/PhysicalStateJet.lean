module

public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCore
public import JainFirst.Native.StripAnalysis.FibreGaugeConjugacy
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.NativeInterface.V2.Strips

/-!
# Changing the chart at one original physical solution

Freeze only the source point in the geometric Hamiltonian jet identity.
The two completed chart domains may have different trace planes.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => volume.restrict (Floer.openStrip : Set Point)

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {P Q : Bool → ℝ → Submodule ℝ E}

local instance : ProperSpace E := FiniteDimensional.proper ℝ E

variable (S : SpatialStripTube I (M := M) δ P) (U : SpatialStripTube I (M := M) δ Q)
  (D : ContinuationData form)

open Pairwise.NativeSelectedContinuationReadoutDraft

def physicalStateJet (z : Point) (j : E × E × E) : E :=
  j.2.1 + S.continuationPrincipalInFrame D z 0 j.2.2 +
    fderiv ℝ (S.continuationZerothResidualInFrame D z) 0 j.1

def IsPhysicalState (L : StripW1p δ P 4 →L[ℝ] StripLp (E := E) 4) : Prop :=
  ∀ b, L b =ᵐ[ν] fun z ↦ physicalStateJet S D z (b.val z)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem frozen_state_jet (z : Point) (j : E × E × E) :
    S.shiftedPairFirstJet (pointFrozenStripData D z) (fun _ ↦ 0) z j =
      physicalStateJet S D z j := by
  have he : S.shiftedPairResidual (fun _ ↦ 0) (pointFrozenStripData D z) z =
      S.continuationZerothResidualInFrame D z := by
    funext x
    simp only [SpatialStripTube.shiftedPairResidual,fderivWithin_const_apply,zero_apply,
      map_zero,zero_add,pointFrozenStripData_zeroth]
  rw [SpatialStripTube.shiftedPairFirstJet,he,pointFrozenStripData_principal]
  rfl

variable {lower upper : ChordInterval → Set M} {x y : C(ChordInterval,M)}
  (u : ContinuationStrip D lower upper x y)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem frozen_state_zero (h : S.map 0 = u.map) {z : Point} (hz : z ∈ openStrip) :
    S.shiftedPairResidual (fun _ ↦ 0) (pointFrozenStripData D z) z 0 = 0 := by
  simp only [SpatialStripTube.shiftedPairResidual,fderivWithin_const_apply,zero_apply,
    map_zero,zero_add]
  rw [pointFrozenStripData_zeroth,S.continuationZerothResidualInFrame_eq_framed_origin D hz]
  have hr : continuationNativeResidual D (S.map 0) z = 0 := by
    rw [h]
    exact u.equation z hz
  rw [hr,map_zero]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem tube_center (z : Point) (hz : z ∈ closedStrip) :
    S.tube (z,0) = stripMap (S.map 0) z := by
  have h := (S.stripMap_eq_tube_fullBoundedValue S.zero_mem_region hz).symm
  rw [_root_.map_zero] at h
  exact h

theorem physicalStateJet_intertwines (hω : form.IsNondegenerate)
    (hS : S.map 0 = u.map) (hU : U.map 0 = u.map)
    (F : Point → E →L[ℝ] E)
    (hF : ∀ w ∈ closedStrip, F w =
      (U.tube_frame w 0 (mem_ball_self U.radius_pos)).toContinuousLinearMap.comp
        (S.tube_frame w 0 (mem_ball_self S.radius_pos)).symm.toContinuousLinearMap)
    {z : Point} (hz : z ∈ openStrip) (hd : DifferentiableAt ℝ F z) (j : E × E × E) :
    physicalStateJet U D z (stripFibreJetField F z j) = F z (physicalStateJet S D z j) := by
  have hmap (w : Point) (hw : w ∈ closedStrip) : S.tube (w,0) = U.tube (w,0) := by
    rw [tube_center S w hw,tube_center U w hw,hS,hU]
  rw [← frozen_state_jet,← frozen_state_jet]
  exact S.shiftedPairFirstJet_intertwines U (pointFrozenStripData D z)
    (fun _ ↦ 0) (fun _ ↦ 0) hω contDiffOn_const contDiffOn_const
    (fun _ _ ↦ mem_ball_self S.radius_pos) (fun _ _ ↦ mem_ball_self U.radius_pos)
    hmap F hz hd hF (frozen_state_zero S D u hS hz) (frozen_state_zero U D u hU hz) j

end JainFirst.Unconditional.ContinuationActualIndexAttachment
