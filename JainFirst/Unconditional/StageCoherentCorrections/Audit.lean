module

public import JainFirst.Unconditional.StageCoherentCorrections.Main

/-!
# Audit of the coherent ordinary-stage correction family

Every public theorem of `JainFirst/Unconditional/StageCoherentCorrections/` depends only on the three standard axioms
(enforced by `#guard_msgs`). The `example`s read each clause of the recorded statement of
`strip-gluing--stage-coherent-corrections` off the fields of the family and show the closing theorems with no
hypothesis beyond those of the published input theorems.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageCoherentCorrections.Audit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Analysis
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.StageRegularity
  JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
  JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
  JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse
  JainFirst.Unconditional.StageCoherentCorrections
open JainFirst.Pairwise.NativeBaseStage (OriginalLocalPacket)
open JainFirst.Pairwise.NativeBaseStageRetained (BaseModelWeightCap)
open JainFirst.Unconditional.StageGluing.Frames (retainedFrames)
open JainFirst.Unconditional.StageGluing.Recovery (StageCorrectionFamily)
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ}

local notation "B" => AllStageBrokenConfigurations G φ P
local notation "Y" => StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4

section Clauses

variable {S : AllStageTwistedSourceThreshold G φ hw} {C : AllStagePhysicalPhaseSlices G φ hw S}
  (K : StageCoherentCorrectionFamily S C)

/-- One choice of a rate `κ > 0`, a bound `M > 0`, a constant `C₀ ≥ 0` and a radius `r > 0`. -/
example : 0 < K.family.rate ∧ 0 < K.family.inverseBound ∧ 0 ≤ K.family.constant ∧ 0 < K.family.radius :=
  ⟨K.family.rate_pos, K.family.inverseBound_pos, K.family.constant_nonneg, K.family.radius_pos⟩

/-- One neck threshold `N` for the complete carrier, past the start of the retained framed family of every member,
past the common ray of the twists and gauges and past the slices. -/
example : (∀ b : B, (retainedFrames G φ hw b.left.val b.right.val).frames.start ≤ K.family.threshold) ∧
    S.start ≤ K.family.threshold ∧ C.neck ≤ K.family.threshold :=
  ⟨K.family.frames_start_le, K.source_start_le, K.slice_neck_le⟩

/-- The right inverse `Q_{b,R}`: a right inverse of the actual centre derivative of the restored completed equation of
the retained framed restored preglue, of norm at most `M`, whose range is the two-phase slice. -/
example (b : B) (R : ℝ) (hR : K.family.threshold ≤ R) :
    (fderiv ℝ (K.family.preglue b R hR).nativeChart.sectionMap 0).comp (K.family.inverse b R hR) =
      ContinuousLinearMap.id ℝ Y ∧
    ‖K.family.inverse b R hR‖ ≤ K.family.inverseBound ∧
    (K.family.inverse b R hR).range = C.slice b ⟨R, K.source_start_le.trans hR⟩ :=
  ⟨K.derivative_comp_inverse b R hR, K.norm_inverse_le b R hR, K.inverse_range b R hR⟩

/-- It is the right inverse of `uniform-right-inverse--stage-phase-slice`: the only right inverse with values in the
slice. -/
example (b : B) (R : ℝ) (hR : K.family.threshold ≤ R)
    (Q' : Y →L[ℝ] StripW1p δ (K.family.preglue b R hR).nativeChart.planes 4)
    (hDQ' : (fderiv ℝ (K.family.preglue b R hR).nativeChart.sectionMap 0).comp Q' = ContinuousLinearMap.id ℝ Y)
    (hQ' : ∀ y, Q' y ∈ C.slice b ⟨R, K.source_start_le.trans hR⟩) :
    Q' = K.family.inverse b R hR :=
  K.inverse_unique b R hR Q' hDQ' hQ'

/-- The zero `x_{b,R}`: the closed ball of radius `r` lies in the coordinate region, `x` lies in that ball, in the
region and in the range of `Q`, it solves the restored-offset completed equation, `‖x‖ ≤ C₀ e^{−κR}`, and it is the
only zero in the ball and the range. -/
example (b : B) (R : ℝ) (hR : K.family.threshold ≤ R) :
    closedBall (0 : StripW1p δ (K.family.preglue b R hR).nativeChart.planes 4) K.family.radius ⊆
      (K.family.preglue b R hR).nativeChart.region ∧
    K.family.correction b R hR ∈
      closedBall (0 : StripW1p δ (K.family.preglue b R hR).nativeChart.planes 4) K.family.radius ∧
    K.family.correction b R hR ∈ (K.family.preglue b R hR).nativeChart.region ∧
    K.family.correction b R hR ∈ (K.family.inverse b R hR).range ∧
    (K.family.preglue b R hR).nativeChart.sectionMap (K.family.correction b R hR) = 0 ∧
    ‖K.family.correction b R hR‖ ≤ K.family.constant * Real.exp (-(K.family.rate * R)) ∧
    ∀ y ∈ closedBall (0 : StripW1p δ (K.family.preglue b R hR).nativeChart.planes 4) K.family.radius,
      y ∈ (K.family.inverse b R hR).range →
      (K.family.preglue b R hR).nativeChart.sectionMap y = 0 → y = K.family.correction b R hR :=
  ⟨K.closedBall_subset_region b R hR, K.correction_mem_closedBall b R hR, K.correction_mem_region b R hR,
    K.correction_mem_range b R hR, K.sectionMap_correction b R hR, K.norm_correction_le b R hR,
    K.correction_unique b R hR⟩

/-- The zero lies in the two-phase slice. -/
example (b : B) (R : ℝ) (hR : K.family.threshold ≤ R) :
    K.family.correction b R hR ∈ C.slice b ⟨R, K.source_start_le.trans hR⟩ :=
  K.correction_mem_slice b R hR

/-- The carried point is `(g♯_{a,R})⁻¹ Θ_R⁻¹ x_{b,R}`, i.e. `carry` is the published identification `Θ_R g♯_{a,R}`
read after `Θ_a`. -/
example (b : B) (a : Ici S.start) (R : (S.weightedGauge b a).neighborhood)
    (x : StripW1p δ (twistedPlanes (allStageRetainedFrames G φ hw b)
      (neckRayInclusion G φ (allStageRetainedFrames G φ hw b) (S.start_mem b) a)) 4) :
    carry S b a R x =
      S.sourceIdentification b a R (literalSourceTwist (allStageRetainedFrames G φ hw b)
        (neckRayInclusion G φ (allStageRetainedFrames G φ hw b) (S.start_mem b) a) x) :=
  carry_apply S b a R x

/-- **Neck continuity**: for every member and every base neck `a ≥ N`, the carried zeros depend continuously on `R`
near `a` (on the gauge neighbourhood of `a`, intersected with `R ≥ N`). -/
example (b : B) (a : Ici S.start) (ha : K.family.threshold ≤ a.val) :
    Continuous (fun R : {R : (S.weightedGauge b a).neighborhood // K.family.threshold ≤ R.val.val} ↦
      (carry S b a R.1).symm (K.family.correction b R.1.val.val R.2)) :=
  K.continuous_carried b a ha

/-- `C` is an instance of the general family, so the recovery theorems of every general family apply to it; e.g. the
literal native recovery of its zeros. -/
example (b : B) (R : ℝ) (hR : K.family.threshold ≤ R) :
    (K.family.nativeStrip b R hR).map = (K.family.preglue b R hR).nativeChart.map (K.family.correction b R hR) :=
  K.family.nativeStrip_map b R hR

/-- A later threshold restricts the same inverses and zeros. -/
example {N' : ℝ} (hN : K.family.threshold ≤ N') (b : B) (R : ℝ) (hR : N' ≤ R) :
    (K.later hN).family.threshold = N' ∧
    (K.later hN).family.inverse b R hR = K.family.inverse b R (hN.trans hR) ∧
    (K.later hN).family.correction b R hR = K.family.correction b R (hN.trans hR) :=
  ⟨K.later_threshold hN, K.later_inverse hN b R hR, K.later_correction hN b R hR⟩

end Clauses

/-- **The closing theorem** with no hypothesis beyond those of the published input theorems. -/
example {rate cap : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (hcap : BaseModelWeightCap G φ ε cap) (hcapδ : δ < cap)
    (S : AllStageTwistedSourceThreshold G φ hw) (C : AllStagePhysicalPhaseSlices G φ hw S) :
    Nonempty (StageCoherentCorrectionFamily S C) :=
  nonempty_stageCoherentCorrectionFamily hPacket hreg hcap hcapδ S C

example {rate cap : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (hcap : BaseModelWeightCap G φ ε cap) (hcapδ : δ < cap) :
    ∃ (S : AllStageTwistedSourceThreshold G φ hw) (C : AllStagePhysicalPhaseSlices G φ hw S),
      Nonempty (StageCoherentCorrectionFamily S C) :=
  exists_slices_stageCoherentCorrectionFamily hPacket hreg hcap hcapδ

/-- The general form from the slice inverses, with finiteness of the carrier. -/
example (S : AllStageTwistedSourceThreshold G φ hw) (C : AllStagePhysicalPhaseSlices G φ hw S)
    (hFin : Finite B) (A : AllStagePhaseSliceInverse G φ hw S C) :
    Nonempty (StageCoherentCorrectionFamily S C) :=
  nonempty_stageCoherentCorrectionFamily_of_inverse hFin A

end JainFirst.Unconditional.StageCoherentCorrections.Audit

/-! ## Axioms of every public theorem -/

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.carry_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.carry_apply

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.carry_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.carry_symm_apply

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.norm_carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.norm_carry

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.laterFamily_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.laterFamily_inverse

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.laterFamily_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.laterFamily_correction

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.closedBall_subset_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.closedBall_subset_region

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.derivative_comp_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.derivative_comp_inverse

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.norm_inverse_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.norm_inverse_le

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.correction_mem_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.correction_mem_closedBall

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.correction_mem_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.correction_mem_region

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.correction_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.correction_mem_range

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.sectionMap_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.sectionMap_correction

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.norm_correction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.norm_correction_le

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.correction_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.correction_unique

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.inverse_mem_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.inverse_mem_slice

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.correction_mem_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.correction_mem_slice

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.derivative_injOn_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.derivative_injOn_slice

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.inverse_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.inverse_unique

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.later_inverse_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.later_inverse_range

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.continuous_carried_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.continuous_carried_later

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.later_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.later_threshold

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.later_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.later_inverse

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.later_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.later_correction

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.exists_uniformCylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.exists_uniformCylinder

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.continuous_norm_intoLiteral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.continuous_norm_intoLiteral

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.continuousAt_cylinderEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.continuousAt_cylinderEquation

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.pulledRestoredEquation_eq_cylinderEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.pulledRestoredEquation_eq_cylinderEquation

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.mem_restoredParameterDomain_of_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.mem_restoredParameterDomain_of_value

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.continuousAt_ordinaryRestoredParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.continuousAt_ordinaryRestoredParameter

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.continuousAt_pulledRestoredEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.continuousAt_pulledRestoredEquation

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.norm_gaugedTwistedValue_base_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.norm_gaugedTwistedValue_base_le

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.exists_member_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.exists_member_error

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.nonempty_coherentMember' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.nonempty_coherentMember

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.norm_literalSourceTwist_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.norm_literalSourceTwist_symm

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.norm_literalTargetTwist_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.norm_literalTargetTwist_symm

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.norm_carry_base_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.norm_carry_base_symm

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.continuous_baseNb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.continuous_baseNb

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.continuous_baseReader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.continuous_baseReader

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.norm_baseG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.norm_baseG

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.norm_baseG_symm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.norm_baseG_symm_le

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseQ_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseQ_spec

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseQ_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseQ_norm

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseRemainder_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseRemainder_eq

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseQuadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseQuadratic

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseLambda_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseLambda_apply

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.continuous_baseLambda' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.continuous_baseLambda

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.phaseMap_eq_zero_of_mem_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.phaseMap_eq_zero_of_mem_slice

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseLambda_symm_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseLambda_symm_Q

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseG_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseG_mem_range

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseZero_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseZero_spec

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.norm_baseZero_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.norm_baseZero_lt

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseLambda_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseLambda_surjective

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.continuous_basePsi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.continuous_basePsi

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseSection_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.baseSection_eq

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.base_equation_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.base_equation_continuousAt

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.base_carried_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.base_carried_continuousAt

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.ambientZero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.ambientZero_of_le

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.ambientZero_eq_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.ambientZero_eq_forward

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.continuousWithinAt_ambientZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.continuousWithinAt_ambientZero

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.continuousOn_ambientZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.continuousOn_ambientZero

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.continuous_carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.continuous_carried

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.nonempty_stageCoherentCorrectionFamily_of_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.nonempty_stageCoherentCorrectionFamily_of_inverse

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.nonempty_stageCoherentCorrectionFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.nonempty_stageCoherentCorrectionFamily

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.exists_slices_stageCoherentCorrectionFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.exists_slices_stageCoherentCorrectionFamily
