module

public import JainFirst.Unconditional.TrineCoherentCorrections.Main

/-!
# Audit of the coherent local-S correction family

Every public theorem of `JainFirst/Unconditional/TrineCoherentCorrections/` depends only on the three
standard axioms (enforced by `#guard_msgs`). The `example`s read each clause of the recorded statement of
`strip-gluing--trine-coherent-corrections` off the fields of the family, and show the closing theorems
with no hypothesis beyond the premise (and, in the general form, the hypotheses of the proved theorems
they apply).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.TrineCoherentCorrections.Audit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  JainFirst.Unconditional.TrineCoherentCorrections JainFirst.Pairwise.NativeBaseStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Y" => StripLp (E := TrineArcFibre) 4
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Clauses

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  (C : TrineCoherentCorrectionFamily A hδ Csl)

/-- One radius `ρ > 0`, one bound `M > 0` and one neck `N`, common to the complete finite carrier, past the
start of the ray of the source identifications, of the original family and of the slices. -/
example : 0 < C.radius ∧ 0 < C.bound ∧ A.parameter_neck ≤ C.neck ∧
    (∀ b, (A.source_data b).neck ≤ C.neck) ∧ A.neck ≤ C.neck ∧ (∀ b, (Csl b).neck ≤ C.neck) :=
  ⟨C.radius_pos, C.bound_pos, C.parameter_neck_le, C.source_neck_le, C.original_neck_le,
    C.slice_neck_le⟩

/-- The original offset of the original packet, with the original rate and offset constant `K`. -/
example (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    IsOriginalOffset (A.branches b).inverse ℓ (originalOffset A b ℓ (C.original_neck_le.trans h)) ∧
      ‖originalOffset A b ℓ (C.original_neck_le.trans h)‖ ≤
        A.error_constant * Real.exp (-(rate * ℓ)) :=
  ⟨C.offset_isOriginal b ℓ h, norm_originalOffset_le A b ℓ _⟩

/-- The right inverse of `uniform-right-inverse--trine-phase-slice` at the original packet: a right inverse
of the centre derivative, with range in (in fact equal to) the two-phase slice and norm at most `M`. -/
example (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    (centreDerivative (A.branches b).inverse
      (originalPacket A b ℓ (C.original_neck_le.trans h))).comp (C.right_inverse b ℓ h) =
        ContinuousLinearMap.id ℝ Y ∧
      (∀ y : Y, C.right_inverse b ℓ h y ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ) ∧
      (C.right_inverse b ℓ h).range = twoPhaseSlice (A.branches b).inverse (Csl b) ℓ ∧
      ‖C.right_inverse b ℓ h‖ ≤ C.bound :=
  ⟨C.inverse_eq b ℓ h, C.right_inverse_mem_slice b ℓ h, C.inverse_range b ℓ h, C.inverse_norm b ℓ h⟩

/-- The zero `x_{b,ℓ}` of the original completed offset section with its original offset: in the closed
ball of radius `ρ`, in the coordinate region of the tube, in the range of the inverse, with
`‖x_{b,ℓ}‖ ≤ 2 M K e^{-rate ℓ}`. -/
example (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    offsetSection (A.branches b).inverse (originalPacket A b ℓ (C.original_neck_le.trans h))
        (originalOffset A b ℓ (C.original_neck_le.trans h)) (C.correction b ℓ h) = 0 ∧
      C.correction b ℓ h ∈ closedBall (0 : Source (A.branches b).inverse ℓ) C.radius ∧
      C.correction b ℓ h ∈ (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.region ∧
      C.correction b ℓ h ∈ (C.right_inverse b ℓ h).range ∧
      ‖C.correction b ℓ h‖ ≤ (2 * C.bound * A.error_constant) * Real.exp (-(rate * ℓ)) :=
  ⟨C.equation_zero b ℓ h, C.correction_mem b ℓ h, C.correction_region b ℓ h,
    C.correction_range b ℓ h, C.correction_norm b ℓ h⟩

/-- `x_{b,ℓ}` is the only zero of the section in the ball and the range. -/
example (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    ∀ y ∈ closedBall (0 : Source (A.branches b).inverse ℓ) C.radius,
      y ∈ (C.right_inverse b ℓ h).range →
      offsetSection (A.branches b).inverse (originalPacket A b ℓ (C.original_neck_le.trans h))
        (originalOffset A b ℓ (C.original_neck_le.trans h)) y = 0 →
      y = C.correction b ℓ h :=
  C.unique_in_range b ℓ h

/-- For every member and every base neck `a ≥ N`, the zeros carried to the fixed source of `a` by the
source identifications depend continuously on `ℓ` on the gauge neighbourhood of `a` (within the ray). -/
example (b : TrineHeightBrokenConfigurations D) (a : Ici (A.source_data b).neck)
    (ha : C.neck ≤ (a : ℝ)) :
    Continuous (fun ℓ : {ℓ : ((A.source_data b).gauges a).neighborhood //
        C.neck ≤ ((ℓ.1 : Ici (A.source_data b).neck) : ℝ)} ↦
      ((A.source_data b).sourceEquiv hδ a ℓ.1).symm
        (C.correction b ((ℓ.1 : Ici (A.source_data b).neck) : ℝ) ℓ.2)) :=
  C.continuous_carried b a ha

end Clauses

/-- The closing theorem at the selected datum: the premise is the only hypothesis beyond the witnesses
of `originalLocalPacket_selector`. -/
example (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {rate δ : ℝ} (hrate : 0 < rate) (hδ : 0 < δ)
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate)
    (Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ.le)
    (hInv : UniformSliceInverseAtOriginalPackets A hδ.le Csl) :
    Nonempty (TrineCoherentCorrectionFamily A hδ.le Csl) :=
  exists_trineCoherentCorrectionFamily_of_originalLocalPacket ε hε hπ hrate hδ F a hPacket A Csl hInv

/-- The three forms of the premise imply one another in the order isomorphism → inverse → original
packets. -/
example {D : StripData trineProductForm} {δ rate : ℝ}
    (A : TrineHeightSourceGluingFiniteFamilyData D δ rate) (hδ : 0 ≤ δ)
    (Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ) :
    (UniformSliceIsomorphism A hδ Csl → UniformSliceInverse A hδ Csl) ∧
      (UniformSliceInverse A hδ Csl → UniformSliceInverseAtOriginalPackets A hδ Csl) :=
  ⟨fun h ↦ h.uniformSliceInverse, fun h ↦ h.atOriginalPackets⟩

end JainFirst.Unconditional.TrineCoherentCorrections.Audit

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.isOriginalOffset_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.isOriginalOffset_unique

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.originalOffset_isOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.originalOffset_isOriginal

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.norm_originalOffset_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.norm_originalOffset_le

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.sliceInverse_of_sliceIsomorphism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.sliceInverse_of_sliceIsomorphism

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.UniformSliceIsomorphism.uniformSliceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.UniformSliceIsomorphism.uniformSliceInverse

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.UniformSliceInverse.atOriginalPackets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.UniformSliceInverse.atOriginalPackets

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.range_eq_twoPhaseSlice_of_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.range_eq_twoPhaseSlice_of_injOn

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.right_inverse_mem_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.right_inverse_mem_slice

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.source_neck_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.source_neck_le

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.offset_isOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.offset_isOriginal

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.norm_sub_le_of_sliceZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.norm_sub_le_of_sliceZero

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.continuousAt_symm_sliceZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.continuousAt_symm_sliceZero

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.exists_originalOffset_of_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.exists_originalOffset_of_packet

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.remainder_spatialOffsetSection_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.remainder_spatialOffsetSection_sub_le

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.exists_memberNewtonBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.exists_memberNewtonBounds

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.exists_sliceZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.exists_sliceZero

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.exists_trineCoherentPreFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.exists_trineCoherentPreFamily

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.surjective_prod_of_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.surjective_prod_of_linearIndependent

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.ambientZero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.ambientZero_of_le

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.right_inverse_mem_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.right_inverse_mem_slice

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuous_baseNb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuous_baseNb

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuous_readerFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuous_readerFamily

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuous_baseReader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuous_baseReader

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.norm_baseG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.norm_baseG

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuous_baseInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuous_baseInv

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.norm_baseG_symm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.norm_baseG_symm_le

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseSet_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseSet_neck

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseSet_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseSet_original

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuous_baseLambda' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuous_baseLambda

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseLambda_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseLambda_apply

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.mem_twoPhaseSlice_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.mem_twoPhaseSlice_iff

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseLambda_symm_right_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseLambda_symm_right_inverse

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseG_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseG_mem_range

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseIndependent

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseProd_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseProd_surjective

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseLambda_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseLambda_surjective

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseQ_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseQ_spec

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseQ_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseQ_norm

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseZero_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseZero_spec

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseQuadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseQuadratic

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseG_basePoint_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseG_basePoint_symm

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.isOpen_baseVicinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.isOpen_baseVicinity

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.basePacket_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.basePacket_eq

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseOffset_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseOffset_eq

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseOffset_isOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseOffset_isOriginal

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuous_basePhi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuous_basePhi

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseSection_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.baseSection_eq

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.norm_base_symm_zero_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.norm_base_symm_zero_lt

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.base_equation_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.base_equation_continuousAt

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.base_carried_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.base_carried_continuousAt

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.ambientZero_eq_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.ambientZero_eq_forward

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuousWithinAt_ambientZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuousWithinAt_ambientZero

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuousOn_ambientZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuousOn_ambientZero

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuous_carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentPreFamily.continuous_carried

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.exists_trineCoherentCorrectionFamily_of_originalPackets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.exists_trineCoherentCorrectionFamily_of_originalPackets

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.exists_trineCoherentCorrectionFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.exists_trineCoherentCorrectionFamily

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.exists_trineCoherentCorrectionFamily_of_isomorphism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.exists_trineCoherentCorrectionFamily_of_isomorphism

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.exists_slices_trineCoherentCorrectionFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.exists_slices_trineCoherentCorrectionFamily

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.finite_brokenConfigurations_of_originalLocalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.finite_brokenConfigurations_of_originalLocalPacket

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.exists_trineCoherentCorrectionFamily_of_originalLocalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.exists_trineCoherentCorrectionFamily_of_originalLocalPacket

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.exists_slices_trineCoherentCorrectionFamily_of_originalLocalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.exists_slices_trineCoherentCorrectionFamily_of_originalLocalPacket
