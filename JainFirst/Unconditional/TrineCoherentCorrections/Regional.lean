module

public import JainFirst.Unconditional.TrineCoherentCorrections.Main
public import JainFirst.Pairwise.NativeTrineRegionalFamilyFinite
public import JainFirst.Pairwise.NativeTrineRegionalFamilyValues

/-!
# Forgetting the coherent family into the regional-zero interface

A forgetful adapter from the once-selected coherent local-S correction family
`C : TrineCoherentCorrectionFamily A hδ Csl` to the source-reviewed regional interface
(`TrineRegionalZeroData`, `TrineRegionalFamilyData`; handoff note
`blueprint/evidence/native-trine-regional-coherent-handoff.md`, sections 1 and 3).

Nothing is chosen here: no Newton step, no new zero, packet or offset. Each regional zero copies the six
fields of the same zero of `C` (its original packet, original offset, the offset identity, the selected
correction, its region membership and its equation). The regional family keeps, for every member of the
complete carrier, the same original `left`, `right`, `splice` and geometric `inverse` of `A.branches b`
(rebuilt field by field, because the branch type of `A` carries further fields), the neck `C.neck`, the
envelope `ℓ ↦ (2 M K) e^{-rate ℓ}` with `M = C.bound`, `K = A.error_constant`, and the estimate
`C.correction_norm`. The phase, uniqueness, inverse-range and neck-continuity witnesses stay on `C`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.TrineCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ rate : ℝ}

/-- The original geometric branch of member `b` of `A`, with only the fields of the regional interface:
the same `left`, `right`, `splice` and `inverse`. -/
def regionalBranch (A : TrineHeightSourceGluingFiniteFamilyData D δ rate)
    (b : TrineHeightBrokenConfigurations D) : TrineRegionalBranchData δ b where
  left := (A.branches b).left
  right := (A.branches b).right
  splice := (A.branches b).splice
  inverse := (A.branches b).inverse

namespace TrineCoherentCorrectionFamily

variable {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  (C : TrineCoherentCorrectionFamily A hδ Csl)

/-- The regional zero of member `b` at neck `ℓ`: the six fields of the same zero of `C`. -/
def regionalZero (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    TrineRegionalZeroData (A.branches b).left (A.branches b).right (A.branches b).splice.chart
      (A.branches b).splice.planes (A.branches b).inverse ℓ where
  tube_data := originalPacket A b ℓ (C.original_neck_le.trans h)
  offset := originalOffset A b ℓ (C.original_neck_le.trans h)
  offset_eq := C.offset_isOriginal b ℓ h
  correction := C.correction b ℓ h
  correction_region := C.correction_region b ℓ h
  equation_zero := C.equation_zero b ℓ h

/-- The regional family of `C` on the complete carrier (only the positive rate is added, for the
envelope to tend to zero). -/
def toRegionalFamily (hrate : 0 < rate) : TrineRegionalFamilyData D δ where
  branches := regionalBranch A
  neck := C.neck
  bound := fun ℓ ↦ (2 * C.bound * A.error_constant) * Real.exp (-(rate * ℓ))
  bound_tendsto_zero :=
    trineRegional_exponential_bound_tendsto_zero (2 * C.bound * A.error_constant) hrate
  zeros := C.regionalZero
  norm_le := C.correction_norm

/-! ## Nothing was re-chosen -/

theorem regionalZero_correction (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
    (h : C.neck ≤ ℓ) : (C.regionalZero b ℓ h).correction = C.correction b ℓ h := rfl

theorem regionalZero_tube_data (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
    (h : C.neck ≤ ℓ) :
    (C.regionalZero b ℓ h).tube_data = originalPacket A b ℓ (C.original_neck_le.trans h) := rfl

theorem regionalZero_offset (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
    (h : C.neck ≤ ℓ) :
    (C.regionalZero b ℓ h).offset = originalOffset A b ℓ (C.original_neck_le.trans h) := rfl

/-- The literal physical map of the regional zero is that of the original packet at the selected state. -/
theorem regionalZero_physicalMap (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
    (h : C.neck ≤ ℓ) :
    (C.regionalZero b ℓ h).physicalMap =
      (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.map (C.correction b ℓ h) := rfl

theorem toRegionalFamily_neck (hrate : 0 < rate) : (C.toRegionalFamily hrate).neck = C.neck := rfl

theorem toRegionalFamily_bound (hrate : 0 < rate) (ℓ : ℝ) :
    (C.toRegionalFamily hrate).bound ℓ =
      (2 * C.bound * A.error_constant) * Real.exp (-(rate * ℓ)) := rfl

theorem toRegionalFamily_branches (hrate : 0 < rate) (b : TrineHeightBrokenConfigurations D) :
    ((C.toRegionalFamily hrate).branches b).left = (A.branches b).left ∧
      ((C.toRegionalFamily hrate).branches b).right = (A.branches b).right ∧
      ((C.toRegionalFamily hrate).branches b).splice = (A.branches b).splice ∧
      ((C.toRegionalFamily hrate).branches b).inverse = (A.branches b).inverse :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem toRegionalFamily_zeros (hrate : 0 < rate) (b : TrineHeightBrokenConfigurations D)
    (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    (C.toRegionalFamily hrate).zeros b ℓ h = C.regionalZero b ℓ h := rfl

/-- The native recovery of the regional family has exactly the physical map of the zero of `C`. -/
theorem toRegionalFamily_recoveredStrip_map (hrate : 0 < rate) (hδ' : 0 < δ)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    ((C.toRegionalFamily hrate).recoveredStrip hδ' b ℓ h).map =
      (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.map (C.correction b ℓ h) :=
  (C.toRegionalFamily hrate).recoveredStrip_map hδ' b ℓ h

end TrineCoherentCorrectionFamily

end JainFirst.Unconditional.TrineCoherentCorrections
