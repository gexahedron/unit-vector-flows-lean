module

public import JainFirst.Unconditional.TrineCoherentCorrections.Regional

/-!
# Audit of the regional adapter of the coherent family

Enforced axiom checks for the public theorems of `Regional.lean`, and `example`s showing that the adapter
needs no hypothesis beyond the family itself and, for the envelope, the positive rate.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.TrineCoherentCorrections.RegionalAudit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices JainFirst.Unconditional.TrineCoherentCorrections

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  (C : TrineCoherentCorrectionFamily A hδ Csl)

/-- The regional family of `C`, its neck, envelope and zeros: no hypothesis beyond `0 < rate`. -/
example (hrate : 0 < rate) :
    (C.toRegionalFamily hrate).neck = C.neck ∧
      (∀ ℓ, (C.toRegionalFamily hrate).bound ℓ =
        (2 * C.bound * A.error_constant) * Real.exp (-(rate * ℓ))) ∧
      ∀ b ℓ (h : C.neck ≤ ℓ), ((C.toRegionalFamily hrate).zeros b ℓ h).correction =
        C.correction b ℓ h :=
  ⟨C.toRegionalFamily_neck hrate, C.toRegionalFamily_bound hrate,
    fun b ℓ h ↦ C.regionalZero_correction b ℓ h⟩

/-- The norm envelope of the regional family is `C`'s estimate `‖x‖ ≤ 2 M K e^{-rate ℓ}`. -/
example (hrate : 0 < rate) (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    ‖((C.toRegionalFamily hrate).zeros b ℓ h).correction‖ ≤
      (C.toRegionalFamily hrate).bound ℓ :=
  (C.toRegionalFamily hrate).norm_le b ℓ h

end JainFirst.Unconditional.TrineCoherentCorrections.RegionalAudit

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.regionalZero_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.regionalZero_correction

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.regionalZero_tube_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.regionalZero_tube_data

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.regionalZero_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.regionalZero_offset

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.regionalZero_physicalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.regionalZero_physicalMap

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.toRegionalFamily_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.toRegionalFamily_neck

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.toRegionalFamily_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.toRegionalFamily_bound

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.toRegionalFamily_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.toRegionalFamily_branches

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.toRegionalFamily_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.toRegionalFamily_zeros

/-- info: 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.toRegionalFamily_recoveredStrip_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.toRegionalFamily_recoveredStrip_map
