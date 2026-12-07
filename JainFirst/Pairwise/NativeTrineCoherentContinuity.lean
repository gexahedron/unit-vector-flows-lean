module

public import JainFirst.Unconditional.TrineCoherentCorrections.Regional
public import JainFirst.Pairwise.NativeTrineRegionalContinuityFamily

/-!
# Full-square continuity of the same coherent local-S correction family

The producer's `continuous_carried` is continuity on each original gauge
neighborhood intersected with the ray of `C`. A continuous subtype inclusion
restricts it to the gauge neighborhood in any later ray. The existing regional
readout theorem then gives continuity of the literal physical maps uniformly
on the full compactified square. The same native recoveries and, when supplied
with nonstationarity, their original translation classes are continuous too.

Every map uses `C.regionalZero`: the original packet and offset at the exact
selected correction of `C`. The same `A.source_data` gauges and the full
original tube radius are kept. There is no new coordinate-continuity premise,
packet choice, radius restriction, inverse estimate or PDE assumption.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.TrineCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.NativeInterface.V2 JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace TrineCoherentCorrectionFamily

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  (C : TrineCoherentCorrectionFamily A hδ Csl)

/-- The producer's fixed-source continuity, restricted to the same original
gauge neighborhood in an arbitrary later ray. -/
theorem continuous_regionalSourceCoordinates
    (b : TrineHeightBrokenConfigurations D) {N : ℝ} (hN : C.neck ≤ N) (a : Ici N) :
    Continuous ((A.source_data b).regionalSourceCoordinates hδ
      ((C.source_neck_le b).trans hN)
      (fun ℓ : Ici N ↦ C.regionalZero b (ℓ : ℝ) (hN.trans ℓ.property)) a) := by
  let S := A.source_data b
  have hS : S.neck ≤ N := (C.source_neck_le b).trans hN
  let j : S.regionalSourceNeighborhood hS a →
      {ℓ : (S.gauges (S.regionalRayInclusion hS a)).neighborhood //
        C.neck ≤ ((ℓ.1 : Ici S.neck) : ℝ)} :=
    fun ℓ ↦ ⟨S.regionalSourceParameter hS a ℓ, hN.trans ℓ.val.property⟩
  have hj : Continuous j :=
    (S.continuous_regionalSourceParameter hS a).subtype_mk _
  exact (C.continuous_carried b (S.regionalRayInclusion hS a)
    (hN.trans a.property)).comp hj

/-- The literal original packet map at the selected coherent correction is
continuous on the full compactified square, on any later neck ray. -/
theorem continuous_physicalMap
    (b : TrineHeightBrokenConfigurations D) {N : ℝ} (hN : C.neck ≤ N) :
    Continuous (fun ℓ : Ici N ↦
      (originalPacket A b (ℓ : ℝ) (C.original_neck_le.trans (hN.trans ℓ.property))).tube.map
        (C.correction b (ℓ : ℝ) (hN.trans ℓ.property))) :=
  (A.source_data b).continuous_regionalZero_physicalMap_on_ray hδ
    ((C.source_neck_le b).trans hN)
    (fun ℓ : Ici N ↦ C.regionalZero b (ℓ : ℝ) (hN.trans ℓ.property))
    (C.continuous_regionalSourceCoordinates b hN)

/-- The native recoveries of these exact coherent zeros are continuous in
the original strip topology induced by their entire compactified maps. -/
theorem continuous_recoveredStrip
    (hrate : 0 < rate) (hδ' : 0 < δ)
    (b : TrineHeightBrokenConfigurations D) {N : ℝ} (hN : C.neck ≤ N) :
    Continuous (fun ℓ : Ici N ↦
      (C.toRegionalFamily hrate).recoveredStrip hδ' b (ℓ : ℝ) (hN.trans ℓ.property)) := by
  exact (A.source_data b).continuous_regionalZero_recovery_on_ray hδ
    ((C.source_neck_le b).trans hN)
    (fun ℓ : Ici N ↦ C.regionalZero b (ℓ : ℝ) (hN.trans ℓ.property))
    (C.continuous_regionalSourceCoordinates b hN)
    (fun ℓ : Ici N ↦
      (C.toRegionalFamily hrate).recoveredStrip hδ' b (ℓ : ℝ) (hN.trans ℓ.property))
    (fun _ ↦ rfl)

/-- The same supplied nonstationarity witnesses give continuity of the same
coherent recoveries in the original native translation quotient. -/
theorem continuous_quotient
    (hrate : 0 < rate) (hδ' : 0 < δ)
    (b : TrineHeightBrokenConfigurations D) {N : ℝ} (hN : C.neck ≤ N)
    (hNonstationary : ∀ ℓ : Ici N,
      ((C.toRegionalFamily hrate).recoveredStrip hδ' b (ℓ : ℝ)
        (hN.trans ℓ.property)).Nonstationary) :
    Continuous (fun ℓ : Ici N ↦
      (C.toRegionalFamily hrate).quotient hδ' b (ℓ : ℝ) (hN.trans ℓ.property)
        (hNonstationary ℓ)) :=
  (isQuotientMap_stripPoint D b.1 b.2.1).continuous.comp
    ((C.continuous_recoveredStrip hrate hδ' b hN).subtype_mk hNonstationary)

end TrineCoherentCorrectionFamily

end JainFirst.Unconditional.TrineCoherentCorrections
