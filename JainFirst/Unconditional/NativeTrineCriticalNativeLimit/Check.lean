module

public import JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Main

/-! Expanded producer consumer: the original P is a fixed parameter throughout.
This does not identify an arbitrary already supplied FullConverges limit. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Check

open Floer Floer.V4 NativeInterface.V2 StripCompactness
open _root_.JainFirst.Pairwise.TrineAmbient NativeRetainedUnaryGeometry
open DiscFaceBuildings

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters)

local notation "Dₜ" => Trine.geometry F aL
local notation "Jₜ" => Trine.boundaryStructure
local notation "μₜ" => Trine.boundaryMaslov

/-- The actual fixed physical witness and disc give the original native
full relation to the shared canonical assignment. The returned witnesses
also expose every along-gauge clause and the fixed full external assignment. -/
theorem literal_physical_witness_native_limit
    (hε : 0 < ε) (hπ : ε < Real.pi)
    {input output : (Dₜ).Generators false true}
    (U : ℕ → (Dₜ).Configurations ![false, true] (unaryInputs Dₜ false true input) output)
    (P : TrineHeightCriticalBoundaryProfile
      (fun n ↦ (Trine.toStrip F aL input output (U n)).val))
    {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion upper P.point (2 * Real.pi))
    (d : HolomorphicDisc triangleModel (if upper then globalEquators else globalTrine)
      ((F.data aL).complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) :
    ∃ (face : Floer.V2.StationaryBubbleAt Dₜ Jₜ μₜ false true input output)
      (representative : FaceRep face),
      CriticalNativeLimit F aL U P w d face representative ∧
      FullConverges Dₜ Jₜ ![false, true] (unaryInputs Dₜ false true input) output
        (fun n ↦ U (P.subsequence (w.sub n)))
        (trineDiscFaceBuilding F aL 1 ![false, true]
          (unaryInputs Dₜ false true input) output (originalStationaryBubbles F aL face)) ∧
      (fun i : Fin 2 ↦ ((0 : Fin 2), i.val)) 0 = (0, 0) := by
  obtain ⟨face, representative, C⟩ := exists_criticalNativeLimit F aL U P w d hε hπ hd
  exact ⟨face, representative, C, C.full_converges, rfl⟩

/-- Applying the original physical-first-disc theorem directly to this P
keeps P itself fixed. The same chosen w and literal classified disc are then
used by every native convergence, energy, class and gauge clause. -/
theorem same_profile_classified_native_limit
    (hε : 0 < ε) (hπ : ε < Real.pi)
    {input output : (Dₜ).Generators false true}
    (U : ℕ → (Dₜ).Configurations ![false, true] (unaryInputs Dₜ false true input) output)
    (P : TrineHeightCriticalBoundaryProfile
      (fun n ↦ (Trine.toStrip F aL input output (U n)).val)) :
    ∃ (upper : Bool)
      (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion upper P.point (2 * Real.pi))
      (d : HolomorphicDisc triangleModel (if upper then globalEquators else globalTrine)
        ((F.data aL).complexStructure.freezeSmooth (if upper then 1 else 0)))
      (i : TrineNativeMinimalDiscIndex upper),
      w.component = Sum.inr d ∧ P.point.im = (if upper then 1 else 0) ∧
      d.val.Nonconstant ∧ d.val.area trineProductForm = 2 * Real.pi ∧
      trineNativeBoundaryMaslov upper d.val.relClass = 2 ∧
      d.val.relClass = trineNativeMinimalDiscClass upper i ∧
      ∃ (face : Floer.V2.StationaryBubbleAt Dₜ Jₜ μₜ false true input output)
        (representative : FaceRep face),
        CriticalNativeLimit F aL U P w d face representative ∧
        FullConverges Dₜ Jₜ ![false, true] (unaryInputs Dₜ false true input) output
          (fun n ↦ U (P.subsequence (w.sub n)))
          (trineDiscFaceBuilding F aL 1 ![false, true]
            (unaryInputs Dₜ false true input) output (originalStationaryBubbles F aL face)) ∧
      (fun i : Fin 2 ↦ ((0 : Fin 2), i.val)) 0 = (0, 0) := by
  obtain ⟨upper, w, hPoint, d, i, hd, hNon, hArea, hMaslov, hClass, _hBody⟩ :=
    P.exists_classifiedPhysicalFirstDisc hε hπ F aL
  obtain ⟨face, representative, C, hFull, hZero⟩ := literal_physical_witness_native_limit F aL hε hπ U P w d hd
  exact ⟨upper, w, d, i, hd, hPoint, hNon, hArea, hMaslov, hClass, face, representative, C, hFull, hZero⟩

end JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Check
