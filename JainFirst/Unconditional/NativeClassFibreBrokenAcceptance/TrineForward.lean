module

public import JainFirst.Unconditional.BrokenEndAcceptance.Trine
public import JainFirst.Unconditional.BrokenCollarFullConvergence.Trine
import all JainFirst.Unconditional.BrokenEndAcceptance.Trine
import all JainFirst.Unconditional.BrokenEndAcceptance.FibreCollar
import all JainFirst.Unconditional.BrokenCollarFullConvergence.Trine
import all JainFirst.Unconditional.NativeStripConvergence.Carriers

/-! Direct arbitrary native-sequence coverage and the literal forward
limit on the same original local-S collar. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Analysis JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.NativeBaseStage
open JainFirst.Unconditional.TrineCoherentCorrections
open JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Unconditional.BrokenEndAcceptance
open JainFirst.Unconditional.BrokenCollarFullConvergence

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 512

variable {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  {A : TrineHeightSourceGluingFiniteFamilyData (F.data aL) δ rate}
  {hδ : 0 ≤ δ} {hδ' : 0 < δ}
  {Csl : ∀ b,TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  {C : TrineCoherentCorrectionFamily A hδ Csl}
  (K : NativeTrineCoherentCollar.CollarFamily C hδ')
  (b : TrineHeightBrokenConfigurations (F.data aL))
  (d : PolygonDomain 1)
  (J : Bool → SmoothAlmostComplexStructure
    (ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) TrineProduct)

local notation "DG" => NativeRetainedUnaryGeometry.Trine.geometry F aL
local notation "Mark" => NativeRetainedUnaryGeometry.Trine.markedStripData F aL
local notation "Cl₋" => NativeRetainedUnaryGeometry.Trine.label_closed false
local notation "Cl₊" => NativeRetainedUnaryGeometry.Trine.label_closed true
local notation "X" => (![false,true] : Fin 2 → Bool)
local notation "xs" => unaryInputs DG false true b.1
local notation "face" => trineRetainedFace F aL b d
local notation "build" => positiveFaceBuilding DG J X xs b.2.1
  (unaryComponentStable_of_markedStripData Mark) face
variable (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))
  (hB : Floer.V2.positiveBrokenClass (NativeRetainedUnaryGeometry.Trine.geometry F aL)
    ![false,true] (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F aL) false true b.1)
    b.2.1 (trineRetainedFace F aL b d) = B)

local notation "Cl" => trineRetainedCollar K b d B hB

/-- The literal native lift on this exact local-S collar has full
convergence when its reciprocal-neck parameter tends to zero. -/
theorem trine_broken_actual_lift_forward
    (hRate : 0 < rate) (a : ℕ → Ioo (0 : ℝ) (1 / K.neck))
    (ha : Tendsto (fun i ↦ (a i).val) atTop (𝓝 (0 : ℝ))) :
    FullConverges DG J X xs b.2.1 ((Cl).native ∘ a) build := by

  have hMap (i : ℕ) :
      (unaryConfigurationStrip DG false true b.1 b.2.1 (Mark false true)
        ((Cl).native (a i))).val.map = (K.nativeStrip b (a i)).map :=
    trineClassFibreCollar_native_map (D := DG) (l₀ := false) (l₁ := true)
      K b rfl rfl rfl (Mark false true) d Cl₋ Cl₊ B hB (a i)
  exact fullConverges_trine_collar (D := DG) (J := J) (l₀ := false) (l₁ := true)
    rfl rfl rfl (Mark false true) (unaryComponentStable_of_markedStripData Mark)
    d b K hRate a ha ((Cl).native ∘ a) hMap

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_broken_actual_lift_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_broken_actual_lift_forward
