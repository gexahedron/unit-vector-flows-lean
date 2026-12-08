module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.Trine
import all JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.TrineCarrier

/-! Every original positive unary face in every fixed integral class
fibre has both actual native broken-end acceptance clauses. This is
only the broken part; stationary disc ends are not asserted here. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Analysis
open JainFirst.Pairwise JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.TrineCoherentCorrections
open JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Unconditional.BrokenEndAcceptance

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Trine

variable {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  {A : TrineHeightSourceGluingFiniteFamilyData (F.data aL) δ rate} {hδ : 0 < δ}
  {Csl : ∀ b,TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ.le}
  {C : TrineCoherentCorrectionFamily A hδ.le Csl}
  (K : NativeTrineCoherentCollar.CollarFamily C hδ)
  (d : PolygonDomain 1)
  (J : Bool → SmoothAlmostComplexStructure
    (ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) TrineProduct)
  (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))

local notation "DG" => NativeRetainedUnaryGeometry.Trine.geometry F aL
local notation "Mark" => NativeRetainedUnaryGeometry.Trine.markedStripData F aL

/-- The native acceptance at one fixed retained gap function and one
actual local-S positive face package. -/
def TrinePositiveFibreAcceptanceAtGap
    (gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ)
    (p : TrinePositiveFacePackage F aL) : Prop :=
  let i := p.1
  let o := p.2.1
  let f := p.2.2
  let X := (![false,true] : Fin 2 → Bool)
  let xs := unaryInputs DG false true i
  let b := positiveFaceBuilding DG J X xs o (unaryComponentStable_of_markedStripData Mark) f
  NativeEndGluingAcceptance DG J X xs o B trineArcBrane 4 δ (min (gap i) (gap o)) b

include K in
/-- The same original selected trine gap function serves all complete
exterior paths, all integral classes and all actual positive faces of the
fixed local datum. No subsequent face chooses a new gap. -/
theorem trine_allExterior_nativeBrokenEndAcceptance
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL) (hRate : 0 < rate) :
    ∃ gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ,
      PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
        (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap ∧
      ∀ (B' : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))
        (f : {p : TrinePositiveFacePackage F aL // trinePositiveFacePackageClass F aL p = B'}),
        ∃ b : TrineHeightBrokenConfigurations (F.data aL),
          trinePositiveFaceOfCarrier F aL d b = f.val ∧
          TrinePositiveFibreAcceptanceAtGap (δ := δ) J B' gap f.val := by
  obtain ⟨gap,hGap,_⟩ := originalLocalPacket_nativeFields ε hε hπ rate δ F aL hPacket
  refine ⟨gap,hGap,?_⟩
  intro B f
  obtain ⟨b,hb⟩ := trinePositiveFaceOfCarrier_class_surjective F aL d B f
  have hf : trinePositiveFaceOfCarrier F aL d b.val = f.val := congrArg Subtype.val hb
  refine ⟨b.val,hf,?_⟩
  rw [← hf]
  exact trine_carrier_nativeBrokenEndAcceptance_at_gap K b.val d J hPacket hRate B b.property gap hGap

/-- Local-S acceptance on the original relative class and both actual
exterior paths, retaining the selected fixed two-sided spectral gap. -/
def TrinePositiveFibreAcceptance (p : TrinePositiveFacePackage F aL) : Prop :=
  let i := p.1
  let o := p.2.1
  let f := p.2.2
  let X := (![false,true] : Fin 2 → Bool)
  let xs := unaryInputs DG false true i
  let b := positiveFaceBuilding DG J X xs o (unaryComponentStable_of_markedStripData Mark) f
  ∃ gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ,
    PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap ∧
    NativeEndGluingAcceptance DG J X xs o B trineArcBrane 4 δ (min (gap i) (gap o)) b

include K in
/-- Every actual local-S positive class-fibre face has native acceptance
on the same original trine collar, with no other representative chosen. -/
theorem trine_allPositive_nativeBrokenEndAcceptance
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL) (hRate : 0 < rate)
    (f : {p : TrinePositiveFacePackage F aL // trinePositiveFacePackageClass F aL p = B}) :
    ∃ b : TrineHeightBrokenConfigurations (F.data aL),
      trinePositiveFaceOfCarrier F aL d b = f.val ∧
      TrinePositiveFibreAcceptance (δ := δ) J B f.val := by
  obtain ⟨gap,hGap,hAll⟩ :=
    trine_allExterior_nativeBrokenEndAcceptance K d J hPacket hRate
  obtain ⟨b,hface,hAcceptance⟩ := hAll B f
  exact ⟨b,hface,gap,hGap,hAcceptance⟩

end Trine

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_allPositive_nativeBrokenEndAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_allPositive_nativeBrokenEndAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_allExterior_nativeBrokenEndAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_allExterior_nativeBrokenEndAcceptance
