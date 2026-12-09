module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.TrinePaper
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.LengthConsumer
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.AssembledPositiveFaceReadback
import all JainFirst.NativeInterface.V2.Rigid

/-! The original positive local-S faces satisfy the native end and
one-dimensional gluing clauses of the actual assembled compactification.
This does not assign any stationary-disc collar. -/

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
open JainFirst.Unconditional.Gluing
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

local notation "DG" => NativeRetainedUnaryGeometry.Trine.geometry F aL
local notation "Mark" => NativeRetainedUnaryGeometry.Trine.markedStripData F aL

local notation "Lbl" => (![false,true] : Fin 2 → Bool)
local notation "Chord" => HamiltonianChord (F.data aL) globalTrine globalEquators
local notation "hUnary" => unaryComponentStable_of_markedStripData Mark

include K d in
/-- The positive local-S arm of the exact compactification gluing obligation.
The original packet supplies one gap for all exterior paths and class fibres.
The assigned full building is the one in the assembled native compactification,
not a new assignment or a stationary/disc case. -/
theorem trine_positive_native_end_and_gluingAtFace
    [hNonempty : Nonempty (FullBuilding (NativeRetainedUnaryGeometry.Trine.geometry F aL) J)]
    (μ : ∀ a, DiscClass ((stripLabels globalTrine globalEquators) a) → ℤ)
    (stat : ∀ n (X : Fin (n + 1) → Bool)
      (x : ∀ i : Fin n, (NativeRetainedUnaryGeometry.Trine.geometry F aL).Generators (X i.castSucc) (X i.succ))
      (z : (NativeRetainedUnaryGeometry.Trine.geometry F aL).Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles (NativeRetainedUnaryGeometry.Trine.geometry F aL) J μ n X x z →
        FullBuilding (NativeRetainedUnaryGeometry.Trine.geometry F aL) J)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL) (hRate : 0 < rate) :
    ∃ gap : Chord → ℝ,
      PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
        (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap ∧
      ∀ (input output : Chord)
        (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))
        (f : FacesOfClass DG J μ Lbl (unaryInputs DG false true input) output B)
        (p : Floer.V2.PositiveBroken DG Lbl (unaryInputs DG false true input) output),
        f.val = Sum.inl p →
          NativeEndGluingAcceptance DG J Lbl (unaryInputs DG false true input) output B
            trineArcBrane 4 δ (min (gap input) (gap output))
            ((assembledFaceBuildings DG J μ hUnary stat).toFull 1 Lbl (unaryInputs DG false true input) output B
              (compactificationFace DG J μ Lbl (unaryInputs DG false true input) output B f)) ∧
          GluingAtFace (assembledFaceBuildings DG J μ hUnary stat) f := by
  obtain ⟨gap,hGap,hAll⟩ := trine_allExterior_nativeBrokenEndAcceptance K d J hPacket hRate
  refine ⟨gap,hGap,?_⟩
  intro input output B f p hf
  let xs := unaryInputs DG false true input
  obtain ⟨hClass,hSame⟩ :=
    assembled_positive_actual_face_readback (D := DG) (J := J) (μ := μ) hUnary stat f p hf
  let pkg : TrinePositiveFacePackage F aL := ⟨input,output,p⟩
  have hPkg : trinePositiveFacePackageClass F aL pkg = B := hClass
  obtain ⟨_,_,hAccept⟩ := hAll B ⟨pkg,hPkg⟩
  let accepts : FullBuilding DG J → Prop :=
    NativeEndGluingAcceptance DG J Lbl xs output B
      trineArcBrane 4 δ (min (gap input) (gap output))
  have hAtPositive : accepts (positiveFaceBuilding DG J Lbl xs output hUnary p) := hAccept
  have hNative := (congrArg accepts hSame).mpr hAtPositive
  exact ⟨hNative,gluingAtFace_of_nativeEndGluingAcceptance
    (assembledFaceBuildings DG J μ hUnary stat) f hNative⟩


end Trine

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_positive_native_end_and_gluingAtFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_positive_native_end_and_gluingAtFace
