module

public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
public import JainFirst.Unconditional.NativeStripConvergence.Carriers
import all JainFirst.Unconditional.NativeStripConvergence.Carriers

/-! No positive class-fibre face is missed by the already selected
complete native broken-pair carriers. The dependent package records
the original stage and both entire exterior chord paths. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.StageGluing.BaseCorrection
open JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 512

section Trine

open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)

local notation "D" => geometry F aL
local notation "Chord" => HamiltonianChord (F.data aL) globalTrine globalEquators

/-- Actual positive local-S faces with their two full original chord paths. -/
abbrev TrinePositiveFacePackage :=
  Σ input : Chord,Σ output : Chord,
    Floer.V2.PositiveBroken D ![false,true] (unaryInputs D false true input) output

/-- The original designated local-S positive face for a member of the
complete retained collar carrier. -/
def trinePositiveFaceOfCarrier (d : PolygonDomain 1) (b : TrineHeightBrokenConfigurations (F.data aL)) :
    TrinePositiveFacePackage F aL :=
  ⟨b.1,b.2.1,isolatedFace (markedStripData F aL false true) d
    (label_closed false) (label_closed true) b.2.2.1 b.2.2.2.1 b.2.2.2.2⟩

/-- The designated map from the entire original local-S carrier is onto
the exact positive unary face package, preserving both full exterior chords. -/
theorem trinePositiveFaceOfCarrier_surjective (d : PolygonDomain 1) :
    Surjective (trinePositiveFaceOfCarrier F aL d) := by
  rintro ⟨input,output,f⟩
  obtain ⟨mid,left,right,hf⟩ := exists_isolatedFace (markedStripData F aL false true) d
    (label_closed false) (label_closed true) f
  refine ⟨⟨input,output,mid,left,right⟩,?_⟩
  exact congrArg (fun v ↦ (⟨input,output,v⟩ : TrinePositiveFacePackage F aL)) hf.symm

/-- The original local-S positive face class, with no new coefficient map. -/
def trinePositiveFacePackageClass (p : TrinePositiveFacePackage F aL) :
    NativeInterface.RelativeClass (stripLabels globalTrine globalEquators) :=
  Floer.V2.positiveBrokenClass D ![false,true] (unaryInputs D false true p.1) p.2.1 p.2.2

/-- The same complete local-S carrier remains onto after restricting to
a literal original integral class. -/
theorem trinePositiveFaceOfCarrier_class_surjective (d : PolygonDomain 1)
    (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators)) :
    Surjective (fun b : {b : TrineHeightBrokenConfigurations (F.data aL) //
        trinePositiveFacePackageClass F aL (trinePositiveFaceOfCarrier F aL d b) = B} ↦
      (⟨trinePositiveFaceOfCarrier F aL d b.val,b.property⟩ :
        {f : TrinePositiveFacePackage F aL // trinePositiveFacePackageClass F aL f = B})) := by
  intro f
  obtain ⟨b,hb⟩ := trinePositiveFaceOfCarrier_surjective F aL d f.val
  have h := congrArg (trinePositiveFacePackageClass F aL) hb
  exact ⟨⟨b,h.trans f.property⟩,Subtype.ext hb⟩

end Trine

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trinePositiveFaceOfCarrier_class_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trinePositiveFaceOfCarrier_class_surjective
