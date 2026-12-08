module

public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.Unconditional.NativeStripConvergence.Carriers
import all JainFirst.Unconditional.NativeStripConvergence.Carriers
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Pairwise.NativeRestoredStageCorrectionFinite
import all JainFirst.Unconditional.StageGluing.BaseCorrection.InterfacesBase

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
open JainFirst.Pairwise.NativeRestoredStage

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 512

section Ordinary

open JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v,Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)

local notation "D" => geometry G φ P

/-- All ordinary positive face fibres, indexed by their actual stage and
complete original exterior chords. -/
abbrev StagePositiveFacePackage :=
  Σ s : Finset E,Σ input : mixedStageChord G (P.data s) s,
    Σ output : mixedStageChord G (P.data s) s,
      Floer.V2.PositiveBroken (D s) ![none,some s] (unaryInputs (D s) none (some s) input) output

/-- The designated face of a member of the actual complete ordinary
collar carrier, including the original protected base summand. -/
def stagePositiveFaceOfCarrier (d : PolygonDomain 1) (b : AllStageBrokenConfigurations G φ P) :
    StagePositiveFacePackage G φ P :=
  ⟨b.stage,b.input,b.output,isolatedFace
    (markedStripData G φ P b.stage none (some b.stage)) d
    (label_closed G φ none) (label_closed G φ (some b.stage))
    b.middle (leftClass b) (rightClass b)⟩

/-- Every literal positive unary face, with its original exterior paths
and stage, is represented by a member of the same complete carrier. -/
theorem stagePositiveFaceOfCarrier_surjective (d : PolygonDomain 1) :
    Surjective (stagePositiveFaceOfCarrier G φ P d) := by
  rintro ⟨s,input,output,f⟩
  obtain ⟨mid,left,right,hf⟩ :=
    exists_isolatedFace (markedStripData G φ P s none (some s)) d
      (label_closed G φ none) (label_closed G φ (some s)) f
  by_cases hs : s = ∅
  · subst s
    let v : BaseBrokenConfigurations G φ P := ⟨input,output,mid,left,right⟩
    let b : AllStageBrokenConfigurations G φ P := .inr v
    have hleft : leftClass b = left := by
      apply Subtype.ext
      change stripPoint (P.data ∅) mid output (Quotient.out left.val) = left.val
      exact Quotient.out_eq left.val
    have hright : rightClass b = right := by
      apply Subtype.ext
      change stripPoint (P.data ∅) input mid (Quotient.out right.val) = right.val
      exact Quotient.out_eq right.val
    refine ⟨b,?_⟩
    let mk := isolatedFace (input := input) (output := output) (markedStripData G φ P ∅ none (some ∅)) d
      (label_closed G φ none) (label_closed G φ (some ∅)) mid
    have h : mk (leftClass b) (rightClass b) = f :=
      (congrArg₂ mk hleft hright).trans hf.symm
    exact congrArg (fun x ↦ (⟨∅,input,output,x⟩ : StagePositiveFacePackage G φ P)) h
  · let v : ProperStageBrokenConfigurations G φ P := ⟨⟨s,hs⟩,input,output,mid,left,right⟩
    let b : AllStageBrokenConfigurations G φ P := .inl v
    have hleft : leftClass b = left :=
      Subtype.ext v.leftRepresentative_point
    have hright : rightClass b = right :=
      Subtype.ext v.rightRepresentative_point
    refine ⟨b,?_⟩
    let mk := isolatedFace (input := input) (output := output) (markedStripData G φ P s none (some s)) d
      (label_closed G φ none) (label_closed G φ (some s)) mid
    have h : mk (leftClass b) (rightClass b) = f :=
      (congrArg₂ mk hleft hright).trans hf.symm
    exact congrArg (fun x ↦ (⟨s,input,output,x⟩ : StagePositiveFacePackage G φ P)) h

/-- Restriction of the same carrier to the exact native integral class;
there is no new finite collection or choice of representatives. -/
def stagePositiveFacePackageClass (p : StagePositiveFacePackage G φ P) :
    NativeInterface.RelativeClass (mixedStageLabels G) :=
  Floer.V2.positiveBrokenClass (D p.1) ![none,some p.1]
    (unaryInputs (D p.1) none (some p.1) p.2.1) p.2.2.1 p.2.2.2

/-- There is no loss of positive faces after restricting both the actual
complete carrier and the actual face package to one original integral class. -/
theorem stagePositiveFaceOfCarrier_class_surjective (d : PolygonDomain 1)
    (B : NativeInterface.RelativeClass (mixedStageLabels G)) :
    Surjective (fun b : {b : AllStageBrokenConfigurations G φ P //
        stagePositiveFacePackageClass G φ P (stagePositiveFaceOfCarrier G φ P d b) = B} ↦
      (⟨stagePositiveFaceOfCarrier G φ P d b.val,b.property⟩ :
        {f : StagePositiveFacePackage G φ P // stagePositiveFacePackageClass G φ P f = B})) := by
  intro f
  obtain ⟨b,hb⟩ := stagePositiveFaceOfCarrier_surjective G φ P d f.val
  have h := congrArg (stagePositiveFacePackageClass G φ P) hb
  exact ⟨⟨b,h.trans f.property⟩,Subtype.ext hb⟩

end Ordinary


end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stagePositiveFaceOfCarrier_class_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stagePositiveFaceOfCarrier_class_surjective
