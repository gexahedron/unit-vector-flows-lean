module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.Core
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.Cofinal
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.TrineCoverage
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.TrineForward
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.TrineCarrier
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.TrineFrame
import all JainFirst.Unconditional.BrokenEndAcceptance.Trine
import all JainFirst.Unconditional.BrokenEndAcceptance.FibreCollar

/-! Full native end acceptance in every local-S positive class fibre.
The class, native lifts, and Sobolev frames remain those of the same
original chosen trine correction and collar. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Analysis JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.NativeBaseStage
open JainFirst.Unconditional.TrineCoherentCorrections
open JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Unconditional.BrokenEndAcceptance
open JainFirst.Unconditional.TrineCollarSobolev JainFirst.Unconditional.StageCollarSobolev

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 512

variable {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  {A : TrineHeightSourceGluingFiniteFamilyData (F.data aL) δ rate}
  {hδ' : 0 < δ}
  {Csl : ∀ b,TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ'.le}
  {C : TrineCoherentCorrectionFamily A hδ'.le Csl}
  (K : NativeTrineCoherentCollar.CollarFamily C hδ')
  (b : TrineHeightBrokenConfigurations (F.data aL))
  (d : PolygonDomain 1)
  (J : Bool → SmoothAlmostComplexStructure
    (ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) TrineProduct)

local notation "DG" => NativeRetainedUnaryGeometry.Trine.geometry F aL
local notation "Mark" => NativeRetainedUnaryGeometry.Trine.markedStripData F aL
local notation "Lbl" => (![false,true] : Fin 2 → Bool)
local notation "xs" => unaryInputs DG false true b.1
local notation "face" => trineRetainedFace F aL b d
local notation "build" => positiveFaceBuilding DG J Lbl xs b.2.1
  (unaryComponentStable_of_markedStripData Mark) face

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

include K in
/-- Both actual acceptance clauses on this exact class-fibre collar at the
retained global trine gap function from the original local packet. -/
theorem trine_carrier_nativeBrokenEndAcceptance_at_gap
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL) (hRate : 0 < rate)
    (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))
    (hB : Floer.V2.positiveBrokenClass DG Lbl xs b.2.1 face = B)
    (gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ)
    (hGap : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap) :
    NativeEndGluingAcceptance DG J Lbl xs b.2.1 B
      trineArcBrane 4 δ (min (gap b.1) (gap b.2.1)) build := by
  let Lc := trineRetainedCollar K b d B hB
  let U := Lc.image
  let e : Ioo (0 : ℝ) (1/K.neck) ≃ₜ U := Lc.chart
  let native : Ioo (0 : ℝ) (1/K.neck) → (DG).Configurations Lbl xs b.2.1 := Lc.native
  have hp : ∀ t,moduliPoint DG Lbl xs b.2.1 (native t) = (e t).val.val.val :=
    Lc.native_moduliPoint
  have hc (t : Ioo (0 : ℝ) (1/K.neck)) :
      (DG).moduliClass Lbl xs b.2.1 (e t).val.val.val = (build).class DG J :=
    (Lc.moduliClass_chart t).trans (hB.symm.trans (trineRetained_class b d J))
  obtain ⟨hCover,hQuot,hNative⟩ :=
    original_collar_criteria_of_cofinal_native_cover (D := DG) (J := J) (n := 1)
      (X := Lbl) (x := xs) (z := b.2.1) (B := B) build K.neck_pos e native hp
      (trine_broken_native_cofinal_cover K b d J B hB hPacket)
      (trine_broken_actual_lift_forward K b d J B hB hRate)
  exact nativeEndGluingAcceptance_of_sameFrame (D := DG) (J := J) (n := 1)
    (X := Lbl) (x := xs) (z := b.2.1) (B := B) build Lc.radius_pos Lc.isOpen_image
    e native trineArcBrane 4 δ (min (gap b.1) (gap b.2.1)) (fun _ ↦ originalUnarySobolevData d δ)
    (trineRetainedFibreFrame K b d B hB) (trineRetainedFibrePlanes K b d) hp
    (fun t ↦ trineRetainedFibreSobolev K b d B hB t gap hGap) hCover hc hQuot hNative

include K in
/-- Both actual native broken end-acceptance conjuncts on this exact local-S
class-fibre collar, including the original common two-sided end gap. -/
theorem trine_carrier_nativeBrokenEndAcceptance
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL) (hRate : 0 < rate)
    (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))
    (hB : Floer.V2.positiveBrokenClass DG Lbl xs b.2.1 face = B) :
    ∃ gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ,
      PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
        (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap ∧
      NativeEndGluingAcceptance DG J Lbl xs b.2.1 B
        trineArcBrane 4 δ (min (gap b.1) (gap b.2.1)) build := by
  obtain ⟨gap,hGap,_⟩ := originalLocalPacket_nativeFields ε hε hπ rate δ F aL hPacket
  exact ⟨gap,hGap,trine_carrier_nativeBrokenEndAcceptance_at_gap K b d J hPacket hRate B hB gap hGap⟩

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_carrier_nativeBrokenEndAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_carrier_nativeBrokenEndAcceptance
