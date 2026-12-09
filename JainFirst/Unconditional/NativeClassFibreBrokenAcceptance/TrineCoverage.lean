module

public import JainFirst.Unconditional.BrokenEndAcceptance.Trine
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.OriginalCover
import all JainFirst.Unconditional.BrokenEndAcceptance.Trine
import all JainFirst.Unconditional.BrokenEndAcceptance.FibreCollar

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
local notation "qHomeo" => NativeRetainedUnaryGeometry.Trine.quotientHomeomorph
  F aL b.1 b.2.1

variable (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))
  (hB : Floer.V2.positiveBrokenClass (NativeRetainedUnaryGeometry.Trine.geometry F aL)
    ![false,true] (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F aL) false true b.1)
    b.2.1 (trineRetainedFace F aL b d) = B)

local notation "Cl" => trineRetainedCollar K b d B hB

/-- Every fully convergent local-S native configuration sequence is
represented in the same chosen original collar at arbitrarily long
necks, without assuming its terms already lie in the class fibre. -/
theorem trine_broken_native_cofinal_cover
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (u : ℕ → (DG).Configurations X xs b.2.1)
    (hu : FullConverges DG J X xs b.2.1 u build) (R : ℝ) :
    ∀ᶠ i in atTop, ∃ t : Ioo (0 : ℝ) (1 / K.neck),
      R < (reciprocalNeckHomeomorph K.neck_pos t).val ∧
      moduliPoint DG X xs b.2.1 ((Cl).native t) = moduliPoint DG X xs b.2.1 (u i) := by
  filter_upwards [trine_broken_original_chart_cofinal K b d J hPacket u hu R] with i ⟨t,hR,ht⟩
  refine ⟨t,hR,(qHomeo).injective ?_⟩
  rw [(Cl).native_moduliPoint t,trineRetainedCollar_passage K b d B hB t]
  exact ht.trans (trine_quotientHomeomorph_apply d b.1 b.2.1 _).symm


end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_broken_native_cofinal_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_broken_native_cofinal_cover
