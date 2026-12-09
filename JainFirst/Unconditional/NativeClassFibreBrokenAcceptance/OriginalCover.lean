module

public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessQuotient
public import JainFirst.Pairwise.NativeTrineSliceClosenessQuotient
public import JainFirst.Unconditional.NativeStripConvergence.Consumer
public import JainFirst.Unconditional.NativeStripConvergence.SphereCharts
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.PhysicalHeightWitness
import all JainFirst.Unconditional.NativeStripConvergence.Carriers

/-! Every arbitrary sequence of fully convergent configurations at the
actual original positive face enters its literal original quotient collar
at arbitrarily long necks. No native sequence is assumed to belong to
the class fibre or to the one-dimensional moduli in advance. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Analysis JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Pairwise JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
open JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.BaseCorrection
open JainFirst.Unconditional.StageCoherentCorrections JainFirst.Unconditional.TrineCoherentCorrections
open JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Stage

local instance {E : Type} [Fintype E] :
    IsManifold (sphereProductModel (Dart E)) ∞ (Dart E → UnitSphere) := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi
    (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v,Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL rate δ : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {hw : StageWeight G φ P δ}
  {S : AllStageTwistedSourceThreshold G φ hw} {Csl : AllStagePhysicalPhaseSlices G φ hw S}
  (C : StageCoherentCorrectionFamily S Csl)
  (K : NativeOrdinaryCoherentCollar.CollarFamily C.family)
  (b : AllStageBrokenConfigurations G φ P)
  (d : PolygonDomain 1)
  (J : Option (Finset E) → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))

local notation "DG" => NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage
local notation "Mark" => NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage
local notation "X" => (![none,some b.stage] : Fin 2 → Option (Finset E))
local notation "xs" => unaryInputs DG none (some b.stage) b.input
local notation "face" => isolatedFace (Mark none (some b.stage)) d
  (NativeRetainedUnaryGeometry.Stage.label_closed G φ none)
  (NativeRetainedUnaryGeometry.Stage.label_closed G φ (some b.stage)) b.middle
  (leftClass b) (rightClass b)
local notation "build" => positiveFaceBuilding DG J X xs b.output
  (unaryComponentStable_of_markedStripData Mark) face
local notation "qHomeo" => unaryConfigurationModuliHomeomorph DG none (some b.stage) b.input b.output
  (Mark none (some b.stage)) d (NativeRetainedUnaryGeometry.Stage.label_closed G φ none)
  (NativeRetainedUnaryGeometry.Stage.label_closed G φ (some b.stage))

/-- Original ordinary configuration convergence entails cofinal entry
into precisely this original quotient collar at the designated pair. -/
theorem stage_broken_original_chart_cofinal
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (u : ℕ → (DG).Configurations X xs b.output)
    (hu : FullConverges DG J X xs b.output u build) (R : ℝ) :
    ∀ᶠ i in atTop, ∃ t : Ioo (0 : ℝ) (1 / K.neck),
      R < (reciprocalNeckHomeomorph K.neck_pos t).val ∧
      (K.chart b t).val = qHomeo (moduliPoint DG X xs b.output (u i)) := by
  have : Nonempty V := by
    rcases isEmpty_or_nonempty V with hempty | hnon
    · let : IsEmpty V := hempty
      exact False.elim
        (DesignatedBrokenPairLimits.no_nonstationary_strip_of_empty_vertices G
          (P.data b.stage) b.left.val b.left.property)
    · exact hnon
  have hq : ModuliBrokenConverges (P.data b.stage)
      (fun i ↦ qHomeo (moduliPoint DG X xs b.output (u i))) b.left.val b.right.val :=
    NativeStripConvergence.Consumer.stage_general_reading (D := DG) (J := J)
      (l₀ := none) (l₁ := some b.stage) b rfl rfl rfl
      (Mark none (some b.stage)) (unaryComponentStable_of_markedStripData Mark) d u hu
  exact NativeOrdinarySliceCoverage.eventually_stage_chart_of_moduliBrokenConverges
    C K b hPacket _ hq R

end Stage

section Trine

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
local notation "face" => isolatedFace (Mark false true) d Cl₋ Cl₊
  b.2.2.1 b.2.2.2.1 b.2.2.2.2
local notation "build" => positiveFaceBuilding DG J X xs b.2.1
  (unaryComponentStable_of_markedStripData Mark) face
local notation "qHomeo" => unaryConfigurationModuliHomeomorph DG false true b.1 b.2.1
  (Mark false true) d Cl₋ Cl₊

/-- Original local-S configuration convergence entails cofinal entry
into precisely this original quotient collar at the designated pair. -/
theorem trine_broken_original_chart_cofinal
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (u : ℕ → (DG).Configurations X xs b.2.1)
    (hu : FullConverges DG J X xs b.2.1 u build) (R : ℝ) :
    ∀ᶠ i in atTop, ∃ t : Ioo (0 : ℝ) (1 / K.neck),
      R < (reciprocalNeckHomeomorph K.neck_pos t).val ∧
      (K.chart b t).val = qHomeo (moduliPoint DG X xs b.2.1 (u i)) := by
  have hq : ModuliBrokenConverges (F.data aL)
      (fun i ↦ qHomeo (moduliPoint DG X xs b.2.1 (u i)))
      (A.branches b).left.representative (A.branches b).right.representative :=
    moduliBrokenConverges_of_fullConverges_unaryFace (D := DG) (J := J)
      (a := false) (b := true) (input := b.1) (output := b.2.1) (Mark false true)
      twoPointCharts_trineProduct (unaryComponentStable_of_markedStripData Mark)
      d Cl₋ Cl₊ b.2.2.1
      (rigidOfIsolated (Mark false true) d Cl₋ Cl₊ b.2.2.2.2)
      (rigidOfIsolated (Mark false true) d Cl₋ Cl₊ b.2.2.2.1)
      ⟨(A.branches b).left.representative,(A.branches b).left.nonstationary⟩
      ⟨(A.branches b).right.representative,(A.branches b).right.nonstationary⟩
      ((A.branches b).left.point.trans (homeomorph_rigidOfIsolated (Mark false true) d Cl₋ Cl₊ _).symm)
      ((A.branches b).right.point.trans (homeomorph_rigidOfIsolated (Mark false true) d Cl₋ Cl₊ _).symm)
      u (Or.inl (by decide : false ≠ true)) hu
  exact eventually_trine_chart_of_moduliBrokenConverges K b hPacket _ hq R

end Trine

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_broken_original_chart_cofinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_broken_original_chart_cofinal

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_broken_original_chart_cofinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_broken_original_chart_cofinal
