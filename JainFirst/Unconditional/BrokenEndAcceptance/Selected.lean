module

public import JainFirst.Unconditional.BrokenEndAcceptance.Stage
public import JainFirst.Unconditional.BrokenEndAcceptance.Trine
public import JainFirst.Pairwise.NativeCoherentBrokenCollarAssembly

/-!
# Broken-end acceptance on the chosen common collar of both families

Blueprint action `strip-gluing--broken-end-acceptance`.

The chosen collar of `collar-coverage--broken-collar` (`exists_selectedCommonCollars`,
`NativeCoherentBrokenCollarInitialSelection.lean`) is one
`NativeCoherentBrokenCollarAssembly.CommonCollarFamily CO CS hδ'` over the ordinary correction family `CO`
(`C.toGeneral` of the coherent producer) and the coherent local-S family `CS` of the same datum `F.data a`:
the fields `.ordinary`, `.trine` are its two collars, at the common neck `.neck`.

`common_brokenEndAcceptance`: for that SAME collar, every member `b` of the complete ordinary carrier (every
stage, the base stage `∅` included) and every member `c` of the complete local-S carrier, the class-fibre
collars `stageRetainedCollar KC.ordinary b d …` and `trineRetainedCollar KC.trine c d …` on the retained native
geometries have the common parameter interval `Ioo 0 (1 / KC.neck)`, pass back to exactly the collar points of
`KC.ordinary` and `KC.trine`, lie in the class `positiveFace_class` of the designated broken face, and are
represented by the literal native recoveries of `CO` and `CS`.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
open JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Analysis.NativeCoherentBrokenCollar
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.BrokenEndAcceptance

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.OrdinaryStage JainFirst.Analysis
open JainFirst.Unconditional.StageGluing.BaseCorrection JainFirst.Unconditional.StageGluing.Recovery
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.TrineCoherentCorrections
open JainFirst.Unconditional.NativeRetainedUnaryGeometry
open JainFirst.Pairwise.NativeCoherentBrokenCollarAssembly (CommonCollarFamily)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {a : HilbertParameters} {P : OrdinaryStageFamily G φ axes F a} {δ rate : ℝ}
  {hw : StageWeight G φ P δ} {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate}
  {hδ : 0 ≤ δ} {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  {CO : StageCorrectionFamily P hw} {CS : TrineCoherentCorrectionFamily A hδ Csl} {hδ' : 0 < δ}
  (KC : CommonCollarFamily CO CS hδ') (d : PolygonDomain 1)

/-- The ordinary class-fibre collars of the chosen collar have the common parameter interval. -/
theorem common_stage_radius (b : AllStageBrokenConfigurations G φ P)
    (B : NativeInterface.RelativeClass (mixedStageLabels G))
    (hB : Floer.V2.positiveBrokenClass (Stage.geometry G φ P b.stage) ![none, some b.stage]
      (unaryInputs (Stage.geometry G φ P b.stage) none (some b.stage) b.input) b.output
      (stageRetainedFace b d) = B) :
    (stageRetainedCollar KC.ordinary b d B hB).radius = 1 / KC.neck := by
  rw [← KC.ordinary_neck]
  rfl

/-- The local-S class-fibre collars of the chosen collar have the common parameter interval. -/
theorem common_trine_radius (c : TrineHeightBrokenConfigurations (F.data a))
    (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))
    (hB : Floer.V2.positiveBrokenClass (Trine.geometry F a) ![false, true]
      (unaryInputs (Trine.geometry F a) false true c.1) c.2.1 (trineRetainedFace F a c d) = B) :
    (trineRetainedCollar KC.trine c d B hB).radius = 1 / KC.neck := by
  rw [← KC.trine_neck]
  rfl

/-- **The action on the chosen common collar, both families.** For the same chosen collar `KC`, any structures
`Jo`, `Jt` and any mark `d`: for every member `b` of the complete ordinary carrier (every stage, `∅` included)
and every member `c` of the complete local-S carrier, the class-fibre collar has the common parameter interval
`Ioo 0 (1 / KC.neck)`, an open image in `OneDimensionalPolygons` of the class
`(positiveFaceBuilding … face).class` of the designated broken face, and at every parameter `t` its point passes
back, under the retained quotient homeomorphism, to exactly the collar point of `KC.ordinary` (resp.
`KC.trine`), lies in that class, and is represented by a native configuration whose read-back strip is the
literal native recovery of `CO` at neck `1 / t` (resp. the coherent recovery of `CS`). -/
theorem common_brokenEndAcceptance
    (Jo : Option (Finset E) →
      SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (Jt : Bool → SmoothAlmostComplexStructure triangleModel TrineProduct) :
    (∀ b : AllStageBrokenConfigurations G φ P,
      (stageRetainedCollar KC.ordinary b d _ (stageRetained_class b d Jo)).radius = 1 / KC.neck ∧
      IsOpen (stageRetainedCollar KC.ordinary b d _ (stageRetained_class b d Jo)).image ∧
      ∀ t : Ioo (0 : ℝ) (1 / KC.ordinary.neck),
        Stage.quotientHomeomorph G φ P b.stage b.input b.output
            ((stageRetainedCollar KC.ordinary b d _ (stageRetained_class b d Jo)).chart t).val.val.val =
          (KC.ordinary.chart b t).val ∧
        (Stage.geometry G φ P b.stage).moduliClass ![none, some b.stage]
            (unaryInputs (Stage.geometry G φ P b.stage) none (some b.stage) b.input) b.output
            ((stageRetainedCollar KC.ordinary b d _ (stageRetained_class b d Jo)).chart t).val.val.val =
          (positiveFaceBuilding (Stage.geometry G φ P b.stage) Jo ![none, some b.stage]
            (unaryInputs (Stage.geometry G φ P b.stage) none (some b.stage) b.input) b.output
            (unaryComponentStable_of_markedStripData (Stage.markedStripData G φ P b.stage))
            (stageRetainedFace b d)).class (Stage.geometry G φ P b.stage) Jo ∧
        moduliPoint (Stage.geometry G φ P b.stage) ![none, some b.stage]
            (unaryInputs (Stage.geometry G φ P b.stage) none (some b.stage) b.input) b.output
            ((stageRetainedCollar KC.ordinary b d _ (stageRetained_class b d Jo)).native t) =
          ((stageRetainedCollar KC.ordinary b d _ (stageRetained_class b d Jo)).chart t).val.val.val ∧
        (Stage.toStrip G φ P b.stage b.input b.output
            ((stageRetainedCollar KC.ordinary b d _ (stageRetained_class b d Jo)).native t)).val =
          CO.nativeStrip b (1 / (t : ℝ))
            (KC.ordinary.threshold_le.trans
              (reciprocalNeckHomeomorph KC.ordinary.neck_pos t).property.le)) ∧
    (∀ c : TrineHeightBrokenConfigurations (F.data a),
      (trineRetainedCollar KC.trine c d _ (trineRetained_class c d Jt)).radius = 1 / KC.neck ∧
      IsOpen (trineRetainedCollar KC.trine c d _ (trineRetained_class c d Jt)).image ∧
      ∀ t : Ioo (0 : ℝ) (1 / KC.trine.neck),
        Trine.quotientHomeomorph F a c.1 c.2.1
            ((trineRetainedCollar KC.trine c d _ (trineRetained_class c d Jt)).chart t).val.val.val =
          (KC.trine.chart c t).val ∧
        (Trine.geometry F a).moduliClass ![false, true]
            (unaryInputs (Trine.geometry F a) false true c.1) c.2.1
            ((trineRetainedCollar KC.trine c d _ (trineRetained_class c d Jt)).chart t).val.val.val =
          (positiveFaceBuilding (Trine.geometry F a) Jt ![false, true]
            (unaryInputs (Trine.geometry F a) false true c.1) c.2.1
            (unaryComponentStable_of_markedStripData (Trine.markedStripData F a))
            (trineRetainedFace F a c d)).class (Trine.geometry F a) Jt ∧
        moduliPoint (Trine.geometry F a) ![false, true]
            (unaryInputs (Trine.geometry F a) false true c.1) c.2.1
            ((trineRetainedCollar KC.trine c d _ (trineRetained_class c d Jt)).native t) =
          ((trineRetainedCollar KC.trine c d _ (trineRetained_class c d Jt)).chart t).val.val.val ∧
        (Trine.toStrip F a c.1 c.2.1
            ((trineRetainedCollar KC.trine c d _ (trineRetained_class c d Jt)).native t)).val =
          CS.nativeStrip hδ' c (1 / (t : ℝ))
            (KC.trine.original_neck_le.trans
              (reciprocalNeckHomeomorph KC.trine.neck_pos t).property.le)) :=
  ⟨fun b ↦ ⟨common_stage_radius KC d b _ _,
      (stage_brokenEndAcceptance KC.ordinary b d Jo).2.1, fun t ↦
      ⟨((stage_brokenEndAcceptance KC.ordinary b d Jo).2.2.2 t).2.1,
        ((stage_brokenEndAcceptance KC.ordinary b d Jo).2.2.2 t).2.2.1,
        ((stage_brokenEndAcceptance KC.ordinary b d Jo).2.2.2 t).2.2.2.1,
        congrArg Subtype.val ((stage_brokenEndAcceptance KC.ordinary b d Jo).2.2.2 t).2.2.2.2.1⟩⟩,
    fun c ↦ ⟨common_trine_radius KC d c _ _,
      (trine_brokenEndAcceptance KC.trine c d Jt).2.1, fun t ↦
      ⟨((trine_brokenEndAcceptance KC.trine c d Jt).2.2.2 t).2.1,
        ((trine_brokenEndAcceptance KC.trine c d Jt).2.2.2 t).2.2.1,
        ((trine_brokenEndAcceptance KC.trine c d Jt).2.2.2 t).2.2.2.1,
        congrArg Subtype.val ((trine_brokenEndAcceptance KC.trine c d Jt).2.2.2 t).2.2.2.2.1⟩⟩⟩

end JainFirst.Unconditional.BrokenEndAcceptance
