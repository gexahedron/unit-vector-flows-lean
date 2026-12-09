module

public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.Pairwise.NativeOrdinaryCoherentCollar
public import JainFirst.NativeInterface.V2.UnaryConfigurationFill

/-! The exact marked unary configuration on the original ordinary stage
collar, with its original strip and both original chord labels. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageCollarSobolev

open JainFirst.Analysis JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.UnaryStrip
open JainFirst.NativeInterface JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Recovery
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {ε : ℝ} {F : JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {C : StageCorrectionFamily P hw}
  (K : JainFirst.Pairwise.NativeOrdinaryCoherentCollar.CollarFamily C)
  (b : AllStageBrokenConfigurations G φ P)
  (t : Ioo (0 : ℝ) (1 / K.neck)) (d : PolygonDomain 1)

local notation "DG" => NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage
local notation "hMark" => NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage none (some b.stage)
local notation "hClosed" => NativeRetainedUnaryGeometry.Stage.label_closed G φ
local notation "rNeck" => reciprocalNeckHomeomorph K.neck_pos t

/-- The actual original quotient representative in the chosen marked domain. -/
def ordinaryOriginalUnaryConfiguration :=
  unaryConfigurationOfStrip DG none (some b.stage) b.input b.output hMark d
    (hClosed none) (hClosed (some b.stage)) ⟨K.nativeStrip b t,K.nonstationary b rNeck⟩

/-- The actual original configuration agrees everywhere on its source with
the very same corrected strip read in the unary coordinates. -/
theorem ordinaryOriginalUnaryConfiguration_readback :
    let U := ordinaryOriginalUnaryConfiguration K b t d
    U.val.1 = d ∧ EqOn U.val.2.solution.toFun
      (stripMap (K.nativeStrip b t).map ∘ unaryStripCoordinate d) d.surface := by
  let v : {v : Strip (P.data b.stage) b.input b.output // v.Nonstationary} :=
    ⟨K.nativeStrip b t,K.nonstationary b rNeck⟩
  let U := ordinaryOriginalUnaryConfiguration K b t d
  have hd : U.val.1 = d :=
    (unaryConfigurationOfStrip_readback DG none (some b.stage) b.input b.output hMark d
      (hClosed none) (hClosed (some b.stage)) v).1
  have hv : (unaryConfigurationStrip DG none (some b.stage) b.input b.output hMark U).val.map =
      v.val.map :=
    unaryConfigurationStrip_ofStrip_map DG none (some b.stage) b.input b.output hMark d
      (hClosed none) (hClosed (some b.stage)) v
  refine ⟨hd,fun z hz ↦ ?_⟩
  have hp := unaryStripCoordinate_mem d hz
  have h := (unaryConfigurationStrip_readback DG none (some b.stage) b.input b.output hMark U).2.2.2 hp
  change stripMap (unaryConfigurationStrip DG none (some b.stage) b.input b.output hMark U).val.map
    (unaryStripCoordinate d z) =
      U.val.2.solution.toFun (unaryFullStripChart U.val.1 (unaryStripCoordinate d z)) at h
  have hzEq : unaryFullStripChart U.val.1 (unaryStripCoordinate d z) = z :=
    (congrArg (fun D' ↦ unaryFullStripChart D' (unaryStripCoordinate d z)) hd).trans
      (unaryStripChart_coordinate d hz)
  rw [hv, hzEq] at h
  exact h.symm

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.ordinaryOriginalUnaryConfiguration_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.ordinaryOriginalUnaryConfiguration_readback
