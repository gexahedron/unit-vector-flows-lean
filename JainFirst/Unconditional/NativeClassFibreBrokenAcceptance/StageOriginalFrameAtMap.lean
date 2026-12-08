module

public import JainFirst.Unconditional.StageCollarSobolev.OrdinaryConfiguredTarget

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ENNReal ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Analysis JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Pairwise JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Recovery
open JainFirst.Unconditional.StageCoherentCorrections
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {S : AllStageTwistedSourceThreshold G φ hw}
  {Cs : AllStagePhysicalPhaseSlices G φ hw S}
  (C : StageCoherentCorrectionFamily S Cs)
  (K : JainFirst.Pairwise.NativeOrdinaryCoherentCollar.CollarFamily C.family)
  (b : AllStageBrokenConfigurations G φ P)
  (t : Ioo (0 : ℝ) (1 / K.neck)) (d : PolygonDomain 1)


local notation "Ix" => sphereProductModel (Dart E)

/-- Rebase exactly the existing original physical frame on the supplied
native map in the same mark and at the same chosen collar parameter. -/
def ordinaryOriginalFrameAtMap (u : ℂ → (Dart E → UnitSphere)) :
    BundleFrame (I := Ix) u :=
  let q := ordinaryOriginalFrameMap C K b t d
  let F₀ := ordinaryOriginalFrame C K b t d
  originalUnaryRebasedFrame (I := Ix) q u F₀

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.ordinaryOriginalFrameAtMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.ordinaryOriginalFrameAtMap
