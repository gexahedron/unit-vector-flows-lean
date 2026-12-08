module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryPositiveScaleCentreAE
public import JainFirst.Unconditional.DiscNonlinear.CompletedFacePositiveScaleCompactTargetContinuity

/-! Continuity of the original ordinary measured centre offset at strictly
positive scale. We fix one W and marked face and apply the compact target
lemma to its checked almost-everywhere representative. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (j : RetainedOrdinaryDiscTag P) (node : ℝ)

local notation "Point" => ℝ × ℝ
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "side" => j.2.2.1

/-- The literal Qε.equation 0 is continuous on every compact positive-scale
interval after the exact native target isometric transport to a fixed
positive scale. Hence it is locally continuous at every strictly positive
scale. The statement is only about the centre, not the full C¹ equation. -/
theorem continuous_ordinaryMeasured_centre_on_positive_Icc
    (hw : StageWeight G φ P δ) (hW : W.PhysicalDomains)
    (l u : ℝ) (hl : 0 < l) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    Continuous (fun ε : Icc l u ↦
      ((faceConformalLpIsometry side node (hl.trans_le ε.property.1)).trans
        (faceConformalLpIsometry side node hε₀).symm)
        ((W.ordinaryMeasured j.1 j.2 node ε (hl.trans_le ε.property.1)).equation 0)) := by
  let J := Icc l u
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let K := discCentreInsertionSupport side node
  let e (p : J × Point) : ℝ × Point := (p.1,p.2)
  let hPos (ε : J) : 0 < (ε : ℝ) := hl.trans_le ε.property.1
  let f (ε : J) : Lp Fibre 4 (faceConformalMeasure side node ε) :=
    (W.ordinaryMeasured j.1 j.2 node ε (hPos ε)).equation 0
  let g (p : J × Point) : Fibre := ordinaryPositiveScaleCentreRepresentative W j node (e p)
  have he : Continuous e := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hE : MapsTo e ((univ : Set J) ×ˢ K) positiveScaleClosedStrip :=
    fun p hp ↦ ⟨hPos p.1,hp.2.1⟩
  have hg : ContinuousOn g ((univ : Set J) ×ˢ K) :=
    (continuousOn_ordinaryPositiveScaleCentreRepresentative W j node hw hW).comp he.continuousOn hE
  exact continuous_transported_measured_discTarget_of_joint_centre_support side node ε₀ hε₀
    (fun ε : J ↦ (ε : ℝ)) hPos f g hg
    (fun ε ↦ ordinaryMeasured_centre_flatten_ae_positiveScaleRepresentative W j node hw hW (hPos ε))

/-- info: 'JainFirst.Unconditional.DiscNonlinear.continuous_ordinaryMeasured_centre_on_positive_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuous_ordinaryMeasured_centre_on_positive_Icc

end JainFirst.Unconditional.DiscNonlinear
