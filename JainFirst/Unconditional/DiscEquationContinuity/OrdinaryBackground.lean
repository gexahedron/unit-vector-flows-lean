module

public import JainFirst.Unconditional.DiscScaleFrames.Main
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryPositiveScaleBackgroundBCF
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryPositiveScaleCentre
public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationBanach

/-!
# The fixed ordinary coefficient model at a positive disc scale

The original retained ordinary row has one finite coefficient formula.
Its actual background and nonzero centre residual admit norm-continuous
extensions from a neighbourhood of any positive scale. The extension
only clips the auxiliary parameter outside that neighbourhood; all
readbacks below concern the literal original row at its original scale.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscEquationContinuity

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue DiscNonlinear DiscScaleFrames
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
open NativeOrdinaryTwistedSpliceSource

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Pos" => Ioi (0 : ℝ)
local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
  (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage) (node : ℝ) (a₀ : Pos)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Bkg" => (RoundGraphSpatialJetFeatures E × ℝ)
local notation "tag" => (⟨stage,c⟩ : RetainedOrdinaryDiscTag P)
local notation "D" => (ordinaryFrames W hw stage c node a₀)
local notation "A" => (D).gauge.neighborhood
local notation "base" => (⟨a₀,(D).gauge.base_mem⟩ : A)
local notation "Q" a:max => W.ordinaryMeasured stage c node (a : Pos).val (a : Pos).property

/-- The literal original residual at zero, in its canonical common L4
target. This is never discarded when constructing the equation model. -/
def ordinaryFlatCentre (a : Pos) : StripLp (E := Fibre) 4 :=
  faceConformalLpIsometry c.2.1 node a.property ((Q a).equation 0)

include hw in
/-- The same centre, including the actual density factor, is continuous
on every compact interval of strictly positive scales. -/
theorem continuous_ordinaryFlatCentre_Icc (hW : W.PhysicalDomains)
    (l u : ℝ) (hl : 0 < l) :
    Continuous (fun a : Icc l u ↦
      ordinaryFlatCentre W stage c node ⟨a.val,hl.trans_le a.property.1⟩) := by
  have h := continuous_ordinaryMeasured_centre_on_positive_Icc W tag node hw hW
    l u hl 1 one_pos
  have h' := (faceConformalLpIsometry (E := Fibre) c.2.1 node
    (one_pos : (0:ℝ)<1)).continuous.comp h
  refine h'.congr ?_
  intro a
  exact (faceConformalLpIsometry (E := Fibre) c.2.1 node
    (one_pos : (0:ℝ)<1)).apply_symm_apply _

/-- Norm-continuous original background and offset on the unchanged
retained gauge neighbourhood, with exact readback on an open window.
The ordinary stage is unrestricted, including the base stage. -/
theorem exists_ordinary_local_coefficient_data (hW : W.PhysicalDomains) :
    ∃ (U K : Set Bkg) (β : A → Point →ᵇ Bkg) (offset : A → StripLp (E := Fibre) 4)
      (N : Set A),
      IsOpen U ∧ IsCompact K ∧ K ⊆ U ∧
      U ×ˢ ball (0:Fibre) W.radius ⊆ ordinaryFixedPhysicalDomain tag ∧
      ContDiffOn ℝ ∞ (ordinaryFixedPhysicalPrincipal tag) (U ×ˢ ball (0:Fibre) W.radius) ∧
      ContDiffOn ℝ ∞ (ordinaryFixedPhysicalZeroth tag) (U ×ˢ ball (0:Fibre) W.radius) ∧
      Continuous β ∧ Continuous offset ∧ IsOpen N ∧ base ∈ N ∧
      (∀ a z, β a z ∈ K) ∧
      (∀ a ∈ N, ∀ z ∈ Floer.closedStrip,
        β a z = ordinaryActualScaledBackground W tag node a.val.val a.val.property z) ∧
      ∀ a ∈ N, offset a = ordinaryFlatCentre W stage c node a.val := by
  have ha₀ : (0 : ℝ) < a₀.val := a₀.property
  let l := a₀.val / 2
  let u := 2 * a₀.val
  have hl : 0 < l := half_pos a₀.property
  have hlu : l ≤ u := by dsimp only [l,u]; linarith [ha₀]
  obtain ⟨U,K,Y,hU,hK,hKU,hDom,hY,hRange,hRead⟩ :=
    exists_ordinary_positiveScaleBackground_BCF W tag node hw hW l u hl
  let clip (a : A) : Icc l u := projIcc l u hlu a.val.val
  have hClip : Continuous clip := continuous_projIcc.comp
    (continuous_subtype_val.comp continuous_subtype_val)
  let β (a : A) := Y (clip a)
  let offset (a : A) := ordinaryFlatCentre W stage c node
    ⟨(clip a).val,hl.trans_le (clip a).property.1⟩
  let N : Set A := {a | l < a.val.val ∧ a.val.val < u}
  have hScale : Continuous (fun a : A ↦ a.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hN : IsOpen N := (isOpen_lt continuous_const hScale).inter
    (isOpen_lt hScale continuous_const)
  have hBase : base ∈ N := by
    change l < a₀.val ∧ a₀.val < u
    dsimp only [l,u]
    constructor <;> linarith [ha₀]
  have hClipEq (a : A) (ha : a ∈ N) : (clip a).val = a.val.val :=
    congrArg Subtype.val (projIcc_of_mem hlu ⟨ha.1.le,ha.2.le⟩)
  have hG : ContDiffOn ℝ ∞ (ordinaryFixedPhysicalPrincipal tag)
      (ordinaryFixedPhysicalDomain tag) :=
    contDiffOn_nativeDiscScaledSpatialPrincipal G φ
      (retainedNativeDiscAxes G φ axes εL stage)
      (ordinaryDiscFaceCore c.2.2 0 (one_pos : (0:ℝ)<1)) (P.data stage).complexStructure
  have hZ : ContDiffOn ℝ ∞ (ordinaryFixedPhysicalZeroth tag)
      (ordinaryFixedPhysicalDomain tag) :=
    contDiffOn_nativeDiscScaledSpatialZeroth G φ
      (retainedNativeDiscAxes G φ axes εL stage)
      (ordinaryDiscFaceCore c.2.2 0 (one_pos : (0:ℝ)<1)) (P.data stage).complexStructure
  refine ⟨U,K,β,offset,N,hU,hK,hKU,hDom,hG.mono hDom,hZ.mono hDom,
    hY.comp hClip,?_,hN,hBase,fun a z ↦ hRange (clip a) z,?_,?_⟩
  · exact (continuous_ordinaryFlatCentre_Icc W hw stage c node hW l u hl).comp hClip
  · intro a ha z hz
    have h := hRead (clip a) z hz
    change β a z = _ at h
    simpa only [hClipEq a ha] using h
  · intro a ha
    dsimp only [offset]
    congr 1
    exact Subtype.ext (hClipEq a ha)

end JainFirst.Unconditional.DiscEquationContinuity
