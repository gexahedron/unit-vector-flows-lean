module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWTrinePositiveScaleBackground
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWTrineCentreCoefficientDomain

/-! The literal fixed local-S row's zero-state representative is jointly
continuous in the strictly positive scale and in both closed-strip
directions. The physical coefficient input stays in the true Γ domain. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (j : RetainedOriginalTrineDiscCarrier F aL) (node : ℝ)

local notation "Point" => ℝ × ℝ
local notation "Fibre" => TrineArcFibre
local notation "side" => j.2.1
local notation "U" => positiveScaleClosedStrip
local notation "f₀" => TrineFace.preglue j.2.2 0 (one_pos : (0:ℝ)<1)

/-- The actual flattened centre coefficient before restricting to the
literal insertion window. The positive density and original δ are kept. -/
def trinePositiveScaleCentreRepresentative (p : ℝ × Point) : Fibre :=
  (faceSqrtFactor side node p.1 p.2)⁻¹ •
    (Real.exp (δ*|p.2.1|) • trineFixedPhysicalZeroth j
      (jointPositiveScaleTrineBackground W j node p,0))

theorem continuousOn_trinePositiveScaleCentreRepresentative
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains) :
    ContinuousOn (trinePositiveScaleCentreRepresentative W j node) U := by
  let β := jointPositiveScaleTrineBackground W j node
  have hβ : ContinuousOn β U := continuousOn_jointPositiveScaleTrineBackground W j node
  have hInput : MapsTo (fun p : ℝ × Point ↦ (β p,(0 : Fibre))) U (trineFixedPhysicalDomain j) := by
    intro p hp
    obtain ⟨hε,hz⟩ := hp
    change (jointPositiveScaleTrineBackground W j node (p.1,p.2),(0:Fibre)) ∈
      trineFixedPhysicalDomain j
    rw [jointPositiveScaleTrineBackground_eq_actual W j node hεL hπ hε hz]
    exact trineActualScaledBackground_zero_mem_fixedPhysicalDomain W j node hεL hπ hW hε p.2
  have hC : ContDiffOn ℝ ∞ (trineFixedPhysicalZeroth j) (trineFixedPhysicalDomain j) :=
    contDiffOn_scaledTrineFaceZeroth f₀ (F.data aL)
  have hZ : ContinuousOn (fun p : ℝ × Point ↦ trineFixedPhysicalZeroth j (β p,0)) U :=
    hC.continuousOn.comp (hβ.prodMk continuousOn_const) hInput
  have ha := continuousOn_jointPositiveScale_faceSourceFactor side node
  have hk : ContinuousOn (fun p : ℝ × Point ↦ (faceSqrtFactor side node p.1 p.2)⁻¹) U :=
    ha.sqrt.inv₀ fun p hp ↦ (faceSqrtFactor_pos side node hp.1 p.2).ne'
  have hwgt : Continuous (fun p : ℝ × Point ↦ Real.exp (δ*|p.2.1|)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_fst.comp continuous_snd).abs)
  exact hk.smul (hwgt.continuousOn.smul hZ)

/-- info: 'JainFirst.Unconditional.DiscNonlinear.continuousOn_trinePositiveScaleCentreRepresentative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_trinePositiveScaleCentreRepresentative

end JainFirst.Unconditional.DiscNonlinear
