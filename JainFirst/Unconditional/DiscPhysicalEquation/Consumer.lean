module

public import JainFirst.Unconditional.DiscPhysicalEquation.Ordinary
public import JainFirst.Unconditional.DiscPhysicalEquation.Trine

/-!
# Original disc-correction equation consumers

The states below are the projections of one supplied correction family.
Only its original region/zero clauses and the inherited physical smoothness
of those same maps are used. No correction family, scale, node, chart,
frame or representative is selected here. The ordinary theorem includes
all stages, and the local-S theorem reuses the established regularity result.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscPhysicalEquation.Consumer

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise DiscNonlinear
open NativeDiscFacePreglue OrdinaryStage TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Point" => ℝ × ℝ
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "SCh" => HamiltonianChord (F.data aL) TrineAmbient.globalTrine TrineAmbient.globalEquators

/-- The same ordinary correction maps satisfy the original equation throughout
the supplied family's scale range, on every original face and every stage.
The smoothness premise is exactly the original smooth-recovery conclusion. -/
theorem original_ordinary_correction_maps_equation
    (W : RetainedJointOriginalDiscW P δ) (hw : SelectedWeight.StageWeight G φ P δ)
    (nodes : ∀ s : Finset E, RetainedOrdinaryDiscCarrier P s → ℝ)
    (εC : ℝ)
    (states : ∀ (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)
      (ε : ℝ) (hε : 0 < ε) (_hC : ε ≤ εC),
      FaceConformalW1p c.2.1 (nodes s c) ε δ
        (W.ordinaryMeasured s c (nodes s c) ε hε).native.chart.planes)
    (hregion : ∀ s c ε hε hC,
      states s c ε hε hC ∈ (W.ordinaryMeasured s c (nodes s c) ε hε).region)
    (hzero : ∀ s c ε hε hC,
      (W.ordinaryMeasured s c (nodes s c) ε hε).equation (states s c ε hε hC) = 0)
    (hsmooth : ∀ s c ε hε hC,
      ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞
        (stripMap ((W.ordinaryMeasured s c (nodes s c) ε hε).map (states s c ε hε hC)))
        Floer.closedStrip) :
    ∀ s c ε hε hC, ∀ z ∈ Floer.openStrip,
      stripResidual (P.data s)
        ((W.ordinaryMeasured s c (nodes s c) ε hε).map (states s c ε hε hC)) z = 0 := by
  intro s c ε hε hC
  exact ordinary_regional_zero_equation W hw s c (nodes s c) ε hε
    (states s c ε hε hC) (hregion s c ε hε hC) (hzero s c ε hε hC)
    (hsmooth s c ε hε hC)

/-- The identical pointwise equation for the complete original local-S
carrier. The already proved same-map local-S regularity supplies its equation. -/
theorem original_trine_correction_maps_equation
    (W : RetainedJointOriginalDiscW P δ)
    (nodes : ∀ (x : SCh) (side : Bool), RetainedOriginalTrineFaceFibre F aL x side → ℝ)
    (εC : ℝ)
    (states : ∀ (x : SCh) (side : Bool) (b : RetainedOriginalTrineFaceFibre F aL x side)
      (ε : ℝ) (hε : 0 < ε) (_hC : ε ≤ εC),
      FaceConformalW1p side (nodes x side b) ε δ
        (W.trineMeasured x side b (nodes x side b) ε hε).native.chart.planes)
    (hregion : ∀ x side b ε hε hC,
      states x side b ε hε hC ∈
        (W.trineMeasured x side b (nodes x side b) ε hε).region)
    (hzero : ∀ x side b ε hε hC,
      (W.trineMeasured x side b (nodes x side b) ε hε).equation
        (states x side b ε hε hC) = 0) :
    ∀ x side b ε hε hC, ∀ z ∈ Floer.openStrip,
      stripResidual (F.data aL)
        ((W.trineMeasured x side b (nodes x side b) ε hε).map
          (states x side b ε hε hC)) z = 0 := by
  intro x side b ε hε hC
  exact localS_regional_zero_equation W x side b (nodes x side b) ε hε
    (states x side b ε hε hC) (hregion x side b ε hε hC) (hzero x side b ε hε hC)

/-- The base-stage specialization retains the identical measured zero and
physical smoothness. No nonempty-stage or native-strip hypothesis is needed. -/
theorem original_empty_stage_zero_equation
    (W : RetainedJointOriginalDiscW P δ) (hw : SelectedWeight.StageWeight G φ P δ)
    (c : RetainedOrdinaryDiscCarrier P ∅) (node ε : ℝ) (hε : 0 < ε)
    (d : FaceConformalW1p c.2.1 node ε δ
      (W.ordinaryMeasured ∅ c node ε hε).native.chart.planes)
    (hregion : d ∈ (W.ordinaryMeasured ∅ c node ε hε).region)
    (hzero : (W.ordinaryMeasured ∅ c node ε hε).equation d = 0)
    (hsmooth : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞
      (stripMap ((W.ordinaryMeasured ∅ c node ε hε).map d)) Floer.closedStrip) :
    ∀ z ∈ Floer.openStrip,
      stripResidual (P.data ∅) ((W.ordinaryMeasured ∅ c node ε hε).map d) z = 0 := by
  exact ordinary_regional_zero_equation W hw ∅ c node ε hε d hregion hzero hsmooth

end JainFirst.Unconditional.DiscPhysicalEquation.Consumer
