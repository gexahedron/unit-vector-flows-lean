module

public import JainFirst.Unconditional.DiscFiniteEnergy.Family
public import JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryEnergy
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroFiniteEnergy
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.StripCore

/-!
# Finite original energy of the supplied disc correction families

These are per-datum consumers. The caller supplies exactly the states of its
coherent correction family, its original scale bound and fixed attaching nodes.
No common choice of zeros for any other datum is required. The ordinary result
only uses the original smoothness and physical-equation recovery conclusions;
the existing local-S theorem additionally derives those conclusions from the
same measured zero. The still separate correction-existence action is not
asserted here.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscFiniteEnergy

open Floer Floer.V4 NativeInterface.V2 OrdinaryStage SelectedWeight DiscNonlinear
open NativeDiscFacePreglue DiscNonlinear.TrineFace
open _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

/-- Every map of the given ordinary correction family has finite original
energy. This quantifies over all stages, including `s = ∅`, and the complete
original face carrier. The family, scale and nodes are passed through verbatim. -/
theorem ordinaryFamily_finiteEnergy
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
    (s : Finset E) (scale : ℝ) (node : RetainedOrdinaryDiscCarrier P s → ℝ)
    (state : OrdinaryStateFamily W s scale node)
    (hregion : ∀ (c : RetainedOrdinaryDiscCarrier P s) (ε : ℝ)
      (hε : 0 < ε) (hsmall : ε ≤ scale),
      state c ε hε hsmall ∈ (W.ordinaryMeasured s c (node c) ε hε).region)
    (hsmooth : ∀ (c : RetainedOrdinaryDiscCarrier P s) (ε : ℝ)
      (hε : 0 < ε) (hsmall : ε ≤ scale),
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞
        (stripMap ((W.ordinaryMeasured s c (node c) ε hε).map (state c ε hε hsmall)))
        Floer.closedStrip)
    (hEquation : ∀ (c : RetainedOrdinaryDiscCarrier P s) (ε : ℝ)
      (hε : 0 < ε) (hsmall : ε ≤ scale), ∀ z ∈ Floer.openStrip,
      stripResidual (P.data s)
        ((W.ordinaryMeasured s c (node c) ε hε).map (state c ε hε hsmall)) z = 0) :
    ∀ (c : RetainedOrdinaryDiscCarrier P s) (ε : ℝ)
      (hε : 0 < ε) (hsmall : ε ≤ scale),
      IntegrableOn (stripDensity (P.data s)
        ((W.ordinaryMeasured s c (node c) ε hε).map (state c ε hε hsmall)))
        Floer.openStrip := by
  intro c ε hε hsmall
  exact ordinary_measured_finiteEnergy W hw s c (node c) ε hε
    (state c ε hε hsmall) (hregion c ε hε hsmall)
    (hsmooth c ε hε hsmall) (hEquation c ε hε hsmall)

/-- The existing local-S zero-energy theorem applies to each literal map
of the same supplied family. It covers both boundary labels and the complete
original carrier, with its own unchanged scale and attaching nodes. -/
theorem trineFamily_finiteEnergy
    (W : RetainedJointOriginalDiscW P δ) (hεL : 0 < εL) (hπ : εL < Real.pi)
    (scale : ℝ) (node : RetainedOriginalTrineDiscCarrier F aL → ℝ)
    (state : TrineStateFamily W scale node)
    (hregion : ∀ (c : RetainedOriginalTrineDiscCarrier F aL) (ε : ℝ)
      (hε : 0 < ε) (hsmall : ε ≤ scale),
      state c ε hε hsmall ∈
        (W.trineMeasured c.1 c.2.1 c.2.2 (node c) ε hε).region)
    (hzero : ∀ (c : RetainedOriginalTrineDiscCarrier F aL) (ε : ℝ)
      (hε : 0 < ε) (hsmall : ε ≤ scale),
      (W.trineMeasured c.1 c.2.1 c.2.2 (node c) ε hε).equation
        (state c ε hε hsmall) = 0) :
    ∀ (c : RetainedOriginalTrineDiscCarrier F aL) (ε : ℝ)
      (hε : 0 < ε) (hsmall : ε ≤ scale),
      IntegrableOn (stripDensity (F.data aL)
        ((W.trineMeasured c.1 c.2.1 c.2.2 (node c) ε hε).map
          (state c ε hε hsmall))) Floer.openStrip := by
  intro c ε hε hsmall
  exact W.actual_trine_measured_zero_finite_energy hεL hπ c.1 c.2.1 c.2.2
    (node c) ε hε (state c ε hε hsmall) (hregion c ε hε hsmall)
    (hzero c ε hε hsmall)

end JainFirst.Unconditional.DiscFiniteEnergy
