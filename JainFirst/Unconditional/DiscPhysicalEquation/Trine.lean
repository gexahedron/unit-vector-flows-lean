module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroRegularity
import all JainFirst.NativeInterface.V2.Strips

/-! The local-S physical equation of the literal original measured zero.
This is the equation component of the existing local-S regularity theorem;
the original proof is reused, with no second choice of tube or correction. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscPhysicalEquation

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue OrdinaryStage
open _root_.JainFirst.Pairwise.TrineAmbient JainFirst.Analysis DiscNonlinear
open DiscNonlinear.TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "SCh" => HamiltonianChord (F.data aL) globalTrine globalEquators

/-- Every regional zero of the original local-S measured section satisfies
the original Hamiltonian-perturbed Cauchy–Riemann equation pointwise.
Neither native-strip membership nor a separately chosen physical map is used. -/
theorem localS_regional_zero_equation (W : RetainedJointOriginalDiscW P δ)
    (x : SCh) (side : Bool) (b : RetainedOriginalTrineFaceFibre F aL x side)
    (node ε : ℝ) (hε : 0 < ε) :
    let Q := W.trineMeasured x side b node ε hε
    let X := FaceConformalW1p side node ε δ Q.native.chart.planes
    ∀ d : X, d ∈ Q.region → Q.equation d = 0 →
      ∀ z ∈ Floer.openStrip, stripResidual (F.data aL) (Q.map d) z = 0 := by
  dsimp only
  intro d hd hz
  obtain ⟨_, _, _, _, _, hEq, _, _⟩ :=
    W.actual_trine_measured_zero_regular x side b node ε hε d hd hz
  exact hEq

end JainFirst.Unconditional.DiscPhysicalEquation
