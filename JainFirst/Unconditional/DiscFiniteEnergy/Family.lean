module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.StripCore

/-!
# The supplied disc-face states and their original physical energy

This is a view of one already supplied family of states of the original W.
It makes no choice of corrections, inverses, frames, faces, or representatives.
Each datum has its own supplied scale bound and fixed attaching nodes.
A coherent correction family supplies such states by forgetting its
additional inverse and continuity properties; no choices are made here.

Region membership, zero, smoothness and physical equation are kept separate
from finite energy. In particular no native Strip or energy property occurs
in the data of the supplied family.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscFiniteEnergy

open Floer Floer.V4 NativeInterface.V2 OrdinaryStage DiscNonlinear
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

local notation "SCh" => HamiltonianChord (F.data aL) globalTrine globalEquators
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable (W : RetainedJointOriginalDiscW P δ)

/-- The literal measured source of an ordinary face of the original W. -/
abbrev OrdinaryState (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)
    (node ε : ℝ) (hε : 0 < ε) :=
  FaceConformalW1p c.2.1 node ε δ
    (W.ordinaryMeasured s c node ε hε).native.chart.planes

/-- The literal measured source of a local-S face of the same original W. -/
abbrev TrineState (x : SCh) (side : Bool)
    (b : RetainedOriginalTrineFaceFibre F aL x side)
    (node ε : ℝ) (hε : 0 < ε) :=
  FaceConformalW1p side node ε δ
    (W.trineMeasured x side b node ε hε).native.chart.planes

/-- An arbitrary supplied family for one ordinary datum, in its exact W sources.
The node is fixed before the scale. This is data, without any zero or energy
assumption and without any selection of new corrections. -/
abbrev OrdinaryStateFamily (s : Finset E) (scale : ℝ)
    (node : RetainedOrdinaryDiscCarrier P s → ℝ) :=
  ∀ (c : RetainedOrdinaryDiscCarrier P s) (ε : ℝ) (hε : 0 < ε),
    ε ≤ scale → OrdinaryState W s c (node c) ε hε

/-- The analogous supplied family for the original local-S datum. -/
abbrev TrineStateFamily (scale : ℝ)
    (node : RetainedOriginalTrineDiscCarrier F aL → ℝ) :=
  ∀ (c : RetainedOriginalTrineDiscCarrier F aL) (ε : ℝ) (hε : 0 < ε),
    ε ≤ scale → TrineState W c.1 c.2.1 c.2.2 (node c) ε hε

end JainFirst.Unconditional.DiscFiniteEnergy
