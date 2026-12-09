module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffBounds
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-! The multiplier estimate on the actual joint retained W, with the
same uniform constant before the ordinary stage, face and side, or
the local-S face; no choice of a new section or weight is needed. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "χ" => DiscSpliceCutoff.physicalCutoff
local notation "hχ" => DiscSpliceCutoff.physicalCutoff_contDiff
local notation "SCh" => HamiltonianChord (F.data aL) globalTrine globalEquators

/-- One true measured source-multiplier bound for all the actual
retained ordinary (including empty stage) and local-S rows. The
scalar field is the literal original cutoff at each selected node. -/
theorem exists_physicalCutoff_uniform_source_norm
    (W : RetainedJointOriginalDiscW P δ) :
    ∃ C ≥ (0 : ℝ), ∃ hC : ∀ (side : Bool) (node : ℝ) (z : ℝ × ℝ), z ∈ Floer.openStrip →
        ‖χ side node z‖ + ‖fderiv ℝ (χ side node) z‖ ≤ C,
      (∀ (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)
        (node ε : ℝ) (hε : 0 < ε),
        ‖(W.ordinaryMeasured s c node ε hε).measuredCutoffSource
          (χ c.2.1 node) (hχ c.2.1 node) (hC c.2.1 node)‖ ≤ C) ∧
      (∀ (x : SCh) (side : Bool) (b : RetainedOriginalTrineFaceFibre F aL x side)
        (node ε : ℝ) (hε : 0 < ε),
        ‖(W.trineMeasured x side b node ε hε).measuredCutoffSource
          (χ side node) (hχ side node) (hC side node)‖ ≤ C) := by
  obtain ⟨C,hC₀,hC⟩ := DiscSpliceCutoff.exists_physicalCutoff_uniform_bound
  have hBound (side : Bool) (node : ℝ) (z : ℝ × ℝ) (_ : z ∈ Floer.openStrip) :
      ‖χ side node z‖ + ‖fderiv ℝ (χ side node) z‖ ≤ C :=
    hC side node z
  refine ⟨C,hC₀,hBound,?_,?_⟩
  · intro s c node ε hε
    exact (W.ordinaryMeasured s c node ε hε).norm_measuredCutoffSource_le
      (χ c.2.1 node) (hχ c.2.1 node) hC₀ (hBound c.2.1 node)
  · intro x side b node ε hε
    exact (W.trineMeasured x side b node ε hε).norm_measuredCutoffSource_le
      (χ side node) (hχ side node) hC₀ (hBound side node)

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_physicalCutoff_uniform_source_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_physicalCutoff_uniform_source_norm
