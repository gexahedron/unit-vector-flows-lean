module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredPhysicalBall
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredEquation

/-! Read the given small-ball correction of a fixed original local-S W
row in its original native chart. This transports the same state and
its Hamiltonian-corrected weak equation, endpoints and brane traces.
No inverse or smooth recovery for an arbitrary weak zero is asserted. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

open Floer Floer.V4 NativeDiscFacePreglue OrdinaryStage NativeInterface.V2
open _root_.JainFirst.Pairwise.TrineAmbient TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "E₃" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "SCh" => HamiltonianChord (F.data aL) globalTrine globalEquators

variable (W : RetainedJointOriginalDiscW P δ)

/-- The source ball is in the original physical half-radius ball of this
actual fixed Q. A zero supplied in it is the very same native state,
with exact unscaled weak residual, original both traces and ends. -/
theorem actual_trine_fixed_measured_ball_readback
    (x : SCh) (side : Bool) (b : RetainedOriginalTrineFaceFibre F aL x side)
    (node ε : ℝ) (hε : 0 < ε) {C : ℝ} (hC : 0 ≤ C) :
    let Q := W.trineMeasured x side b node ε hε
    let X := FaceConformalW1p side node ε δ Q.native.chart.planes
    ‖Q.physicalValue‖ ≤ C →
    ∃ ρ > (0 : ℝ), ρ = ((W.radius/2)/2)/(C+1) ∧
      ∀ d ∈ closedBall (0 : X) ρ, d ∈ Q.region ∧
        (∀ z : Point, Q.readValue d z ∈ ball (0 : E₃) (W.radius/2)) ∧
        (Q.equation d = 0 →
          let u := Q.sourceEquiv.symm d
          Q.sourceEquiv u = d ∧ u ∈ Q.native.chart.region ∧
          Q.native.chart.sectionMap u = 0 ∧
          (∀ t : ChordInterval, Q.map d (chordStart,t) = x.val t ∧
            Q.map d (chordFinish,t) = x.val t) ∧
          (∀ (edge : Bool) (s : ℝ), stripMap (Q.map d) (s,if edge then 1 else 0) ∈
            (trineArcBrane edge).support) ∧
          (∀ᵐ z ∂ν,
            (u.val z).2.1 +
              Q.native.tube.pairPrincipalInFrame (F.data aL) z (Q.readValue d z) (u.val z).2.2 +
              Real.exp (δ*|z.1|) •
                Q.native.tube.pairZerothResidualInFrame (F.data aL) z (Q.readValue d z) = 0)) := by
  let Q := W.trineMeasured x side b node ε hε
  dsimp only
  intro hCgood
  have hRad : Q.native.tube.radius = W.radius :=
    (W.trine x side b node ε hε).property.2.1
  have hLe : W.radius/2 ≤ Q.native.tube.radius := by
    rw [hRad]
    exact half_le_self W.radius_pos.le
  obtain ⟨ρ,hρ,hR,hBall⟩ := Q.exists_closed_source_ball_in_physical_ball
    (half_pos W.radius_pos) hLe hC hCgood
  refine ⟨ρ,hρ,hR,?_⟩
  intro d hd
  obtain ⟨hdReg,_,hv⟩ := hBall d hd
  refine ⟨hdReg,hv,?_⟩
  intro hd0
  let u := Q.sourceEquiv.symm d
  have huReg : u ∈ Q.native.chart.region := hdReg
  have hu0 : Q.native.chart.sectionMap u = 0 := (Q.equation_eq_zero_iff_native d).1 hd0
  have hWeak := Q.native.weak_section u huReg
  rw [hu0] at hWeak
  refine ⟨Q.sourceEquiv.apply_symm_apply d,huReg,hu0,Q.map_ends d,?_,?_⟩
  · intro edge s
    have hEdge := Q.map_original_boundary hdReg edge s
    cases edge
    · exact hEdge
    · exact hEdge
  · exact hWeak.symm.trans (Lp.coeFn_zero _ _ _)

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actual_trine_fixed_measured_ball_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actual_trine_fixed_measured_ball_readback
