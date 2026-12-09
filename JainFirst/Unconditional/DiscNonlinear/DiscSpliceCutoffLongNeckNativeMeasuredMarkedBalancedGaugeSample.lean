module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedLogAnnulusDensity
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedNodalBalancedCutoff
import Mathlib.Tactic.Linarith

/-! The exact marked value of the gauged field on the actual measured row.
The point normalization controls the projected nonconstant sample, not the
central angular mean by itself. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ENNReal Interval Manifold

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval

/-- Consume the readout of the already selected actual measured marked
sample. The gauge at the literal balanced point is the supplied physical
frame composed with the fixed reference inverse, exactly as in the
held-scale physical forcing identity. No choice of a new reader, frame,
or value representative is made. -/
theorem nativeMeasuredMarkedBalancedGauge_projectedComplement_sample
    {N E H M : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
    {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M}
    {centre : C(Sq,M)} {δ : ℝ} {side : Bool} {node R : ℝ}
    (Q : ConformalRetainedDiscSection A x lower upper centre δ side node (Real.exp (-3*R)))
    (e₀ eStar : (N × N) ≃L[ℝ] E)
    (g : Point → E →L[ℝ] E)
    (hg : g (markedNodalBalancedPoint side node (Real.exp (-3*R))) =
      (eStar : (N × N) →L[ℝ] E).comp (e₀.symm : E →L[ℝ] (N × N)))
    (r : FaceConformalW1p side node (Real.exp (-3*R)) δ Q.native.chart.planes →L[ℝ] N)
    (hr : ∀ u, r u = (eStar.symm
      (Q.readValue u (markedNodalBalancedPoint side node (Real.exp (-3*R))))).1)
    (v : FaceConformalW1p side node (Real.exp (-3*R)) δ Q.native.chart.planes) :
    let p := discNeckLogPolar side node R
    let u (q : Point) := Ring.inverse (g (p q)) (Q.readValue v (p q))
    let m (y : ℝ) : N :=
      Real.pi⁻¹ • ∫ θ in 0..Real.pi, (e₀.symm (u (1/2+y/R,θ))).1
    let h (q : Point) : E := u q - e₀ (m (R*(q.1-1/2)),0)
    let qStar : Point := (1/2,Real.pi/2)
    (e₀.symm (u qStar)).1 = r v ∧
    (e₀.symm (h qStar)).1 = r v - m 0 ∧
    (r v = 0 → m 0 = -(e₀.symm (h qStar)).1) := by
  let p := discNeckLogPolar side node R
  let qStar : Point := (1/2,Real.pi/2)
  let pStar := markedNodalBalancedPoint side node (Real.exp (-3*R))
  let u (q : Point) := Ring.inverse (g (p q)) (Q.readValue v (p q))
  let m (y : ℝ) : N :=
    Real.pi⁻¹ • ∫ θ in 0..Real.pi, (e₀.symm (u (1/2+y/R,θ))).1
  let h (q : Point) : E := u q - e₀ (m (R*(q.1-1/2)),0)
  have hc : sideCoordinate side node (p qStar) = sideCoordinate side node pStar :=
    (markedLogAnnulus_balanced_sideCoordinate side node R).trans
      (sideCoordinate_markedNodalBalancedPoint side node (Real.exp (-3*R))).symm
  have hp : p qStar = pStar := by
    have hre := congrArg Complex.re hc
    have him := congrArg Complex.im hc
    rw [sideCoordinate_re,sideCoordinate_re] at hre
    rw [sideCoordinate_im,sideCoordinate_im] at him
    cases side <;> simp at hre him <;> exact Prod.ext (by linarith) (by linarith)
  let e : E ≃L[ℝ] E := e₀.symm.trans eStar
  let U : (E →L[ℝ] E)ˣ :=
    { val := e.toContinuousLinearMap
      inv := e.symm.toContinuousLinearMap
      val_inv := ContinuousLinearMap.ext e.apply_symm_apply
      inv_val := ContinuousLinearMap.ext e.symm_apply_apply }
  have hU : (U : E →L[ℝ] E) = g pStar := hg.symm
  have hAt : u qStar = e₀ (eStar.symm (Q.readValue v pStar)) := by
    change Ring.inverse (g (p qStar)) (Q.readValue v (p qStar)) = _
    rw [hp,← hU,Ring.inverse_unit] ; rfl
  have hSample : (e₀.symm (u qStar)).1 = r v := by
    rw [hAt,e₀.symm_apply_apply,hr]
  have hClock : R*(qStar.1-1/2) = 0 := by simp [qStar]
  have hComplement : (e₀.symm (h qStar)).1 = r v - m 0 := by
    change (e₀.symm (u qStar - e₀ (m (R*(qStar.1-1/2)),0))).1 = _
    rw [hClock,map_sub,e₀.symm_apply_apply]
    change (e₀.symm (u qStar)).1 - m 0 = _
    rw [hSample]
  refine ⟨hSample,hComplement,?_⟩
  intro hv
  rw [hComplement,hv,zero_sub,neg_neg]

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.nativeMeasuredMarkedBalancedGauge_projectedComplement_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.nativeMeasuredMarkedBalancedGauge_projectedComplement_sample
