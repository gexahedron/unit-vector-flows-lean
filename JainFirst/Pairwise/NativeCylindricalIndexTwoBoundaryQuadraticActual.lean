module

public import JainFirst.Floer.V4.PairExistence.SpatialStripQuadratic
public import JainFirst.Unconditional.StageGluing.Nonlinear.Estimate.SubBall
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRelativeRemainder
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! The exact restored weighted strip equation has uniform quadratic
control on the original completed Newton ball. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis Floer NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.StripGluing JainFirst.Unconditional.StageGluing.Nonlinear.Estimate

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance quadraticActualFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The completed strip equation has the two estimates needed for
Newton and for reverse recovery. The latter uses small physical values,
and does not presume smallness of the entire weighted norm. -/
@[expose] def CylindricalQuadraticEstimate
    {X Y E' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E']
    (region : Set X) (read : X → (Point →ᵇ E')) (f : X → Y) (D : X →L[ℝ] Y)
    (r C K q : ℝ) : Prop :=
  closedBall (0 : X) r ⊆ region ∧
  (∀ x ∈ closedBall (0 : X) r, ∀ y ∈ closedBall (0 : X) r,
    ‖remainder f D x - remainder f D y‖ ≤ C*(‖x‖+‖y‖)*‖x-y‖) ∧
  (∀ y : X, y ∈ region → ‖read y‖ < q → ‖remainder f D y‖ ≤ K*‖read y‖*‖y‖)

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
local notation "Dom" => (StripW1p δ planes 4)
local notation "Target" => (StripLp (E := E) 4)

/-- Pass the quantitative estimates to the literal original completed
equation without changing its offset, derivative, trace or weight. -/
theorem quadratic_of_actualCoefficients
    (Tsp : SpatialStripTube I (M := M) δ planes)
    (β : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hg : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 Tsp.radius))
    (hf : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 Tsp.radius))
    (hβ : β ∈ boundedCompositionDomain U)
    (J : Point → E → E →L[ℝ] E) (Q : Point → E → E)
    (E₀ : Dom → Target) (D : Dom →L[ℝ] Target) (offset : Target) (hZero : E₀ 0 = offset)
    (hDeriv : HasFDerivAt E₀ D 0)
    (hState : ∀ x ∈ Tsp.region, E₀ x =ᵐ[ν] fun z ↦
      (x.val z).2.1 + J z (Tsp.fullBoundedValue x z) (x.val z).2.2 +
        Real.exp (δ*|z.1|) • Q z (Tsp.fullBoundedValue x z))
    (hStitch : ∀ z ∈ openStrip, ∀ v ∈ ball (0 : E) Tsp.radius,
      G (β z,v) = J z v ∧ F (β z,v) = Q z v)
    {r q K C : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hReader : ‖Tsp.fullBoundedValue‖ ≤ C)
    (hSmall : C*r < q) (hq : q ≤ Tsp.radius)
    (hLip : ∀ z x y, x ∈ ball (0 : E) q → y ∈ ball 0 q →
      ‖G (β z,x)-G (β z,y)‖ ≤ K*‖x-y‖ ∧
      ‖fiberHadamardFactor F (β z,x)-fiberHadamardFactor F (β z,y)‖ ≤ K*‖x-y‖) :
    CylindricalQuadraticEstimate (X := Dom) (Y := Target) (E' := E)
      Tsp.region Tsp.fullBoundedValue E₀ D r (2*K*C) (2*K) q := by
  let Eqn := Tsp.spatialOffsetSection β U hU G F hg hf offset
  obtain ⟨hReg,hQuad⟩ := spatialOffsetSection_quadratic_of_subBall Tsp β U hU G F hg hf hβ offset
    hK hReader hSmall hq (fun z _ x hx y hy ↦ hLip z x y hx hy)
  have h0 : (0 : Dom) ∈ Tsp.region := hReg (mem_closedBall_self hr.le)
  have hOn : EqOn E₀ Eqn Tsp.region :=
    eqOn_restoredOffset_of_actualCoefficients Tsp β U hU G F hg hf hβ J Q E₀ offset hZero h0 hState hStitch
  have hN : Tsp.region ∈ 𝓝 (0 : Dom) :=
    mem_of_superset (closedBall_mem_nhds (0 : Dom) hr) hReg
  have hEg : E₀ =ᶠ[𝓝 (0 : Dom)] Eqn := hOn.eventuallyEq_of_mem hN
  have hD : D = fderiv ℝ Eqn 0 := hDeriv.fderiv.symm.trans hEg.fderiv_eq
  have hrem (x : Dom) (hx : x ∈ Tsp.region) :
      remainder E₀ D x = remainder Eqn (fderiv ℝ Eqn 0) x := by
    rw [remainder,remainder,hOn hx,hOn h0,hD]
  refine ⟨hReg,fun x hx y hy ↦ ?_,fun y hy hySmall ↦ ?_⟩
  · rw [hrem x (hReg hx),hrem y (hReg hy)]
    exact hQuad x hx y hy
  let Lin := Tsp.spatialLinearization β U hU G F hg hf
  have hLin : fderiv ℝ Eqn 0 = Lin :=
    (Tsp.spatialOffsetSection_hasFDerivAt_zero β U hU G F hg hf offset hβ).fderiv
  rw [hrem y hy,hLin,remainder_spatialOffsetSection]
  exact norm_spatialRemainder_le_physicalValue Tsp β U hU G F hg hf hβ hK hLip y hy hySmall

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.quadratic_of_actualCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.quadratic_of_actualCoefficients
