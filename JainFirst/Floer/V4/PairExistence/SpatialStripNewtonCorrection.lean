module

public import JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
public import JainFirst.Floer.V4.PairExistence.SpatialStripQuadratic
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation

/-! The native Newton correction solves the restored physical equation
in the same completed moving-trace space. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Analysis JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Source" => StripW1p δ planes 4
local notation "Target" => StripLp (E := E) 4
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable (T : SpatialStripTube I (M := M) δ planes)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))

local notation "D" => T.spatialLinearization background U hU G F hG hF

/-- A bounded right inverse of the actual spatial derivative and the
stated coefficient bounds give a weak zero of the restored equation.
Both nonlinear traces are subsequently read through the actual tube. -/
theorem exists_spatialOffsetSection_zero_in_nativeSlice
    (e : Target) (he : (e : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ*|z.1|) • F (background z,0))
    (hδ : 0 ≤ δ) (hbackground : background ∈ boundedCompositionDomain U)
    (Q : Target →L[ℝ] Source) (hQ : (D).comp Q = ContinuousLinearMap.id ℝ Target)
    {r A C K : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hBound : ‖Q‖ ≤ A) (hValue : ‖T.fullBoundedValue‖ ≤ C)
    (hRegion : closedBall (0 : Source) r ⊆ T.region)
    (hLipschitz : ∀ z : Point, ∀ u v : E, u ∈ ball (0 : E) T.radius → v ∈ ball (0 : E) T.radius →
      ‖G (background z,u)-G (background z,v)‖ ≤ K*‖u-v‖ ∧
      ‖fiberHadamardFactor F (background z,u)-fiberHadamardFactor F (background z,v)‖ ≤ K*‖u-v‖)
    (hSmall : 4*A*(2*K*C)*r ≤ 1) (hDefect : A*‖e‖ ≤ r/2) :
    ∃ b ∈ closedBall (0 : Source) r,
      b ∈ Q.range ∧
      T.spatialOffsetSection background U hU G F hG hF e b = 0 ∧
      ‖b‖ ≤ 2*A*‖e‖ ∧
      (∀ y ∈ closedBall (0 : Source) r, y ∈ Q.range →
        T.spatialOffsetSection background U hU G F hG hF e y = 0 → y = b) ∧
      IsWeakCauchyRiemannOn 4 JainFirst.Native.StripAnalysis.complexClosedStrip
        (fun z v ↦ G (background (z.re,z.im),v)) (fun z v ↦ -F (background (z.re,z.im),v))
        (fun z ↦ T.fullBoundedValue b (z.re,z.im)) := by
  let S := T.spatialOffsetSection background U hU G F hG hF e
  let S₀ := T.spatialSection background U hU G F hG hF
  let : CompleteSpace Source := Submodule.topologicalClosure.completeSpace _
  have hRem (b : Source) : remainder S D b = remainder S₀ D b := by
    unfold remainder S S₀ spatialOffsetSection
    abel
  have hQuad (x : Source) (hx : x ∈ closedBall (0 : Source) r)
      (y : Source) (hy : y ∈ closedBall (0 : Source) r) :
      ‖remainder S D x-remainder S D y‖ ≤ (2*K*C)*(‖x‖+‖y‖)*‖x-y‖ := by
    rw [hRem,hRem]
    exact T.norm_spatialRemainder_sub_le background U hU G F hG hF hbackground
      hRegion hC hK hValue hLipschitz x y hx hy
  have hS : S 0 = e := T.spatialOffsetSection_zero background U hU G F hG hF e
  obtain ⟨b,hb,hQR,hZero,hNorm,hUnique,_⟩ := exists_unique_zero_in_slice S D Q hA (by positivity) hr
    hQ hBound hQuad hSmall (by rwa [hS])
  exact ⟨b,hb,hQR,hZero,by simpa only [hS] using hNorm,hUnique,
    T.spatialOffsetSection_zero_isWeakCauchyRiemannOn background U hU G F hG hF e he hδ hbackground b
      (hRegion hb) hZero⟩

end JainFirst.NativeInterface.V2.SpatialStripTube
