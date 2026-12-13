module
import all JainFirst.Native.BlockF2TraceBound
public import JainFirst.Unconditional.CompactEndCoverage.Bounds
public import JainFirst.Unconditional.CompactEndPhase.Paper
public import JainFirst.Unconditional.MovingEndCoverage.Core
public import JainFirst.Unconditional.MovingEndCoverage.Newton
public import JainFirst.Unconditional.CompactEndFrames.Equation

public import JainFirst.Unconditional.CompactEndFrames.Restored
public import JainFirst.Unconditional.CompactEndResidual.Breaking
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Correct the same joint equation on a prescribed slice and keep uniqueness for small pointwise values. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndCoverage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactCoverSolveFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)

local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactCoverSolveDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactCoverSolveDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactCoverSolveJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

open JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CompactEndResidual

local notation "J" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)
local notation "ν" => (volume.restrict openStrip : Measure Point)


open JainFirst.Unconditional.CompactEndFrames
  JainFirst.Unconditional.CompactEndPhase
  JainFirst.Unconditional.MovingEndCoverage
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.CompactCompositionFrames
  JainFirst.Unconditional.ContinuationEndJets

variable {R : RoundTrip E} {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R}
  {δ : ℝ} (W : JainFirst.Unconditional.CompactEndFrames.Family m e δ)

local notation "S₀" => Floer.closedStrip
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "cut" => (|e.length|+2)
local notation "jetP" => (Jet × (Fibre × ℝ))
local notation "Tgt" => StripLp (E := Fibre) 4
variable (L : ℝ) (hL : W.start ≤ L)
set_option quotPrecheck false
local notation "eqn" => (W.equation L hL)
local notation "State" => StripW1p δ (W.equation L hL).planes 4


open JainFirst.Native.StripAnalysis

def Corrected (phase : StripW1p δ (W.equation L hL).planes 4 →L[ℝ] ℝ)
    (M ρ η : ℝ) (x : State × ℝ) : Prop :=
  x.1 ∈ (eqn).tube.region ∧ x.2 ∈ Ioo (-1 : ℝ) 1 ∧
  HasPhysicalJointInverse phase (fderiv ℝ (W.joint L hL) 0) M ∧
  JointCorrection (W.joint L hL) phase (atPoint W L hL) M ρ η x

theorem solve_joint (hδ : 0 ≤ δ) {M : ℝ} (hM : 0 < M) :
    ∃ ρ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ l hl,
      ∀ phase : StripW1p δ (W.equation l hl).planes 4 →L[ℝ] ℝ,
      HasPhysicalJointInverse phase (fderiv ℝ (W.joint l hl) 0) M →
      2 * M * ‖W.joint l hl 0‖ ≤ ρ →
        ∃ x, Corrected W l hl phase M ρ η x := by
  obtain ⟨B⟩ := exists_fields W
  obtain ⟨r,hr,hB,hr₁,C,hC,k,hk,H⟩ := joint_control W B hδ
  obtain ⟨ρ,hρ,hρ',η,hη,_,h⟩ :=
    joint_zero («J» := (Fibre × ℝ) × Fibre × Fibre) (V := Fibre × ℝ)
      («Y» := Fibre) (p := 4) (μ := ν) hr hC hk hM
  refine ⟨ρ,hρ,η,hη,?_⟩
  intro l hl phase hi he
  let T := W.equation l hl
  let _ : CompleteSpace (StripW1p δ T.planes 4) := Submodule.topologicalClosure.completeSpace _
  obtain ⟨x,hx⟩ := h (X := StripW1p δ T.planes 4) _ _ _ _ (H l hl) phase hi he
  have hh (z : Point) : ‖(T.tube.fullBoundedValue x.1 z,x.2)‖ ≤ C*ρ :=
    ((H l hl).bound z x).trans (mul_le_mul_of_nonneg_left hx.2.2.2.1 hC.le)
  refine ⟨x,?_,?_,hi,hx⟩
  · rw [T.tube.region_eq_fullBoundedValue_preimage,T.tube_radius]
    apply mem_ball_zero_iff.mpr
    refine lt_of_le_of_lt ?_ (hρ'.trans hB)
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hC.le hρ.le)).mpr
    exact fun z ↦ (_root_.norm_fst_le (T.tube.fullBoundedValue x.1 z,x.2)).trans (hh z)
  · apply abs_lt.mp
    rw [← Real.norm_eq_abs]
    exact ((_root_.norm_snd_le (T.tube.fullBoundedValue x.1 0,x.2)).trans (hh 0)).trans_lt (hρ'.trans_le hr₁)

end JainFirst.Unconditional.CompactEndCoverage
