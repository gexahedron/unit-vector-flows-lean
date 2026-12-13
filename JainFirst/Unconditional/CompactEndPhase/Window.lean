module
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.CompactEndFrames.Family
public import JainFirst.Unconditional.CompactEndFrames.Sections
public import JainFirst.Unconditional.CompactEndFrames.Pieces
public import JainFirst.Unconditional.CompactEndFrames.Translate
public import JainFirst.Unconditional.CompactCompositionFrames.Trace

public import JainFirst.Unconditional.CompactEndFrames.Restored
public import JainFirst.Unconditional.CompactEndResidual.Breaking
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! The entire original tube coincides on the translated test window. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndPhase
open JainFirst.Unconditional.CompactEndFrames
  JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option maxRecDepth 4096
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactPhaseWindowFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

open JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CompactEndResidual

local notation "J" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)
local notation "ν" => (volume.restrict openStrip : Measure Point)


open JainFirst.Unconditional.CompactCompositionFrames (AmbientFlow Transports)
open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "S₀" => Floer.closedStrip
local notation "Iₛ" => sphereProductModel D

variable {R : RoundTrip E} {m : NondegenerateEnd R.base R.lower R.upper}
  {e : Breaking R} {δ : ℝ} (W : Family m e δ)


theorem matched_matrix (L K : ℝ) (hL : W.start ≤ L) (hK : W.start ≤ K)
    {B : ℝ} (h₁ : 2*(B+1) ≤ L) (h₂ : 2*(B+1) ≤ K) (z : Point)
    (hz : z ∈ componentPhaseWindow B) :
    stripMap (W.atLength L hL).frame.matrix (z - (e.phaseShift L,0)) =
      stripMap (W.atLength K hK).frame.matrix (z - (e.phaseShift K,0)) := by
  rcases z with ⟨s,r⟩
  cases e with
  | neg t ht i x y w u =>
    have h := left_matrix _ W.flow _ _ W.transports _ (W.atLength L hL).frame_eq
      s r (componentPhaseWindow_negative_plateau h₁ hz).2
    have h' := left_matrix _ W.flow _ _ W.transports _ (W.atLength K hK).frame_eq
      s r (componentPhaseWindow_negative_plateau h₂ hz).2
    simpa only [Breaking.phaseShift,Prod.mk_sub_mk,sub_zero] using h.trans h'.symm
  | pos t ht o x y w u =>
    have h := right_matrix _ W.flow _ _ W.transports _ (W.atLength L hL).frame_eq
      s r (componentPhaseWindow_positive_plateau h₁ hz).2
    have h' := right_matrix _ W.flow _ _ W.transports _ (W.atLength K hK).frame_eq
      s r (componentPhaseWindow_positive_plateau h₂ hz).2
    simpa only [Breaking.phaseShift,Prod.mk_sub_mk,sub_zero,sub_neg_eq_add] using h.trans h'.symm

/-- Only the spatial features enter the readout, even though the equation uses the clock. -/
theorem matched_tube (L K : ℝ) (hL : W.start ≤ L) (hK : W.start ≤ K)
    {B : ℝ} (h₁ : 2*(B+1) ≤ L) (h₂ : 2*(B+1) ≤ K) (z : Point)
    (hz : z ∈ componentPhaseWindow B)
    (hc : stripMap (e.preglue m L) (z - (e.phaseShift L,0)) =
      stripMap (e.preglue m K) (z - (e.phaseShift K,0)))
    (v : Fibre) (hv : v ∈ ball (0 : Fibre) (W.equation K hK).tube.radius) :
    (W.equation L hL).tube.tube (z - (e.phaseShift L,0),v) =
      (W.equation K hK).tube.tube (z - (e.phaseShift K,0),v) := by
  rw [W.radius] at hv
  have ht (a : ℝ) : z - (a,0) ∈ S₀ := by
    change z.2 - (0 : ℝ) ∈ Icc (0:ℝ) 1
    rw [sub_zero]
    exact Ioo_subset_Icc_self hz.2
  apply (J).isSmoothEmbedding.isEmbedding.injective
  rw [← (W.equation L hL).readout_tube _ (ht _) v hv,
    ← (W.equation K hK).readout_tube _ (ht _) v hv,W.readout_eq,W.readout_eq]
  unfold Family.equation
  rw [(W.atLength L hL).features_eq,(W.atLength K hK).features_eq]
  have hf := matched_matrix W L K hL hK h₁ h₂ z hz
  change W.readout (((chordParameter (z.2 - 0) : ℝ),
      J (stripMap (e.preglue m L) (z - (e.phaseShift L,0))),
      stripMap (W.atLength L hL).frame.matrix (z - (e.phaseShift L,0))),v) =
    W.readout (((chordParameter (z.2 - 0) : ℝ),
      J (stripMap (e.preglue m K) (z - (e.phaseShift K,0))),
      stripMap (W.atLength K hK).frame.matrix (z - (e.phaseShift K,0))),v)
  rw [hc,hf]

end JainFirst.Unconditional.CompactEndPhase
