module
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Reference
public import JainFirst.Unconditional.CompactEndPhase.Window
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

/-! Each original weighted source carries the restriction of one physical translation test. -/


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

local instance compactPhasePullbackFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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


open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

namespace FixedTest
variable {W} (P : FixedTest W)

/-- This functional uses no length increment. -/
def functional (hδ : 0 ≤ δ) (L : ℝ) (hL : P.neck ≤ L) :
    StripW1p δ (W.equation L (P.start_le.trans hL)).planes 4 →L[ℝ] ℝ :=
  P.reference.functional hδ (e.phaseShift L) (LinearIsometryEquiv.refl ℝ Fibre)

variable (hδ : 0 ≤ δ) (L : ℝ) (hL : P.neck ≤ L)

theorem nonzero : P.functional hδ L hL ≠ 0 :=
  P.reference.functional_nonzero hδ (e.phaseShift L) (LinearIsometryEquiv.refl ℝ Fibre)

theorem kernel :
    IsClosed ((P.functional hδ L hL).ker :
      Set (StripW1p δ (W.equation L (P.start_le.trans hL)).planes 4)) ∧
    Module.finrank ℝ (StripW1p δ (W.equation L (P.start_le.trans hL)).planes 4 ⧸
        (P.functional hδ L hL).ker) = 1 :=
  P.reference.kernel_closed_codim_one hδ (e.phaseShift L) (LinearIsometryEquiv.refl ℝ Fibre)

theorem pullback (x : StripW1p δ (W.equation L (P.start_le.trans hL)).planes 4)
    (hx : x ∈ (W.equation L (P.start_le.trans hL)).tube.region) :
    shiftedPhysicalMap (e.phaseShift L) ((W.equation L (P.start_le.trans hL)).tube.map x) ∈
      P.reference.domain ∧
    P.reference.phase (shiftedPhysicalMap (e.phaseShift L)
      ((W.equation L (P.start_le.trans hL)).tube.map x)) = P.functional hδ L hL x := by
  apply P.reference.pullback hδ _ _ (LinearIsometryEquiv.refl ℝ Fibre)
    ((W.radius L (P.start_le.trans hL)).trans (W.radius P.neck P.start_le).symm) ?_ x hx
  intro z hz v hv
  exact matched_tube W P.neck L P.start_le (P.start_le.trans hL) P.large (P.large.trans hL)
    z hz ((P.late _ le_rfl z hz).trans (P.late L hL z hz).symm) v hv

/-- On the original jointly varying domain the scalar equation factors through
the very same projection to the section coordinate for every increment. -/
theorem joint_pullback
    (p : StripW1p δ (W.equation L (P.start_le.trans hL)).planes 4 × ℝ)
    (hp : p ∈ (W.equation L (P.start_le.trans hL)).tube.region ×ˢ Ioo (-1 : ℝ) 1) :
    P.reference.phase (shiftedPhysicalMap (e.phaseShift L)
      ((W.equation L (P.start_le.trans hL)).tube.map p.1)) =
      (P.functional hδ L hL).comp (ContinuousLinearMap.fst ℝ _ ℝ) p :=
  (P.pullback hδ L hL p.1 hp.1).2

end FixedTest

end JainFirst.Unconditional.CompactEndPhase
