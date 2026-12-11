module

public import JainFirst.Unconditional.DiscPhysicalNormalization.PhysicalPullback
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets

/-!
# Compact physical fields in the unchanged measured source

The observation clocks used for a disc slice are multiplied by an interior
smooth cutoff.  This file realizes their actual compact fields in the same
weighted completion and reads them back pointwise through the retained tube.
It introduces no new source norm, frame, boundary plane or right inverse of
the Floer equation.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Floer NativeInterface.V2 DiscNonlinear DiscNonlinear.TrineFace
open CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Square, M)}
  {δ node ε : ℝ} {side : Bool}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes

/-- A compact interior field has both original trace conditions, because
its values vanish on the two physical boundary edges. -/
theorem compact_interior_field_trace (ξ : Point → E)
    (hSupport : tsupport ξ ⊆ openStrip) (s : ℝ) :
    ξ (s, 0) ∈ Q.native.chart.planes false s ∧
      ξ (s, 1) ∈ Q.native.chart.planes true s := by
  have hLower : (s, (0 : ℝ)) ∉ tsupport ξ := by
    intro h
    have hh := hSupport h
    exact (lt_irrefl (0 : ℝ)) hh.1
  have hUpper : (s, (1 : ℝ)) ∉ tsupport ξ := by
    intro h
    have hh := hSupport h
    exact (lt_irrefl (1 : ℝ)) hh.2
  rw [image_eq_zero_of_notMem_tsupport hLower,
    image_eq_zero_of_notMem_tsupport hUpper]
  exact ⟨(Q.native.chart.planes false s).zero_mem,
    (Q.native.chart.planes true s).zero_mem⟩

/-- The literal compact field is represented in the original measured
completion. Its continuous physical values are the same field everywhere
on the closed strip, including both boundaries. -/
theorem exists_measured_compact_field (ξ : Point → E)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip) (hCompact : HasCompactSupport ξ)
    (hSupport : tsupport ξ ⊆ openStrip) :
    ∃ b : X, ∀ z : ClosedStripDomain, Q.physicalValue b z = ξ z.val := by
  obtain ⟨v, hJet, _⟩ := mem_stripW1p_of_hasCompactSupport δ
    Q.native.chart.planes hξ hCompact (compact_interior_field_trace Q ξ hSupport)
  refine ⟨Q.sourceEquiv v, fun z ↦ ?_⟩
  change Q.native.tube.value (Q.sourceEquiv.symm (Q.sourceEquiv v)) z = ξ z.val
  rw [Q.sourceEquiv.symm_apply_apply]
  exact Q.native.tube.value_smooth ξ v hξ hJet z

/-- Choose each compact clock lift once; no different representative is
selected when the resulting moment matrix is used. -/
def measuredCompactField (ξ : Point → E)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip) (hCompact : HasCompactSupport ξ)
    (hSupport : tsupport ξ ⊆ openStrip) : X :=
  (exists_measured_compact_field Q ξ hξ hCompact hSupport).choose

theorem measuredCompactField_readback (ξ : Point → E)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip) (hCompact : HasCompactSupport ξ)
    (hSupport : tsupport ξ ⊆ openStrip) (z : ClosedStripDomain) :
    Q.physicalValue (measuredCompactField Q ξ hξ hCompact hSupport) z = ξ z.val :=
  (exists_measured_compact_field Q ξ hξ hCompact hSupport).choose_spec z

end JainFirst.Unconditional.DiscPhysicalNormalization
