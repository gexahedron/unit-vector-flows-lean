module

public import JainFirst.Unconditional.DiscPhysicalNormalization.PhysicalPullback
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Actual interior observations on the original measured source

An interior value of the original tube can be prescribed by an actual smooth
compactly supported variation with both boundary traces zero.  Consequently
any onto two-dimensional physical reading of that value has a bounded lift
on the unchanged measured source.  This lift concerns the observation only;
it is not an inverse of the Floer operator.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounded evaluation of an actual continuous physical coordinate. -/
def physicalEvaluation (z : ClosedStripDomain) :
    C₀(ClosedStripDomain, E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun v ↦ by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact v.toBCF.norm_coe_le_norm z)

@[simp] theorem physicalEvaluation_apply (z : ClosedStripDomain)
    (v : C₀(ClosedStripDomain, E)) : physicalEvaluation z v = v z := rfl

/-- Two physical coordinates of the same inverse field at the same point. -/
def pointObservation (z : ClosedStripDomain) (reading : E →L[ℝ] (ℝ × ℝ)) :
    C₀(ClosedStripDomain, E) →L[ℝ] (ℝ × ℝ) :=
  reading.comp (physicalEvaluation z)

@[simp] theorem pointObservation_apply (z : ClosedStripDomain)
    (reading : E →L[ℝ] (ℝ × ℝ)) (v : C₀(ClosedStripDomain, E)) :
    pointObservation z reading v = reading (v z) := rfl

variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Square, M)}
  {δ node ε : ℝ} {side : Bool}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes

/-- The value at an interior physical point is onto on the actual source,
by a smooth compactly supported field in the original trace planes. -/
theorem physicalValue_interior_surjective (z : ClosedStripDomain)
    (hz : z.val ∈ openStrip) : Surjective (fun b : X ↦ Q.physicalValue b z) := by
  intro e
  obtain ⟨ξ, hξ, hCompact, hBoundary, hValue⟩ := exists_interior_bump hz e
  have hPlanes (s : ℝ) :
      ξ (s, 0) ∈ Q.native.chart.planes false s ∧
        ξ (s, 1) ∈ Q.native.chart.planes true s := by
    rw [(hBoundary s).1, (hBoundary s).2]
    exact ⟨(Q.native.chart.planes false s).zero_mem,
      (Q.native.chart.planes true s).zero_mem⟩
  obtain ⟨v, hJet, _⟩ := mem_stripW1p_of_hasCompactSupport δ
    Q.native.chart.planes hξ hCompact hPlanes
  refine ⟨Q.sourceEquiv v, ?_⟩
  change Q.native.tube.value (Q.sourceEquiv.symm (Q.sourceEquiv v)) z = e
  rw [Q.sourceEquiv.symm_apply_apply, Q.native.tube.value_smooth ξ v hξ hJet z]
  exact hValue

/-- The genuine two-coordinate observation is onto whenever its physical
fibre reading is onto. No equation-kernel hypothesis is introduced. -/
theorem pointPullback_surjective (z : ClosedStripDomain) (hz : z.val ∈ openStrip)
    (reading : E →L[ℝ] (ℝ × ℝ)) (hReading : Surjective reading) :
    Surjective (pullback Q (pointObservation z reading)) := by
  intro y
  obtain ⟨e, he⟩ := hReading y
  obtain ⟨b, hb⟩ := physicalValue_interior_surjective Q z hz e
  refine ⟨b, ?_⟩
  change reading (Q.physicalValue b z) = y
  rw [hb, he]

/-- A bounded lift for the physical observation, in exactly the original
measured source. This supplies constant rank for local kernel transport. -/
theorem pointPullback_has_rightInverse (z : ClosedStripDomain)
    (hz : z.val ∈ openStrip) (reading : E →L[ℝ] (ℝ × ℝ))
    (hReading : Surjective reading) :
    ∃ R : (ℝ × ℝ) →L[ℝ] X,
      (pullback Q (pointObservation z reading)).comp R =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
  (pullback Q (pointObservation z reading)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (pointPullback_surjective Q z hz reading hReading))

end JainFirst.Unconditional.DiscPhysicalNormalization
