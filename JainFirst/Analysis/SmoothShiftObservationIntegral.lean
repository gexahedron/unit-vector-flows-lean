module

public import JainFirst.Analysis.SmoothBoundedObservationIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import all Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Smooth raw integrals of shifted physical observations

On a bounded shift interval the translated supports lie in one compact
source set. Restricting the original bounded state reader to that set
reduces the raw integral to the compact-source observation theorem.
Only the observation kernel is shifted; no source derivative of the
unknown state or smooth action on its ambient space is assumed.
-/

public noncomputable section

open Function MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)

variable {X Z F W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A compactly supported smooth observation of the original finite
physical readout has a jointly C∞ raw integral in shift and state. -/
theorem contDiffOn_raw_shiftObservationIntegral
    (background : Point →ᵇ Z) (read : X →L[ℝ] (Point →ᵇ F))
    (physical : Z × F → W) (hphysical : ContDiff ℝ ∞ physical)
    (K : Point × W → ℝ) (hK : ContDiff ℝ ∞ K)
    (C : Set Point) (hC : IsCompact C)
    (hKS : ∀ z w, z ∉ C → K (z, w) = 0) (e : Point) :
    ContDiffOn ℝ ∞ (fun q : ℝ × X ↦
      ∫ z : Point, K (z - q.1 • e, physical (background z, read q.2 z)))
      (ball (0 : ℝ) 1 ×ˢ (univ : Set X)) := by
  let addShift (p : Point × ℝ) : Point := p.1 + p.2 • e
  let C' : Set Point := addShift '' (C ×ˢ closedBall (0 : ℝ) 1)
  have hC' : IsCompact C' :=
    (hC.prod (isCompact_closedBall (0 : ℝ) 1)).image
      (continuous_fst.add (continuous_snd.smul continuous_const))
  let : CompactSpace C' := isCompact_iff_compactSpace.1 hC'
  let μ₀ : Measure Point := volume.restrict C'
  let : IsFiniteMeasure μ₀ := isFiniteMeasure_restrict.2 hC'.measure_lt_top.ne
  let μ : Measure C' := μ₀.comap Subtype.val
  let position : C(C', Point) := ⟨Subtype.val, continuous_subtype_val⟩
  let restrictedBackground : C(C', Z) :=
    ⟨fun z ↦ background (z : Point), background.continuous.comp continuous_subtype_val⟩
  let restrictedRead : X →L[ℝ] (C' →ᵇ F) :=
    (BoundedContinuousFunction.compContinuousCLM F ℝ position).comp read
  let integrand (q : ℝ × X) (z : Point) :=
    K (z - q.1 • e, physical (background z, read q.2 z))
  have hCompact : ContDiff ℝ ∞
      (fun q : ℝ × X ↦ ∫ z : C', integrand q (z : Point) ∂μ) :=
    contDiff_compact_shiftObservation μ position restrictedBackground restrictedRead
      physical hphysical K hK e
  have hSubtype (q : ℝ × X) :
      (∫ z : C', integrand q (z : Point) ∂μ) = ∫ z in C', integrand q z := by
    change (∫ z : C', integrand q (z : Point)
      ∂((volume.restrict C').comap Subtype.val)) = _
    rw [integral_subtype_comap hC'.measurableSet]
    rw [Measure.restrict_restrict_of_subset (Subset.rfl : C' ⊆ C')]
  have hOff (q : ℝ × X) (hq : q ∈ ball (0 : ℝ) 1 ×ˢ (univ : Set X)) :
      ∀ z : Point, z ∉ C' → integrand q z = 0 := by
    intro z hz
    apply hKS
    intro hmem
    apply hz
    refine ⟨(z - q.1 • e, q.1), ⟨hmem, ball_subset_closedBall hq.1⟩, ?_⟩
    exact sub_add_cancel z (q.1 • e)
  apply hCompact.contDiffOn.congr
  intro q hq
  exact ((hSubtype q).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hOff q hq))).symm

end JainFirst.Analysis
