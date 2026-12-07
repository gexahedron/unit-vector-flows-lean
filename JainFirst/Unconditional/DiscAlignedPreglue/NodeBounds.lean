module

public import JainFirst.Unconditional.DiscRightInverse.Nodal

/-!
# Uniform evaluation bounds as the boundary node moves

The realization of a retained physical section already contains a two-sided,
uniform comparison between its frame and the model tangent norm. At the
centre of that same section this bounds `frameInverse` on the entire closed
strip. Combining this with the completed tube's bounded value reader bounds
the defined chart-reading composite `nodeEvaluation` for any fixed brane
chart point, uniformly over the closed strip. Its interpretation as an
intrinsic physical evaluation uses the existing `nodeEvaluation_spec`,
including compatibility of the brane point and the strip value, and the
boundary-plane clauses.

For a stationary face strip, its section, tube and retained disc-chart centre
stay fixed while the node varies. The chart's `centre_embedding` and the
stationary endpoint identities supply that point compatibility at every
node. The existing `lowerNodeEvaluation_spec` and `upperNodeEvaluation_spec`
then identify the bounded composite with the actual physical evaluation.
`exists_faceNodeEvaluation_uniform_bound` provides one bound before the node
is chosen, with no supplied frame-bound premise.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance nodeBoundsExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Pt" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)

section PhysicalSection

variable {axes : Dart E → Vec3} {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}

/-- The inverse frame of a retained physical section at its centre has one
operator-norm bound on the whole closed strip. The bound is derived from
that section's actual `SectionRealized` witness. -/
theorem exists_frameInverse_uniform_bound
    (C : CompletedPhysicalSection G φ axes u δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ w ∈ Floer.closedStrip, ‖frameInverse G φ C w‖ ≤ K := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, K, hK, hframe⟩ := C.realized
  refine ⟨K, hK, ?_⟩
  intro w hw
  refine ContinuousLinearMap.opNorm_le_bound _ hK.le fun x ↦ ?_
  change ‖tangentSpaceCastModel Iₛ (stripMap (C.chart.map 0) w)
    ((C.chart.frame 0 w).symm x)‖ ≤ K * ‖x‖
  have h :=
    (hframe 0 C.tube.zero_mem_region w hw ((C.chart.frame 0 w).symm x)).2
  change ‖tangentSpaceCastModel Iₛ (stripMap (C.chart.map 0) w)
    ((C.chart.frame 0 w).symm x)‖ ≤
      K * ‖C.chart.frame 0 w ((C.chart.frame 0 w).symm x)‖ at h
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

/-- For a fixed brane chart point, the defined chart-reading composite
`nodeEvaluation` is uniformly bounded over the closed strip. Its intrinsic
physical interpretation follows from `nodeEvaluation_spec` when the point
and boundary-plane compatibility conditions hold. -/
theorem exists_nodeEvaluation_uniform_bound
    (C : CompletedPhysicalSection G φ axes u δ) (B : BraneData Iₛ Pt) (y : B.carrier) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (w : ℝ × ℝ) (hw : w ∈ Floer.closedStrip),
      ‖nodeEvaluation G φ C B y w hw‖ ≤ K := by
  obtain ⟨K, hK, hframe⟩ := exists_frameInverse_uniform_bound G φ C
  refine ⟨‖braneChartReading B y‖ * (K * ‖C.tube.value‖),
    mul_nonneg (braneChartReading B y).opNorm_nonneg
      (mul_nonneg hK.le C.tube.value.opNorm_nonneg), ?_⟩
  intro w hw
  exact (norm_nodeEvaluation_le G φ C B y w hw).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hframe w hw) C.tube.value.opNorm_nonneg)
      (braneChartReading B y).opNorm_nonneg)

end PhysicalSection

section OrdinaryFace

variable {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}

/-- For a fixed brane chart point `y`, the retained stationary section's
`faceNodeEvaluation` has one norm bound before its longitudinal node is
chosen. At the retained disc-chart centre, `centre_embedding` and the
existing lower/upper evaluation specifications identify it with the actual
physical node evaluation. The full datum and retained section stay fixed
as the node moves. -/
theorem exists_faceNodeEvaluation_uniform_bound
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s)
    (upper : Bool) (y : (faceBrane G φ s upper).carrier) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s₀ : ℝ,
      ‖faceNodeEvaluation G φ P hw hs z s₀ upper y‖ ≤ K := by
  obtain ⟨K, hK, hbound⟩ := exists_nodeEvaluation_uniform_bound G φ
    (faceStripSection G φ P hw hs z) (faceBrane G φ s upper) y
  refine ⟨K, hK, ?_⟩
  intro s₀
  cases upper with
  | false => exact hbound (s₀, 0) (lowerPoint_mem s₀)
  | true => exact hbound (s₀, 1) (upperPoint_mem s₀)

end OrdinaryFace

end JainFirst.Unconditional.DiscRightInverse
