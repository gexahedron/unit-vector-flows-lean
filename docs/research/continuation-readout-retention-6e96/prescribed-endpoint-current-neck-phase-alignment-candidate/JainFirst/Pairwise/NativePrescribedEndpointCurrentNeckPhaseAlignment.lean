module

public import JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase
public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment
import all JainFirst.Floer.StripDomain

/-!
# The prescribed endpoint frame at the actual current neck

The endpoint transport, compact frame family and normalized paper phase are
inputs. At every later neck, their original physical anchor defines one
constant model isometry from the prescribed endpoint frame to that neck.
The actual exterior rotation formula proves the full ambient comparison
throughout its genuine plateau, including both boundary lines.

These maps have norm at most one in both directions, uniformly in the neck.
Their composition with the paper phase's already fixed neck comparison is
exactly the original endpoint comparison. The full-vector readback is
derived from the current frame's actual retained readout, and hence gives
the original physical translation readback on the fixed test window.

This is the frame/phase part of a current-neck column construction. It
neither constructs a cutoff map between the completed trace spaces nor
supplies the unresolved overlap operator estimate. In particular, the
ordinary guard at scale R is not asserted to lie in the exact endpoint
plateau, and no weighted source translation is called an isometry. The
smooth-weight density of a later patched column remains unchanged.
This isolated source candidate has not been compiled.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (transpose_mem_of_mem)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] assemblyJetProper

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "R²" => EuclideanSpace ℝ (Fin 2)

section Matrix

variable {D : Type} [Fintype D]
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {γ : C(ChordInterval, D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {C : ChordFlowCoordinates P L₀ L₁ γ V}

/-- Expand only the actual prescribed physical matrix at a finite point.
The midpoint correction is retained, rather than identified with an
independently selected frame. -/
private theorem prescribed_endpoint_matrix_at_point
    (flow : ChordRotationFlow C) (m : C(Square, D → UnitSphere))
    (Tu : ∀ d, SphereStripTransport (stripSphereCoordinate (C.straightC m) d))
    (z : Point) (hz : z ∈ Floer.closedStrip) (d : D) :
    (flow.prescribedPhysicalRotationField m Tu).matrix d
        (stripParameter z.1, chordParameter z.2) =
      (flow.rot d z.2 * stripMap (Tu d).matrix z) *
        (flow.rot d (stripTransportMidpoint : ℝ))ᵀ := by
  change flow.rot d (chordParameter z.2 : ℝ) *
      (Tu d).matrix (stripParameter z.1, chordParameter z.2) *
      (flow.rot d (stripTransportMidpoint : ℝ))ᵀ = _
  rw [show (chordParameter z.2 : ℝ) = z.2 from
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz), stripMap]

end Matrix

section Compact

variable {D : Type} [Fintype D]
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

local notation "Fibre" => D → R²
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

section Negative

variable {input : C(ChordInterval, D → UnitSphere)}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
  {T : NegativeCompactFrames lowerBrane upperBrane δ C w u}

namespace NegativeCompactPhase

/-- The endpoint-to-current-neck isometry uses the same original phase
anchor, endpoint transport and current retained rotation field. -/
def prescribedEndpointToNeck (F : NegativeCompactPhase T) (R : Ici F.neck) :
    Fibre ≃ₗᵢ[ℝ] Fibre :=
  rotationModelComparison
    (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu)
    (T.spliced.field R (T.spliced_le R (F.start_le.trans R.property)))
    (stripParameter F.phase.anchor.1, chordParameter F.phase.anchor.2)
    (negativeEndSquare R F.phase.anchor)

/-- The actual model comparison and its inverse have one uniform bound.
This is a finite-fibre statement, not a weighted translation estimate. -/
theorem prescribedEndpointToNeck_norms
    (F : NegativeCompactPhase T) (R : Ici F.neck) :
    ‖(F.prescribedEndpointToNeck R).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 ∧
      ‖(F.prescribedEndpointToNeck R).symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    change ‖F.prescribedEndpointToNeck R a‖ ≤ 1 * ‖a‖
    rw [(F.prescribedEndpointToNeck R).norm_map, one_mul]
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    change ‖(F.prescribedEndpointToNeck R).symm a‖ ≤ 1 * ‖a‖
    rw [(F.prescribedEndpointToNeck R).symm.norm_map, one_mul]

/-- The original paper comparison composes exactly with this current-neck
map. No continuity or equality of independent frame choices is needed. -/
theorem prescribedEndpointToNeck_phaseComparison
    (F : NegativeCompactPhase T) (R : Ici F.neck) (a : Fibre) :
    F.comparison R (F.prescribedEndpointToNeck R a) =
      F.prescribedEndpointComparison a := by
  apply (rotationModelRead
    (T.spliced.field F.neck (T.spliced_le F.neck F.start_le))
    (negativeEndSquare F.neck F.phase.anchor)).injective
  simp only [comparison, negativeEndComparison, prescribedEndpointToNeck,
    prescribedEndpointComparison, rotationModelRead_comparison]

/-- The actual prescribed frame is read in the current-neck frame on the
whole genuine negative endpoint plateau, not on the larger ordinary guard. -/
theorem prescribedEndpointToNeck_ambient
    (F : NegativeCompactPhase T) (R : Ici F.neck)
    {z : Point} (hz : z ∈ Floer.closedStrip)
    (hplateau : z.1 - R.val ≤ -(R.val / 2) - 1) (a : Fibre) :
    (T.spliced.field R (T.spliced_le R (F.start_le.trans R.property))).ambientFrame.matrix
        (negativeEndSquare R z) (F.prescribedEndpointToNeck R a) =
      (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
        (stripParameter z.1, chordParameter z.2) a := by
  have hac : F.phase.anchor ∈ Floer.closedStrip :=
    Ioo_subset_Icc_self F.phase.anchor_mem.2
  have hap := (componentPhaseWindow_negative_plateau
    (F.width_neck.trans R.property) F.phase.anchor_mem).2
  unfold prescribedEndpointToNeck
  apply ambient_rotationModelComparison_of_ratio
  · exact (negative_preglue_at_endPoint T R (F.start_le.trans R.property)
      F.phase.anchor hac hap).symm
  · intro d
    rw [negative_frame_at_endPoint T R (F.start_le.trans R.property) z hz hplateau d,
      negative_frame_at_endPoint T R (F.start_le.trans R.property) F.phase.anchor hac hap d,
      prescribed_endpoint_matrix_at_point T.flow u.map T.spliced.Tu z hz d,
      prescribed_endpoint_matrix_at_point T.flow u.map T.spliced.Tu F.phase.anchor hac d]
    rw [rotation_rightFactor_ratio _ _ _
        (T.spliced.leftAlign_mem R (T.spliced_le R (F.start_le.trans R.property)) d),
      rotation_rightFactor_ratio _ _ _ (transpose_mem_of_mem (T.flow.mem d _))]

/-- Differentiate the actual current readout at its centre. The resulting
identity holds for every physical tangent vector and keeps the supplied Tu. -/
theorem prescribedEndpointToNeck_physicalReadback
    (F : NegativeCompactPhase T) (R : Ici F.neck)
    {z : Point} (hz : z ∈ Floer.closedStrip)
    (hplateau : z.1 - R.val ≤ -(R.val / 2) - 1)
    (a : TangentSpace (sphereProductModel D) (stripMap u.map z)) :
    F.prescribedEndpointToNeck R
        (((T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.frame
          (stripParameter z.1, chordParameter z.2)).symm a) =
      (T.frames R (F.start_le.trans R.property)).tube.frame 0
        (negativeEndPoint R z) a := by
  have hRead := readout_vertical_centre_frame (T.frames R (F.start_le.trans R.property))
    (negativeEndPoint_closed R hz) a
  rw [(T.readout_centre _
    ((T.frames R (F.start_le.trans R.property)).features_mem (negativeEndSquare R z))).2] at hRead
  rw [T.features_eq R (F.start_le.trans R.property)] at hRead
  change (T.spliced.field R (T.spliced_le R (F.start_le.trans R.property))).ambientFrame.matrix
      (negativeEndSquare R z)
      ((T.frames R (F.start_le.trans R.property)).tube.frame 0 (negativeEndPoint R z) a) =
    mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3) incl
      (negativeBreakingPreglue C w u R (negativeEndSquare R z)) a at hRead
  rw [negative_preglue_at_endPoint T R (F.start_le.trans R.property) z hz hplateau] at hRead
  apply (T.spliced.field R
    (T.spliced_le R (F.start_le.trans R.property))).ambientFrame.matrix_injective
      (negativeEndSquare R z)
  calc
    _ = (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
        (stripParameter z.1, chordParameter z.2)
        (((T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.frame
          (stripParameter z.1, chordParameter z.2)).symm a) :=
      F.prescribedEndpointToNeck_ambient R hz hplateau _
    _ = mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3) incl (stripMap u.map z) a := by
      rw [(T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix_eq,
        ContinuousLinearEquiv.apply_symm_apply]
    _ = _ := hRead.symm

/-- On the original test window the actual endpoint-to-neck map is read
by the original paper functional in its original reference tube. -/
theorem prescribedEndpointToNeck_originalPhaseReadback
    (F : NegativeCompactPhase T) (R : Ici F.neck) {z : Point}
    (hz : z ∈ componentPhaseWindow F.phase.width)
    (a : TangentSpace (sphereProductModel D) (stripMap u.map z)) :
    F.comparison R
        (F.prescribedEndpointToNeck R
          (((T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.frame
            (stripParameter z.1, chordParameter z.2)).symm a)) =
      (T.frames F.neck F.start_le).tube.frame 0 (z - (F.neck, 0)) a := by
  rw [F.prescribedEndpointToNeck_phaseComparison R, negativeEndPoint_eq_sub]
  simpa only [prescribedEndpointToNeck, prescribedEndpointComparison] using
    F.prescribedEndpointToNeck_physicalReadback ⟨F.neck, le_rfl⟩
      (Ioo_subset_Icc_self hz.2)
      (componentPhaseWindow_negative_plateau F.width_neck hz).2 a

end NegativeCompactPhase
end Negative

section Positive

variable {output : C(ChordInterval, D → UnitSphere)}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  {T : PositiveCompactFrames lowerBrane upperBrane δ C w u}

namespace PositiveCompactPhase

/-- The positive endpoint-to-current-neck isometry uses the same original
phase anchor and the prescribed positive endpoint transport. -/
def prescribedEndpointToNeck (F : PositiveCompactPhase T) (R : Ici F.neck) :
    Fibre ≃ₗᵢ[ℝ] Fibre :=
  rotationModelComparison
    (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu)
    (T.spliced.field R (T.spliced_le R (F.start_le.trans R.property)))
    (stripParameter F.phase.anchor.1, chordParameter F.phase.anchor.2)
    (positiveEndSquare R F.phase.anchor)

theorem prescribedEndpointToNeck_norms
    (F : PositiveCompactPhase T) (R : Ici F.neck) :
    ‖(F.prescribedEndpointToNeck R).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 ∧
      ‖(F.prescribedEndpointToNeck R).symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    change ‖F.prescribedEndpointToNeck R a‖ ≤ 1 * ‖a‖
    rw [(F.prescribedEndpointToNeck R).norm_map, one_mul]
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    change ‖(F.prescribedEndpointToNeck R).symm a‖ ≤ 1 * ‖a‖
    rw [(F.prescribedEndpointToNeck R).symm.norm_map, one_mul]

theorem prescribedEndpointToNeck_phaseComparison
    (F : PositiveCompactPhase T) (R : Ici F.neck) (a : Fibre) :
    F.comparison R (F.prescribedEndpointToNeck R a) =
      F.prescribedEndpointComparison a := by
  apply (rotationModelRead
    (T.spliced.field F.neck (T.spliced_le F.neck F.start_le))
    (positiveEndSquare F.neck F.phase.anchor)).injective
  simp only [comparison, positiveEndComparison, prescribedEndpointToNeck,
    prescribedEndpointComparison, rotationModelRead_comparison]

/-- The positive plateau uses the true positive source shift. -/
theorem prescribedEndpointToNeck_ambient
    (F : PositiveCompactPhase T) (R : Ici F.neck)
    {z : Point} (hz : z ∈ Floer.closedStrip)
    (hplateau : R.val / 2 + 1 ≤ z.1 + R.val) (a : Fibre) :
    (T.spliced.field R (T.spliced_le R (F.start_le.trans R.property))).ambientFrame.matrix
        (positiveEndSquare R z) (F.prescribedEndpointToNeck R a) =
      (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
        (stripParameter z.1, chordParameter z.2) a := by
  have hac : F.phase.anchor ∈ Floer.closedStrip :=
    Ioo_subset_Icc_self F.phase.anchor_mem.2
  have hap := (componentPhaseWindow_positive_plateau
    (F.width_neck.trans R.property) F.phase.anchor_mem).2
  unfold prescribedEndpointToNeck
  apply ambient_rotationModelComparison_of_ratio
  · exact (positive_preglue_at_endPoint T R (F.start_le.trans R.property)
      F.phase.anchor hac hap).symm
  · intro d
    rw [positive_frame_at_endPoint T R (F.start_le.trans R.property) z hz hplateau d,
      positive_frame_at_endPoint T R (F.start_le.trans R.property) F.phase.anchor hac hap d,
      prescribed_endpoint_matrix_at_point T.flow u.map T.spliced.Tu z hz d,
      prescribed_endpoint_matrix_at_point T.flow u.map T.spliced.Tu F.phase.anchor hac d]
    rw [rotation_rightFactor_ratio _ _ _
        (T.spliced.rightAlign_mem R (T.spliced_le R (F.start_le.trans R.property)) d),
      rotation_rightFactor_ratio _ _ _ (transpose_mem_of_mem (T.flow.mem d _))]

theorem prescribedEndpointToNeck_physicalReadback
    (F : PositiveCompactPhase T) (R : Ici F.neck)
    {z : Point} (hz : z ∈ Floer.closedStrip)
    (hplateau : R.val / 2 + 1 ≤ z.1 + R.val)
    (a : TangentSpace (sphereProductModel D) (stripMap u.map z)) :
    F.prescribedEndpointToNeck R
        (((T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.frame
          (stripParameter z.1, chordParameter z.2)).symm a) =
      (T.frames R (F.start_le.trans R.property)).tube.frame 0
        (positiveEndPoint R z) a := by
  have hRead := readout_vertical_centre_frame (T.frames R (F.start_le.trans R.property))
    (positiveEndPoint_closed R hz) a
  rw [(T.readout_centre _
    ((T.frames R (F.start_le.trans R.property)).features_mem (positiveEndSquare R z))).2] at hRead
  rw [T.features_eq R (F.start_le.trans R.property)] at hRead
  change (T.spliced.field R (T.spliced_le R (F.start_le.trans R.property))).ambientFrame.matrix
      (positiveEndSquare R z)
      ((T.frames R (F.start_le.trans R.property)).tube.frame 0 (positiveEndPoint R z) a) =
    mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3) incl
      (positiveBreakingPreglue C w u R (positiveEndSquare R z)) a at hRead
  rw [positive_preglue_at_endPoint T R (F.start_le.trans R.property) z hz hplateau] at hRead
  apply (T.spliced.field R
    (T.spliced_le R (F.start_le.trans R.property))).ambientFrame.matrix_injective
      (positiveEndSquare R z)
  calc
    _ = (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
        (stripParameter z.1, chordParameter z.2)
        (((T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.frame
          (stripParameter z.1, chordParameter z.2)).symm a) :=
      F.prescribedEndpointToNeck_ambient R hz hplateau _
    _ = mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3) incl (stripMap u.map z) a := by
      rw [(T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix_eq,
        ContinuousLinearEquiv.apply_symm_apply]
    _ = _ := hRead.symm

/-- The original positive reference offset remains minus the reference
neck; no auxiliary phase replaces it. -/
theorem prescribedEndpointToNeck_originalPhaseReadback
    (F : PositiveCompactPhase T) (R : Ici F.neck) {z : Point}
    (hz : z ∈ componentPhaseWindow F.phase.width)
    (a : TangentSpace (sphereProductModel D) (stripMap u.map z)) :
    F.comparison R
        (F.prescribedEndpointToNeck R
          (((T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.frame
            (stripParameter z.1, chordParameter z.2)).symm a)) =
      (T.frames F.neck F.start_le).tube.frame 0 (z - (-F.neck, 0)) a := by
  rw [F.prescribedEndpointToNeck_phaseComparison R, positiveEndPoint_eq_sub]
  simpa only [prescribedEndpointToNeck, prescribedEndpointComparison] using
    F.prescribedEndpointToNeck_physicalReadback ⟨F.neck, le_rfl⟩
      (Ioo_subset_Icc_self hz.2)
      (componentPhaseWindow_positive_plateau F.width_neck hz).2 a

end PositiveCompactPhase
end Positive
end Compact

end JainFirst.Unconditional.ContinuationPhysicalPhase
