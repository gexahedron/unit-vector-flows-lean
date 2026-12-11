module

public import JainFirst.Pairwise.NativePrescribedTransportFrameGauge
public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase
public import JainFirst.Unconditional.ContinuationPreglueResidual.Norm
public import JainFirst.Unconditional.ContinuationPhaseNormalization.ReferenceIntegral
import all JainFirst.Floer.StripDomain

/-!
# The original compact physical phase on the prescribed endpoint translation

The phase is an input: its reference neck, chart, test, covector and
normalization are never chosen again. A constant model isometry is
constructed from the original prescribed endpoint rotation field and the
original reference-neck rotation field, at the phase's original anchor.
Their right orthogonal factors cancel on the original compact test window.

The centre derivative of the actual retained readout identifies the
reference tube frame with that rotation field. Hence the fixed physical
covector evaluates to one on every completed raw representative of the
same physical translation in the prescribed endpoint frame. The weight
is cancelled only inside the actual compact dual pairing.

The nonlinear physical phase itself has derivative one along the
original physical translation, by the production reference integral
theorem. No auxiliary phase or equality of independently selected tubes
is used. No weighted source translation is declared an isometry.
This endpoint normalization does not remove the later smooth-weight
density errors of a patched preglue column.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.ContinuationPhaseNormalization
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.StageGluing.Frames.Transport (transpose_mem_of_mem)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000

attribute [local instance] assemblyJetProper

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

private local instance originalPrescribedPhaseFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

section OriginalReference

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁} {δ : ℝ}
  {planes₀ : Bool → ℝ → Submodule ℝ E}
  {u : Strip P input output} {S : SpatialStripTube I (M := M) δ planes₀}
  {a₀ : ℝ}

/-- The actual fixed original phase, including its original offset,
has derivative one along the positive physical translate of its strip. -/
theorem OriginalReferencePhase.hasDerivAt_originalPhysicalTranslate
    (D : OriginalReferencePhase u S a₀) :
    HasDerivAt (fun t : ℝ ↦ D.phase
      (physicalTranslate (-t) (physicalReadback u.map))) 1 0 := by
  have h := reference_phase_hasDerivAt S D.test.cutoff D.test.smooth
    D.test.compact D.test.interior D.test.covector D.chart
    D.chart_source D.chart_graph u a₀
    (fun z hz ↦ D.centre_tube (D.test_support hz)) D.normalized
  change HasDerivAt (fun t : ℝ ↦ D.phase
    (physicalTranslate (-t) (physicalReadback u.map))) 1 0 at h
  exact h

/-- The actual raw pairing, with the original weight cancelled in its
value slot, reads the fixed normalized physical covector. The pointwise
identity is supplied below by the actual retained rotation frames. -/
private theorem originalFunctional_of_physicalReadback
    (D : OriginalReferencePhase u S a₀) (hδ : 0 ≤ δ)
    (e : E ≃ₗᵢ[ℝ] E) (ξ : Point → E)
    (hRead : ∀ z ∈ tsupport D.test.cutoff,
      e (ξ z) = S.frame 0 (z - (a₀, 0))
        (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z (1, 0)))
    {planes : Bool → ℝ → Submodule ℝ E}
    (orbit : StripW1p δ planes 4)
    (hRaw : (orbit.val : Point → E × E × E) =ᵐ[μStrip] stripJet δ ξ) :
    D.functional hδ 0 e orbit = 1 := by
  change D.test.ambientFunctional δ hδ 0 e.toContinuousLinearEquiv orbit.val = 1
  rw [D.test.ambientFunctional_apply_smoothJet hδ hRaw]
  have hIntegral :
      (∫ z, D.test.cutoff (z + ((0 : ℝ), 0)) *
        D.test.covector (e.toContinuousLinearEquiv (ξ z)) ∂μStrip) =
      ∫ z in Floer.openStrip, D.test.cutoff z * D.test.covector
        (S.frame 0 (z - (a₀, 0))
          (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z (1, 0))) := by
    apply integral_congr_ae
    filter_upwards [] with z
    change D.test.cutoff (z + (0 : Point)) * D.test.covector (e (ξ z)) = _
    rw [add_zero]
    by_cases hz : z ∈ tsupport D.test.cutoff
    · rw [hRead z hz]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
  rw [hIntegral, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz ↦ by
      have hs : z ∉ tsupport D.test.cutoff := fun h ↦ hz (D.test.interior h)
      rw [image_eq_zero_of_notMem_tsupport hs, zero_mul])]
  exact D.normalized

end OriginalReference

section Rotation

variable {D : Type} [Fintype D]

local notation "Target" => D → UnitSphere
local notation "Fibre" => D → R²

/-- Injectivity is the actual ambient immersion composed with the
supplied frame equivalence; no lower-bound or new frame is assumed. -/
private theorem rotationAmbient_injective {m : C(Square, Target)}
    (R : RotationField m) (q : Square) : Injective (R.ambientFrame.matrix q) := by
  intro a b h
  apply (R.ambientFrame.frame q).injective
  apply (cobordismFixedBoundary_sphereProductInclusion D).isSmoothEmbedding.isImmersion.mfderiv_injective
    (by simp) (m q)
  simpa only [← R.ambientFrame.matrix_eq] using h

/-- The prescribed physical field has its literal original endpoint
matrix followed by the constant midpoint rotation. -/
private theorem prescribed_matrix_at_point
    {form : SmoothTwoForm (sphereProductModel D) Target}
    {P : StripData form} {L₀ L₁ : Set Target} {γ : C(ChordInterval, Target)}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ChordFlowCoordinates P L₀ L₁ γ V}
    (flow : ChordRotationFlow C) (m : C(Square, Target))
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

end Rotation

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

/-- The isometry from the prescribed endpoint fibre to the fixed
original negative reference fibre, at the original physical anchor. -/
def NegativeCompactPhase.prescribedEndpointComparison (F : NegativeCompactPhase T) :
    Fibre ≃ₗᵢ[ℝ] Fibre :=
  rotationModelComparison
    (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu)
    (T.spliced.field F.neck (T.spliced_le F.neck F.start_le))
    (stripParameter F.phase.anchor.1, chordParameter F.phase.anchor.2)
    (negativeEndSquare F.neck F.phase.anchor)

private theorem negative_prescribed_ambient_comparison
    (F : NegativeCompactPhase T) {z : Point}
    (hz : z ∈ componentPhaseWindow F.phase.width) (a : Fibre) :
    (T.spliced.field F.neck (T.spliced_le F.neck F.start_le)).ambientFrame.matrix
        (negativeEndSquare F.neck z) (F.prescribedEndpointComparison a) =
      (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
        (stripParameter z.1, chordParameter z.2) a := by
  have hzc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz.2
  have hac : F.phase.anchor ∈ Floer.closedStrip :=
    Ioo_subset_Icc_self F.phase.anchor_mem.2
  have hzp := (componentPhaseWindow_negative_plateau F.width_neck hz).2
  have hap := (componentPhaseWindow_negative_plateau F.width_neck F.phase.anchor_mem).2
  apply ambient_rotationModelComparison_of_ratio
  · exact (negative_preglue_at_endPoint T F.neck F.start_le
      F.phase.anchor hac hap).symm
  · intro d
    rw [negative_frame_at_endPoint T F.neck F.start_le z hzc hzp d,
      negative_frame_at_endPoint T F.neck F.start_le F.phase.anchor hac hap d,
      prescribed_matrix_at_point T.flow u.map T.spliced.Tu z hzc d,
      prescribed_matrix_at_point T.flow u.map T.spliced.Tu F.phase.anchor hac d]
    rw [rotation_rightFactor_ratio _ _ _
        (T.spliced.leftAlign_mem F.neck (T.spliced_le F.neck F.start_le) d),
      rotation_rightFactor_ratio _ _ _ (transpose_mem_of_mem (T.flow.mem d _))]

/-- The evaluated physical vector is read in the original reference tube
by differentiating its actual retained readout. No equality between the
two nonlinear tubes is asserted. -/
private theorem negative_prescribed_translation_readback
    (F : NegativeCompactPhase T) {z : Point}
    (hz : z ∈ componentPhaseWindow F.phase.width) :
    F.prescribedEndpointComparison
        (((T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.frame
          (stripParameter z.1, chordParameter z.2)).symm
          (mfderiv 𝓘(ℝ, Point) (sphereProductModel D) (stripMap u.map) z (1, 0))) =
      (T.frames F.neck F.start_le).tube.frame 0 (z - (F.neck, 0))
        (mfderiv 𝓘(ℝ, Point) (sphereProductModel D) (stripMap u.map) z (1, 0)) := by
  let a : Fibre := mfderiv 𝓘(ℝ, Point) (sphereProductModel D) (stripMap u.map) z (1, 0)
  have hzc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz.2
  have hzp := (componentPhaseWindow_negative_plateau F.width_neck hz).2
  have hRead := readout_vertical_centre_frame (T.frames F.neck F.start_le)
    (negativeEndPoint_closed F.neck hzc) a
  rw [(T.readout_centre _
    ((T.frames F.neck F.start_le).features_mem (negativeEndSquare F.neck z))).2] at hRead
  rw [T.features_eq F.neck F.start_le] at hRead
  change (T.spliced.field F.neck (T.spliced_le F.neck F.start_le)).ambientFrame.matrix
      (negativeEndSquare F.neck z)
      ((T.frames F.neck F.start_le).tube.frame 0 (negativeEndPoint F.neck z) a) =
    mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3) incl
      (negativeBreakingPreglue C w u F.neck (negativeEndSquare F.neck z)) a at hRead
  rw [negative_preglue_at_endPoint T F.neck F.start_le z hzc hzp] at hRead
  rw [negativeEndPoint_eq_sub]
  apply rotationAmbient_injective
    (T.spliced.field F.neck (T.spliced_le F.neck F.start_le)) (negativeEndSquare F.neck z)
  calc
    _ = (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
        (stripParameter z.1, chordParameter z.2)
        (((T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.frame
          (stripParameter z.1, chordParameter z.2)).symm a) :=
      negative_prescribed_ambient_comparison F hz _
    _ = mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3) incl (stripMap u.map z) a := by
      rw [(T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix_eq,
        ContinuousLinearEquiv.apply_symm_apply]
    _ = _ := hRead.symm

/-- The fixed original negative phase is normalized on the actual
prescribed endpoint translation, for any completed representative with
its full original weighted raw jet. -/
theorem NegativeCompactPhase.prescribedTranslation_normalized
    (F : NegativeCompactPhase T) (hδ : 0 ≤ δ)
    {planes : Bool → ℝ → Submodule ℝ Fibre} (orbit : StripW1p δ planes 4)
    (hRaw : (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[μStrip]
      stripJet δ (fun z ↦
        ((T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.frame
          (stripParameter z.1, chordParameter z.2)).symm
          (mfderiv 𝓘(ℝ, Point) (sphereProductModel D) (stripMap u.map) z (1, 0)))) :
    F.phase.functional hδ 0 F.prescribedEndpointComparison orbit = 1 := by
  exact originalFunctional_of_physicalReadback F.phase hδ F.prescribedEndpointComparison _
    (fun z hz ↦ negative_prescribed_translation_readback F (F.phase.test_support hz))
    orbit hRaw

end Negative

section Positive

variable {output : C(ChordInterval, D → UnitSphere)}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  {T : PositiveCompactFrames lowerBrane upperBrane δ C w u}

/-- The isometry from the prescribed endpoint fibre to the fixed
original positive reference fibre, at the original physical anchor. -/
def PositiveCompactPhase.prescribedEndpointComparison (F : PositiveCompactPhase T) :
    Fibre ≃ₗᵢ[ℝ] Fibre :=
  rotationModelComparison
    (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu)
    (T.spliced.field F.neck (T.spliced_le F.neck F.start_le))
    (stripParameter F.phase.anchor.1, chordParameter F.phase.anchor.2)
    (positiveEndSquare F.neck F.phase.anchor)

private theorem positive_prescribed_ambient_comparison
    (F : PositiveCompactPhase T) {z : Point}
    (hz : z ∈ componentPhaseWindow F.phase.width) (a : Fibre) :
    (T.spliced.field F.neck (T.spliced_le F.neck F.start_le)).ambientFrame.matrix
        (positiveEndSquare F.neck z) (F.prescribedEndpointComparison a) =
      (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
        (stripParameter z.1, chordParameter z.2) a := by
  have hzc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz.2
  have hac : F.phase.anchor ∈ Floer.closedStrip :=
    Ioo_subset_Icc_self F.phase.anchor_mem.2
  have hzp := (componentPhaseWindow_positive_plateau F.width_neck hz).2
  have hap := (componentPhaseWindow_positive_plateau F.width_neck F.phase.anchor_mem).2
  apply ambient_rotationModelComparison_of_ratio
  · exact (positive_preglue_at_endPoint T F.neck F.start_le
      F.phase.anchor hac hap).symm
  · intro d
    rw [positive_frame_at_endPoint T F.neck F.start_le z hzc hzp d,
      positive_frame_at_endPoint T F.neck F.start_le F.phase.anchor hac hap d,
      prescribed_matrix_at_point T.flow u.map T.spliced.Tu z hzc d,
      prescribed_matrix_at_point T.flow u.map T.spliced.Tu F.phase.anchor hac d]
    rw [rotation_rightFactor_ratio _ _ _
        (T.spliced.rightAlign_mem F.neck (T.spliced_le F.neck F.start_le) d),
      rotation_rightFactor_ratio _ _ _ (transpose_mem_of_mem (T.flow.mem d _))]

private theorem positive_prescribed_translation_readback
    (F : PositiveCompactPhase T) {z : Point}
    (hz : z ∈ componentPhaseWindow F.phase.width) :
    F.prescribedEndpointComparison
        (((T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.frame
          (stripParameter z.1, chordParameter z.2)).symm
          (mfderiv 𝓘(ℝ, Point) (sphereProductModel D) (stripMap u.map) z (1, 0))) =
      (T.frames F.neck F.start_le).tube.frame 0 (z - (-F.neck, 0))
        (mfderiv 𝓘(ℝ, Point) (sphereProductModel D) (stripMap u.map) z (1, 0)) := by
  let a : Fibre := mfderiv 𝓘(ℝ, Point) (sphereProductModel D) (stripMap u.map) z (1, 0)
  have hzc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz.2
  have hzp := (componentPhaseWindow_positive_plateau F.width_neck hz).2
  have hRead := readout_vertical_centre_frame (T.frames F.neck F.start_le)
    (positiveEndPoint_closed F.neck hzc) a
  rw [(T.readout_centre _
    ((T.frames F.neck F.start_le).features_mem (positiveEndSquare F.neck z))).2] at hRead
  rw [T.features_eq F.neck F.start_le] at hRead
  change (T.spliced.field F.neck (T.spliced_le F.neck F.start_le)).ambientFrame.matrix
      (positiveEndSquare F.neck z)
      ((T.frames F.neck F.start_le).tube.frame 0 (positiveEndPoint F.neck z) a) =
    mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3) incl
      (positiveBreakingPreglue C w u F.neck (positiveEndSquare F.neck z)) a at hRead
  rw [positive_preglue_at_endPoint T F.neck F.start_le z hzc hzp] at hRead
  rw [positiveEndPoint_eq_sub]
  apply rotationAmbient_injective
    (T.spliced.field F.neck (T.spliced_le F.neck F.start_le)) (positiveEndSquare F.neck z)
  calc
    _ = (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
        (stripParameter z.1, chordParameter z.2)
        (((T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.frame
          (stripParameter z.1, chordParameter z.2)).symm a) :=
      positive_prescribed_ambient_comparison F hz _
    _ = mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3) incl (stripMap u.map z) a := by
      rw [(T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix_eq,
        ContinuousLinearEquiv.apply_symm_apply]
    _ = _ := hRead.symm

/-- The original positive phase retains its original reference offset;
the completed endpoint translation is read without moving the weight. -/
theorem PositiveCompactPhase.prescribedTranslation_normalized
    (F : PositiveCompactPhase T) (hδ : 0 ≤ δ)
    {planes : Bool → ℝ → Submodule ℝ Fibre} (orbit : StripW1p δ planes 4)
    (hRaw : (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[μStrip]
      stripJet δ (fun z ↦
        ((T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.frame
          (stripParameter z.1, chordParameter z.2)).symm
          (mfderiv 𝓘(ℝ, Point) (sphereProductModel D) (stripMap u.map) z (1, 0)))) :
    F.phase.functional hδ 0 F.prescribedEndpointComparison orbit = 1 := by
  exact originalFunctional_of_physicalReadback F.phase hδ F.prescribedEndpointComparison _
    (fun z hz ↦ positive_prescribed_translation_readback F (F.phase.test_support hz))
    orbit hRaw

end Positive
end Compact
end JainFirst.Unconditional.ContinuationPhysicalPhase
