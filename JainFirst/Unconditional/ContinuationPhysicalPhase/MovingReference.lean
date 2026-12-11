module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest
public import JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesGraph

/-!
# One normalized physical reference for each moving continuation breaking

For both original planar directions and each breaking sign, a
nonstationary endpoint component fixes a derivative point and a bounded
open component window before the reference neck is chosen. A sufficiently
large neck of the same original moving family supplies the literal
physical spatial tube, at its unchanged full radius, and an augmented
inverse chart. The test is normalized against the true longitudinal
derivative in that original physical tube frame.

The centre comparison holds on the same window at every later neck.
The planar factor and the two trace spheres are retained in the original
model fibre throughout, together with every original dart coordinate.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

attribute [local instance] movingAssemblyBaseNormedGroup movingAssemblyBaseNormedSpace
  movingAssemblyFeatureNormedSpace movingAssemblyFeatureDerivativeNormedSpace
  movingAssemblyJetNormedSpace movingAssemblyJetProper
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (Plane × Plane)) × (D → Plane))
local notation "I₀" => (ModelWithCorners.prod IP 𝓘(ℝ, Fibre))
local notation "I₁" => (ModelWithCorners.prod IP IM)

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW}
  {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {P : StripData form} {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

section Negative

variable {input : C(ChordInterval, (CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
  (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u)

/-- The literal original negative tube has the original component as its
centre throughout the fixed physical window once the neck is long enough. -/
theorem negative_moving_reference_centre {B R : ℝ} (hR : T.start ≤ R)
    (hlarge : 2 * (B + 1) ≤ R) {z : Point} (hz : z ∈ componentPhaseWindow B) :
    stripMap ((T.frames R hR).tube.map 0) (negativeEndPoint R z) = stripMap u.map z := by
  rw [(T.frames R hR).centre_map]
  exact negative_moving_preglue_at_endPoint T R hR z (Ioo_subset_Icc_self hz.2)
    (componentPhaseWindow_negative_plateau hlarge hz).2

/-- All reference choices are made once from the same retained negative
family and the actual nonstationary end component. The augmented chart
uses the original coefficient radius, and the same centre comparison
remains available at every later neck. -/
theorem exists_negative_moving_physical_reference (hu : u.Nonstationary) :
    ∃ B > (0 : ℝ), ∃ z₀ ∈ componentPhaseWindow B,
      mfderiv IP IM (stripMap u.map) z₀ (1, 0) ≠ 0 ∧
      ∃ R₀ : ℝ, ∃ hR₀ : T.start ≤ R₀,
        2 * (B + 1) ≤ R₀ ∧
        ∃ (χ : PartialDiffeomorph I₀ I₁ (Point × Fibre) (Point × Target) ∞)
          (J : InteriorPhaseTest Fibre),
          χ.source = openStrip ×ˢ ball (0 : Fibre) T.coefficients.radius ∧
          (χ : Point × Fibre → Point × Target) =
            augmentedTube (T.frames R₀ hR₀).tube ∧
          tsupport J.cutoff ⊆ componentPhaseWindow B ∧
          (∀ z, 0 ≤ J.cutoff z) ∧
          (∫ z, J.cutoff z * J.covector
            ((T.frames R₀ hR₀).tube.frame 0 (negativeEndPoint R₀ z)
              (mfderiv IP IM (stripMap u.map) z (1, 0)))) = 1 ∧
          ContMDiffOn IP ((IM).prod 𝓘(ℝ, Fibre →L[ℝ] ℝ)) ∞
            (fun z ↦ (⟨stripMap u.map z,
              referencePhaseCovector (E := Fibre) (T.frames R₀ hR₀).tube (negativeEndPoint R₀) J z⟩ :
                CotangentBundle IM Target)) openStrip ∧
          HasCompactSupport (referencePhaseCovector (T.frames R₀ hR₀).tube
            (negativeEndPoint R₀) J) ∧
          ∀ (R : ℝ) (hR : R₀ ≤ R) (z : Point), z ∈ componentPhaseWindow B →
            stripMap ((T.frames R (hR₀.trans hR)).tube.map 0) (negativeEndPoint R z) =
              stripMap u.map z := by
  obtain ⟨B, hB, z₀, hz₀, hn⟩ := exists_nonstationary_component_phase_window u hu
  let R₀ : ℝ := max T.start (2 * (B + 1))
  have hR₀ : T.start ≤ R₀ := le_max_left _ _
  have hlarge : 2 * (B + 1) ≤ R₀ := le_max_right _ _
  let S := (T.frames R₀ hR₀).tube
  have hc : ∀ z ∈ componentPhaseWindow B,
      stripMap (S.map 0) (z.1 + -R₀, z.2) = stripMap u.map z := by
    intro z hz
    simpa only [negativeEndPoint, sub_eq_add_neg] using
      negative_moving_reference_centre T hR₀ hlarge hz
  obtain ⟨J, hJS, hJnonneg, hJone, hJsmooth, hJcompact⟩ :=
    exists_smooth_normalized_shifted_reference_component_test S
      (cobordismFixedBoundary_fullAmbientInclusion D) u (-R₀)
      (isOpen_componentPhaseWindow B) (componentPhaseWindow_subset_openStrip B) hc hz₀ hn
  obtain ⟨χ, hχsource, hχ⟩ := exists_augmentedTubeChart S
  have hshift : (fun z : Point ↦ (z.1 + -R₀, z.2)) = negativeEndPoint R₀ := by
    funext z
    exact Prod.ext (sub_eq_add_neg z.1 R₀).symm rfl
  refine ⟨B, hB, z₀, hz₀, hn, R₀, hR₀, hlarge, χ, J, ?_, hχ,
    hJS, hJnonneg, ?_, ?_, ?_, ?_⟩
  · exact hχsource.trans (congrArg (fun r : ℝ ↦ openStrip ×ˢ ball (0 : Fibre) r)
      (T.frames R₀ hR₀).tube_radius)
  · rw [← hshift]
    exact hJone
  · rw [← hshift]
    exact hJsmooth
  · rw [← hshift]
    exact hJcompact
  · intro R hR z hz
    exact negative_moving_reference_centre T (hR₀.trans hR) (hlarge.trans hR) hz

end Negative

section Positive

variable {output : C(ChordInterval, (CobordismFixedBoundaryAmbient (D → UnitSphere)))}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u)

/-- The literal original positive tube has the original component as its
centre throughout the same fixed window, with the positive shift. -/
theorem positive_moving_reference_centre {B R : ℝ} (hR : T.start ≤ R)
    (hlarge : 2 * (B + 1) ≤ R) {z : Point} (hz : z ∈ componentPhaseWindow B) :
    stripMap ((T.frames R hR).tube.map 0) (positiveEndPoint R z) = stripMap u.map z := by
  rw [(T.frames R hR).centre_map]
  exact positive_moving_preglue_at_endPoint T R hR z (Ioo_subset_Icc_self hz.2)
    (componentPhaseWindow_positive_plateau hlarge hz).2

/-- The signed positive construction fixes one actual reference chart and
one normalized physical test before every later neck, with the same
retained positive family and its original coefficient radius. -/
theorem exists_positive_moving_physical_reference (hu : u.Nonstationary) :
    ∃ B > (0 : ℝ), ∃ z₀ ∈ componentPhaseWindow B,
      mfderiv IP IM (stripMap u.map) z₀ (1, 0) ≠ 0 ∧
      ∃ R₀ : ℝ, ∃ hR₀ : T.start ≤ R₀,
        2 * (B + 1) ≤ R₀ ∧
        ∃ (χ : PartialDiffeomorph I₀ I₁ (Point × Fibre) (Point × Target) ∞)
          (J : InteriorPhaseTest Fibre),
          χ.source = openStrip ×ˢ ball (0 : Fibre) T.coefficients.radius ∧
          (χ : Point × Fibre → Point × Target) =
            augmentedTube (T.frames R₀ hR₀).tube ∧
          tsupport J.cutoff ⊆ componentPhaseWindow B ∧
          (∀ z, 0 ≤ J.cutoff z) ∧
          (∫ z, J.cutoff z * J.covector
            ((T.frames R₀ hR₀).tube.frame 0 (positiveEndPoint R₀ z)
              (mfderiv IP IM (stripMap u.map) z (1, 0)))) = 1 ∧
          ContMDiffOn IP ((IM).prod 𝓘(ℝ, Fibre →L[ℝ] ℝ)) ∞
            (fun z ↦ (⟨stripMap u.map z,
              referencePhaseCovector (E := Fibre) (T.frames R₀ hR₀).tube (positiveEndPoint R₀) J z⟩ :
                CotangentBundle IM Target)) openStrip ∧
          HasCompactSupport (referencePhaseCovector (T.frames R₀ hR₀).tube
            (positiveEndPoint R₀) J) ∧
          ∀ (R : ℝ) (hR : R₀ ≤ R) (z : Point), z ∈ componentPhaseWindow B →
            stripMap ((T.frames R (hR₀.trans hR)).tube.map 0) (positiveEndPoint R z) =
              stripMap u.map z := by
  obtain ⟨B, hB, z₀, hz₀, hn⟩ := exists_nonstationary_component_phase_window u hu
  let R₀ : ℝ := max T.start (2 * (B + 1))
  have hR₀ : T.start ≤ R₀ := le_max_left _ _
  have hlarge : 2 * (B + 1) ≤ R₀ := le_max_right _ _
  let S := (T.frames R₀ hR₀).tube
  have hc : ∀ z ∈ componentPhaseWindow B,
      stripMap (S.map 0) (z.1 + R₀, z.2) = stripMap u.map z :=
    fun z hz ↦ positive_moving_reference_centre T hR₀ hlarge hz
  obtain ⟨J, hJS, hJnonneg, hJone, hJsmooth, hJcompact⟩ :=
    exists_smooth_normalized_shifted_reference_component_test S
      (cobordismFixedBoundary_fullAmbientInclusion D) u R₀
      (isOpen_componentPhaseWindow B) (componentPhaseWindow_subset_openStrip B) hc hz₀ hn
  obtain ⟨χ, hχsource, hχ⟩ := exists_augmentedTubeChart S
  refine ⟨B, hB, z₀, hz₀, hn, R₀, hR₀, hlarge, χ, J, ?_, hχ,
    hJS, hJnonneg, hJone, hJsmooth, hJcompact, ?_⟩
  · exact hχsource.trans (congrArg (fun r : ℝ ↦ openStrip ×ˢ ball (0 : Fibre) r)
      (T.frames R₀ hR₀).tube_radius)
  · intro R hR z hz
    exact positive_moving_reference_centre T (hR₀.trans hR) (hlarge.trans hR) hz

end Positive

end JainFirst.Unconditional.ContinuationPhysicalPhase

