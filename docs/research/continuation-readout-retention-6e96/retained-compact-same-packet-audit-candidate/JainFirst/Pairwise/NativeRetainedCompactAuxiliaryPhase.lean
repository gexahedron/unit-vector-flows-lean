module

public import JainFirst.Pairwise.NativeRetainedCompactTranslationKernel
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase
public import JainFirst.Unconditional.ContinuationPhaseNormalization.ReferenceIntegral
import all JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesIndependence
import all JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesPhysical
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.StripDomain

/-!
# An auxiliary physical phase from the same retained autonomous packet

The inverse chart is constructed from the supplied original tube itself.
Consequently its physical phase pulls back to the literal bounded linear
functional on every state in that tube region. The compact test reads the
actual physical translation vector and has derivative one on the original
translated strip.

This is an auxiliary device for the isolated-quotient index argument.
It does not replace or identify the fixed phase already chosen for the
paper's eventual splice. The supplied P, its reference, weight, physical
strip, full branes and Hamiltonian remain unchanged.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise
open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationPhysicalPhase
open JainFirst.Unconditional.ContinuationPhaseNormalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

private local instance retainedAuxiliaryPhaseFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

private local instance retainedAuxiliaryPhaseStateNormedSpace
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (weight : ℝ) (planes : Bool → ℝ → Submodule ℝ E) :
    NormedSpace ℝ (StripW1p weight planes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight planes 4)

section SameTube

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M} {K : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord K L₀ L₁}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- Choose an auxiliary physical phase on the exact supplied tube. Its
whole-region linear readback is proved using the identity comparison of
that tube with itself, and its original translation derivative is one. -/
theorem SpatialStripTube.exists_sameTube_auxiliaryPhysicalPhase
    (S : SpatialStripTube I (M := M) δ planes)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (u : Strip K input output) (hu : u.Nonstationary)
    (hMap : S.map 0 = u.map) (hδ : 0 ≤ δ) :
    ∃ D : OriginalReferencePhase u S 0,
      (∀ b ∈ S.region,
        D.phase (shiftedPhysicalMap 0 (S.map b)) =
          D.functional hδ 0 (LinearIsometryEquiv.refl ℝ E) b) ∧
      HasDerivAt (fun a : ℝ ↦ D.phase
        (physicalTranslate (-a) (physicalReadback u.map))) 1 0 := by
  obtain ⟨B, hB, z, hz, hn⟩ := exists_nonstationary_component_phase_window u hu
  have hCentre : ∀ q ∈ componentPhaseWindow B,
      stripMap (S.map 0) (q.1 + 0, q.2) = stripMap u.map q := by
    intro q hq
    rw [hMap, add_zero]
  obtain ⟨J, hJ, _, hNorm, hSmooth, _⟩ :=
    exists_smooth_normalized_shifted_reference_component_test S i u 0
      (isOpen_componentPhaseWindow B) (componentPhaseWindow_subset_openStrip B)
      hCentre hz hn
  obtain ⟨C, hSource, hGraph⟩ := exists_augmentedTubeChart S
  let D : OriginalReferencePhase u S 0 :=
    { width := B
      width_pos := hB
      anchor := z
      anchor_mem := hz
      test := J
      test_support := hJ
      chart := C
      chart_source := hSource
      chart_graph := hGraph
      centre := by
        intro q hq
        simpa only [add_zero, sub_zero] using hCentre q hq
      normalized := by
        simpa only [add_zero, sub_zero] using hNorm
      physical_covector_smooth := by
        simpa only [add_zero, sub_zero] using hSmooth }
  refine ⟨D, ?_, ?_⟩
  · intro b hb
    exact (D.pullback hδ S 0 (LinearIsometryEquiv.refl ℝ E) rfl
      (by intro q hq a ha; rfl) b hb).2
  · have hD := reference_phase_hasDerivAt S D.test.cutoff D.test.smooth
      D.test.compact D.test.interior D.test.covector D.chart
      D.chart_source D.chart_graph u 0
      (fun q hq ↦ D.centre_tube (D.test_support hq)) D.normalized
    change HasDerivAt (fun a : ℝ ↦ D.phase
      (physicalTranslate (-a) (physicalReadback u.map))) 1 0 at hD
    exact hD

end SameTube

section OriginalPacket

variable {Edge : Type} [Fintype Edge]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B H : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {L₀ L₁ : Set (Dart Edge → UnitSphere)}
  {input output : HamiltonianChord H L₀ L₁}
  {v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val}
  {δ : ℝ}

local notation "Fibre" => Dart Edge → R²
local notation "Model" => sphereProductModel (Dart Edge)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)

/-- The very same P has a nonzero physical translation kernel vector and
an auxiliary physical phase normalized on it. The exact whole-region
readback and translation derivative are retained together; there is no
claim about the independently fixed paper phase. -/
theorem RetainedCompactSectionConstruction.exists_actualKernel_auxiliaryPhysicalPhase
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ v δ)
    (g : FixedSphereProductReadoutGeometry P.reference)
    (hData : selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2 =
      ContinuationData.ofStripData H)
    (u : Strip H input output) (hPhysical : v.map = u.map)
    (hu : u.Nonstationary) (hEnd : ContinuationStripFullEndJets v δ)
    (hδ : 0 ≤ δ) :
    ∃ (orbit : StripW1p δ P.reference.planes 4)
      (D : OriginalReferencePhase u P.reference.tube 0),
      (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[μStrip]
        stripJet δ (fun z ↦
          (g.ambientFrame.frame (stripParameter z.1, chordParameter z.2)).symm
            (mfderiv 𝓘(ℝ, Point) Model (stripMap v.map) z (1, 0))) ∧
      orbit ≠ 0 ∧
      D.functional hδ 0 (LinearIsometryEquiv.refl ℝ Fibre) orbit = 1 ∧
      P.linearization orbit = 0 ∧
      (∀ b ∈ P.reference.tube.region,
        D.phase (shiftedPhysicalMap 0 (P.reference.tube.map b)) =
          D.functional hδ 0 (LinearIsometryEquiv.refl ℝ Fibre) b) ∧
      HasDerivAt (fun a : ℝ ↦ D.phase
        (physicalTranslate (-a) (physicalReadback u.map))) 1 0 := by
  obtain ⟨orbit, _, hRaw, hNonzero, _, hKernel⟩ :=
    P.exists_actualWeightedTranslationKernel g hData u hPhysical hu hEnd
  obtain ⟨D, hPullback, hDerivative⟩ :=
    P.reference.tube.exists_sameTube_auxiliaryPhysicalPhase incl u hu
      (P.reference.map_zero.trans hPhysical) hδ
  refine ⟨orbit, D, hRaw, hNonzero, ?_, hKernel, hPullback, hDerivative⟩
  let w (z : Point) : Fibre :=
    (g.ambientFrame.frame (stripParameter z.1, chordParameter z.2)).symm
      (mfderiv 𝓘(ℝ, Point) Model (stripMap v.map) z (1, 0))
  have hFrame (z : Point) (hz : z ∈ Floer.closedStrip) (a : Fibre) :
      (P.reference.tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
        (g.ambientFrame.frame (stripParameter z.1, chordParameter z.2) a) = a := by
    have hValue : P.reference.tube.value 0 ⟨z, hz⟩ = 0 := by
      rw [map_zero]
      rfl
    have he := P.reference.tube.frame_eq_tubeFrame P.reference.tube.zero_mem_region hz
    rw [hValue] at he
    rw [he, ← g.tube_frame_zero z a _]
    exact ContinuousLinearEquiv.apply_symm_apply _ a
  have hPoint (z : Point) (hz : z ∈ Floer.openStrip) :
      w z = P.reference.tube.frame 0 z
        (mfderiv 𝓘(ℝ, Point) Model (stripMap u.map) z (1, 0)) := by
    have he := hFrame z (Ioo_subset_Icc_self hz) (w z)
    have hPhysicalValue :
        g.ambientFrame.frame (stripParameter z.1, chordParameter z.2) (w z) =
          mfderiv 𝓘(ℝ, Point) Model (stripMap u.map) z (1, 0) := by
      change (g.ambientFrame.frame (stripParameter z.1, chordParameter z.2))
        ((g.ambientFrame.frame (stripParameter z.1, chordParameter z.2)).symm
          (mfderiv 𝓘(ℝ, Point) Model (stripMap v.map) z (1, 0))) = _
      rw [ContinuousLinearEquiv.apply_symm_apply, hPhysical]
    rw [hPhysicalValue] at he
    exact he.symm
  change D.test.ambientFunctional δ hδ 0
    (ContinuousLinearEquiv.refl ℝ Fibre) orbit.val = 1
  rw [D.test.ambientFunctional_apply_smoothJet hδ hRaw]
  have hIntegral :
      (∫ z, D.test.cutoff (z + ((0 : ℝ), 0)) *
        D.test.covector ((ContinuousLinearEquiv.refl ℝ Fibre) (w z)) ∂μStrip) =
      ∫ z in Floer.openStrip, D.test.cutoff z * D.test.covector
        (P.reference.tube.frame 0 z
          (mfderiv 𝓘(ℝ, Point) Model (stripMap u.map) z (1, 0))) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hz
    change D.test.cutoff (z + (0 : Point)) * D.test.covector (w z) = _
    rw [add_zero, hPoint z hz]
  change (∫ z, D.test.cutoff (z + ((0 : ℝ), 0)) *
    D.test.covector ((ContinuousLinearEquiv.refl ℝ Fibre) (w z)) ∂μStrip) = 1
  rw [hIntegral, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz ↦ by
      have hOutside : z ∉ tsupport D.test.cutoff := fun hs ↦ hz (D.test.interior hs)
      rw [image_eq_zero_of_notMem_tsupport hOutside, zero_mul])]
  simpa only [sub_zero] using D.normalized

end OriginalPacket
end JainFirst.Pairwise.NativeRelativeContinuationSection
