module

public import JainFirst.Analysis.SpatialCoefficientFirstJetFiberBound
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinarySpliceRecovery
public import JainFirst.Floer.V4.PairExistence.SpatialStripCoefficientWeight
public import JainFirst.Native.StripAnalysis.StripSourceTranslation

/-!
# Exponential coefficient drift in the original ordinary splice chart

UNCOMPILED SOURCE CANDIDATE. Outside production and contribution manifests.

The original retained ordinary coefficients, evaluated at the actual
recovered splice and its transverse derivative, differ exponentially
from the original centre operator coefficient. This includes all four
terms of the spatial first jet.

This is the ordinary-chart part of the comparison. It does not identify
the preglue gauge or remove the nonzero-residual frame correction.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.RightInverse
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

variable {P : Floer.StripData (I := (sphereProductModel (Dart E))) (M := (Dart E → UnitSphere)) (sphereProductForm (Dart E))} {stage : Finset E}
  {i o : mixedStageChord G P stage} (u : Floer.Strip P i o) {δ : ℝ}

/-- The literal four-term finite first jet of the original retained
ordinary section, at its original background and arbitrary fibre state. -/
def ordinaryFiniteFirstJet
    {P : Floer.StripData (I := Iₛ) (M := Pt) σ} {stage : Finset E}
    {i o : mixedStageChord G P stage} (u : Floer.Strip P i o)
    (C : CompletedPhysicalSection G φ axes u δ)
    (z : Point) (x tx : Fibre) (j : Fibre × Fibre × Fibre) : Fibre :=
  spatialCoefficientFirstJet
    (mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) P.complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) P.complexStructure)
    (C.background z) x tx j

/-- At the centre this is the coefficient of the original completed
ordinary linearization, on the same original weight and source carriers. -/
theorem ordinaryFiniteFirstJet_center_ae
    {P : Floer.StripData (I := Iₛ) (M := Pt) σ} {stage : Finset E}
    {i o : mixedStageChord G P stage} (u : Floer.Strip P i o)
    (C : CompletedPhysicalSection G φ axes u δ) :
    ∀ᵐ z ∂μ, ∀ j : Fibre × Fibre × Fibre,
      ordinaryFiniteFirstJet G φ axes u C z 0 0 j = sectionCoefficient C z j := by
  let g := mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) P.complexStructure
  let f := mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) P.complexStructure
  filter_upwards [C.tube.spatialCentreJetCoefficient_ae C.background C.domain C.domain_open g f
    C.principal_smooth C.residual_smooth C.background_mem] with z hz j
  simpa only [ordinaryFiniteFirstJet, sectionCoefficient, spatialCoefficientFirstJet, g, f, map_zero, add_zero] using
    (hz j).symm

/-- The original smooth coefficient family and compact bounded background
derive one constant before every source point (and therefore every
translation). The half-radius is only a compact estimation set inside
the unchanged original tube; no chart or radius is replaced. -/
theorem exists_originalOrdinary_finiteFirstJet_bound
    {P : Floer.StripData (I := Iₛ) (M := Pt) σ} {stage : Finset E}
    {i o : mixedStageChord G P stage} (u : Floer.Strip P i o)
    (C : CompletedPhysicalSection G φ axes u δ) :
    ∃ B > (0 : ℝ), ∀ z : Point, ∀ x tx : Fibre, ‖x‖ ≤ C.tube.radius / 2 →
      ∀ j : Fibre × Fibre × Fibre,
        ‖ordinaryFiniteFirstJet G φ axes u C z x tx j -
          ordinaryFiniteFirstJet G φ axes u C z 0 0 j‖ ≤
            B * (‖x‖ + ‖tx‖) * ‖j‖ := by
  obtain ⟨B, hB, hBound⟩ := exists_spatialCoefficientFirstJet_fiber_bound
    (mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) P.complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) P.complexStructure)
    C.domain C.domain_open C.tube.radius_pos C.principal_smooth C.residual_smooth
    (closure (range C.background)) C.background.isBounded_range.isCompact_closure C.background_mem
    (r := C.tube.radius / 2) (half_pos C.tube.radius_pos).le
    (half_lt_self C.tube.radius_pos)
  exact ⟨B, hB, fun z x tx hx j ↦
    hBound (C.background z) (subset_closure (mem_range_self z)) x tx hx j⟩

section Breakings

variable {F X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {middle outer : mixedStageChord G P stage}
  {coordinates : ChordFlowCoordinates (I := (sphereProductModel (Dart E))) (M := (Dart E → UnitSphere)) (form := (sphereProductForm (Dart E)))
    P G.vertexConstraint (edgeStage stage) middle.val X}
  {K : Floer.ContinuationData (I := (sphereProductModel (Dart E))) (M := (Dart E → UnitSphere)) (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}

/-- On the actual negative splice, the original ordinary four-term
symbol at its recovered state differs exponentially from the original
translated centre operator. Constants precede every admissible neck.
The exact physical recovery and its local source germ are retained. -/
theorem exists_negative_actualOrdinary_spliceCoefficient_bound
    {input : C(ChordInterval, Pt)}
    {w : Floer.ContinuationStrip K lower upper input middle.val} {u : Floer.Strip P middle outer}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (C : CompletedPhysicalSection G φ axes u δ)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : NegativeExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ Q : Features × Ambient → Fibre, ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ hR : T.start ≤ R,
        ∀ᵐ z ∂μ, |z.1 + R / 2| ≤ 1 →
          let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
            (negativeOrdinaryAmbientDifference coordinates w u ι R)
          ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
            (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
              (z + (R, 0)), ξ z) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) ∧
            C.tube.tube (z + (R, 0), ξ z) = stripMap ((T.frames R hR).tube.map 0) z ∧
            ((fun q ↦ C.tube.tube (q + (R, 0), ξ q)) =ᶠ[𝓝 z]
              stripMap ((T.frames R hR).tube.map 0)) ∧
            ContDiffAt ℝ ∞ ξ z ∧
            ∀ j : Fibre × Fibre × Fibre,
              ‖ordinaryFiniteFirstJet G φ axes u C (z + (R, 0)) (ξ z)
                  (fderiv ℝ ξ z (0, 1)) j -
                sectionCoefficient C (z + (R, 0)) j‖ ≤
                  B * Real.exp (-(rate * (R / 2))) * ‖j‖ := by
  obtain ⟨Q, rate, hrate, hgap, Bstate, hBstate, hState⟩ :=
    exists_negative_actualOrdinary_spliceRecovery G φ axes T C hRate hcol
  obtain ⟨Bcoefficient, hBcoefficient, hCoefficient⟩ :=
    exists_originalOrdinary_finiteFirstJet_bound G φ axes u C
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have hexp : Tendsto (fun R : ℝ ↦ Bstate * Real.exp (-(rate * (R / 2))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hhalf.const_mul_atTop hrate)).const_mul Bstate
  refine ⟨Q, rate, hrate, hgap, Bcoefficient * Bstate, mul_pos hBcoefficient hBstate, ?_⟩
  filter_upwards [hState, hexp.eventually (Iio_mem_nhds (half_pos C.tube.radius_pos))]
    with R hStateR hsmall
  intro hR
  have hCenter := (measurePreserving_nativeStripShift R).quasiMeasurePreserving.tendsto_ae.eventually
    (ordinaryFiniteFirstJet_center_ae G φ axes u C)
  filter_upwards [hCenter, Floer.openStrip_ae] with z hzCenter hz
  intro hwindow
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
    (negativeOrdinaryAmbientDifference coordinates w u ι R)
  obtain ⟨hBall, hDomain, hRead, hGerm, hSmooth, hSize⟩ := hStateR hR z hz hwindow
  have hxSmall : ‖ξ z‖ ≤ C.tube.radius / 2 :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hSize).trans hsmall.le
  have hTransverse : ‖fderiv ℝ ξ z (0, 1)‖ ≤ ‖fderiv ℝ ξ z‖ := by
    simpa using (fderiv ℝ ξ z).le_opNorm ((0, 1) : Point)
  have hJetSize : ‖ξ z‖ + ‖fderiv ℝ ξ z (0, 1)‖ ≤
      Bstate * Real.exp (-(rate * (R / 2))) :=
    (add_le_add (le_refl _) hTransverse).trans hSize
  refine ⟨hBall, hDomain, hRead, hGerm, hSmooth, fun j ↦ ?_⟩
  rw [← hzCenter j]
  calc
    _ ≤ Bcoefficient * (‖ξ z‖ + ‖fderiv ℝ ξ z (0, 1)‖) * ‖j‖ :=
      hCoefficient (z + (R, 0)) (ξ z) (fderiv ℝ ξ z (0, 1)) hxSmall j
    _ ≤ Bcoefficient * (Bstate * Real.exp (-(rate * (R / 2)))) * ‖j‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hJetSize hBcoefficient.le) (norm_nonneg _)
    _ = (Bcoefficient * Bstate) * Real.exp (-(rate * (R / 2))) * ‖j‖ := by ring

/-- The corresponding positive splice estimate uses the actual -R
ordinary shift and the same original component, coefficient maps,
weight and completed centre operator. -/
theorem exists_positive_actualOrdinary_spliceCoefficient_bound
    {output : C(ChordInterval, Pt)}
    {w : Floer.ContinuationStrip K lower upper middle.val output} {u : Floer.Strip P outer middle}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (C : CompletedPhysicalSection G φ axes u δ)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : PositiveExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ Q : Features × Ambient → Fibre, ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ hR : T.start ≤ R,
        ∀ᵐ z ∂μ, |z.1 - R / 2| ≤ 1 →
          let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
            (positiveOrdinaryAmbientDifference coordinates w u ι R)
          ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
            (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
              (z - (R, 0)), ξ z) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) ∧
            C.tube.tube (z - (R, 0), ξ z) = stripMap ((T.frames R hR).tube.map 0) z ∧
            ((fun q ↦ C.tube.tube (q - (R, 0), ξ q)) =ᶠ[𝓝 z]
              stripMap ((T.frames R hR).tube.map 0)) ∧
            ContDiffAt ℝ ∞ ξ z ∧
            ∀ j : Fibre × Fibre × Fibre,
              ‖ordinaryFiniteFirstJet G φ axes u C (z - (R, 0)) (ξ z)
                  (fderiv ℝ ξ z (0, 1)) j -
                sectionCoefficient C (z - (R, 0)) j‖ ≤
                  B * Real.exp (-(rate * (R / 2))) * ‖j‖ := by
  obtain ⟨Q, rate, hrate, hgap, Bstate, hBstate, hState⟩ :=
    exists_positive_actualOrdinary_spliceRecovery G φ axes T C hRate hcol
  obtain ⟨Bcoefficient, hBcoefficient, hCoefficient⟩ :=
    exists_originalOrdinary_finiteFirstJet_bound G φ axes u C
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have hexp : Tendsto (fun R : ℝ ↦ Bstate * Real.exp (-(rate * (R / 2))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hhalf.const_mul_atTop hrate)).const_mul Bstate
  refine ⟨Q, rate, hrate, hgap, Bcoefficient * Bstate, mul_pos hBcoefficient hBstate, ?_⟩
  filter_upwards [hState, hexp.eventually (Iio_mem_nhds (half_pos C.tube.radius_pos))]
    with R hStateR hsmall
  intro hR
  have hCenter₀ := (measurePreserving_nativeStripShift (-R)).quasiMeasurePreserving.tendsto_ae.eventually
    (ordinaryFiniteFirstJet_center_ae G φ axes u C)
  have hCenter : ∀ᵐ z ∂μ, ∀ j : Fibre × Fibre × Fibre,
      ordinaryFiniteFirstJet G φ axes u C (z - (R, 0)) 0 0 j =
        sectionCoefficient C (z - (R, 0)) j := by
    simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using hCenter₀
  filter_upwards [hCenter, Floer.openStrip_ae] with z hzCenter hz
  intro hwindow
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
    (positiveOrdinaryAmbientDifference coordinates w u ι R)
  obtain ⟨hBall, hDomain, hRead, hGerm, hSmooth, hSize⟩ := hStateR hR z hz hwindow
  have hxSmall : ‖ξ z‖ ≤ C.tube.radius / 2 :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hSize).trans hsmall.le
  have hTransverse : ‖fderiv ℝ ξ z (0, 1)‖ ≤ ‖fderiv ℝ ξ z‖ := by
    simpa using (fderiv ℝ ξ z).le_opNorm ((0, 1) : Point)
  have hJetSize : ‖ξ z‖ + ‖fderiv ℝ ξ z (0, 1)‖ ≤
      Bstate * Real.exp (-(rate * (R / 2))) :=
    (add_le_add (le_refl _) hTransverse).trans hSize
  refine ⟨hBall, hDomain, hRead, hGerm, hSmooth, fun j ↦ ?_⟩
  rw [← hzCenter j]
  calc
    _ ≤ Bcoefficient * (‖ξ z‖ + ‖fderiv ℝ ξ z (0, 1)‖) * ‖j‖ :=
      hCoefficient (z - (R, 0)) (ξ z) (fderiv ℝ ξ z (0, 1)) hxSmall j
    _ ≤ Bcoefficient * (Bstate * Real.exp (-(rate * (R / 2)))) * ‖j‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hJetSize hBcoefficient.le) (norm_nonneg _)
    _ = (Bcoefficient * Bstate) * Real.exp (-(rate * (R / 2))) * ‖j‖ := by ring

end Breakings

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
