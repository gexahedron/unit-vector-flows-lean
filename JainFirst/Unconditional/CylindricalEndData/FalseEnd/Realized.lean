module

public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Interfaces
public import JainFirst.Floer.V4.PairExistence.SpatialRelativeCurrentDerivative
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
public import JainFirst.NativeInterface.V2.StripSectionChartRelative
import all JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity

/-!
# Package X: a regular witness is a realized-chart regular strip (agent `fer`)

* `ActiveJointCenter.fderiv_fixedSpatial`: copy of `MixedJointCenter.fderiv_fixedSpatial`
  (`StageRegularity/Residual/FixedSlice.lean:41`) for the generalized family: the fixed-parameter slice of the joint
  section has the derivative of the spatial section of that parameter.
* `activeRegularRealized : ActiveRegularRealized G φ`: the chart of a regular witness is the joint-centre tube chart
  at the reference parameter (realized, `section_realized`) re-sectioned at the parameter `p`
  (`StripSectionChart.withRelativeSection_realized`, same map, frame and core); its derivative at the coordinate is
  onto (`derivative_onto` through `fderiv_fixedSpatial`). So the stage packages' conclusion gives
  `ActualStripStateRegular` with the vertex brane and the stage brane directly: no chart transfer, no conjugacy.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CylindricalEndData.FalseEnd

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Fixed-parameter slice** (copy of `MixedJointCenter.fderiv_fixedSpatial`). -/
theorem ActiveJointCenter.fderiv_fixedSpatial {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3}
    {U : Set (Dart E → UnitSphere)} {fam : ActiveHeightFamily a U} {p₀ : HilbertParameters}
    {s : Finset E} {i o : mixedStageChord G (fam.data p₀) s} {v : Strip (fam.data p₀) i o}
    {δ : ℝ} (C : ActiveJointCenter G φ a fam p₀ v δ) (p : HilbertParameters)
    {b : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ a
      (MixedStageCompatibleCoreMap.ofStrip G v) C.transport) 4}
    (hb : b ∈ C.region) :
    fderiv ℝ (fun x ↦ C.equation (x, p)) b =
      fderiv ℝ (C.tube.spatialSection C.background C.features C.features_open
        (mixedStageCompatibleCoreSpatialPrincipal G φ a (MixedStageCompatibleCoreMap.ofStrip G v)
          (fam.data p).complexStructure)
        (mixedStageCompatibleCoreSpatialZerothResidual G φ a
          (MixedStageCompatibleCoreMap.ofStrip G v) (fam.data p).complexStructure)
        (C.gSmooth p) (C.fSmooth p)) b := by
  have hDom (w : ℝ × ℝ) (hw : w ∈ Floer.openStrip) (x : Dart E → EuclideanSpace ℝ (Fin 2))
      (hx : x ∈ ball 0 C.tube.radius) :
      (mixedStageCompatibleCoreSpatialFeatureMap G a (MixedStageCompatibleCoreMap.ofStrip G v)
          C.transport w, x) ∈
        mixedStageCompatibleCoreSpatialCoefficientDomain G φ a
          (MixedStageCompatibleCoreMap.ofStrip G v) := by
    have hc := Ioo_subset_Icc_self hw
    have hB := C.background_mem (subset_closure (mem_range_self w))
    rw [C.background_jet w hc] at hB
    exact C.domain (show (mixedStageCompatibleCoreSpatialJetAt G a
        (MixedStageCompatibleCoreMap.ofStrip G v) C.transport w, x) ∈
      C.features ×ˢ ball 0 C.tube.radius from ⟨hB, hx⟩)
  refine C.tube.fderiv_eq_currentSpatialSection C.background C.features C.features_open
    (fam.data p) _ _ (C.gSmooth p) (C.fSmooth p) C.background_mem
    ?_ ?_ C.region C.region_open C.zero_mem C.region_subset (fun x ↦ C.equation (x, p))
    (C.equation_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hb ↦ ⟨hb, mem_univ _⟩)) (fun x hx ↦ C.equation_literal x hx p) b hb
  · intro w hw x hx
    rw [C.background_jet w (Ioo_subset_Icc_self hw)]
    exact mixedStageCompatibleCoreSpatialPrincipal_eq_pair G φ a
      (MixedStageCompatibleCoreMap.ofStrip G v) C.transport C.tube C.tube_literal (fam.data p)
      w (Ioo_subset_Icc_self hw) x hx (hDom w hw x hx)
  · intro w hw x hx
    rw [C.background_jet w (Ioo_subset_Icc_self hw)]
    exact mixedStageCompatibleCoreSpatialZerothResidual_eq_pair G φ a
      (MixedStageCompatibleCoreMap.ofStrip G v) C.transport C.tube C.tube_literal (fam.data p)
      (mixedStageCompatibleCore_chordVectorField a (fam.sameHamiltonian p)) w hw x hx
      (hDom w hw x hx)

/-- **Package X.** A regular witness of a strip of any stage gives a realized-chart regular strip with the vertex
brane and the stage brane. -/
theorem activeRegularRealized {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : ActiveRegularRealized G φ := by
  intro a U fam p A s i o u δ r
  obtain ⟨hA, p₁, i₁, o₁, -, -, v, C, b, hbCore, hbRegion, hMap, hZero, hOnto⟩ := r
  subst hA
  have hSmooth : ContDiffOn ℝ ∞ (fun x ↦ C.equation (x, p)) C.region :=
    C.equation_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hb ↦ ⟨hb, mem_univ _⟩)
  have hReal := (C.tube.spatialSectionChart C.background C.features C.features_open
      (mixedStageCompatibleCoreSpatialPrincipal G φ a (MixedStageCompatibleCoreMap.ofStrip G v)
        (fam.data p₁).complexStructure)
      (mixedStageCompatibleCoreSpatialZerothResidual G φ a (MixedStageCompatibleCoreMap.ofStrip G v)
        (fam.data p₁).complexStructure)
      (C.gSmooth p₁) (C.fSmooth p₁) (fam.data p₁) i₁ o₁).withRelativeSection_realized i o
    (graphBranes G φ JainFirst.Floer.V2.Label.vertex) (nativeStageBrane s) C.section_realized C.region
    C.region_open C.region_subset (fun x ↦ C.equation (x, p)) hSmooth
    (fun x hx ↦ C.equation_literal x ⟨hx.2, hx.1⟩ p)
  unfold ActualStripStateRegular
  refine ⟨_, hReal, b, ⟨hbCore, hbRegion⟩, hMap, hZero, ?_⟩
  change Surjective (fderiv ℝ (fun x ↦ C.equation (x, p)) b)
  rw [C.fderiv_fixedSpatial p hbRegion]
  exact hOnto

end JainFirst.Unconditional.CylindricalEndData.FalseEnd
