module

public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Floer.V4.PairExistence.SpatialRelativeCurrentDerivative
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification

/-!
# The fixed-parameter slice of a mixed joint centre (package R, part 2)

Mixed-stage analogue of `RoundGraphRelativeJointCenter.fderiv_fixedSpatial`
(`RoundGraphRelativeJointCenter.lean`): at every state `b` of the open region of a joint centre
`C : MixedJointCenter G φ a fam p₀ v δ` and every parameter `p`, the derivative of the fixed
slice `x ↦ C.equation (x, p)` is the derivative of the spatial section of the parameter-`p`
coefficients in the centre's tube. Inputs: the general
`SpatialStripTube.fderiv_eq_currentSpatialSection`, and the mixed coefficient identifications
`mixedStageCompatibleCoreSpatial{Principal,ZerothResidual}_eq_pair` with the height vector field
`mixedStageCompatibleCore_chordVectorField a (fam.sameHamiltonian p)`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.StagePerturbation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Fixed-parameter slice.** At every state `b` of the open region of a mixed joint centre and
every parameter `p`, the fixed slice `x ↦ C.equation (x, p)` of the joint section has the same
derivative at `b` as the spatial section of the parameter-`p` coefficients in the centre's tube. -/
theorem MixedJointCenter.fderiv_fixedSpatial {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3}
    {U : Set (Dart E → UnitSphere)} {fam : HeightStagePerturbation a U} {p₀ : HilbertParameters}
    {s : Finset E} {i o : mixedStageChord G (fam.data p₀) s} {v : Strip (fam.data p₀) i o}
    {δ : ℝ} (C : MixedJointCenter G φ a fam p₀ v δ) (p : HilbertParameters)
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

end JainFirst.Unconditional.StageRegularity
