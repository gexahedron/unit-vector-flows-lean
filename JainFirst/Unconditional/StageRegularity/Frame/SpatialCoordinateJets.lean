module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialRecoveryEstimate
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
public import JainFirst.Analysis.BoundedOpenComposition
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.Strip

/-!
# First jets of an arbitrary represented coordinate in a mixed-stage tube (package T1)

Mixed-stage analogue of `RoundGraphSpatialCoordinateJets.lean`, for any tube `S` on the moving trace
planes of a compatible core `m` and a transport `T` (canonical compact tube where needed) and any
state `b`:

* `contDiffOn_mixedStageCompatibleCoreSpatial_fullBoundedValue`: for `b ∈ S.core` the completed
  coordinate `S.fullBoundedValue b` is smooth on the closed strip;
* `exists_mixedStageCompatibleCoreSpatial_fullBoundedValue_compactDomain`: for `b ∈ S.region` the
  feature–coordinate pairs lie in a compact subset of the literal coefficient domain (from the
  closed range of the jet background and the strict norm margin of the coordinate);
* `fderivWithin_mixedStageCompatibleCoreSpatial_fullBoundedValue`: implicit differentiation of the
  ambient map with the Gram left inverse;
* `exists_mixedStageCompatibleCoreSpatial_fullBoundedValue_deriv_bound`: the coordinate of a core
  state has bounded closed-strip derivative whenever the represented physical map has bounded
  ambient first derivative.
-/

@[expose] public noncomputable section

open Function Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (m : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (m.straightened axes))

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "χ" => mixedStageCompatibleCoreSpatialFeatureMap G axes m T
local notation "ι" => sphereProductInclusion D
local notation "dom" => mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m
local notation "F" => mixedStageCompatibleCoreSpatialAmbient G φ axes m

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {δ : ℝ}
  (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
    (mixedStageCompatibleCoreSpatialPlanes G φ axes m T))
  (b : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes m T) 4)

local notation "ξ" => S.fullBoundedValue b

/-- The completed coordinate of a state of the smooth core is the smooth representative from that
core, including both transverse edges. -/
theorem contDiffOn_mixedStageCompatibleCoreSpatial_fullBoundedValue (hb : b ∈ S.core) :
    ContDiffOn ℝ ∞ ξ Floer.closedStrip := by
  obtain ⟨x, hx, hJet⟩ := S.core_realized hb
  exact hx.congr fun _ hz ↦ S.fullBoundedValue_smooth x b hx hJet hz

/-- The closed range of the jet background and the strict norm margin of the coordinate give a
compact set in the literal open coefficient domain containing all feature–coordinate pairs. -/
theorem exists_mixedStageCompatibleCoreSpatial_fullBoundedValue_compactDomain (hb : b ∈ S.region)
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ Floer.closedStrip,
      background z = mixedStageCompatibleCoreSpatialJetAt G axes m T z)
    (U : Set Jets) (hBg : background ∈ boundedCompositionDomain U)
    (hDom : U ×ˢ ball (0 : Fibre) S.radius ⊆ roundGraphSpatialPrimary ⁻¹' dom) :
    ∃ K : Set (Features × Fibre), IsCompact K ∧ K ⊆ dom ∧
      MapsTo (fun z : Point ↦ (χ z, ξ z)) Floer.closedStrip K := by
  let A := Prod.fst '' closure (range background)
  let Q := closedBall (0 : Fibre) ‖ξ‖
  have hA : IsCompact A := background.isBounded_range.isCompact_closure.image continuous_fst
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hRadius : ‖ξ‖ < S.radius := by
    rw [S.region_eq_fullBoundedValue_preimage] at hb
    exact mem_ball_zero_iff.1 hb
  refine ⟨A ×ˢ Q, hA.prod hQ, ?_, ?_⟩
  · rintro ⟨q, y⟩ ⟨⟨a, ha, rfl⟩, hy⟩
    exact hDom (show (a, y) ∈ U ×ˢ ball (0 : Fibre) S.radius from
      ⟨hBg ha, closedBall_subset_ball hRadius hy⟩)
  · intro z hz
    refine ⟨⟨background z, subset_closure (mem_range_self z), ?_⟩, ?_⟩
    · rw [hJet z hz]
      rfl
    · rw [mem_closedBall, dist_zero_right]
      exact BoundedContinuousFunction.norm_coe_le_norm (S.fullBoundedValue b) z

/-- Implicit differentiation of the literal ambient map, using the true Gram left inverse at the
actual displacement. The formula holds within the closed strip. -/
theorem fderivWithin_mixedStageCompatibleCoreSpatial_fullBoundedValue (hb : b ∈ S.core)
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)
    {z : Point} (hz : z ∈ Floer.closedStrip) (hDomain : (χ z, ξ z) ∈ dom) :
    fderivWithin ℝ ξ Floer.closedStrip z =
      (mixedStageCompatibleCoreSpatialRead G φ axes m (χ z, ξ z)).comp
        (fderivWithin ℝ (ι ∘ stripMap (S.map b)) Floer.closedStrip z -
          (mixedStageCompatibleCoreSpatialHorizontal G φ axes m (χ z, ξ z)).comp
            (fderivWithin ℝ χ Floer.closedStrip z)) := by
  have hξ := contDiffOn_mixedStageCompatibleCoreSpatial_fullBoundedValue G φ axes m T S b hb
  let q (w : Point) := (χ w, ξ w)
  have hq : EqOn (F ∘ q) (ι ∘ stripMap (S.map b)) Floer.closedStrip := by
    intro w hw
    change F (χ w, ξ w) = ι (stripMap (S.map b) w)
    rw [mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes m T S hTube,
      S.stripMap_eq_tube_fullBoundedValue (S.core_subset_region hb) hw]
  have hχD := (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T).differentiableOn
    (by simp) z hz
  have hξD := hξ.differentiableOn (by simp) z hz
  have hF := (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes m).differentiable
    (by simp) (q z)
  have hD := (hF.hasFDerivAt.comp_hasFDerivWithinAt z
    (hχD.hasFDerivWithinAt.prodMk hξD.hasFDerivWithinAt)).fderivWithin
      (uniqueDiffOn_closedStrip z hz)
  rw [← fderivWithin_congr' hq hz, hD]
  apply ContinuousLinearMap.ext
  intro a
  let dχ := fderivWithin ℝ χ Floer.closedStrip z a
  let dξ := fderivWithin ℝ ξ Floer.closedStrip z a
  let L := fderiv ℝ F (q z)
  change dξ = mixedStageCompatibleCoreSpatialRead G φ axes m (q z) (L (dχ, dξ) - L (dχ, 0))
  have hAdd : L (dχ, dξ) = L (dχ, 0) + L (0, dξ) := by
    rw [← map_add]
    simp
  rw [hAdd, add_sub_cancel_left]
  exact (mixedStageCompatibleCoreSpatialRead_apply G φ axes m (q z) hDomain dξ).symm

/-- The coordinate of a state of the smooth core has a bounded closed-strip derivative whenever the
represented physical map has bounded ambient first derivative. -/
theorem exists_mixedStageCompatibleCoreSpatial_fullBoundedValue_deriv_bound (hb : b ∈ S.core)
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ Floer.closedStrip,
      background z = mixedStageCompatibleCoreSpatialJetAt G axes m T z)
    (U : Set Jets) (hBg : background ∈ boundedCompositionDomain U)
    (hDom : U ×ˢ ball (0 : Fibre) S.radius ⊆ roundGraphSpatialPrimary ⁻¹' dom)
    (M : ℝ) (hM : 0 ≤ M)
    (hMapBound : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (ι ∘ stripMap (S.map b)) Floer.closedStrip z‖ ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ ξ Floer.closedStrip z‖ ≤ C := by
  obtain ⟨K, hK, hDomK, hRange⟩ :=
    exists_mixedStageCompatibleCoreSpatial_fullBoundedValue_compactDomain
      G φ axes m T S b (S.core_subset_region hb) background hJet U hBg hDom
  obtain ⟨H, hH⟩ := hK.exists_bound_of_continuousOn
    (contDiff_mixedStageCompatibleCoreSpatialHorizontal G φ axes m).continuous.continuousOn
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes m).continuousOn.mono hDomK)
  let C := max 0 R * (M + max 0 H * (2 * ‖background‖))
  refine ⟨C, by dsimp only [C]; positivity, fun z hz ↦ ?_⟩
  let q : Features × Fibre := (χ z, ξ z)
  have hq : q ∈ K := hRange hz
  have hχ := norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le G axes m T
    background hJet hz
  have hHor : ‖(mixedStageCompatibleCoreSpatialHorizontal G φ axes m q).comp
      (fderivWithin ℝ χ Floer.closedStrip z)‖ ≤ max 0 H * (2 * ‖background‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((hH q hq).trans (le_max_right _ _)) hχ (norm_nonneg _) (le_max_left _ _))
  rw [fderivWithin_mixedStageCompatibleCoreSpatial_fullBoundedValue G φ axes m T S b hb hTube hz
    (hDomK hq)]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul ((hR q hq).trans (le_max_right _ _))
    ((norm_sub_le _ _).trans (add_le_add (hMapBound z hz) hHor)) (norm_nonneg _) (le_max_left _ _)

end JainFirst.Unconditional.StageRegularity
