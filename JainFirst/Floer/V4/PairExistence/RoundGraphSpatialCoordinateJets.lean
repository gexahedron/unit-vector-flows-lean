module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRecoveryEstimate
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
public import JainFirst.Analysis.BoundedOpenComposition
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.Strip

/-! First jets of an arbitrary represented coordinate in the original graph tube. -/

public noncomputable section

open Function Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "χ" => roundGraphSpatialFeatureMap G φ u T
local notation "ι" => sphereProductInclusion D
local notation "dom" => roundGraphSpatialCoefficientDomain G φ u
local notation "F" => roundGraphSpatialAmbient G φ u

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {δ : ℝ}
  (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
    (roundGraphSpatialPlanes G φ u T))
  (b : StripW1p δ (roundGraphSpatialPlanes G φ u T) 4)

local notation "ξ" => S.fullBoundedValue b

/-- The completed coordinate is the smooth representative from its actual
core, including both transverse edges. -/
theorem contDiffOn_roundGraphSpatial_fullBoundedValue (hb : b ∈ S.core) :
    ContDiffOn ℝ ∞ ξ closedStrip := by
  obtain ⟨x, hx, hJet⟩ := S.core_realized hb
  exact hx.congr fun _ hz ↦ S.fullBoundedValue_smooth x b hx hJet hz

/-- The closed range of the actual background and the strict norm margin
of the recovered displacement give a compact set in the literal open
coefficient domain. -/
theorem exists_roundGraphSpatial_fullBoundedValue_compactDomain (hb : b ∈ S.region)
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z = roundGraphSpatialJetAt G φ u T z)
    (U : Set Jets) (hBg : background ∈ boundedCompositionDomain U)
    (hDom : U ×ˢ ball (0 : Fibre) S.radius ⊆ roundGraphSpatialPrimary ⁻¹' dom) :
    ∃ K : Set (Features × Fibre), IsCompact K ∧ K ⊆ dom ∧
      MapsTo (fun z : Point ↦ (χ z, ξ z)) closedStrip K := by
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

/-- Implicit differentiation of the literal ambient map, using the true
Gram left inverse at the actual displacement. The formula holds within
the closed strip. -/
theorem fderivWithin_roundGraphSpatial_fullBoundedValue (hb : b ∈ S.core)
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    {z : Point} (hz : z ∈ closedStrip) (hDomain : (χ z, ξ z) ∈ dom) :
    fderivWithin ℝ ξ closedStrip z =
      (roundGraphSpatialRead G φ u (χ z, ξ z)).comp
        (fderivWithin ℝ (ι ∘ stripMap (S.map b)) closedStrip z -
          (roundGraphSpatialHorizontal G φ u (χ z, ξ z)).comp
            (fderivWithin ℝ χ closedStrip z)) := by
  have hξ := contDiffOn_roundGraphSpatial_fullBoundedValue G φ u T S b hb
  let q (w : Point) := (χ w, ξ w)
  have hq : EqOn (F ∘ q) (ι ∘ stripMap (S.map b)) closedStrip := by
    intro w hw
    change F (χ w, ξ w) = ι (stripMap (S.map b) w)
    rw [roundGraphSpatialAmbient_eq_tube G φ u T S hTube,
      S.stripMap_eq_tube_fullBoundedValue (S.core_subset_region hb) hw]
  have hχD := (contDiffOn_roundGraphSpatialFeatureMap G φ u T).differentiableOn (by simp) z hz
  have hξD := hξ.differentiableOn (by simp) z hz
  have hF := (contDiff_roundGraphSpatialAmbient G φ u).differentiable (by simp) (q z)
  have hD := (hF.hasFDerivAt.comp_hasFDerivWithinAt z
    (hχD.hasFDerivWithinAt.prodMk hξD.hasFDerivWithinAt)).fderivWithin
      (uniqueDiffOn_closedStrip z hz)
  rw [← fderivWithin_congr' hq hz, hD]
  apply ContinuousLinearMap.ext
  intro a
  let dχ := fderivWithin ℝ χ closedStrip z a
  let dξ := fderivWithin ℝ ξ closedStrip z a
  let L := fderiv ℝ F (q z)
  change dξ = roundGraphSpatialRead G φ u (q z) (L (dχ, dξ) - L (dχ, 0))
  have hAdd : L (dχ, dξ) = L (dχ, 0) + L (0, dξ) := by
    rw [← map_add]
    simp
  rw [hAdd, add_sub_cancel_left]
  exact (roundGraphSpatialRead_apply G φ u (q z) hDomain dξ).symm

/-- The represented smooth coordinate has a bounded closed-strip derivative
whenever the exact ambient map has bounded first derivative. -/
theorem exists_roundGraphSpatial_fullBoundedValue_deriv_bound (hb : b ∈ S.core)
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z = roundGraphSpatialJetAt G φ u T z)
    (U : Set Jets) (hBg : background ∈ boundedCompositionDomain U)
    (hDom : U ×ˢ ball (0 : Fibre) S.radius ⊆ roundGraphSpatialPrimary ⁻¹' dom)
    (M : ℝ) (hM : 0 ≤ M)
    (hMapBound : ∀ z ∈ closedStrip, ‖fderivWithin ℝ (ι ∘ stripMap (S.map b)) closedStrip z‖ ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip, ‖fderivWithin ℝ ξ closedStrip z‖ ≤ C := by
  obtain ⟨K, hK, hDomK, hRange⟩ := exists_roundGraphSpatial_fullBoundedValue_compactDomain
    G φ u T S b (S.core_subset_region hb) background hJet U hBg hDom
  obtain ⟨H, hH⟩ := hK.exists_bound_of_continuousOn
    (contDiff_roundGraphSpatialHorizontal G φ u).continuous.continuousOn
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_roundGraphSpatialRead G φ u).continuousOn.mono hDomK)
  let C := max 0 R * (M + max 0 H * (2 * ‖background‖))
  refine ⟨C, by dsimp only [C]; positivity, fun z hz ↦ ?_⟩
  let q : Features × Fibre := (χ z, ξ z)
  have hq : q ∈ K := hRange hz
  have hχ := norm_fderivWithin_roundGraphSpatialFeatureMap_le G φ u T background hJet hz
  have hHor : ‖(roundGraphSpatialHorizontal G φ u q).comp (fderivWithin ℝ χ closedStrip z)‖ ≤
      max 0 H * (2 * ‖background‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((hH q hq).trans (le_max_right _ _)) hχ (norm_nonneg _) (le_max_left _ _))
  rw [fderivWithin_roundGraphSpatial_fullBoundedValue G φ u T S b hb hTube hz (hDomK hq)]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul ((hR q hq).trans (le_max_right _ _))
    ((norm_sub_le _ _).trans (add_le_add (hMapBound z hz) hHor)) (norm_nonneg _) (le_max_left _ _)

end JainFirst.Floer.V4
