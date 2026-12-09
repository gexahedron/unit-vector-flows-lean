module

public import JainFirst.Pairwise.TrineSpatialResidualIdentification
public import JainFirst.Pairwise.TrineSpatialWeightedCoverage
public import JainFirst.Floer.V4.PairExistence.SpatialStripDecayingState
public import JainFirst.Analysis.BoundedOpenComposition
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import all JainFirst.Pairwise.TrineSpatialResidualCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.Strip

/-! First jets of an arbitrary represented coordinate in the original trine tube. -/

public noncomputable section

open Manifold Function Metric Set TauCeti
open scoped Manifold BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4500000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Features" => TrineSpatialFeatures
local notation "Jets" => TrineSpatialJetFeatures
local notation "ι" => trineSpatialInclusion

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))

local notation "χ" => trineSpatialResidualFeatureMap u.map T
local notation "dom" => trineSpatialResidualDomain u.map
local notation "F" => trineSpatialResidualAmbient u.map
local notation "Plane" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets

variable {δ : ℝ} (S : SpatialStripTube Iₛ (M := P) δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
  (b : StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4)

local notation "ξ" => S.fullBoundedValue b

/-- The completed coordinate is the smooth representative from its actual
core, including both transverse edges. -/
theorem contDiffOn_trineSpatial_fullBoundedValue (hb : b ∈ S.core) :
    ContDiffOn ℝ ∞ ξ closedStrip := by
  obtain ⟨x, hx, hJet⟩ := S.core_realized hb
  exact hx.congr fun _ hz ↦ S.fullBoundedValue_smooth x b hx hJet hz

/-- The closed range of the actual background and the strict norm margin
of the recovered displacement give a compact set in the literal open
coefficient domain. -/
theorem exists_trineSpatial_fullBoundedValue_compactDomain (hb : b ∈ S.region)
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z = trineSpatialResidualJetAt u.map T z)
    (U : Set Jets) (hBg : background ∈ boundedCompositionDomain U)
    (hDom : U ×ˢ ball (0 : Fibre) S.radius ⊆ trineSpatialResidualPrimary ⁻¹' dom) :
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
theorem fderivWithin_trineSpatial_fullBoundedValue (hb : b ∈ S.core)
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    {z : Point} (hz : z ∈ closedStrip) (hDomain : (χ z, ξ z) ∈ dom) :
    fderivWithin ℝ ξ closedStrip z =
      (trineSpatialResidualRead u.map (χ z, ξ z)).comp
        (fderivWithin ℝ (ι ∘ stripMap (S.map b)) closedStrip z -
          (trineSpatialResidualHorizontal u.map (χ z, ξ z)).comp
            (fderivWithin ℝ χ closedStrip z)) := by
  have hξ := contDiffOn_trineSpatial_fullBoundedValue u T S b hb
  let q (w : Point) := (χ w, ξ w)
  have hq : EqOn (F ∘ q) (ι ∘ stripMap (S.map b)) closedStrip := by
    intro w hw
    change F (χ w, ξ w) = ι (stripMap (S.map b) w)
    have hValue : S.fullBoundedValue b w = S.value b ⟨w, hw⟩ := by
      rw [S.fullBoundedValue_apply]
      exact congrArg (S.value b) (Subtype.ext (closedStripValuePoint_coe hw))
    rw [trineSpatialResidualAmbient_eq_tube u T S hTube,
      S.stripMap_eq_tube (S.core_subset_region hb) hw, hValue]
  have hχD := (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth).differentiableOn (by simp) z hz
  have hξD := hξ.differentiableOn (by simp) z hz
  have hF := (contDiff_trineSpatialResidualAmbient u.map).differentiable (by simp) (q z)
  have hD := (hF.hasFDerivAt.comp_hasFDerivWithinAt z
    (hχD.hasFDerivWithinAt.prodMk hξD.hasFDerivWithinAt)).fderivWithin
      (uniqueDiffOn_closedStrip z hz)
  rw [← fderivWithin_congr' hq hz, hD]
  apply ContinuousLinearMap.ext
  intro a
  let dχ := fderivWithin ℝ χ closedStrip z a
  let dξ := fderivWithin ℝ ξ closedStrip z a
  let L := fderiv ℝ F (q z)
  change dξ = trineSpatialResidualRead u.map (q z) (L (dχ, dξ) - L (dχ, 0))
  have hAdd : L (dχ, dξ) = L (dχ, 0) + L (0, dξ) := by
    rw [← map_add]
    simp
  rw [hAdd, add_sub_cancel_left]
  exact (trineSpatialResidualRead_apply u.map (q z) hDomain dξ).symm

/-- The represented smooth coordinate has a bounded closed-strip derivative
whenever the exact ambient map has bounded first derivative. -/
theorem exists_trineSpatial_fullBoundedValue_deriv_bound (hb : b ∈ S.core)
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z = trineSpatialResidualJetAt u.map T z)
    (U : Set Jets) (hBg : background ∈ boundedCompositionDomain U)
    (hDom : U ×ˢ ball (0 : Fibre) S.radius ⊆ trineSpatialResidualPrimary ⁻¹' dom)
    (M : ℝ) (hM : 0 ≤ M)
    (hMapBound : ∀ z ∈ closedStrip, ‖fderivWithin ℝ (ι ∘ stripMap (S.map b)) closedStrip z‖ ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip, ‖fderivWithin ℝ ξ closedStrip z‖ ≤ C := by
  obtain ⟨K, hK, hDomK, hRange⟩ := exists_trineSpatial_fullBoundedValue_compactDomain
    u T S b (S.core_subset_region hb) background hJet U hBg hDom
  obtain ⟨H, hH⟩ := hK.exists_bound_of_continuousOn
    (contDiff_trineSpatialResidualHorizontal u.map).continuous.continuousOn
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_trineSpatialResidualRead u.map).continuousOn.mono hDomK)
  let C := max 0 R * (M + max 0 H * (2 * ‖background‖))
  refine ⟨C, by dsimp only [C]; positivity, fun z hz ↦ ?_⟩
  let q : Features × Fibre := (χ z, ξ z)
  have hq : q ∈ K := hRange hz
  have hχ := norm_fderivWithin_trineSpatialResidualFeatureMap_le u.map T background hJet hz
  have hHor : ‖(trineSpatialResidualHorizontal u.map q).comp (fderivWithin ℝ χ closedStrip z)‖ ≤
      max 0 H * (2 * ‖background‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((hH q hq).trans (le_max_right _ _)) hχ (norm_nonneg _) (le_max_left _ _))
  rw [fderivWithin_trineSpatial_fullBoundedValue u T S b hb hTube hz (hDomK hq)]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul ((hR q hq).trans (le_max_right _ _))
    ((norm_sub_le _ _).trans (add_le_add (hMapBound z hz) hHor)) (norm_nonneg _) (le_max_left _ _)

end JainFirst.Pairwise.TrineAmbient
