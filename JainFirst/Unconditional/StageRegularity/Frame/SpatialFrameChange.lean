module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-!
# The frame change between two mixed-stage tubes (package T1)

Mixed-stage analogue of `RoundGraphSpatialFrameChange.lean`. For two compatible cores `m, m'` of
the same stage with transports `T, T'`, the Gram reader of `m'` composed with the vertical
derivative of `m` is the finite-feature expression `mixedStageCompatibleCoreSpatialFrameChange`.
It is smooth on the closed strip wherever the second coordinate stays in the coefficient domain,
and, at two states `b, c` of tubes with the canonical compact tubes representing the same physical
map, it is exactly the composition of the two geometric frames
(`mixedStageCompatibleCoreSpatialFrameChange_eq_frames`); the reverse change is its pointwise
inverse (`…_leftInverse`).
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 150000

section Formula

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (m m' : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (m.straightened axes))
  (T' : StripProductTransport (m'.straightened axes))

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "χ" => mixedStageCompatibleCoreSpatialFeatureMap G axes m T
local notation "χ'" => mixedStageCompatibleCoreSpatialFeatureMap G axes m' T'

/-- The finite-feature expression for the change from the fibre frame of the first tube (core `m`,
coordinate `ξ`) to the fibre frame of the second tube (core `m'`, coordinate `η`). -/
def mixedStageCompatibleCoreSpatialFrameChange (ξ η : Point → Fibre) (z : Point) :
    Fibre →L[ℝ] Fibre :=
  (mixedStageCompatibleCoreSpatialRead G φ axes m' (χ' z, η z)).comp
    (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes m) (χ z, ξ z))

/-- The frame change is smooth on the whole closed strip when both coordinates are smooth there and
the second pair stays in the coefficient domain of `m'`. -/
theorem contDiffOn_mixedStageCompatibleCoreSpatialFrameChange
    (ξ η : Point → Fibre) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hη : ContDiffOn ℝ ∞ η Floer.closedStrip)
    (hDomain : ∀ z ∈ Floer.closedStrip,
      (χ' z, η z) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m') :
    ContDiffOn ℝ ∞ (mixedStageCompatibleCoreSpatialFrameChange G φ axes m m' T T' ξ η)
      Floer.closedStrip :=
  ((contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes m').comp
    ((contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m' T').prodMk hη) hDomain).clm_comp
      ((contDiff_mixedStageCompatibleCoreSpatialVertical G φ axes m).comp_contDiffOn
        ((contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T).prodMk hξ))

end Formula

section Frames

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (m m' : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (m.straightened axes))
  (T' : StripProductTransport (m'.straightened axes))

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Iₛ" => sphereProductModel D
local notation "χ" => mixedStageCompatibleCoreSpatialFeatureMap G axes m T
local notation "χ'" => mixedStageCompatibleCoreSpatialFeatureMap G axes m' T'
local notation "dι" => mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {δ : ℝ}
  (S : SpatialStripTube (sphereProductModel (Dart E)) (M := (Dart E → UnitSphere)) δ
    (mixedStageCompatibleCoreSpatialPlanes G φ axes m T))
  (S' : SpatialStripTube (sphereProductModel (Dart E)) (M := (Dart E → UnitSphere)) δ
    (mixedStageCompatibleCoreSpatialPlanes G φ axes m' T'))
  (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)
  (hTube' : S'.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m' T')
  (b : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes m T) 4)
  (c : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes m' T') 4)
  (hb : b ∈ S.region) (hc : c ∈ S'.region) (hMap : S.map b = S'.map c)

include hTube hTube' hb hc hMap in
/-- At two states representing the same physical map, the finite formula is the exact composition
of the two geometric frames. -/
theorem mixedStageCompatibleCoreSpatialFrameChange_eq_frames {z : Point}
    (hz : z ∈ Floer.closedStrip)
    (hDomain : (χ' z, S'.fullBoundedValue c z) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m') :
    mixedStageCompatibleCoreSpatialFrameChange G φ axes m m' T T'
        (S.fullBoundedValue b) (S'.fullBoundedValue c) z =
      (S'.frame c z : Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
        (S.frame b z : Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap := by
  let x := S.value b ⟨z, hz⟩
  let y := S'.value c ⟨z, hz⟩
  have hx : x ∈ ball (0 : Fibre) S.radius := S.value_ball hb _
  have hy : y ∈ ball (0 : Fibre) S'.radius := S'.value_ball hc _
  have hxRead : S.fullBoundedValue b z = x := by
    rw [S.fullBoundedValue_apply,
      show closedStripValuePoint z = ⟨z, hz⟩ from Subtype.ext (closedStripValuePoint_coe hz)]
  have hyRead : S'.fullBoundedValue c z = y := by
    rw [S'.fullBoundedValue_apply,
      show closedStripValuePoint z = ⟨z, hz⟩ from Subtype.ext (closedStripValuePoint_coe hz)]
  have hPoint : S.tube (z, x) = S'.tube (z, y) := by
    rw [← S.stripMap_eq_tube hb hz, ← S'.stripMap_eq_tube hc hz, hMap]
  rw [hyRead] at hDomain
  apply ContinuousLinearMap.ext
  intro a
  change mixedStageCompatibleCoreSpatialRead G φ axes m' (χ' z, S'.fullBoundedValue c z)
      (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes m)
        (χ z, S.fullBoundedValue b z) a) =
    S'.frame c z ((S.frame b z).symm a)
  rw [hxRead, hyRead, S.frame_eq_tubeFrame hb hz, S'.frame_eq_tubeFrame hc hz,
    mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes m T S hTube z x hx a]
  change mixedStageCompatibleCoreSpatialRead G φ axes m' (χ' z, y)
      (dι (S.tube (z, x)) ((S.tube_frame z x hx).symm a)) =
    S'.tube_frame z y hy ((S.tube_frame z x hx).symm a)
  rw [hPoint]
  exact mixedStageCompatibleCoreSpatialRead_eq_tube G φ axes m' T' S' hTube' z y hy hDomain _

include hTube hTube' hb hc hMap in
/-- The reverse finite transition is the true pointwise inverse. -/
theorem mixedStageCompatibleCoreSpatialFrameChange_leftInverse {z : Point}
    (hz : z ∈ Floer.closedStrip)
    (hDomain : (χ z, S.fullBoundedValue b z) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m)
    (hDomain' : (χ' z, S'.fullBoundedValue c z) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m')
    (a : Fibre) :
    mixedStageCompatibleCoreSpatialFrameChange G φ axes m' m T' T
        (S'.fullBoundedValue c) (S.fullBoundedValue b) z
      (mixedStageCompatibleCoreSpatialFrameChange G φ axes m m' T T'
        (S.fullBoundedValue b) (S'.fullBoundedValue c) z a) = a := by
  rw [mixedStageCompatibleCoreSpatialFrameChange_eq_frames G φ axes m m' T T' S S' hTube hTube'
      b c hb hc hMap hz hDomain',
    mixedStageCompatibleCoreSpatialFrameChange_eq_frames G φ axes m' m T' T S' S hTube' hTube
      c b hc hb hMap.symm hz hDomain]
  change S.frame b z ((S'.frame c z).symm (S'.frame c z ((S.frame b z).symm a))) = a
  exact (congrArg (S.frame b z) ((S'.frame c z).symm_apply_apply
    ((S.frame b z).symm a))).trans ((S.frame b z).apply_symm_apply a)

end Frames

end JainFirst.Unconditional.StageRegularity
