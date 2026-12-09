module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-!
# The actual frame change between two graph-strip tubes

The ambient Gram reader composed with the other vertical derivative is
exactly the change of geometric tangent frames at a common physical map.
This formula is smooth in the finite features even where the manifold's
chosen coordinate chart changes.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u v : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))
  (T' : StripProductTransport (heightGraphStripStraightenedMap G X Y φ v))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "χ" => roundGraphSpatialFeatureMap G φ u T
local notation "χ'" => roundGraphSpatialFeatureMap G φ v T'
local notation "dι" => mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D)

/-- The finite-feature expression for the change from the first fibre frame
to the second. -/
@[expose] def roundGraphSpatialFrameChange (ξ η : Point → Fibre) (z : Point) :
    Fibre →L[ℝ] Fibre :=
  (roundGraphSpatialRead G φ v (χ' z, η z)).comp
    (fiberDerivative (roundGraphSpatialAmbient G φ u) (χ z, ξ z))

/-- The actual transition is smooth on the whole original closed strip. -/
theorem contDiffOn_roundGraphSpatialFrameChange
    (ξ η : Point → Fibre) (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hη : ContDiffOn ℝ ∞ η closedStrip)
    (hDomain : ∀ z ∈ closedStrip, (χ' z, η z) ∈ roundGraphSpatialCoefficientDomain G φ v) :
    ContDiffOn ℝ ∞ (roundGraphSpatialFrameChange G φ u v T T' ξ η) closedStrip :=
  ((contDiffOn_roundGraphSpatialRead G φ v).comp
    ((contDiffOn_roundGraphSpatialFeatureMap G φ v T').prodMk hη) hDomain).clm_comp
      ((contDiff_roundGraphSpatialVertical G φ u).comp_contDiffOn
        ((contDiffOn_roundGraphSpatialFeatureMap G φ u T).prodMk hξ))

variable {δ : ℝ}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable
  (S : SpatialStripTube (sphereProductModel (Dart E)) (M := (Dart E → UnitSphere)) δ
    (roundGraphSpatialPlanes G φ u T))
  (S' : SpatialStripTube (sphereProductModel (Dart E)) (M := (Dart E → UnitSphere)) δ
    (roundGraphSpatialPlanes G φ v T'))
  (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
  (hTube' : S'.compactTube = roundGraphSpatialCompactTube G φ v T')
  (b : StripW1p δ (roundGraphSpatialPlanes G φ u T) 4)
  (c : StripW1p δ (roundGraphSpatialPlanes G φ v T') 4)
  (hb : b ∈ S.region) (hc : c ∈ S'.region) (hMap : S.map b = S'.map c)

include hTube hTube' hb hc hMap in
/-- At the same represented physical map the finite formula is the exact
composition of the original geometric frames. -/
theorem roundGraphSpatialFrameChange_eq_frames {z : Point} (hz : z ∈ closedStrip)
    (hDomain : (χ' z, S'.fullBoundedValue c z) ∈ roundGraphSpatialCoefficientDomain G φ v) :
    roundGraphSpatialFrameChange G φ u v T T' (S.fullBoundedValue b) (S'.fullBoundedValue c) z =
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
  change roundGraphSpatialRead G φ v (χ' z, S'.fullBoundedValue c z)
      (fiberDerivative (roundGraphSpatialAmbient G φ u) (χ z, S.fullBoundedValue b z) a) =
    S'.frame c z ((S.frame b z).symm a)
  rw [hxRead, hyRead, S.frame_eq_tubeFrame hb hz, S'.frame_eq_tubeFrame hc hz,
    roundGraphSpatialVertical_eq_tube G φ u T S hTube z x hx a]
  change roundGraphSpatialRead G φ v (χ' z, y)
      (dι (S.tube (z, x)) ((S.tube_frame z x hx).symm a)) =
    S'.tube_frame z y hy ((S.tube_frame z x hx).symm a)
  rw [hPoint]
  exact roundGraphSpatialRead_eq_tube G φ v T' S' hTube' z y hy hDomain _

include hTube hTube' hb hc hMap in
/-- The reverse finite transition is the true pointwise inverse. -/
theorem roundGraphSpatialFrameChange_leftInverse {z : Point} (hz : z ∈ closedStrip)
    (hDomain : (χ z, S.fullBoundedValue b z) ∈ roundGraphSpatialCoefficientDomain G φ u)
    (hDomain' : (χ' z, S'.fullBoundedValue c z) ∈ roundGraphSpatialCoefficientDomain G φ v)
    (a : Fibre) :
    roundGraphSpatialFrameChange G φ v u T' T (S'.fullBoundedValue c) (S.fullBoundedValue b) z
      (roundGraphSpatialFrameChange G φ u v T T' (S.fullBoundedValue b) (S'.fullBoundedValue c) z a) = a := by
  rw [roundGraphSpatialFrameChange_eq_frames G φ u v T T' S S' hTube hTube' b c hb hc hMap hz hDomain',
    roundGraphSpatialFrameChange_eq_frames G φ v u T' T S' S hTube' hTube c b hc hb hMap.symm hz hDomain]
  change S.frame b z ((S'.frame c z).symm (S'.frame c z ((S.frame b z).symm a))) = a
  exact (congrArg (S.frame b z) ((S'.frame c z).symm_apply_apply
    ((S.frame b z).symm a))).trans ((S.frame b z).apply_symm_apply a)

end JainFirst.Floer.V4
