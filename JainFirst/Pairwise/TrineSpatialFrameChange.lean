module

public import JainFirst.Pairwise.TrineSpatialResidualIdentification
import all JainFirst.Pairwise.TrineSpatialResidualCoefficients
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.Strip
import all JainFirst.Pairwise.TrineSpatialCompactTube
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The actual frame change between two trine-strip tubes

The ambient Gram reader composed with the other vertical derivative is
exactly the change of geometric tangent frames at a common physical map.
This formula is smooth in the finite features even where the manifold's
chosen coordinate chart changes.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "dι" => mfderiv Iₛ 𝓘(ℝ, Ambient) trineSpatialInclusion

variable {D D' : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {input' output' : HamiltonianChord D' globalTrine globalEquators}
  (u : Strip D input output) (v : Strip D' input' output')
  (T : StripProductTransport (trineSpatialIndexedMap u.map))
  (T' : StripProductTransport (trineSpatialIndexedMap v.map))

local notation "χ" => trineSpatialResidualFeatureMap u.map T
local notation "χ'" => trineSpatialResidualFeatureMap v.map T'

/-- The finite-feature expression for the change from the first fibre frame
to the second. -/
@[expose] def trineSpatialFrameChange (ξ η : Point → Fibre) (z : Point) :
    Fibre →L[ℝ] Fibre :=
  (trineSpatialResidualRead v.map (χ' z, η z)).comp
    (fiberDerivative (trineSpatialResidualAmbient u.map) (χ z, ξ z))

/-- The actual transition is smooth on the whole original closed strip. -/
theorem contDiffOn_trineSpatialFrameChange
    (ξ η : Point → Fibre) (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hη : ContDiffOn ℝ ∞ η closedStrip)
    (hDomain : ∀ z ∈ closedStrip, (χ' z, η z) ∈ trineSpatialResidualDomain v.map) :
    ContDiffOn ℝ ∞ (trineSpatialFrameChange u v T T' ξ η) closedStrip :=
  ((contDiffOn_trineSpatialResidualRead v.map).comp
    ((contDiffOn_trineSpatialResidualFeatureMap v.map T' v.smooth).prodMk hη) hDomain).clm_comp
      ((contDiff_trineSpatialResidualVertical u.map).comp_contDiffOn
        ((contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth).prodMk hξ))

variable {δ : ℝ}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (S : SpatialStripTube Iₛ (M := P) δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
  (S' : SpatialStripTube Iₛ (M := P) δ (trineSpatialPlanes v.map T' (trineSpatialStripEdges v)))
  (hTube : S.compactTube = trineSpatialCompactTube u.map T)
  (hTube' : S'.compactTube = trineSpatialCompactTube v.map T')
  (b : StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4)
  (c : StripW1p δ (trineSpatialPlanes v.map T' (trineSpatialStripEdges v)) 4)
  (hb : b ∈ S.region) (hc : c ∈ S'.region) (hMap : S.map b = S'.map c)

include hTube hTube' hb hc hMap in
/-- At the same represented physical map the finite formula is the exact
composition of the original geometric frames. -/
theorem trineSpatialFrameChange_eq_frames {z : Point} (hz : z ∈ closedStrip)
    (hDomain : (χ' z, S'.fullBoundedValue c z) ∈ trineSpatialResidualDomain v.map) :
    trineSpatialFrameChange u v T T' (S.fullBoundedValue b) (S'.fullBoundedValue c) z =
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
  change trineSpatialResidualRead v.map (χ' z, S'.fullBoundedValue c z)
      (fiberDerivative (trineSpatialResidualAmbient u.map) (χ z, S.fullBoundedValue b z) a) =
    S'.frame c z ((S.frame b z).symm a)
  have hFrame : (S.frame b z : Fibre ≃L[ℝ] Fibre) = S.tube_frame z x hx :=
    S.frame_eq_tubeFrame hb hz
  have hFrame' : (S'.frame c z : Fibre ≃L[ℝ] Fibre) = S'.tube_frame z y hy :=
    S'.frame_eq_tubeFrame hc hz
  simp only [hxRead, hyRead, hFrame, hFrame']
  rw [trineSpatialResidualVertical_eq_tube u T S hTube z x hx a]
  change trineSpatialResidualRead v.map (χ' z, y)
      (dι (S.tube (z, x)) ((S.tube_frame z x hx).symm a)) =
    S'.tube_frame z y hy ((S.tube_frame z x hx).symm a)
  rw [hPoint]
  exact trineSpatialResidualRead_eq_tube v T' S' hTube' z y hy hDomain _

include hTube hTube' hb hc hMap in
/-- The reverse finite transition is the true pointwise inverse. -/
theorem trineSpatialFrameChange_leftInverse {z : Point} (hz : z ∈ closedStrip)
    (hDomain : (χ z, S.fullBoundedValue b z) ∈ trineSpatialResidualDomain u.map)
    (hDomain' : (χ' z, S'.fullBoundedValue c z) ∈ trineSpatialResidualDomain v.map)
    (a : Fibre) :
    trineSpatialFrameChange v u T' T (S'.fullBoundedValue c) (S.fullBoundedValue b) z
      (trineSpatialFrameChange u v T T' (S.fullBoundedValue b) (S'.fullBoundedValue c) z a) = a := by
  simp only [trineSpatialFrameChange_eq_frames u v T T' S S' hTube hTube' b c hb hc hMap hz hDomain',
    trineSpatialFrameChange_eq_frames v u T' T S' S hTube' hTube c b hc hb hMap.symm hz hDomain]
  change S.frame b z ((S'.frame c z).symm (S'.frame c z ((S.frame b z).symm a))) = a
  exact (congrArg (S.frame b z) ((S'.frame c z).symm_apply_apply
    ((S.frame b z).symm a))).trans ((S.frame b z).apply_symm_apply a)

end JainFirst.Pairwise.TrineAmbient
