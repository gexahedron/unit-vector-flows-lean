module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPrincipalAlgebra
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.NativeInterface.Data

/-!
# The genuine almost complex equation at every completed graph-chart state
-/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "σ" => sphereProductForm D
local notation "χ" => roundGraphSpatialFeatureMap G φ u T

variable {δ : ℝ}
variable (S : JainFirst.NativeInterface.V2.SpatialStripTube (sphereProductModel (Dart E))
  (M := Dart E → UnitSphere) δ (roundGraphSpatialPlanes G φ u T))
variable (hTube : SpatialStripTube.compactTube S = roundGraphSpatialCompactTube G φ u T)

include hTube in
/-- Every actual point in the tube lies in the verified open coefficient
domain. This follows from the inverse vertical derivative already present
in the geometric tube. -/
theorem roundGraphSpatialCoefficientDomain_mem_of_tube (w : Point) (x : Fibre)
    (hx : x ∈ ball 0 S.radius) :
    (χ w, x) ∈ roundGraphSpatialCoefficientDomain G φ u := by
  let y := S.tube (w, x)
  let e : Fibre ≃L[ℝ] Fibre := S.tube_frame w x hx
  let L : Fibre →L[ℝ] Ambient :=
    mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) y
  have hL (v : Fibre) : ‖L v‖ = ‖v‖ := norm_mvfderiv_sphereProductInclusion D y v
  have hi := (AddMonoidHomClass.isometry_of_norm L hL).injective.comp e.symm.injective
  refine ⟨?_, ?_⟩
  · intro a b hab
    apply hi
    exact (roundGraphSpatialVertical_eq_tube G φ u T S hTube w x hx a).symm.trans
      (hab.trans (roundGraphSpatialVertical_eq_tube G φ u T S hTube w x hx b))
  · rw [roundGraphSpatialAmbient_eq_tube G φ u T S hTube]
    exact sphereProductInclusion_mem_ambientOpen D y

include hTube in
/-- The weak equation's actual bounded continuous value reader sees an almost
complex principal matrix at each point of the closed strip. -/
theorem roundGraphSpatialPrincipal_fullBoundedValue_sq (A : PairData (form := σ))
    (background : Point →ᵇ RoundGraphSpatialJetFeatures E)
    (hJet : ∀ w ∈ closedStrip, background w = roundGraphSpatialJetAt G φ u T w)
    {b : StripW1p δ (roundGraphSpatialPlanes G φ u T) 4} (hb : b ∈ S.region)
    (w : Point) (hw : w ∈ closedStrip) :
    let J := roundGraphSpatialPrincipal G φ u A.complexStructure (background w, S.fullBoundedValue b w)
    J * J = -1 := by
  let x : Fibre := S.fullBoundedValue b w
  have hx : x ∈ ball (0 : Fibre) S.radius := by
    unfold x
    rw [S.fullBoundedValue_apply]
    exact S.value_ball hb (closedStripValuePoint w)
  dsimp only
  rw [hJet w hw]
  exact roundGraphSpatialPrincipal_square_neg G φ u T S hTube A w hw x hx
    (roundGraphSpatialCoefficientDomain_mem_of_tube G φ u T S hTube w x hx)

end JainFirst.Floer.V4
