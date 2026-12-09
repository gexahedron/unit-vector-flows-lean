module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.NativeInterface.Data
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Exact square and centre-frame identities for the actual spatial tube
-/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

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
local notation "Plans" => roundGraphSpatialPlanes G φ u T
local notation "σ" => sphereProductForm D
local notation "χ" => roundGraphSpatialFeatureMap G φ u T
local notation "dom" => roundGraphSpatialCoefficientDomain G φ u

variable {δ : ℝ}
variable (S : JainFirst.NativeInterface.V2.SpatialStripTube (sphereProductModel (Dart E))
  (M := Dart E → UnitSphere) δ (roundGraphSpatialPlanes G φ u T))
variable (hTube : SpatialStripTube.compactTube S = roundGraphSpatialCompactTube G φ u T)

include hTube in
/-- The literal inverse native tube frame at zero is the exact physical
centre frame used for Hamiltonian untwisting and end transport. -/
theorem roundGraphSpatialTube_frame_symm_zero (w : Point) :
    (S.tube_frame w 0 (mem_ball_self S.radius_pos)).symm =
      (roundGraphSpatialCentreFrame G φ u T (stripParameter w.1, chordParameter w.2)).trans
        (tangentSpaceCast Iₛ (u.map (stripParameter w.1, chordParameter w.2)) (S.tube (w, 0))) := by
  let q := (stripParameter w.1, chordParameter w.2)
  let e := S.tube_frame w 0 (mem_ball_self S.radius_pos)
  have hpt : S.tube (w, 0) = u.map q := by
    rw [← S.compactTube_pullback, hTube, roundGraphSpatialCompactTube_zero]
  let L (p : P) : Fibre →L[ℝ] Ambient :=
    mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) p
  have hn (v : Fibre) : ‖L (u.map q) v‖ = ‖v‖ :=
    norm_mvfderiv_sphereProductInclusion D (u.map q) v
  have hinj := (AddMonoidHomClass.isometry_of_norm (L (u.map q)) hn).injective
  apply ContinuousLinearEquiv.ext
  funext v
  apply hinj
  have hv := roundGraphSpatialVertical_eq_tube G φ u T S hTube w 0 (mem_ball_self S.radius_pos) v
  have hc := roundGraphSpatialVertical_eq_centreFrame G φ u T q v
  change L (u.map q) (e.symm v) =
    L (u.map q) (roundGraphSpatialCentreFrame G φ u T q v)
  calc
    _ = L (S.tube (w, 0)) (e.symm v) := congrArg (fun p : P ↦ L p (e.symm v)) hpt.symm
    _ = _ := hv.symm.trans hc

include hTube in
/-- At every represented displacement the true nonlinear principal coefficient
has square minus the identity on the original native coordinates. -/
theorem roundGraphSpatialPrincipal_square_neg (A : PairData (form := σ))
    (w : Point) (hw : w ∈ closedStrip) (x : Fibre) (hx : x ∈ ball 0 S.radius)
    (hq : (χ w, x) ∈ dom) :
    let J := roundGraphSpatialPrincipal G φ u A.complexStructure (roundGraphSpatialJetAt G φ u T w, x)
    J.comp J = -ContinuousLinearMap.id ℝ Fibre := by
  dsimp only
  rw [roundGraphSpatialPrincipal_eq_pair G φ u T S hTube A w hw x hx hq]
  simp only [SpatialStripTube.pairPrincipalInFrame, dite_eq_left hx]
  apply ContinuousLinearMap.ext
  intro v
  let e : Fibre ≃L[ℝ] Fibre := S.tube_frame w x hx
  let J : Fibre →L[ℝ] Fibre := A.complexStructure.tangentEndomorphism (w.2, S.tube (w, x))
  have hJ : J.comp J = -ContinuousLinearMap.id ℝ Fibre :=
    A.complexStructure.square_neg (w.2, S.tube (w, x))
  have hJv (a : Fibre) : J (J a) = -a := DFunLike.congr_fun hJ a
  change e (J (e.symm (e (J (e.symm v))))) = -v
  rw [e.symm_apply_apply, hJv, map_neg, e.apply_symm_apply]

end JainFirst.Floer.V4
