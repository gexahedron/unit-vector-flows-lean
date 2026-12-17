module

public import JainFirst.Floer.V4.PairExistence.RoundGraphNativeRotationFrame
public import JainFirst.Floer.V4.PairExistence.RoundGraphRotationChartTransition
public import JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.V4.PairExistence.StationaryAdaptedSymplecticPlanes

/-!
# Exact end-chart Jacobian of the actual reversed spatial tube

The transition coefficients read from the certified finite rotation
features are the genuine fibre derivative of the geometric tube in the
normalized chart.
-/

public noncomputable section

open Manifold Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2750000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "w" => heightGraphStripStraightenedMap G X Y φ u
local notation "pair₀" => roundGraphHeightPairData G φ X Y
local notation "hSymp" => (sphereProductForm_isSymplectic D)

/-- The normalized chart Jacobian is the same coefficient as the actual
finite physical frame on every open-strip point in the chart. -/
theorem roundGraph_chartFibreFDeriv_undoHamiltonian_eq
    {δ : ℝ} (S : SpatialStripTube Iₛ (M := P) δ (roundGraphSpatialPlanes G φ u T))
    (A : StripData (I := Iₛ) (sphereProductForm D)) (hH : A.hamiltonian = (pair₀).hamiltonian)
    (hK : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
    {z : Point} (hz : z ∈ openStrip)
    (hψ : w (stripParameter z.1, chordParameter z.2) ∈ ψ.source) :
    let U := S.undoHamiltonian A (hSymp).isNondegenerate
    chartFibreFDeriv (U.coordinateTube ψ) z 0 =
      roundGraphRotationChartTransition G φ u ψ
        (roundGraphRotationChartParameter G φ u T (stripParameter z.1, chordParameter z.2)) := by
  let q : Square := (stripParameter z.1, chordParameter z.2)
  let U := S.undoHamiltonian A (hSymp).isNondegenerate
  obtain ⟨hU, hF⟩ := roundGraph_undoHamiltonian_centre_frame G φ u T S A hH hK (Ioo_subset_Icc_self hz)
  have hψ₀ : U.tube (z, 0) ∈ ψ.source := hU.symm ▸ hψ
  have hD := U.chartFibreFDeriv_coordinateTube_eq ψ hz (mem_ball_self U.radius_pos) hψ₀
  apply ContinuousLinearMap.ext
  intro a
  have h := DFunLike.congr_fun hD a
  change chartFibreFDeriv (U.coordinateTube ψ) z 0 a =
    partialChartFrame ψ (U.tube (z, 0)) hψ₀ ((U.tube_frame z 0 (mem_ball_self U.radius_pos)).symm a) at h
  erw [hF a, partialChartFrame_eq_of_eq ψ hψ₀ hψ hU] at h
  exact h.trans (roundGraphRotationChartTransition_eq G φ u T ψ q hψ a).symm

end JainFirst.Floer.V4

