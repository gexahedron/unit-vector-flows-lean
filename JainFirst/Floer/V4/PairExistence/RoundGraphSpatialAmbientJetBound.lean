module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRecoveryEstimate
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.Strip

/-! Global first-jet bounds for the same actual strip as its bounded spatial background. -/

public noncomputable section

open Function Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3600000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (v : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ v))

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "χ" => roundGraphSpatialFeatureMap G φ v T
local notation "ι" => sphereProductInclusion D
local notation "A" => roundGraphSpatialAmbient G φ v

/-- A bounded exact feature background bounds the actual ambient first
derivative of its own centre strip on the full closed cylinder. -/
theorem exists_roundGraphSpatial_centreAmbient_deriv_bound
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z = roundGraphSpatialJetAt G φ v T z) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (ι ∘ stripMap v.map) closedStrip z‖ ≤ C := by
  let K : Set (Features × Fibre) :=
    range (roundGraphSpatialFeatures G φ v T) ×ˢ {(0 : Fibre)}
  have hK : IsCompact K := (isCompact_range (roundGraphSpatialFeatures G φ v T).continuous).prod
    isCompact_singleton
  obtain ⟨H, hH⟩ := hK.exists_bound_of_continuousOn
    (contDiff_roundGraphSpatialHorizontal G φ v).continuous.continuousOn
  let q (z : Point) : Features × Fibre := (χ z, 0)
  have hq : A ∘ q = ι ∘ stripMap v.map := by
    funext z
    let p : Square := (stripParameter z.1, chordParameter z.2)
    change A (roundGraphSpatialFeatures G φ v T p, 0) = ι (v.map p)
    have h := congrFun (roundGraphSpatialAmbient_eq_compactTube G φ v T p) (0 : Fibre)
    change A (roundGraphSpatialFeatures G φ v T p, 0) =
      ι (roundGraphSpatialCompactTube G φ v T (p, 0)) at h
    rwa [roundGraphSpatialCompactTube_zero G φ v T p] at h
  let C := max 0 H * (2 * ‖background‖)
  refine ⟨C, by dsimp only [C]; positivity, fun z hz ↦ ?_⟩
  have hzK : q z ∈ K :=
    ⟨mem_range_self (stripParameter z.1, chordParameter z.2), mem_singleton _⟩
  have hdχ := (contDiffOn_roundGraphSpatialFeatureMap G φ v T).differentiableOn (by simp) z hz
  have hA := (contDiff_roundGraphSpatialAmbient G φ v).differentiable (by simp) (q z)
  have hArg : HasFDerivWithinAt q ((fderivWithin ℝ χ closedStrip z).prod 0) closedStrip z :=
    hdχ.hasFDerivWithinAt.prodMk (hasFDerivWithinAt_const (0 : Fibre) z closedStrip)
  have hD := (hA.hasFDerivAt.comp_hasFDerivWithinAt z hArg).fderivWithin
    (uniqueDiffOn_closedStrip z hz)
  rw [← hq, hD]
  change ‖(roundGraphSpatialHorizontal G φ v (q z)).comp (fderivWithin ℝ χ closedStrip z)‖ ≤ C
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ((hH _ hzK).trans (le_max_right _ _))
      (norm_fderivWithin_roundGraphSpatialFeatureMap_le G φ v T background hJet hz)
      (norm_nonneg _) (le_max_left _ _))

end JainFirst.Floer.V4
