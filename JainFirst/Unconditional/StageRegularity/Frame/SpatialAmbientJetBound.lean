module

public import JainFirst.Unconditional.StageRegularity.Frame.SpatialRecoveryEstimate
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.Strip

/-!
# Ambient first-jet bound of a mixed-stage core from its jet background (package T1)

Mixed-stage analogue of `RoundGraphSpatialAmbientJetBound.lean`: a bounded background equal to the
true jet of the compatible core `m` in the transport `T` bounds the ambient first derivative of the
core map `ι ∘ stripMap m.map` on the whole closed strip. For `m = core u` this is the derivative of
the strip `u` itself (`(MixedStageCompatibleCoreMap.ofStrip G u).map = u.map`), bounded by the jet
background of any completed physical section of `u`.
-/

@[expose] public noncomputable section

open Function Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (m : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (m.straightened axes))

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "χ" => mixedStageCompatibleCoreSpatialFeatureMap G axes m T
local notation "ι" => sphereProductInclusion D
local notation "A" => mixedStageCompatibleCoreSpatialAmbient G φ axes m

include φ in
/-- A bounded exact jet background bounds the ambient first derivative of its own core map on the
full closed strip. (The orientation `φ` enters only the proof, through the ambient tube.) -/
theorem exists_mixedStageCompatibleCoreSpatial_centreAmbient_deriv_bound
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ Floer.closedStrip,
      background z = mixedStageCompatibleCoreSpatialJetAt G axes m T z) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (ι ∘ stripMap m.map) Floer.closedStrip z‖ ≤ C := by
  let K : Set (Features × Fibre) :=
    range (mixedStageCompatibleCoreSpatialFeatures G axes m T) ×ˢ {(0 : Fibre)}
  have hK : IsCompact K :=
    (isCompact_range (mixedStageCompatibleCoreSpatialFeatures G axes m T).continuous).prod
      isCompact_singleton
  obtain ⟨H, hH⟩ := hK.exists_bound_of_continuousOn
    (contDiff_mixedStageCompatibleCoreSpatialHorizontal G φ axes m).continuous.continuousOn
  let q (z : Point) : Features × Fibre := (χ z, 0)
  have hq : A ∘ q = ι ∘ stripMap m.map := by
    funext z
    let p : Square := (stripParameter z.1, chordParameter z.2)
    change A (mixedStageCompatibleCoreSpatialFeatures G axes m T p, 0) = ι (m.map p)
    have h := congrFun (mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ axes m T p)
      (0 : Fibre)
    change A (mixedStageCompatibleCoreSpatialFeatures G axes m T p, 0) =
      ι (mixedStageCompatibleCoreSpatialCompactTube G φ axes m T (p, 0)) at h
    rwa [mixedStageCompatibleCoreSpatialCompactTube_zero G φ axes m T p] at h
  let C := max 0 H * (2 * ‖background‖)
  refine ⟨C, by dsimp only [C]; positivity, fun z hz ↦ ?_⟩
  have hzK : q z ∈ K :=
    ⟨mem_range_self (stripParameter z.1, chordParameter z.2), mem_singleton _⟩
  have hdχ := (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T).differentiableOn
    (by simp) z hz
  have hA := (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes m).differentiable
    (by simp) (q z)
  have hArg : HasFDerivWithinAt q ((fderivWithin ℝ χ Floer.closedStrip z).prod 0)
      Floer.closedStrip z :=
    hdχ.hasFDerivWithinAt.prodMk (hasFDerivWithinAt_const (0 : Fibre) z Floer.closedStrip)
  have hD := (hA.hasFDerivAt.comp_hasFDerivWithinAt z hArg).fderivWithin
    (uniqueDiffOn_closedStrip z hz)
  rw [← hq, hD]
  change ‖(mixedStageCompatibleCoreSpatialHorizontal G φ axes m (q z)).comp
    (fderivWithin ℝ χ Floer.closedStrip z)‖ ≤ C
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ((hH _ hzK).trans (le_max_right _ _))
      (norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le G axes m T background hJet hz)
      (norm_nonneg _) (le_max_left _ _))

end JainFirst.Unconditional.StageRegularity
