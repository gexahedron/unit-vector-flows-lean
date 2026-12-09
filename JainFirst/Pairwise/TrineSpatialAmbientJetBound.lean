module

public import JainFirst.Pairwise.TrineSpatialWeightedCoverage
public import JainFirst.Pairwise.TrineSpatialResidualCoefficients
import all JainFirst.Pairwise.TrineSpatialResidualCoefficients
import all JainFirst.Pairwise.TrineSpatialCompactTubeFormula
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.Strip

/-! Global first-jet bounds for the same actual strip as its bounded spatial background. -/

public noncomputable section

open Manifold Function Metric Set TauCeti
open scoped Manifold BoundedContinuousFunction ContDiff Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3600000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Features" => TrineSpatialFeatures
local notation "Jets" => TrineSpatialJetFeatures
local notation "ι" => trineSpatialInclusion

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (v : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap v.map))

local notation "χ" => trineSpatialResidualFeatureMap v.map T
local notation "A" => trineSpatialResidualAmbient v.map

/-- A bounded exact feature background bounds the actual ambient first
derivative of its own centre strip on the full closed cylinder. -/
theorem exists_trineSpatial_centreAmbient_deriv_bound
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z = trineSpatialResidualJetAt v.map T z) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (ι ∘ stripMap v.map) closedStrip z‖ ≤ C := by
  let K : Set (Features × Fibre) :=
    range (trineSpatialFeatures v.map T) ×ˢ {(0 : Fibre)}
  have hK : IsCompact K := (isCompact_range (trineSpatialFeatures v.map T).continuous).prod
    isCompact_singleton
  obtain ⟨H, hH⟩ := hK.exists_bound_of_continuousOn
    (contDiff_trineSpatialResidualHorizontal v.map).continuous.continuousOn
  let q (z : Point) : Features × Fibre := (χ z, 0)
  have hq : A ∘ q = ι ∘ stripMap v.map := by
    funext z
    let p : Square := (stripParameter z.1, chordParameter z.2)
    change A (trineSpatialFeatures v.map T p, 0) = ι (v.map p)
    have h := trineSpatialResidualAmbient_eq_compactTube v.map T p (0 : Fibre)
    change A (trineSpatialFeatures v.map T p, 0) =
      ι (trineSpatialCompactTube v.map T (p, 0)) at h
    rwa [trineSpatialCompactTube_zero v.map T p] at h
  let C := max 0 H * (2 * ‖background‖)
  refine ⟨C, by dsimp only [C]; positivity, fun z hz ↦ ?_⟩
  have hzK : q z ∈ K :=
    ⟨mem_range_self (stripParameter z.1, chordParameter z.2), mem_singleton _⟩
  have hdχ := (contDiffOn_trineSpatialResidualFeatureMap v.map T v.smooth).differentiableOn (by simp) z hz
  have hA := (contDiff_trineSpatialResidualAmbient v.map).differentiable (by simp) (q z)
  have hArg : HasFDerivWithinAt q ((fderivWithin ℝ χ closedStrip z).prod 0) closedStrip z :=
    hdχ.hasFDerivWithinAt.prodMk (hasFDerivWithinAt_const (0 : Fibre) z closedStrip)
  have hD := (hA.hasFDerivAt.comp_hasFDerivWithinAt z hArg).fderivWithin
    (uniqueDiffOn_closedStrip z hz)
  rw [← hq, hD]
  change ‖(trineSpatialResidualHorizontal v.map (q z)).comp (fderivWithin ℝ χ closedStrip z)‖ ≤ C
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ((hH _ hzK).trans (le_max_right _ _))
      (norm_fderivWithin_trineSpatialResidualFeatureMap_le v.map T background hJet hz)
      (norm_nonneg _) (le_max_left _ _))

end JainFirst.Pairwise.TrineAmbient
