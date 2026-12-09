module

public import JainFirst.Pairwise.TrineSpatialZeroStrip
public import JainFirst.Floer.V4.PairExistence.SpatialStripZeroOfEquation
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import all JainFirst.Floer.V4.PairExistence.SpatialStripRepresentationTopology
import all JainFirst.Floer.Strip

/-!
# Exact native interpretation of the completed trine equation

A regional weighted state represents a native strip precisely when it
solves the original completed spatial section. The reverse implication
uses the native map's smoothness to recover the same coordinate value,
then the physical equation; no regularity or section-zero hypothesis is
imposed on the represented native strip.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => TrineSpatialJetFeatures

local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
  {δ : ℝ} (S : SpatialStripTube I₃ (M := TrineProduct) δ
    (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))

local notation "planes" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)
local notation "G" => trineSpatialResidualPrincipal u.map D
local notation "F" => trineSpatialResidualZeroth u.map D

/-- A native strip represented by a regional tube state belongs to the
actual smooth core and solves the original completed nonlinear section. -/
theorem trineSpatialSection_zero_of_native_map
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (hmap : S.map 0 = u.map)
    (hδ : 0 ≤ δ) (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : Fibre) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region)
    (w : Strip D input output) (hw : w.map = S.map b) :
    b ∈ S.core ∧ S.spatialSection background U hU G F hG hF b = 0 := by
  have hSmooth : ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap (S.map b)) Floer.closedStrip := by
    rw [← hw]
    exact w.smooth
  have hξ : ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → Fibre) Floer.closedStrip :=
    fun z hz ↦ trineSpatialTube_fullBoundedValue_contDiffWithinAt u T S hTube hb hz
      (hSmooth z hz)
  have hzero := trineSpatial_reference_zero u T S hTube hmap background hJet U hF hbackground
  refine ⟨S.mem_core_of_fullBoundedValue_contDiffOn hδ hb hξ, ?_⟩
  refine S.spatialSection_eq_zero_of_stripResidual D background U hU G F hG hF
    hδ hbackground hzero ?_ ?_ b hb hξ ?_
  · intro z hz x hx
    rw [hJet z (Ioo_subset_Icc_self hz)]
    exact trineSpatialResidualPrincipal_eq_pair u T S hTube z (Ioo_subset_Icc_self hz) x hx
      (trineSpatialResidualDomain_mem_of_tube u T S hTube z x hx)
  · intro z hz x hx
    rw [hJet z (Ioo_subset_Icc_self hz)]
    exact trineSpatialResidualZeroth_eq_pair u T S hTube z hz x hx
      (trineSpatialResidualDomain_mem_of_tube u T S hTube z x hx)
  · intro z hz
    rw [← hw]
    exact w.equation z hz

/-- The regional zero set consists exactly of the unique native
finite-energy strips with the same physical tube maps. The decay and
certified transport hypotheses concern only the reference strip. -/
theorem trineSpatialSection_zero_iff_native_strip
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (hmap : S.map 0 = u.map)
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out)
    (hδ : 0 < δ) (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : Fibre) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region) :
    S.spatialSection background U hU G F hG hF b = 0 ↔
      ∃! w : Strip D input output, w.map = S.map b := by
  constructor
  · intro hsection
    obtain ⟨w, hw⟩ := exists_trineSpatialSectionZero_strip u T S hTube hmap hCert
      hγ hDecay a ha hδ background hJet U hU hG hF hbackground b hb hsection
    refine ⟨w, hw, ?_⟩
    intro w' hw'
    exact SpatialStripTube.nativeStrip_map_injective (hw'.trans hw.symm)
  · rintro ⟨w, hw, _⟩
    exact (trineSpatialSection_zero_of_native_map u T S hTube hmap hδ.le background hJet
      U hU hG hF hbackground b hb w hw).2

end JainFirst.Pairwise.TrineAmbient
