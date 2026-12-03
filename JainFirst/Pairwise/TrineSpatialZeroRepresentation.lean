module

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import JainFirst.Pairwise.TrineSpatialZeroStrip
public import JainFirst.Floer.V4.PairExistence.SpatialStripRepresentationTopology
import all JainFirst.Floer.Strip

/-! Continuous injective forward representation of actual completed trine zeros. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2800000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => TrineSpatialJetFeatures

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

/-- The selected completed section has a continuous injective native
representation near every nonstationary reference strip. Its maps are
exactly the maps of the same tube, with no open-image or recovery premise. -/
theorem exists_trineSpatialSectionZero_nonstationary_representation
    (hu : u.Nonstationary)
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
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ Metric.ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ Metric.ball (0 : Fibre) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U) :
    let W := StripW1p δ planes 4
    let sectionMap := S.spatialSection background U hU G F hG hF
    ∃ N : Set W, IsOpen N ∧ (0 : W) ∈ N ∧ N ⊆ S.region ∧
      ∃ r : {b : W // b ∈ N ∧ sectionMap b = 0} →
          {w : Strip D input output // w.Nonstationary},
        Continuous r ∧ Injective r ∧ (∀ b, (r b).val.map = S.map b.val) ∧
          ∃ b, b.val = 0 ∧ (r b).val = u := by
  let sectionMap := S.spatialSection background U hU G F hG hF
  exact S.exists_continuous_injective_nonstationary_representation hδ.le u hu hmap sectionMap
    (S.spatialSection_zero background U hU G F hG hF)
    (fun b hb hz ↦ exists_trineSpatialSectionZero_strip u T S hTube hmap hCert hγ hDecay a ha
      hδ background hJet U hU hG hF hbackground b hb hz)

end JainFirst.Pairwise.TrineAmbient
