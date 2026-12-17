module

public import JainFirst.Pairwise.TrineKleinHilbertSpatialIdentification
public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Floer.Strip
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! A geometric regularity witness retaining the actual off-center tube. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false

local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures
local notation "Point" => (ℝ × ℝ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (δ : ℝ)

/-- The selected regularity witness keeps the reference strip, its literal
tube, the exact represented state, and the derivative of the current physical
equation. Thus the original weighted domain and both boundary traces remain
available when changing to a chart centered at the current strip. -/
structure TrineSpatialOffCenterRegularity where
  referenceData : StripData trineProductForm
  referenceInput : HamiltonianChord referenceData globalTrine globalEquators
  referenceOutput : HamiltonianChord referenceData globalTrine globalEquators
  reference : Strip referenceData referenceInput referenceOutput
  transport : StripProductTransport (trineSpatialIndexedMap reference.map)
  tube : SpatialStripTube Iₛ (M := TrineProduct) δ
    (trineSpatialPlanes reference.map transport (trineSpatialStripEdges reference))
  tube_literal : tube.compactTube = trineSpatialCompactTube reference.map transport
  background : Point →ᵇ Jets
  background_jet : ∀ z ∈ Floer.closedStrip,
    background z = trineSpatialResidualJetAt reference.map transport z
  features : Set Jets
  features_open : IsOpen features
  background_mem : background ∈ boundedCompositionDomain features
  domain : features ×ˢ ball (0 : Fibre) tube.radius ⊆
    trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain reference.map
  coordinate : StripW1p δ
    (trineSpatialPlanes reference.map transport (trineSpatialStripEdges reference)) 4
  coordinate_core : coordinate ∈ tube.core
  actual_map : tube.map coordinate = u.map
  derivative_onto : Surjective (fderiv ℝ
    (tube.spatialSection background features features_open
      (trineSpatialResidualPrincipal reference.map D) (trineSpatialResidualZeroth reference.map D)
      ((contDiffOn_trineSpatialResidualPrincipal reference.map D).mono domain)
      ((contDiffOn_trineSpatialResidualZeroth reference.map D).mono domain)) coordinate)

end JainFirst.Pairwise.TrineAmbient
