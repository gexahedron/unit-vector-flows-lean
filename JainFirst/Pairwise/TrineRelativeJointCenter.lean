module

public import JainFirst.Pairwise.TrineKleinHilbertPhysicalSection
public import JainFirst.Floer.V4.PairExistence.SpatialRelativeCurrentDerivative
import all JainFirst.Pairwise.TrineKleinHilbertSpatialIdentification
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripDomain
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! A genuine joint chart retaining the original trine spatial data. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => TrineSpatialJetFeatures
local notation "Λ" => HilbertParameters
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable (data : Λ → StripData trineProductForm) (a₀ : Λ)
  {input output : HamiltonianChord (data a₀) globalTrine globalEquators}
  (u : Strip (data a₀) input output) (δ : ℝ)

/-- The tube, background and physical equation of a universal chart at one
actual solution. All state derivatives below retain these same data. -/
structure TrineRelativeJointCenter where
  transport : StripProductTransport (trineSpatialIndexedMap u.map)
  background : Point →ᵇ Jets
  background_jet : ∀ w ∈ Floer.closedStrip, background w = trineSpatialResidualJetAt u.map transport w
  tube : SpatialStripTube Iₛ (M := TrineProduct) δ
    (trineSpatialPlanes u.map transport (trineSpatialStripEdges u))
  tube_literal : tube.compactTube = trineSpatialCompactTube u.map transport
  tube_center : tube.map 0 = u.map
  features : Set Jets
  features_open : IsOpen features
  background_mem : background ∈ boundedCompositionDomain features
  domain : features ×ˢ ball (0 : Fibre) tube.radius ⊆
    trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain u.map
  region : Set (StripW1p δ (trineSpatialPlanes u.map transport (trineSpatialStripEdges u)) 4)
  region_open : IsOpen region
  zero_mem : 0 ∈ region
  region_subset : region ⊆ tube.region
  equation : StripW1p δ (trineSpatialPlanes u.map transport (trineSpatialStripEdges u)) 4 × Λ →
    StripLp (E := Fibre) 4
  equation_smooth : ContDiffOn ℝ ∞ equation (region ×ˢ univ)
  equation_literal : ∀ b ∈ region ∩ tube.core, ∀ a : Λ, equation (b, a) =ᵐ[μ] fun w ↦
    Real.exp (δ * |w.1|) • tube.frame b w (stripResidual (data a) (tube.map b) w)
  equation_zero : equation (0, a₀) = 0
  left_fredholm : ((fderiv ℝ equation (0, a₀)).comp (ContinuousLinearMap.inl ℝ _ Λ)).IsFredholm
  derivative_onto : Surjective (fderiv ℝ equation (0, a₀))

variable {data a₀ u δ}

/-- The fixed current-parameter derivative of this joint equation is
exactly the derivative of the original spatial completion at that state.
The constant background correction disappears under differentiation. -/
theorem TrineRelativeJointCenter.fderiv_fixedSpatial
    (C : TrineRelativeJointCenter data a₀ u δ) (a : Λ) {b}
    (hb : b ∈ C.region) :
    fderiv ℝ (fun x ↦ C.equation (x, a)) b =
      fderiv ℝ (C.tube.spatialSection C.background C.features C.features_open
        (trineSpatialResidualPrincipal u.map (data a))
        (trineSpatialResidualZeroth u.map (data a))
        ((contDiffOn_trineSpatialResidualPrincipal u.map (data a)).mono C.domain)
        ((contDiffOn_trineSpatialResidualZeroth u.map (data a)).mono C.domain)) b := by
  have hDom (w : Point) (hw : w ∈ Floer.openStrip) (x : Fibre) (hx : x ∈ ball 0 C.tube.radius) :
      (trineSpatialResidualFeatureMap u.map C.transport w, x) ∈ trineSpatialResidualDomain u.map := by
    have hB := C.background_mem (subset_closure (mem_range_self w))
    rw [C.background_jet w (Ioo_subset_Icc_self hw)] at hB
    exact C.domain (show (trineSpatialResidualJetAt u.map C.transport w, x) ∈
      C.features ×ˢ ball 0 C.tube.radius from ⟨hB, hx⟩)
  refine C.tube.fderiv_eq_currentSpatialSection C.background C.features C.features_open
    (data a) (trineSpatialResidualPrincipal u.map (data a))
    (trineSpatialResidualZeroth u.map (data a))
    ((contDiffOn_trineSpatialResidualPrincipal u.map (data a)).mono C.domain)
    ((contDiffOn_trineSpatialResidualZeroth u.map (data a)).mono C.domain)
    C.background_mem ?_ ?_ C.region C.region_open C.zero_mem C.region_subset
    (fun x ↦ C.equation (x, a))
    (C.equation_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hx ↦ ⟨hx, mem_univ _⟩)) (fun x hx ↦ C.equation_literal x hx a) b hb
  · intro w hw x hx
    rw [C.background_jet w (Ioo_subset_Icc_self hw)]
    exact trineSpatialResidualPrincipal_eq_otherPair u C.transport C.tube C.tube_literal
      (data a) w (Ioo_subset_Icc_self hw) x hx (hDom w hw x hx)
  · intro w hw x hx
    rw [C.background_jet w (Ioo_subset_Icc_self hw)]
    exact trineSpatialResidualZeroth_eq_otherPair u C.transport C.tube C.tube_literal
      (data a) w hw x hx (hDom w hw x hx)

end JainFirst.Pairwise.TrineAmbient
