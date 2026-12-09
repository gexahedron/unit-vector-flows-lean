module

public import JainFirst.Pairwise.TrineHeightGluingLocalModels
import all JainFirst.Pairwise.TrineSpatialSectionEndLimits

/-!
# Physical readback of the retained component symbols

The original bounded component symbol is identified with both geometric
coefficient slots of its retained physical tube. The complete lower-order
derivative is retained, and its differentiability follows from the actual
finite residual on a neighbourhood of zero displacement.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "Jets" => TrineSpatialJetFeatures
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}

/-- Both literal linear coefficient slots are the physical pair-field
coefficients for every tube with the original compact tube. No selected
radius or finite-feature domain is assumed to coincide with another one. -/
theorem trineSpatialResidualLinearCoefficients_eq_physical_of_literalTube
    (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
    {δ : ℝ}
    (S : SpatialStripTube I₃ (M := TrineProduct) δ
      (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (z : Point) (hz : z ∈ Floer.openStrip) :
    (trineSpatialResidualLinearCoefficients u.map D (trineSpatialResidualJetAt u.map T z)).1 =
        S.pairPrincipalInFrame D z 0 ∧
      (trineSpatialResidualLinearCoefficients u.map D (trineSpatialResidualJetAt u.map T z)).2 =
        fderiv ℝ (S.pairZerothResidualInFrame D z) 0 ∧
      DifferentiableAt ℝ (S.pairZerothResidualInFrame D z) 0 := by
  let b := trineSpatialResidualJetAt u.map T z
  let Ω := trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain u.map
  let q := (stripParameter z.1, chordParameter z.2)
  obtain ⟨U, r, _hU, hr, hRange, hDomain⟩ := exists_trineSpatialResidualDomain u.map T
  have hFeature : trineSpatialResidualFeatureMap u.map T z ∈ U := hRange (mem_range_self q)
  have hZero : (trineSpatialResidualFeatureMap u.map T z, (0 : Fibre)) ∈
      trineSpatialResidualDomain u.map := hDomain ⟨hFeature, mem_ball_self hr⟩
  have hΩ : IsOpen Ω := (isOpen_trineSpatialResidualDomain u.map).preimage
    (contDiff_trineSpatialResidualPrimary (n := ∞)).continuous
  have hMem : (b, (0 : Fibre)) ∈ Ω := hZero
  have hF : ContDiffAt ℝ ∞ (trineSpatialResidualZeroth u.map D) (b, (0 : Fibre)) :=
    ((contDiffOn_trineSpatialResidualZeroth u.map D) _ hMem).contDiffAt (hΩ.mem_nhds hMem)
  have hDiff : DifferentiableAt ℝ (fun x : Fibre ↦ trineSpatialResidualZeroth u.map D (b,x)) 0 :=
    (hF.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hEq : (fun x : Fibre ↦ trineSpatialResidualZeroth u.map D (b,x)) =ᶠ[𝓝 0]
      S.pairZerothResidualInFrame D z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr),
      isOpen_ball.mem_nhds (mem_ball_self S.radius_pos)] with x hx hS
    exact trineSpatialResidualZeroth_eq_pair u T S hTube z hz x hS (hDomain ⟨hFeature, hx⟩)
  refine ⟨?_, hEq.fderiv_eq, hDiff.congr_of_eventuallyEq hEq.symm⟩
  exact trineSpatialResidualPrincipal_eq_pair u T S hTube z (Ioo_subset_Icc_self hz)
    0 (mem_ball_self S.radius_pos) hZero

/-- The retained original bounded symbol is the complete physical centre
symbol of the retained component tube, almost everywhere on the strip. -/
theorem TrineHeightIsolatedGluingData.coefficient_ae_eq_physical
    {q : IsolatedStrip input output} {δ : ℝ} (L : TrineHeightIsolatedGluingData q δ) :
    ∀ᵐ z ∂μ, ∀ j : Fibre × Fibre × Fibre,
      L.coefficient z j = j.2.1 + L.component.tube.pairPrincipalInFrame D z 0 j.2.2 +
        fderiv ℝ (L.component.tube.pairZerothResidualInFrame D z) 0 j.1 := by
  filter_upwards [L.coefficient_literal,
    ae_restrict_mem ((isOpen_Ioo.preimage continuous_snd).measurableSet :
      MeasurableSet Floer.openStrip)] with z hM hz
  have h := trineSpatialResidualLinearCoefficients_eq_physical_of_literalTube
    L.representative L.transport L.component.tube L.component.tube_literal z hz
  intro j
  rw [hM j, h.1, h.2.1]

/-- The physical lower-order residual of the retained component is
differentiable at zero at every interior strip point. -/
theorem TrineHeightIsolatedGluingData.physicalZeroth_differentiableAt_zero
    {q : IsolatedStrip input output} {δ : ℝ} (L : TrineHeightIsolatedGluingData q δ)
    (z : Point) (hz : z ∈ Floer.openStrip) :
    DifferentiableAt ℝ (L.component.tube.pairZerothResidualInFrame D z) 0 :=
  (trineSpatialResidualLinearCoefficients_eq_physical_of_literalTube
    L.representative L.transport L.component.tube L.component.tube_literal z hz).2.2

end JainFirst.Pairwise.TrineAmbient
