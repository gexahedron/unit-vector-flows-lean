module

public import JainFirst.Floer.GraphConstantDiscSection
public import JainFirst.Floer.GraphDiscPhysicalGeometry
import all JainFirst.Floer.GraphConstantDiscTube
import all JainFirst.Floer.GraphConstantDiscSection
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Physical state variation in the retained constant-disc chart

The actual inverse adapted chart differentiates to the inverse of the
frame already used in the nonlinear CR section.  Its affine readout on
the original raw-jet completion therefore gives the exact represented
state derivative, including at every boundary point.  The theorem uses
the map and frame formulas for the supplied section, and selects no
replacement section.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {E F H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The inverse physical frame is the genuine inverse-chart derivative
applied to the retained constant linear coordinates. -/
theorem graphDiscChartFrame_symm_apply
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (L : E ≃L[ℝ] F)
    {y : M} (hy : y ∈ ψ.source) (v : E) :
    (graphDiscChartFrame ψ L y).symm v =
      mfderiv 𝓘(ℝ, F) I ψ.symm (ψ y) (L v) := by
  let B := graphDiscChartFrame ψ L y
  have hread : (mfderiv I 𝓘(ℝ, F) ψ y (B.symm v) : F) = L v := by
    calc
      _ = L (L.symm (mfderiv I 𝓘(ℝ, F) ψ y (B.symm v))) :=
        (L.apply_symm_apply _).symm
      _ = L (B (B.symm v)) :=
        congrArg L (graphDiscChartFrame_apply ψ L hy (B.symm v)).symm
      _ = L v := congrArg L (B.apply_symm_apply v)
  have h := ψ.mfderiv_symm_apply_mfderiv_apply (by simp) hy (B.symm v)
  exact ((congrArg (fun a : F ↦ mfderiv 𝓘(ℝ, F) I ψ.symm (ψ y) a) hread).symm.trans h).symm

omit [IsManifold I ∞ M] in
/-- An affine line in the genuine adapted chart has velocity given by
the inverse of that chart's physical frame. -/
theorem graphDiscChart_physicalVariation
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (L : E ≃L[ℝ] F)
    {y : M} (hy : y ∈ ψ.source) (v : E) :
    HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ ψ.symm (ψ y + t • L v)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((graphDiscChartFrame ψ L y).symm v)) := by
  let B := graphDiscChartFrame ψ L y
  let η (t : ℝ) : F := ψ y + t • L v
  have hη : HasFDerivAt η ((1 : ℝ →L[ℝ] ℝ).smulRight (L v)) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const (L v)).const_add (ψ y)
  have hη0 : η 0 = ψ y := by simp only [η, zero_smul, add_zero]
  have hbase : HasMFDerivAt 𝓘(ℝ, F) I ψ.symm (η 0)
      (mfderiv 𝓘(ℝ, F) I ψ.symm (ψ y)) := by
    rw [hη0]
    exact (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hy)).hasMFDerivAt
  have hinverse : mfderiv 𝓘(ℝ, F) I ψ.symm (ψ y) (L v) = B.symm v := by
    exact (graphDiscChartFrame_symm_apply ψ L hy v).symm
  apply (hbase.comp 0 hη.hasMFDerivAt).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro t
  change ℝ at t
  change mfderiv 𝓘(ℝ, F) I ψ.symm (ψ y) (t • L v) = t • B.symm v
  rw [map_smul, hinverse]

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℂ C] [CompleteSpace C]
  [FiniteDimensional ℝ C] {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) (fun _ : ℂ ↦ P)

/-- The retained finite-chart formulas imply the physical represented
state derivative on the same completed source and the same frame.
Only openness of the supplied neighbourhood is needed to follow a
state line near zero. -/
theorem graphConstantDisc_physicalVariation_of_chart
    (e : E ≃L[ℝ] C) (P : Submodule ℝ E) (hq : 2 < q)
    {J : SmoothAlmostComplexStructure I M} {centre : ℂ → M} {support : Set M}
    (d : GraphDiscSection (p := (q : ℝ≥0∞)) (fun _ ↦ P) J centre support)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (L : E ≃L[ℝ] F) (y : M)
    (hvalues : ∀ x ∈ d.U, ∀ z : K,
      ψ y + L (graphConstantDiscValue e P hq x z) ∈ ψ.target)
    (hmap : ∀ x ∈ d.U, ∀ z : K,
      d.map x z = ψ.symm (ψ y + L (graphConstantDiscValue e P hq x z)))
    (hframe : ∀ x ∈ d.U, ∀ z : K,
      d.frame x z = graphDiscChartFrame ψ L (d.map x z))
    {x : W(P)} (hx : x ∈ d.U) (v : W(P)) {ξ : ℂ → E}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hraw : (v.val : ℂ → E × E × E) =ᵐ[μ] jet ξ) (z : K) :
    HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ d.map (x + t • v) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((d.frame x z).symm (ξ z))) := by
  let V := graphConstantDiscValue e P hq
  have hread : V v z = ξ z := graphConstantDiscValue_represented e P hq v hξ hraw z
  have hsource : d.map x z ∈ ψ.source := by
    rw [hmap x hx z]
    exact ψ.map_target (hvalues x hx z)
  have hcoord : ψ (d.map x z) = ψ y + L (V x z) := by
    rw [hmap x hx z]
    exact ψ.right_inv (hvalues x hx z)
  have hline : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ d.U :=
    hline.preimage_mem_nhds (by simpa only [zero_smul, add_zero] using d.open_U.mem_nhds hx)
  have heq : (fun t : ℝ ↦ d.map (x + t • v) z) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ ψ.symm (ψ (d.map x z) + t • L (ξ z))) := by
    filter_upwards [hnear] with t ht
    rw [hmap (x + t • v) ht z, hcoord]
    rw [V.map_add, V.map_smul]
    change ψ.symm (ψ y + L (V x z + t • V v z)) = _
    rw [hread, L.map_add, L.map_smul, add_assoc]
  rw [hframe x hx z]
  exact (graphDiscChart_physicalVariation ψ L hsource (ξ z)).congr_of_eventuallyEq heq

end JainFirst.NativeInterface.V2
