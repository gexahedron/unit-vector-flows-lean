module

public import JainFirst.Floer.GraphDiscPhysicalOrbitTransport
public import JainFirst.Floer.GraphDiscSlicedRegularSection
public import JainFirst.Floer.GraphDiscRegroupRegularity
public import JainFirst.Floer.GraphDiscRegroupSection
import all JainFirst.Floer.GraphDiscRegroupRegularity
import all JainFirst.Floer.GraphDiscRegroupSection
import all JainFirst.Floer.GraphDiscRegroupTube

/-!
# The physical marked source orbits through literal graph regrouping

The original raw-jet source, nonlinear physical map and residual are
transported together. The chain rule proves that the transported full
operator is the derivative of that same section. Its index is unchanged.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000



variable {E F H K M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F K}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace K N] [IsManifold I' ∞ N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- Construct the physical original graph section and its full regular
derivative by the same actual regrouping of all source and target slots. -/
def graphDiscRegroupPhysicalSlicedSection (R : E ≃ₗᵢ[ℝ] F) (φ : M ≃ₘ⟮I, I'⟯ N)
    (P : ℂ → Submodule ℝ F)
    (A : SmoothAlmostComplexStructure I M) (B : SmoothAlmostComplexStructure I' N)
    (hφ : ∀ (y : N) (v : TangentSpace I' y),
      mfderiv I' I φ.symm y (B y v) =
        A (φ.symm y) (mfderiv I' I φ.symm y v))
    (centre : ℂ → N) (support : Set N) (k : ℤ)
    (d : GraphDiscPhysicalSlicedSection (p := p) P B centre support k) :
    GraphDiscPhysicalSlicedSection (p := p) (graphDiscRegroupPlanes R P) A
      (φ.symm ∘ centre) (φ ⁻¹' support) k := by
  let G := graphDiscRegroupDomain (p := p) R P
  let T := graphDiscTargetEquiv (p := p) R.symm.toContinuousLinearEquiv μ
  obtain ⟨hU, h0, hC, hD⟩ := graphDiscRegroup_neighbourhood R P
    d.open_U d.zero_core d.core_subset d.core_dense
  refine {
    U := G ⁻¹' d.U, core := G ⁻¹' d.core,
    map := fun x z ↦ φ.symm (d.map (G x) z),
    frame := fun x z ↦ graphDiscRegroupFrame R φ (d.map (G x) z) (d.frame (G x) z),
    residual := fun x ↦ T (d.residual (G x)),
    open_U := hU, zero_core := h0, core_subset := hC, core_dense := hD,
    map_zero := ?_, tube := graphDiscRegroup_tube R φ P d.tube,
    boundary := ?_, core_smooth := ?_, residual_smooth := ?_,
    residual_zero := ?_, residual_physical := ?_,
    linearization := T.toContinuousLinearMap.comp (d.linearization.comp G.toContinuousLinearMap),
    hasFDerivAt_zero := ?_, fredholm := (d.fredholm.comp_equiv G).equiv_comp T,
    surjective := T.surjective.comp (d.surjective.comp G.surjective), index_eq := ?_,
    normalization := d.normalization.conjugate G T,
    physical_orbit := ?_
  }
  · funext z
    rw [G.map_zero, d.map_zero]
    rfl
  · intro x hx w
    change φ (φ.symm (d.map (G x) w)) ∈ support
    rw [φ.apply_symm_apply]
    exact d.boundary (G x) hx w
  · intro x hx
    exact φ.symm.contMDiff.comp_contMDiffOn (d.core_smooth (G x) hx)
  · exact T.toContinuousLinearMap.contDiff.comp_contDiffOn
      (d.residual_smooth.comp G.toContinuousLinearMap.contDiff.contDiffOn (fun _ hx ↦ hx))
  · rw [G.map_zero, d.residual_zero, T.map_zero]
  · intro x hx
    have ho : ∀ᵐ z ∂μ, z ∈ openDisc := by
      unfold surfaceMeasure
      exact ae_restrict_mem isOpen_ball.measurableSet
    filter_upwards [R.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
      (d.residual (G x)), d.residual_physical (G x) hx, ho] with z hT hf hz
    rw [show (T (d.residual (G x)) : ℂ → E) z =
      (R.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL p μ
        (d.residual (G x)) : ℂ → E) z from rfl, hT, hf]
    exact (graphDiscRegroup_physicalResidual R φ A B hφ (d.map (G x))
      (d.core_smooth (G x) hx) z hz (d.frame (G x) z)).symm
  · apply T.toContinuousLinearMap.hasFDerivAt.comp
    apply HasFDerivAt.comp
    · simpa only [G.map_zero] using d.hasFDerivAt_zero
    · exact G.toContinuousLinearMap.hasFDerivAt
  · rw [ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]
    exact d.index_eq

  · intro j
    have h := graphDiscRegroupPhysicalOrbit R φ P (d.map 0)
      (d.core_smooth 0 d.zero_core) (d.frame 0)
      (graphDiscNormalizationOrbit d.normalization j) (graphDiscMarkedSource j)
      (d.physical_orbit j)
    have ho : graphDiscNormalizationOrbit (d.normalization.conjugate G T) j =
        G.symm (graphDiscNormalizationOrbit d.normalization j) := by
      fin_cases j <;> rfl
    rw [ho, G.map_zero]
    exact h

end JainFirst.NativeInterface.V2
