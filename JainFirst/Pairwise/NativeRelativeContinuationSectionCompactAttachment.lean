module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients
public import JainFirst.Pairwise.NativeRelativeContinuationSectionNativeZero
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# Actual compact relative sections from the original solution

The finite chart, its feature jet and its coefficient domain are constructed
from the original native solution before any coefficient calculus is applied.
The source cutoff is the finite-neck radius `|p₀.1| + 2`.  All subsequent
coefficients, the completed section, both derivatives and the zero readbacks
use that one constructed tube with its unchanged weight and spatial radius.

The only analytic chart input is the full end-jet bound of the given solution
at the retained weight.  Joint coefficient smoothness, native coefficient
readbacks, a bounded feature background, an open coefficient domain and a
physical tube are conclusions of the construction, not hypotheses.  This
does not assert Fredholmness, regularity of arbitrary completed zeros,
finite energy of such zeros, or coverage by a selected native atlas.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Parameter" => ℝ × HilbertParameters
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {Edge : Type} [Fintype Edge]
local notation "TargetOf(" e ")" => (Dart e → UnitSphere)
local notation "ModelOf(" e ")" => sphereProductModel (Dart e)
local notation "FibreOf(" e ")" => (Dart e → EuclideanSpace ℝ (Fin 2))
local notation "LpOf(" e ")" => StripLp (E := FibreOf(e)) 4

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- At an original solution of the selected compact relative family,
construct one retained native chart and its full geometric/Hilbert section.
The actual state and parameter derivatives are expressed in that same frame.
Smooth-core zeros and completed weak zeros retain the literal original datum.
No chart, finite coefficient or section-realization hypothesis is required. -/
theorem exists_compactRelative_nativeContinuationSection
    {Dminus Dmiddle : StripData (sphereProductForm (Dart Edge))}
    (Qf : CompactContinuationFamily (E := Edge) Dminus Dmiddle)
    (Qr : CompactContinuationFamily (E := Edge) Dmiddle Dminus)
    (bf br : HilbertParameters) (p₀ : Parameter)
    (j₀ : SmoothEmbedding I₀ ModelOf(Edge) ∞ N₀ TargetOf(Edge))
    (j₁ : SmoothEmbedding I₁ ModelOf(Edge) ∞ N₁ TargetOf(Edge))
    {input output : C(ChordInterval, TargetOf(Edge))}
    (u : ContinuationStrip
      (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    {δ : ℝ} (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ (C : FixedSphereProductReadout j₀ j₁ u δ (|p₀.1| + 2))
      (Ψ : StripW1p δ C.planes 4 × Parameter → LpOf(Edge))
      (L : StripW1p δ C.planes 4 →L[ℝ] LpOf(Edge))
      (Bparam : Parameter →L[ℝ] LpOf(Edge)),
      ContDiffOn ℝ ∞ Ψ (C.tube.region ×ˢ (univ : Set Parameter)) ∧
      Ψ (0, p₀) = 0 ∧
      HasFDerivAt (fun b ↦ Ψ (b, p₀)) L 0 ∧
      HasFDerivAt Ψ (L.coprod Bparam) (0, p₀) ∧
      (∀ b : StripW1p δ C.planes 4, L b =ᵐ[ν] fun z ↦
        (b.val z).2.1 + C.tube.continuationPrincipalInFrame
          (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z 0 (b.val z).2.2 +
        fderiv ℝ (C.tube.continuationZerothResidualInFrame
          (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z) 0 (b.val z).1) ∧
      (∀ p : Parameter, Bparam p =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun q ↦ (C.tube.frame 0 z : FibreOf(Edge) ≃L[ℝ] FibreOf(Edge))
          (continuationNativeResidual
            (selectedCompactRelativeData Qf Qr bf br q.1 q.2) (C.tube.map 0) z)) p₀ p) ∧
      (∀ b ∈ C.tube.core, ∀ p ∈ compactNeckNeighborhood p₀.1,
        ContMDiffOn 𝓘(ℝ, Point) ModelOf(Edge) ∞ (stripMap (C.tube.map b)) Floer.closedStrip ∧
        Ψ (b, p) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • C.tube.frame b z
          (continuationNativeResidual
            (selectedCompactRelativeData Qf Qr bf br p.1 p.2) (C.tube.map b) z)) ∧
      (∀ b ∈ C.tube.core, ∀ p ∈ compactNeckNeighborhood p₀.1,
        Ψ (b, p) = 0 ↔ ∀ z ∈ Floer.openStrip,
          continuationNativeResidual
            (selectedCompactRelativeData Qf Qr bf br p.1 p.2) (C.tube.map b) z = 0) ∧
      (∀ b ∈ C.tube.region, ∀ p ∈ compactNeckNeighborhood p₀.1,
        Ψ (b, p) = 0 → ∀ᵐ z ∂ν, let ξ := C.tube.fullBoundedValue b z
          SpatialStripTube.coordinateWeakDerivative b z (1, 0) +
            C.tube.continuationPrincipalInFrame
              (selectedCompactRelativeData Qf Qr bf br p.1 p.2) z ξ
                (SpatialStripTube.coordinateWeakDerivative b z (0, 1)) +
            C.tube.continuationZerothResidualInFrame
              (selectedCompactRelativeData Qf Qr bf br p.1 p.2) z ξ = 0) := by
  obtain ⟨C⟩ := exists_fixedSphereProductReadout j₀ j₁ u hδ hEnd
    (|p₀.1| + 2) (by positivity)
  let incl := cobordismFixedBoundary_sphereProductInclusion (Dart Edge)
  obtain ⟨G, F, hG, hF, hGn, hFn⟩ :=
    compact_coefficients_of_retained_readout Qf Qr bf br C.tube p₀.1
      incl C.normalize C.ambientDomain_open incl.contMDiff C.normalize_smooth
      C.inclusion_mem C.normalize_leftInverse C.readout C.readout_smooth
      C.clock C.clock_smooth C.feature C.feature_smooth C.clock_eq C.readout_eq
      C.background C.backgroundDomain C.background_mem C.background_jet C.coefficientDomain
  let Ψ := C.tube.spatialRelativeSection C.background C.backgroundDomain
    C.backgroundDomain_open p₀ G F hG hF (|p₀.1| + 2)
  let L := C.tube.spatialLinearization C.background C.backgroundDomain C.backgroundDomain_open
    (fun x ↦ G (p₀, x)) (fun x ↦ F (p₀, x))
    (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
  obtain ⟨hSmooth, hL, hCore, _, _⟩ :=
    compact_section_realizes Qf Qr bf br C.tube p₀ u C.map_zero C.background
      C.backgroundDomain C.backgroundDomain_open G F hG hF C.background_mem hGn hFn
  obtain ⟨hZero, Bparam, hTotal, hParam⟩ :=
    compact_section_jointAtCenter Qf Qr bf br C.tube p₀ u C.map_zero C.background
      C.backgroundDomain C.backgroundDomain_open G F hG hF C.background_mem hGn hFn
  have hState := compact_stateDerivative_native Qf Qr bf br C.tube p₀ u C.map_zero
    C.background C.backgroundDomain C.backgroundDomain_open G F hG hF C.background_mem hGn hFn
  have hFreeze := compact_coefficient_freeze Qf Qr bf br C.tube p₀ C.background F hFn
  refine ⟨C, Ψ, L, Bparam, hSmooth, hZero, hL, hTotal, hState, hParam, hCore, ?_, ?_⟩
  · intro b hb p hp
    exact C.tube.nativeRelativeContinuation_core_zero_iff_nativeEquation
      (fun q : Parameter ↦ selectedCompactRelativeData Qf Qr bf br q.1 q.2)
      p₀ u C.map_zero C.background C.backgroundDomain C.backgroundDomain_open G F hG hF
      C.background_mem (compactNeckNeighborhood p₀.1) (compactNeckNeighborhood_mem_nhds p₀)
      hGn hFn (|p₀.1| + 2) hFreeze hb p hp
  · intro b hb p hp hzero
    exact C.tube.nativeRelativeContinuation_completed_zero_weakEquation
      (fun q : Parameter ↦ selectedCompactRelativeData Qf Qr bf br q.1 q.2)
      p₀ u C.map_zero C.background C.backgroundDomain C.backgroundDomain_open G F hG hF
      C.background_mem (compactNeckNeighborhood p₀.1) (compactNeckNeighborhood_mem_nhds p₀)
      hGn hFn (|p₀.1| + 2) hFreeze hb p hp hzero

end JainFirst.Pairwise.NativeRelativeContinuationSection
