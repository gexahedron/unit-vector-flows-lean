module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedFredholm
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompact

/-!
# The original compact relative state and neck derivative is Fredholm

The certified reference, relative section, native state operator and
geometric derivative belong to a single retained construction. The
geometric derivative holds the original Hilbert perturbation fixed and
varies the original neck coordinate. Its Fredholm premise is supplied
by the actual signed-end proof for that very state operator.

The compact signed-end construction is reused unchanged from claim #170,
source 13a8d42eaa2f68da16a8aba38afc44d61a694712. This theorem adds the
literal state-plus-neck conclusion needed by parameter Fredholmness.
It does not replace the round-trip clock by a one-way time coordinate,
or assert the separately owned Maslov/numerical index identification.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Pairwise.NativeRelativeContinuation
  Pairwise.NativeRelativeContinuationSection Unconditional.ContinuationData
  Unconditional.ContinuationEndJets Pairwise.NativeSelectedContinuationSection
  Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 4500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

private local instance compactFredholmStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

variable {Edge : Type} [Fintype Edge]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {δ gapPlus gapMinus : ℝ}


/-- The original compact hypotheses construct one section whose actual
state and original-neck derivative is Fredholm. Both Fredholm statements
and the index shift refer to the identical retained section and weight. -/
theorem exists_retainedCompactSection_geometricFredholm
    (hj₀ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₀ j₀)
    (hj₁ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₁ j₁)
    (input : HamiltonianChord A (range j₀) (range j₁))
    (output : HamiltonianChord A (range j₀) (range j₁))
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    (hWeightPlus : JainFirst.NativeInterface.AdmissibleWeight δ gapPlus)
    (hWeightMinus : JainFirst.NativeInterface.AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization A (JainFirst.Pairwise.cobordismFixedBoundary_embeddingBrane j₀)
      (JainFirst.Pairwise.cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization A (JainFirst.Pairwise.cobordismFixedBoundary_embeddingBrane j₀)
      (JainFirst.Pairwise.cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ C : CertifiedFixedSphereProductReadout j₀ j₁ u δ (|p₀.1| + 2),
      ∃ P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ,
        P.reference =
          C.toRetainedFixedSphereProductReadout.toFixedSphereProductReadout ∧
        Nonempty (FixedSphereProductReadoutGeometry P.reference) ∧
        P.linearization.IsFredholm ∧
        (fderiv ℝ
          (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
            P.sectionMap (q.1, (q.2, p₀.2))) (0, p₀.1)).IsFredholm ∧
        (fderiv ℝ
          (fun q : StripW1p δ P.reference.planes 4 × ℝ ↦
            P.sectionMap (q.1, (q.2, p₀.2))) (0, p₀.1)).index =
          P.linearization.index + 1 := by
  obtain ⟨C, P, hP, hGeometry, hState, _, _⟩ :=
    exists_retainedCompactSectionConstruction_fredholm
      hj₀ hj₁ input output u hWeightPlus hWeightMinus hSpecPlus hSpecMinus hEnd
  refine ⟨C, P, hP, hGeometry, hState, ?_, ?_⟩
  · exact compact_geometricDerivative_isFredholm Qf Qr bf br
      P.reference.tube p₀ u P.reference.map_zero
      P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
      P.principal P.zeroth P.principal_smooth P.zeroth_smooth P.reference.background_mem
      P.principal_native P.zeroth_native hState
  · exact compact_geometricDerivative_index Qf Qr bf br
      P.reference.tube p₀ u P.reference.map_zero
      P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
      P.principal P.zeroth P.principal_smooth P.zeroth_smooth P.reference.background_mem
      P.principal_native P.zeroth_native hState

end JainFirst.Unconditional.RelativeContinuationFredholm
