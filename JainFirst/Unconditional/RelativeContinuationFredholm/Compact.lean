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

/-- Restrict a joint derivative to its actual real parameter before
instantiating the retained geometric packet. The parameter space P is held
fixed and need not be finite dimensional. -/
private theorem compactFredholm_fixedParameter_fredholm_index
    {E Y P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Ψ : E × (ℝ × P) → Y) (L : E →L[ℝ] Y) (B : (ℝ × P) →L[ℝ] Y)
    (T : ℝ) (p : P) (hΨ : HasFDerivAt Ψ (L.coprod B) ((0 : E), (T, p)))
    (hL : L.IsFredholm) :
    (fderiv ℝ (fun q : E × ℝ ↦ Ψ (q.1, (q.2, p))) ((0 : E), T)).IsFredholm ∧
      (fderiv ℝ (fun q : E × ℝ ↦ Ψ (q.1, (q.2, p))) ((0 : E), T)).index =
        L.index + 1 := by
  let ι : E × ℝ →L[ℝ] E × (ℝ × P) :=
    (ContinuousLinearMap.fst ℝ E ℝ).prod
      ((ContinuousLinearMap.inl ℝ ℝ P).comp (ContinuousLinearMap.snd ℝ E ℝ))
  have hι₀ : HasFDerivAt
      (fun q : E × ℝ ↦ ι q + ((0 : E), ((0 : ℝ), p))) ι ((0 : E), T) :=
    (hasFDerivAt_add_const_iff (𝕜 := ℝ) (f := fun q : E × ℝ ↦ ι q)
      (f' := ι) (x := ((0 : E), T)) ((0 : E), ((0 : ℝ), p))).2
      (ι.hasFDerivAt (x := ((0 : E), T)))
  have hι : HasFDerivAt (fun q : E × ℝ ↦ (q.1, (q.2, p))) ι ((0 : E), T) := by
    simpa [ι] using hι₀
  have he : (L.coprod B).comp ι =
      L.coprod (B.comp (ContinuousLinearMap.inl ℝ ℝ P)) := by
    apply ContinuousLinearMap.ext
    intro q
    simp [ι]
  have h : HasFDerivAt (fun q : E × ℝ ↦ Ψ (q.1, (q.2, p)))
      ((L.coprod B).comp ι) ((0 : E), T) :=
    HasFDerivAt.comp (x := ((0 : E), T))
      (f := fun q : E × ℝ ↦ (q.1, (q.2, p))) (f' := ι)
      (g := Ψ) (g' := L.coprod B) hΨ hι
  have hRestricted : HasFDerivAt (fun q : E × ℝ ↦ Ψ (q.1, (q.2, p)))
      (L.coprod (B.comp (ContinuousLinearMap.inl ℝ ℝ P))) ((0 : E), T) :=
    he ▸ h
  constructor
  · rw [hRestricted.fderiv]
    exact hL.coprod_of_finiteDimensional (B.comp (ContinuousLinearMap.inl ℝ ℝ P))
  · rw [hRestricted.fderiv]
    have := hL.finite_ker
    have := hL.finite_coker
    simpa using L.index_coprod (B.comp (ContinuousLinearMap.inl ℝ ℝ P))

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
  obtain ⟨Bparam, _, _, _, hJoint, _, _, _, _, _⟩ := P.nativeSection
  obtain ⟨hGeom, hIndex⟩ :=
    compactFredholm_fixedParameter_fredholm_index
      P.sectionMap P.linearization Bparam p₀.1 p₀.2 hJoint hState
  exact ⟨C, P, hP, hGeometry, hState, hGeom, hIndex⟩

end JainFirst.Unconditional.RelativeContinuationFredholm
