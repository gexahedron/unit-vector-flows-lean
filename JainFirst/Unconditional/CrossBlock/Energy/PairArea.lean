module

public import JainFirst.Unconditional.CrossBlock.Energy.ChainIndex
public import JainFirst.Unconditional.CrossBlock.Energy.FamilyCaps
public import JainFirst.Unconditional.Extraction.EnergyArea.LabelCharts
public import JainFirst.StripEnergyClassFinal
public import JainFirst.StripEndscDarboux
import all JainFirst.StripCompactnessMonotonePeriods

/-!
# The actual area character of the cylinder pair and the energy readback

The two boundary supports `L₀ = range j₀`, `L₁ = range j₁` of the fixed cylinder carry the smooth atlases of
their actual parametrizations `j₀ : N₀ → Xₘ`, `j₁ : N₁ → Xₘ`, pulled back along `Lₖ ≃ₜ Nₖ`
(`Extraction/EnergyArea/LabelCharts.lean`). The actual product form `nativeLiftedCollarForm.prod
(sphereProductForm D)` is closed and vanishes on both labels (Lagrangian embeddings), so integration defines the
area character `pairArea` on the labelled polygon classes of the pair (`areaEvaluationFamily`, one model per
label, the construction of the compact-stage family area). No compactness of the target is used: the
labels are sigma-compact because `Xₘ` is second countable and the `Nₖ` are locally compact.

For the zero-Hamiltonian datum, every actual strip has energy equal to the area of its class
(`strip_energy_eq_pairArea`). The end charts are the simultaneous Darboux charts of the transverse pair at the
two constant end chords (`exists_stripEndDarbouxChart`), and the readback is
`strip_areaEvaluationFamily_eq_energy_sub_hamiltonian`. Consequently the energy of an actual strip minus the
total energy of a matched chain with the same exterior chords is the area of the closed source-minus-chain class
(`chainEnergy_sub_eq_pairArea`).
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CrossBlock

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)

/-! ### The two actual brane presentations and their label atlases -/

/-- The lower support, presented by its actual parametrization. -/
def lowerBrane : BraneData (Iₘ D) (Xₘ D) where
  modelSpace := B₀
  chartSpace := H₀
  model := I₀
  carrier := N₀
  embedding := j₀

/-- The upper support, presented by its actual parametrization. -/
def upperBrane : BraneData (Iₘ D) (Xₘ D) where
  modelSpace := B₁
  chartSpace := H₁
  model := I₁
  carrier := N₁
  embedding := j₁

/-- The two presentations, in the order of the two labels of a strip. -/
def pairBrane : Fin 2 → BraneData (Iₘ D) (Xₘ D) := ![lowerBrane D j₀, upperBrane D j₁]

include hRange₀ hRange₁ in
theorem pairBrane_range (j : Fin 2) :
    range (pairBrane D j₀ j₁ j).embedding = nativeTwoLabels L₀ L₁ j := by
  fin_cases j
  · exact hRange₀
  · exact hRange₁

theorem pairBrane_isSmoothEmbedding (j : Fin 2) :
    IsSmoothEmbedding (pairBrane D j₀ j₁ j).model (Iₘ D) ∞ (pairBrane D j₀ j₁ j).embedding := by
  fin_cases j
  · exact j₀.isSmoothEmbedding
  · exact j₁.isSmoothEmbedding

theorem pairBrane_isEmbedding (j : Fin 2) : IsEmbedding (pairBrane D j₀ j₁ j).embedding :=
  (pairBrane_isSmoothEmbedding D j₀ j₁ j).isEmbedding

theorem pairBrane_isManifold (j : Fin 2) :
    IsManifold (pairBrane D j₀ j₁ j).model ∞ (pairBrane D j₀ j₁ j).carrier := by
  fin_cases j
  · change IsManifold I₀ ∞ N₀
    infer_instance
  · change IsManifold I₁ ∞ N₁
    infer_instance

theorem pairBrane_isLagrangian
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁) (j : Fin 2) :
    (hω D).isNondegenerate.IsLagrangianEmbedding (pairBrane D j₀ j₁ j).model
      (pairBrane D j₀ j₁ j).embedding := by
  fin_cases j
  · exact hL₀
  · exact hL₁

/-- **The label atlas**: each support carries the atlas of its actual parametrization. -/
@[instance_reducible] def pairLabelCharts (j : Fin 2) :
    ChartedSpace (pairBrane D j₀ j₁ j).chartSpace (nativeTwoLabels L₀ L₁ j) :=
  supportCharts (pairBrane D j₀ j₁ j) (pairBrane_range D j₀ j₁ hRange₀ hRange₁ j)
    (pairBrane_isEmbedding D j₀ j₁ j)

theorem pairLabel_isManifold (j : Fin 2) :
    letI := pairLabelCharts D j₀ j₁ hRange₀ hRange₁ j
    IsManifold (pairBrane D j₀ j₁ j).model ∞ (nativeTwoLabels L₀ L₁ j) := by
  have := pairBrane_isManifold D j₀ j₁ j
  exact support_isManifold _ _ _

/-- The inclusion of each support is a smooth embedding for its label atlas. -/
theorem pairLabel_isSmoothEmbedding (j : Fin 2) :
    letI := pairLabelCharts D j₀ j₁ hRange₀ hRange₁ j
    IsSmoothEmbedding (pairBrane D j₀ j₁ j).model (Iₘ D) ∞
      (Subtype.val : nativeTwoLabels L₀ L₁ j → Xₘ D) := by
  let := pairLabelCharts D j₀ j₁ hRange₀ hRange₁ j
  have := pairBrane_isManifold D j₀ j₁ j
  have := pairLabel_isManifold D j₀ j₁ hRange₀ hRange₁ j
  have h := isSmoothEmbedding_comp_diffeomorph
    (supportDiffeomorph (pairBrane D j₀ j₁ j) (pairBrane_range D j₀ j₁ hRange₀ hRange₁ j)
      (pairBrane_isEmbedding D j₀ j₁ j)) (pairBrane_isSmoothEmbedding D j₀ j₁ j)
  rwa [show (pairBrane D j₀ j₁ j).embedding ∘ supportDiffeomorph (pairBrane D j₀ j₁ j)
      (pairBrane_range D j₀ j₁ hRange₀ hRange₁ j) (pairBrane_isEmbedding D j₀ j₁ j) = Subtype.val from
    supportDiffeomorph_val _ _ _] at h

/-- The actual product form vanishes on each support. -/
theorem pairLabel_pullback_zero
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁) (j : Fin 2) :
    letI := pairLabelCharts D j₀ j₁ hRange₀ hRange₁ j
    mpullback (pairBrane D j₀ j₁ j).model (Iₘ D)
      (Subtype.val : nativeTwoLabels L₀ L₁ j → Xₘ D) (nativeForm D).val = 0 := by
  have := pairBrane_isManifold D j₀ j₁ j
  exact mpullback_support_val_eq_zero _ _ _ (pairBrane_isSmoothEmbedding D j₀ j₁ j).contMDiff
    (nativeForm D) (mpullback_eq_zero_of_isLagrangianEmbedding' (hω D).isNondegenerate
      (pairBrane_isLagrangian D j₀ j₁ hL₀ hL₁ j))

include j₀ j₁ hRange₀ hRange₁ in
/-- Each support is sigma-compact: a locally compact subspace of the second-countable ambient. No
compactness of the support is used. -/
theorem pairLabel_sigmaCompact (j : Fin 2) : SigmaCompactSpace (nativeTwoLabels L₀ L₁ j) := by
  let := pairLabelCharts D j₀ j₁ hRange₀ hRange₁ j
  have : LocallyCompactSpace (pairBrane D j₀ j₁ j).chartSpace :=
    (pairBrane D j₀ j₁ j).model.locallyCompactSpace
  have : LocallyCompactSpace (nativeTwoLabels L₀ L₁ j) :=
    ChartedSpace.locallyCompactSpace (pairBrane D j₀ j₁ j).chartSpace (nativeTwoLabels L₀ L₁ j)
  infer_instance

theorem nativeForm_closed : mextDeriv (nativeForm D).val = 0 :=
  (SmoothForm.isClosed_def _).mp (hω D).isClosed

/-! ### The area character -/

/-- **The actual area character of the pair**: integration of the actual product form on the labelled polygon
classes of `(L₀, L₁)`, with the actual native atlas on each label. -/
def pairArea (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁) :
    PolygonClass (TopCat.of (Xₘ D)) (stripLabels L₀ L₁) →ₗ[ℤ] ℝ :=
  letI (j : Fin 2) : ChartedSpace (pairBrane D j₀ j₁ j).chartSpace (nativeTwoLabels L₀ L₁ j) :=
    pairLabelCharts D j₀ j₁ hRange₀ hRange₁ j
  haveI (j : Fin 2) : IsManifold (pairBrane D j₀ j₁ j).model ∞ (nativeTwoLabels L₀ L₁ j) :=
    pairLabel_isManifold D j₀ j₁ hRange₀ hRange₁ j
  haveI (j : Fin 2) : SigmaCompactSpace (nativeTwoLabels L₀ L₁ j) :=
    pairLabel_sigmaCompact D j₀ j₁ hRange₀ hRange₁ j
  (areaEvaluationFamily (nativeTwoLabels L₀ L₁) (fun j ↦ (pairBrane D j₀ j₁ j).model) (nativeForm D)
    (nativeForm_closed D) (fun j ↦ (pairLabel_isSmoothEmbedding D j₀ j₁ hRange₀ hRange₁ j).contMDiff)
    (pairLabel_pullback_zero D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁)).comp (nativeClassUnrelabel L₀ L₁).hom

/-! ### Energy readback -/

variable {A : StripData (nativeForm D)}

/-- The frozen structure of the datum is compatible with the form. -/
theorem frozen_compatible :
    (nativeForm D).Compatible (A.complexStructure.freezeSmooth 0) := by
  have hJapply (x : Xₘ D) (v : TangentSpace (Iₘ D) x) :
      (A.complexStructure.freezeSmooth 0).toEndomorphism x v =
        A.complexStructure.tangentEndomorphism (0, x) v := by
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
    exact A.complexStructure.freeze_apply 0 x v
  refine ⟨SmoothTwoForm.invariant_iff.mpr fun x v w ↦ ?_, SmoothTwoForm.tames_iff.mpr fun x v hv ↦ ?_⟩
  · simpa only [hJapply] using A.invariant 0 x v w
  · simpa only [hJapply] using A.tame 0 x v hv

theorem hamiltonianIntegral_eq_zero (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (g : HamiltonianChord A L₀ L₁) : g.hamiltonianIntegral = 0 := by
  simp [HamiltonianChord.hamiltonianIntegral, hZero]

include hRange₀ hRange₁ in
/-- **Centred end chart at an actual chord.** At a constant chord of the zero-Hamiltonian datum the two supports
meet transversally; the simultaneous Darboux chart of the pair is centred there and carries both supports to
linear subspaces. -/
theorem exists_pairEndChart (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    (g : HamiltonianChord A L₀ L₁) :
    ∃ (ψ : PartialDiffeomorph (Iₘ D) 𝓘(ℝ, BoundaryCoordinates (Module.finrank ℝ B₀)) (Xₘ D)
        (BoundaryCoordinates (Module.finrank ℝ B₀)) ∞)
      (Q₀ Q₁ : Submodule ℝ (BoundaryCoordinates (Module.finrank ℝ B₀))),
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀ ∧ ψ.toOpenPartialHomeomorph.IsImage L₁ Q₁ ∧
      ∀ y ∈ ψ.source, ∀ v w : TangentSpace (Iₘ D) y,
        (nativeForm D).eval₂ y v w = stripEndSymplecticForm (Module.finrank ℝ B₀)
          (mfderiv (Iₘ D) 𝓘(ℝ, BoundaryCoordinates (Module.finrank ℝ B₀)) ψ y v)
          (mfderiv (Iₘ D) 𝓘(ℝ, BoundaryCoordinates (Module.finrank ℝ B₀)) ψ y w) := by
  obtain ⟨p₀, hp₀⟩ : g.val chordStart ∈ range j₀ := hRange₀ ▸ g.property.1
  obtain ⟨p₁, hp₁⟩ : g.val chordStart ∈ range j₁ := by
    rw [hRange₁, ← Native.Gluing.chord_constant_of_zeroHamiltonian A hZero g chordFinish]
    exact g.property.2.1
  obtain ⟨ψ, Q, hx, hzero, -, -, -, hI₀, hI₁, hform, -⟩ :=
    exists_stripEndDarbouxChart (hω D) (frozen_compatible D (A := A)) hL₀ hL₁ (hp₀.trans hp₁.symm)
      (hTrans g p₀ p₁ hp₀ hp₁)
  rw [hRange₀] at hI₀
  rw [hRange₁] at hI₁
  exact ⟨ψ, boundaryPlane _, Q, hp₀ ▸ hx, hp₀ ▸ hzero, hI₀, hI₁, hform⟩

include hRange₀ hRange₁ in
/-- **Energy readback.** For the zero-Hamiltonian datum, every actual strip has energy equal to the actual area
of its labelled class. -/
theorem strip_energy_eq_pairArea (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output) :
    u.energy = pairArea D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁ u.polygonClass := by
  let (j : Fin 2) : ChartedSpace (pairBrane D j₀ j₁ j).chartSpace (nativeTwoLabels L₀ L₁ j) :=
    pairLabelCharts D j₀ j₁ hRange₀ hRange₁ j
  have (j : Fin 2) : IsManifold (pairBrane D j₀ j₁ j).model ∞ (nativeTwoLabels L₀ L₁ j) :=
    pairLabel_isManifold D j₀ j₁ hRange₀ hRange₁ j
  have (j : Fin 2) : SigmaCompactSpace (nativeTwoLabels L₀ L₁ j) :=
    pairLabel_sigmaCompact D j₀ j₁ hRange₀ hRange₁ j
  obtain ⟨ψm, Qm₀, Qm₁, hxm, hzm, hm₀, hm₁, hfm⟩ :=
    exists_pairEndChart D j₀ j₁ hRange₀ hRange₁ hZero hL₀ hL₁ hTrans output
  obtain ⟨ψp, Qp₀, Qp₁, hxp, hzp, hp₀, hp₁, hfp⟩ :=
    exists_pairEndChart D j₀ j₁ hRange₀ hRange₁ hZero hL₀ hL₁ hTrans input
  have h := strip_areaEvaluationFamily_eq_energy_sub_hamiltonian
    (I' := fun j ↦ (pairBrane D j₀ j₁ j).model) u (hω D).isNondegenerate (nativeForm_closed D)
    (pairLabel_isSmoothEmbedding D j₀ j₁ hRange₀ hRange₁)
    (pairLabel_pullback_zero D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁) ψm ψp hxm hxp hzm hzp
    (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output)
    (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input) hm₀ hm₁ hp₀ hp₁ hfm hfp
  rw [hamiltonianIntegral_eq_zero D hZero, hamiltonianIntegral_eq_zero D hZero, sub_zero,
    sub_zero] at h
  exact h.symm

include hRange₀ hRange₁ in
/-- **Energy difference of a matched chain.** The energy of an actual strip minus the total energy of a matched
chain with the same exterior chords is the actual area of the closed source-minus-chain class. -/
theorem chainEnergy_sub_eq_pairArea (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (c : MatchedChain A L₀ L₁ input output) :
    u.energy - c.energy = pairArea D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁ (closedChainClass u c).val := by
  change _ = pairArea D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁
    (u.polygonClass - ∑ i, (c.level i).polygonClass)
  rw [map_sub, map_sum, ← strip_energy_eq_pairArea D j₀ j₁ hRange₀ hRange₁ hZero hL₀ hL₁ hTrans u]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    strip_energy_eq_pairArea D j₀ j₁ hRange₀ hRange₁ hZero hL₀ hL₁ hTrans (c.level i)

end JainFirst.Unconditional.CrossBlock
