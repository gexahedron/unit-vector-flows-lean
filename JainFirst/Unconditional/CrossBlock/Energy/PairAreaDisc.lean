module

public import JainFirst.Unconditional.CrossBlock.Energy.PairArea
public import JainFirst.Unconditional.Extraction.EnergyArea.AreaFamilyDiscRestriction
public import JainFirst.Native.BlockC2ClassNaturality
import all JainFirst.Pairwise.StripNativeLabelledClass

/-!
# The pair area on disc classes

On the disc class of a relative class of one label, the area character `pairArea` of the fixed cylinder pair is
the ordinary relative integration area (`relativeArea`, the pairing of `cylindricalTraceRelativeArea`) of the
actual product form on that label, with the label's actual native atlas. This identifies `pairArea` on the
generators of the closed classes of a simply connected ambient with the per-label areas.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CrossBlock

open JainFirst JainFirst.Floer JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Unconditional.Extraction.EnergyArea JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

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
  (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
  (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)

/-- The actual relative integration area of the label `j` of the pair, with its native atlas. -/
def pairLabelRelativeArea (j : Fin 2) :
    (TopPair.ofSubset (X := TopCat.of (Xₘ D)) (nativeTwoLabels L₀ L₁ j)).singularHomology Zₘ 2 ⟶
      ModuleCat.of ℤ ℝ :=
  letI := pairLabelCharts D j₀ j₁ hRange₀ hRange₁ j
  haveI := pairLabel_isManifold D j₀ j₁ hRange₀ hRange₁ j
  haveI := pairLabel_sigmaCompact D j₀ j₁ hRange₀ hRange₁ j
  relativeArea (pairLabel_isSmoothEmbedding D j₀ j₁ hRange₀ hRange₁ j).contMDiff
    (by exact IsEmbedding.subtypeVal) (nativeForm D) (nativeForm_closed D)
    (pairLabel_pullback_zero D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁ j)

/-- **The pair area on a disc class** is the relative integration area of its label. -/
theorem pairArea_disc (b : Bool)
    (B : ↥((TopPair.ofSubset (X := TopCat.of (Xₘ D)) (stripLabels L₀ L₁ b)).singularHomology Zₘ 2)) :
    pairArea D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁
        (PolygonClass.disc (X := TopCat.of (Xₘ D)) (stripLabels L₀ L₁) b B) =
      pairLabelRelativeArea D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁ (finTwoEquiv.symm b)
        (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of (Xₘ D)))
          (show MapsTo (𝟙 (TopCat.of (Xₘ D))) (stripLabels L₀ L₁ b)
            (nativeTwoLabels L₀ L₁ (finTwoEquiv.symm b)) from by
              intro y hy
              change y ∈ stripLabels L₀ L₁ (finTwoEquiv (finTwoEquiv.symm b))
              rwa [Equiv.apply_symm_apply])) Zₘ 2 B) := by
  let (j : Fin 2) : ChartedSpace (pairBrane D j₀ j₁ j).chartSpace (nativeTwoLabels L₀ L₁ j) :=
    pairLabelCharts D j₀ j₁ hRange₀ hRange₁ j
  have (j : Fin 2) : IsManifold (pairBrane D j₀ j₁ j).model ∞ (nativeTwoLabels L₀ L₁ j) :=
    pairLabel_isManifold D j₀ j₁ hRange₀ hRange₁ j
  have (j : Fin 2) : SigmaCompactSpace (nativeTwoLabels L₀ L₁ j) :=
    pairLabel_sigmaCompact D j₀ j₁ hRange₀ hRange₁ j
  change areaEvaluationFamily (nativeTwoLabels L₀ L₁) (fun j ↦ (pairBrane D j₀ j₁ j).model)
    (nativeForm D) (nativeForm_closed D)
    (fun j ↦ (pairLabel_isSmoothEmbedding D j₀ j₁ hRange₀ hRange₁ j).contMDiff)
    (pairLabel_pullback_zero D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁)
    (nativeClassUnrelabel L₀ L₁ (PolygonClass.disc (X := TopCat.of (Xₘ D)) (stripLabels L₀ L₁) b B)) = _
  rw [nativeClassUnrelabel, polygonClass_map_disc, areaEvaluationFamily_disc]
  rfl

end JainFirst.Unconditional.CrossBlock
