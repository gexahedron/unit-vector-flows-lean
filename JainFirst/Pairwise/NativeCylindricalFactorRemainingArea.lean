module

public import JainFirst.Pairwise.NativeCylindricalFactorRemainingGeometry
public import JainFirst.Pairwise.GraphStageNativeMaslov
public import JainFirst.Native.BlockC2RelativeNaturality
import all JainFirst.Pairwise.NativeStageActualArea
import all JainFirst.Pairwise.NativeStageAreaSupport
import all JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all TauCeti.Topology.Category.TopPair
import all Mathlib.Topology.Category.TopPair

/-!
# Actual relative integration of the remaining-factor inclusion

The pair map inserts the unchanged remaining coordinates into the original
full graph stage. Relative integration naturality proves the identity on
every integral relative class; neither a numerical area calibration nor a
class-generation statement is an assumption.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalFactor

open Floer Floer.V4 NativeCylindricalReindex CylindricalGraphBraneAttachment
open GraphCoefficients.NativeStageSupport GraphCoefficients.NativeStageArea
open JainFirst.Unconditional.CrossBlock
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

local notation "RD" => RemainingDart edge

/-- Full integral relative area is unchanged by the actual frozen-edge
insertion into `edgeStage (insert edge s)` in the original graph ambient. -/
theorem remainingStageSlice_area (s : Finset E) (p : UnitSphere)
    (b : DiscClass (M := RD → UnitSphere) (range (remainingEmbedding edge s))) :
    nativeStageSupportArea (insert edge s)
      (TopPair.singularHomologyMap (remainingStageSlicePairMap edge s p) Zₘ 2 b) =
      factorArea (sphereProductForm RD) ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic RD).isClosed)
        (remainingEmbedding edge s)
        (remainingEmbedding_pullback_zero edge s) b := by
  let t := insert edge s
  let Q := remainingEmbedding edge s
  let := factorCharts Q
  have := factor_isManifold Q
  have := factor_sigmaCompact Q
  let := nativeStageSupportCharts t
  have := nativeStageSupport_isManifold t
  have := nativeStageSupport_sigmaCompactSpace t
  let f := remainingStageSlice edge p
  let g : range Q → edgeStage t := fun y ↦ ⟨f y.val, remainingStageSlice_mem edge s p y⟩
  have hg : ContMDiff (nativeStageModel (remainingActive edge s))
      (nativeStageModel t) ∞ g :=
    (remainingNativeStage_support_isSmoothEmbedding t).contMDiff_iff_comp.mpr
      ((remainingStageSlice_smooth edge p).comp (factor_contMDiff_val Q))
  have hvan := remainingEmbedding_pullback_zero edge s
  have hnat := relativeArea_naturality
    (factor_contMDiff_val Q) Topology.IsEmbedding.subtypeVal
    (support_inclusion_smooth t) Topology.IsEmbedding.subtypeVal
    (remainingStageSlice_smooth edge p) hg (g := g) rfl
    (sphereProductForm RD) ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic RD).isClosed)
    (factor_pullback_zero Q _ hvan)
    (sphereProductForm (Dart E))
    ((SmoothForm.isClosed_def _).mp (sphereProductForm_isSymplectic (Dart E)).isClosed)
    (support_form_zero t) (remainingStageSlice_mpullback edge p)
  have hm : continuousRelativePairMap
      (factor_contMDiff_val Q) Topology.IsEmbedding.subtypeVal
      (support_inclusion_smooth t) Topology.IsEmbedding.subtypeVal
      (remainingStageSlice_smooth edge p) hg (g := g) rfl =
        remainingStageSlicePairMap edge s p :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  rw [hm] at hnat
  exact ConcreteCategory.congr_hom hnat b

end JainFirst.Pairwise.NativeCylindricalFactor
