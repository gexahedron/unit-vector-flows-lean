module

public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView

/-! Addition commutes with the exact existing presentation transport from
the native coefficient supports to the installed common labels. This changes
neither a physical square nor its side orientation, and is used only after
the actual geometric class comparison has been established. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2 Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalReindex
open Pairwise.CylindricalGraphBraneAttachment
open ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The canonical equality transport of the original label presentations
is additive. No change of geometric class or representative is involved. -/
theorem polygonClass_labelCast_add {M O : Type} [TopologicalSpace M]
    {L L' : O → Set M} (h : L = L') (x y : PolygonClass (TopCat.of M) L) :
    cast (congrArg (fun U : O → Set M ↦ ↥(PolygonClass (TopCat.of M) U)) h) (x + y) =
      cast (congrArg (fun U : O → Set M ↦ ↥(PolygonClass (TopCat.of M) U)) h) x +
      cast (congrArg (fun U : O → Set M ↦ ↥(PolygonClass (TopCat.of M) U)) h) y := by
  cases h
  rfl

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {r : ℝ} (hr : 0 < r) [Fact (r < 1 / 8)] (s : Finset E) (a : Dart E → Vec3)

local notation "Target" => CylindricalTarget edge
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => (CylindricalGraphBraneAttachment.upperBrane edge hr s).support

/-- A proved class sum in the actual native coefficient supports is the
same sum in the original installed common-label module. The three datums
and all six complete endpoint paths can be different. -/
theorem installedMovingCoefficientClass_add_of_original_add
    {A B C : ContinuationData Form}
    {i₁ o₁ i₂ o₂ i₃ o₃ : C(ChordInterval,Target)}
    (v : ContinuationStrip A (fun _ ↦ Low) (fun _ ↦ High) i₁ o₁)
    (u : ContinuationStrip B (fun _ ↦ Low) (fun _ ↦ High) i₂ o₂)
    (w : ContinuationStrip C (fun _ ↦ Low) (fun _ ↦ High) i₃ o₃)
    (h : v.polygonClass = u.polygonClass + w.polygonClass) :
    installedMovingCoefficientClass G edge hRef upper hUpper hr s a v =
      installedMovingCoefficientClass G edge hRef upper hUpper hr s a u +
        installedMovingCoefficientClass G edge hRef upper hUpper hr s a w := by
  unfold installedMovingCoefficientClass
  rw [h]
  exact polygonClass_labelCast_add _ _ _

end JainFirst.Unconditional.ContinuationCoherentClass
