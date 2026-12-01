module

public import JainFirst.Pairwise.TrineAmbientOtherCircle

@[expose] public section

/-! Identify the explicit standard pairing with the actual product two-form
used by the previously checked native six-dimensional Floer strip data. -/

noncomputable section
open TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Simplification15.BalancedNative

set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "IF" => PlaneModel.prod (PlaneModel.prod PlaneModel)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The actual v15 native product form has exactly the displayed standard pairing. -/
theorem nativeFullForm_area (x v w : Space) :
    (show ℝ from (planeForm.prod (planeForm.prod planeForm)).eval₂ x v w) = area v w := by
  rw [SmoothTwoForm.eval₂_prod, SmoothTwoForm.eval₂_prod]
  simp only [Manifold.tangentSpaceProdEquiv_apply, planeForm_apply]
  exact (add_assoc _ _ _).symm

/-- The two source model-with-corners presentations are the same actual model. -/
theorem nativeFullModel_eq : IF = IS := by
  change (𝓘(ℝ, Plane).prod (𝓘(ℝ, Plane).prod 𝓘(ℝ, Plane))) = 𝓘(ℝ, Space)
  rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod]

/-- Smoothness with the exact native product model used by the flat strip data. -/
theorem contMDiff_ambientMap_nativeModel : ContMDiff IF I₃ ∞ ambientMap := by
  simpa +instances only [PlaneModel, Space, Plane, Simplification15.BalancedNative.Plane,
    ModelProd, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod] using contMDiff_ambientMap

/-- Actual native round area pulls back to the exact native flat-strip form,
using the canonical Euclidean source model of the constructed ambient chart. -/
theorem ambientMap_nativeFullForm (z : ambientDomain) (v w : Space) :
    (show ℝ from trineProductForm.eval₂ (ambientMap z)
      (mfderiv IS I₃ ambientMap z v) (mfderiv IS I₃ ambientMap z w)) =
    (show ℝ from (planeForm.prod (planeForm.prod planeForm)).eval₂ (z : Space) v w) :=
  (ambientMap_area z v w).trans (nativeFullForm_area (z : Space) v w).symm

/-- The same actual-form identification on the other clean circle. -/
theorem otherAmbientMap_nativeFullForm (z : ambientDomain) (v w : Space) :
    (show ℝ from trineProductForm.eval₂ (otherAmbientMap z)
      (mfderiv IS I₃ otherAmbientMap z v) (mfderiv IS I₃ otherAmbientMap z w)) =
    (show ℝ from (planeForm.prod (planeForm.prod planeForm)).eval₂ (z : Space) v w) :=
  (otherAmbientMap_area z v w).trans (nativeFullForm_area (z : Space) v w).symm

end JainFirst.Pairwise.TrineAmbient
