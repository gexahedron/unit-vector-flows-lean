module

public import JainFirst.RelativeArea
public import JainFirst.TrineDiscBasis
public import JainFirst.TrineRelativeDisc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Relative area of the round trine

The product form on the three round spheres is closed and its pullback to
the Lagrangian trine vanishes. Integration and relative smoothing therefore
give a real-valued functional on integral relative homology.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped ContDiff Manifold
open scoped BigOperators

namespace JainFirst

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

private theorem contMDiff_trineLevel_val :
    ContMDiff Iₜ I₃ ∞ (Subtype.val : TrineLevel → TrineProduct) :=
  isLagrangianEmbedding_trineLevel.isImmersion.contMDiff

private theorem mpullback_trineProductForm_trineLevel :
    mpullback Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) trineProductForm.val = 0 := by
  have h := (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero
    (hσ := isSymplectic_trineProductForm.isNondegenerate) contMDiff_trineLevel_val).mp
    isLagrangianEmbedding_trineLevel.isLagrangianMap.isIsotropicMap
  simpa only [SmoothForm.coe_mpullback, Submodule.coe_zero] using
    congrArg (fun (form : SmoothForm Iₜ TrineLevel ℝ 2) ↦ form.val) h

/-- Integrated symplectic area on the second integral relative homology of the trine pair. -/
def trineRelativeArea :
    trinePair.singularHomology (ModuleCat.of ℤ ℤ) 2 ⟶ ModuleCat.of ℤ ℝ :=
  relativeArea contMDiff_trineLevel_val Topology.IsEmbedding.subtypeVal trineProductForm
    ((SmoothForm.isClosed_def _).mp isSymplectic_trineProductForm.isClosed)
    mpullback_trineProductForm_trineLevel

/-- The area of a trine class is the sum of the areas on the diagonal basis, weighted
by its three intersection numbers. -/
theorem trineRelativeArea_eq_sum_diagonalBasis (a : IntegralTrineRelativeSecondHomology) :
    trineRelativeArea a = ∑ i, trineIntersection a i • trineRelativeArea (trineDiagonalBasis i) :=
  relative_addHom_eq_sum trineIntersection.toAddMonoidHom trineDiagonalBasis
    trineIntersection_bijective.injective trineIntersection_trineDiagonalBasis
    trineRelativeArea.hom.toAddMonoidHom a

/-- If all three factor spheres have area `2 * s`, each diagonal-oriented disc class
has area `s`. -/
theorem trineRelativeArea_diagonalBasis_of_sphereAreas
    (p : TrineProduct) (s : ℝ)
    (hs : ∀ i : Fin 3, trineRelativeArea
      ((trinePair.singularHomologyπ (ModuleCat.of ℤ ℤ) 2).hom (trineSphereFactorClass p i)) =
        2 * s) (i : Fin 3) :
    trineRelativeArea (trineDiagonalBasis i) = s := by
  have h (k : Fin 3) : trineRelativeArea (trineDiagonalBasis (k + 1)) +
      trineRelativeArea (trineDiagonalBasis (k + 2)) = 2 * s := by
    rw [← trineRelativeArea.hom.map_add]
    exact (congrArg (fun a : IntegralTrineRelativeSecondHomology ↦ trineRelativeArea a)
      (trineSphereFactorClass_eq_add_diagonalBasis p k)).symm.trans (hs k)
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  norm_num at h₀ h₁ h₂
  fin_cases i
  · change trineRelativeArea (trineDiagonalBasis 0) = s
    linarith only [h₀, h₁, h₂]
  · change trineRelativeArea (trineDiagonalBasis 1) = s
    linarith only [h₀, h₁, h₂]
  · change trineRelativeArea (trineDiagonalBasis 2) = s
    linarith only [h₀, h₁, h₂]

end JainFirst
