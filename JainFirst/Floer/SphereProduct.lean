module

public import JainFirst.Antidiagonal
public import TauCeti.Geometry.Manifold.MFDeriv.Pi
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Finite products of round spheres

The form on an indexed product is the sum of the pullbacks of the round form.
Using the index type of the half-edges keeps the ambient space of the graph
constraints definitionally equal to the one used in the analytic constructions.
-/

@[expose] public noncomputable section

open scoped BigOperators ContDiff Manifold
open Set TauCeti

namespace JainFirst.Floer

/-- The model for a finite product of unit round spheres. -/
abbrev sphereProductModel (D : Type) [Fintype D] :=
  ModelWithCorners.pi (fun _ : D ↦ 𝓡 2)

/-- The equal-area product form, with area `4π` on each unit sphere. -/
def sphereProductForm (D : Type) [Fintype D] :
    SmoothTwoForm (sphereProductModel D) (D → UnitSphere) :=
  ∑ i : D, SmoothForm.mpullback (fun x : D → UnitSphere ↦ x i)
    (contMDiff_apply (Ii := fun _ : D ↦ 𝓡 2)) sphereAreaForm

/-- In the product tangent spaces the form is evaluated coordinate by coordinate. -/
theorem sphereProductForm_eval {D : Type} [Fintype D] (p : D → UnitSphere)
    (v w : TangentSpace (sphereProductModel D) p) :
    (sphereProductForm D).eval₂ p v w = ∑ i, sphereAreaForm.eval₂ (p i) (v i) (w i) := by
  classical
  unfold sphereProductForm
  refine Finset.induction_on Finset.univ ?_ ?_
  · simp
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rw [SmoothBundleForm.eval₂_add, ih, SmoothForm.eval₂_mpullback, TauCeti.mfderiv_apply]
    rfl

/-- The product of the equal-area sphere forms is symplectic. -/
theorem sphereProductForm_isSymplectic (D : Type) [Fintype D] :
    (sphereProductForm D).IsSymplectic := by
  classical
  constructor
  · unfold sphereProductForm
    refine Finset.induction_on Finset.univ SmoothForm.isClosed_zero ?_
    intro i s hi ih
    rw [Finset.sum_insert hi]
    exact (isSymplectic_sphereAreaForm.isClosed.mpullback _
      (contMDiff_apply (Ii := fun _ : D ↦ 𝓡 2))).add ih
  · rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro p v hv
    funext i
    apply (SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp
      isSymplectic_sphereAreaForm.isNondegenerate) (p i) (v i)
    intro w
    let W : TangentSpace (sphereProductModel D) p := fun j ↦ if j = i then w else 0
    have hw := hv W
    rw [sphereProductForm_eval p v W, Finset.sum_eq_single i] at hw
    · simpa [W] using hw
    · intro j _ hj
      rw [show W j = 0 by simp [W, hj]]
      exact SmoothBundleForm.eval₂_zero_right _ _ _
    · simp

end JainFirst.Floer
