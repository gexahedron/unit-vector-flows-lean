module

public import JainFirst.Pairwise.SphereEndLongitudeGraph
public import JainFirst.Pairwise.SphereEndShearVectorField
import all JainFirst.Pairwise.SphereEndShearVectorField

/-!
# The native opposite-rotation Hamiltonian

The smooth primitive of the actual longitude graph is evaluated on the native
height difference. In Tau Ceti's convention its sign is positive. Its vector
field rotates the two angular coordinates with opposite velocities and fixes
both heights.
-/

@[expose] public noncomputable section

open Set Topology TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

set_option backward.isDefEq.respectTransparency false

local notation "Raw" => (Plane × Plane)
local notation "S" => (angleDomain × angleDomain)
local notation "IS" => (ModelWithCorners.prod 𝓘(ℝ, Plane) 𝓘(ℝ, Plane))
local notation "N" => (UnitSphere × UnitSphere)
local notation "I₂" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "σedge" => (SmoothTwoForm.prod sphereAreaForm sphereAreaForm)

/-- The actual difference of the two sphere heights. -/
def edgeHeightDifference (p : N) : ℝ :=
  edgeSphereCoordinate 2 p.1 - edgeSphereCoordinate 2 p.2

theorem contMDiff_edgeHeightDifference : ContMDiff I₂ 𝓘(ℝ) ∞ edgeHeightDifference :=
  ((contMDiff_edgeSphereCoordinate 2).comp contMDiff_fst).sub
    ((contMDiff_edgeSphereCoordinate 2).comp contMDiff_snd)

/-- The actual native Hamiltonian for the opposite rotations. -/
def nativeSphereEndRotationHamiltonian {R : ℝ} (D : SphereEndShearData R) (p : N) : ℝ :=
  D.rotationPrimitive (edgeHeightDifference p)

theorem contMDiff_nativeSphereEndRotationHamiltonian {R : ℝ} (D : SphereEndShearData R) :
    ContMDiff I₂ 𝓘(ℝ) ∞ (nativeSphereEndRotationHamiltonian D) :=
  D.contDiff_rotationPrimitive.contMDiff.comp contMDiff_edgeHeightDifference

/-- The global native rotation field is the height-difference field rescaled
by the actual longitude graph, including at the poles. -/
theorem nativeSphereEndRotationHamiltonian_vectorField {R : ℝ} (D : SphereEndShearData R)
    (p : N) :
    (σedge).hamiltonianVectorField (nativeSphereEndRotationHamiltonian D) p =
      D.longitudeGraph (edgeHeightDifference p) •
        (σedge).hamiltonianVectorField edgeHeightDifference p := by
  change (σedge).hamiltonianVectorField (D.rotationPrimitive ∘ edgeHeightDifference) p = _
  rw [SmoothTwoForm.hamiltonianVectorField_comp
    (D.hasDerivAt_rotationPrimitive (edgeHeightDifference p)).differentiableAt
    (contMDiff_edgeHeightDifference.mdifferentiableAt (by simp)),
    (D.hasDerivAt_rotationPrimitive (edgeHeightDifference p)).deriv]

private theorem rawHeightDifference_derivative (z v : Raw) :
    fderiv ℝ (fun z : Raw ↦ z.1.2 - z.2.2) z v = v.1.2 - v.2.2 := by
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).snd.sub
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).snd)
  change HasFDerivAt (fun z : Raw ↦ z.1.2 - z.2.2) _ z at hd
  rw [hd.fderiv]
  rfl

private theorem edgeHeightDifference_derivative (z : S) (v : TangentSpace IS z) :
    mvfderiv I₂ edgeHeightDifference (edgeAngleMap z) (mfderiv IS I₂ edgeAngleMap z v) =
      v.1.2 - v.2.2 := by
  have hc := mvfderiv_comp_apply z
    (contMDiff_edgeHeightDifference.mdifferentiableAt (by simp))
    (contMDiff_edgeAngleMap.mdifferentiableAt (by simp)) v
  refine hc.symm.trans ?_
  have he : edgeHeightDifference ∘ edgeAngleMap =
      (fun z : Raw ↦ z.1.2 - z.2.2) ∘ edgeAngleRead := rfl
  rw [he]
  have hraw : MDifferentiableAt IS 𝓘(ℝ) (fun z : Raw ↦ z.1.2 - z.2.2)
      (edgeAngleRead z) := by
    have h : Differentiable ℝ (fun z : Raw ↦ z.1.2 - z.2.2) := by fun_prop
    simpa +instances only [ModelProd, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod] using
      h.mdifferentiable.mdifferentiableAt (x := edgeAngleRead z)
  refine (mvfderiv_comp_apply z hraw (contMDiff_edgeAngleRead.mdifferentiableAt (by simp)) v).trans ?_
  rw [edgeAngleRead_derivative, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
    TauCeti.mvfderiv_eq_fderiv_apply]
  exact rawHeightDifference_derivative (edgeAngleRead z) v

/-- In each actual angular chart the height-difference Hamiltonian has unit
and opposite angular velocities and zero height velocities. -/
theorem edgeHeightDifference_vectorField (z : S) :
    (σedge).hamiltonianVectorField edgeHeightDifference (edgeAngleMap z) =
      mfderiv IS I₂ edgeAngleMap z ((1, 0), (-1, 0)) := by
  have hσ : (σedge).IsNondegenerate :=
    (isSymplectic_sphereAreaForm.prod isSymplectic_sphereAreaForm).isNondegenerate
  apply (hσ.isInvertible_flat (edgeAngleMap z)).injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (edgeAngleMap_isLocalDiffeomorph z).isInvertible_mfderiv (by simp) |>.surjective w
  rw [hσ.flat_hamiltonianVectorField, SmoothTwoForm.flat_apply,
    edgeHeightDifference_derivative]
  calc
    v.1.2 - v.2.2 = edgeAnglePairing ((1, 0), (-1, 0)) v := by simp [edgeAnglePairing, sub_eq_add_neg]
    _ = _ := (edgeAngleMap_area z ((1, 0), (-1, 0)) v).symm

/-- The second explicit Hamiltonian has the advertised opposite rotations
on the native sphere product, not just on the reduced annulus. -/
theorem nativeSphereEndRotationHamiltonian_angular_vectorField {R : ℝ}
    (D : SphereEndShearData R) (z : S) :
    (σedge).hamiltonianVectorField (nativeSphereEndRotationHamiltonian D) (edgeAngleMap z) =
      mfderiv IS I₂ edgeAngleMap z
        ((D.longitudeGraph (z.1.val.2 - z.2.val.2), 0),
          (-D.longitudeGraph (z.1.val.2 - z.2.val.2), 0)) := by
  rw [nativeSphereEndRotationHamiltonian_vectorField, edgeHeightDifference_vectorField,
    ← map_smul]
  have hh : edgeHeightDifference (edgeAngleMap z) = z.1.val.2 - z.2.val.2 := rfl
  rw [hh]
  apply congrArg (mfderiv IS I₂ edgeAngleMap z)
  change ((D.longitudeGraph (z.1.val.2 - z.2.val.2) * 1,
      D.longitudeGraph (z.1.val.2 - z.2.val.2) * 0),
    (D.longitudeGraph (z.1.val.2 - z.2.val.2) * (-1),
      D.longitudeGraph (z.1.val.2 - z.2.val.2) * 0)) = _
  simp only [mul_one, mul_zero, mul_neg_one]

end JainFirst.Pairwise.GraphTrace
