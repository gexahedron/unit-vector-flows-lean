module

public import JainFirst.TriangleDiscRegularityShear
public import JainFirst.TriangleDiscRegularityConjugation
-- Unfold the split boundary operator to the general boundary operator it abbreviates.
import all JainFirst.DiscSplit

/-!
# Regularity of the minimal triangle disc

The linearized Cauchy–Riemann operator of the minimal Maslov-two disc `β₁ = trineDisc` of the
equilateral-triangle Lagrangian (the trine in the code), in the product chart of `(ℂP¹)³` at
`(∞, 0, 0)`, is the weak operator `∂̄` on `W^{1,q}` fields, `q > 2`, whose traces lie in the
tangent planes of the Lagrangian along the boundary of the disc. The holomorphic shear
`triangleShear w = A + w² B` conjugates this operator to the split operator with twists
`(0, 0, 2)`. Hence the operator is Fredholm of index `3 + 2 = 5` and onto.

The same holds after any constant complex-linear change of coordinates; this covers the discs
`β₂` and `β₃`, whose boundary planes are the cyclic coordinate rotations of those of `β₁`.

## What remains

The operator here is `∂̄` written in the holomorphic product chart, with the standard complex
structure. Since that structure is integrable and the chart is holomorphic, the linearization
of the nonlinear operator at the holomorphic disc `β₁` is exactly this operator. A Lean statement
closing the gap would say: for a holomorphic chart `χ` around the image of `β₁` and the
nonlinear map `u ↦ ∂̄ (χ ∘ u)` on `W^{1,q}` maps with boundary on the Lagrangian, the Fréchet
derivative at `β₁` is `boundaryDbarL hq id triangleTangentPlanes` after identifying the tangent
space of the Sobolev manifold with the boundary-condition subspace via `dχ`.
-/

public noncomputable section

open TauCeti JainFirst.DiscSobolev
open scoped ENNReal NNReal

namespace JainFirst

private theorem differentiable_sq : Differentiable ℂ fun w : ℂ ↦ w ^ 2 :=
  differentiable_id.pow 2

private theorem triangleShear_inv_left (x : ℂ) :
    (triangleShearInvConst + (fun w : ℂ ↦ w ^ 2) x • triangleShearInvQuad).comp
        (triangleShearConst + (fun w : ℂ ↦ w ^ 2) x • triangleShearQuad) =
      ContinuousLinearMap.id ℂ _ :=
  triangleShearInv_comp_triangleShear x

private theorem triangleShear_inv_right (x : ℂ) :
    (triangleShearConst + (fun w : ℂ ↦ w ^ 2) x • triangleShearQuad).comp
        (triangleShearInvConst + (fun w : ℂ ↦ w ^ 2) x • triangleShearInvQuad) =
      ContinuousLinearMap.id ℂ _ :=
  triangleShear_comp_triangleShearInv x

private theorem mem_triangleTangentPlanes_iff' (z : Circle) (v : TrineComplexCoordinates) :
    v ∈ triangleTangentPlanes z ↔
      (triangleShearConst + (fun w : ℂ ↦ w ^ 2) z • triangleShearQuad) v ∈
        splitRotatingPlanes triangleTwists z :=
  mem_triangleTangentPlanes_iff z v

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

/-- The linearized operator at the minimal disc `β₁` in the product chart: the weak `∂̄` on
`W^{1,q}` fields whose traces lie in the tangent planes of the Lagrangian along the disc. -/
abbrev triangleDiscDbarL :
    boundarySubmodule hq id triangleTangentPlanes →L[ℝ] DiscLp TrineComplexCoordinates q :=
  boundaryDbarL hq id triangleTangentPlanes

/-- The holomorphic shear on the Sobolev spaces with boundary conditions. -/
def triangleDiscDomainEquiv :
    boundarySubmodule hq id triangleTangentPlanes ≃L[ℝ]
      boundarySubmodule hq id (splitRotatingPlanes triangleTwists) :=
  triangleHoloBoundaryEquiv (fun w : ℂ ↦ w ^ 2) differentiable_sq hq triangleShearConst
    triangleShearQuad triangleShearInvConst triangleShearInvQuad triangleShear_inv_left
    triangleShear_inv_right _ _ mem_triangleTangentPlanes_iff'

/-- The holomorphic shear on the `Lᵠ` fields. -/
def triangleDiscCodomainEquiv : DiscLp TrineComplexCoordinates q ≃L[ℝ] DiscLp (Fin 3 → ℂ) q :=
  triangleHoloLpEquiv (fun w : ℂ ↦ w ^ 2) differentiable_sq triangleShearConst triangleShearQuad
    triangleShearInvConst triangleShearInvQuad triangleShear_inv_left triangleShear_inv_right

/-- The shear acts on Sobolev fields by pointwise multiplication on the closed disc. -/
theorem representative_triangleDiscDomainEquiv
    (u : boundarySubmodule hq id triangleTangentPlanes) (z : Metric.closedBall (0 : ℂ) 1) :
    representativeL hq (triangleDiscDomainEquiv hq u : DiscW1p (Fin 3 → ℂ) q) z =
      triangleShear z (representativeL hq u.1 z) := by
  have h := triangleHoloBoundaryEquiv_coe (fun w : ℂ ↦ w ^ 2) differentiable_sq hq
    triangleShearConst triangleShearQuad triangleShearInvConst triangleShearInvQuad
    triangleShear_inv_left triangleShear_inv_right _ _ mem_triangleTangentPlanes_iff' u
  have h' := TriangleSmoothFrame.representative_mulW1pL
    (triangleHoloFrame (fun w : ℂ ↦ w ^ 2) differentiable_sq triangleShearConst
      triangleShearQuad) hq u.1 z
  rw [triangleHoloFrame_toFun_apply, ← h] at h'
  exact h'

/-- The shear acts on `Lᵠ` fields by pointwise multiplication. -/
theorem triangleDiscCodomainEquiv_ae (f : DiscLp TrineComplexCoordinates q) :
    triangleDiscCodomainEquiv f =ᵐ[discMeasure] fun x ↦ triangleShear x (f x) := by
  rw [triangleDiscCodomainEquiv, triangleHoloLpEquiv_apply]
  exact triangleHoloLpL_ae _ _ _ _ f

/-- **Conjugation to the split model.** The holomorphic shear intertwines the linearized
operator of the minimal disc with the split operator of twists `(0, 0, 2)`. -/
theorem triangleDiscDbarL_conj :
    (triangleDiscCodomainEquiv (q := q)).toContinuousLinearMap.comp (triangleDiscDbarL hq) =
      (splitBoundaryDbarL hq triangleTwists).comp
        (triangleDiscDomainEquiv hq).toContinuousLinearMap :=
  triangleHolo_conj_boundaryDbarL _ differentiable_sq hq _ _ _ _ triangleShear_inv_left
    triangleShear_inv_right _ _ mem_triangleTangentPlanes_iff'

/-- **Regularity of the minimal disc.** The linearized operator is Fredholm of index five. -/
theorem triangleDiscDbarL_isFredholm_index :
    (triangleDiscDbarL hq).IsFredholm ∧ (triangleDiscDbarL hq).index = 5 := by
  obtain ⟨hF, hI⟩ := splitBoundaryDbarL_isFredholm_index hq triangleTwists
  obtain ⟨h, hi⟩ := boundaryDbarL_isFredholm_index_of_triangleHolo _ differentiable_sq hq _ _ _ _
    triangleShear_inv_left triangleShear_inv_right _ _ mem_triangleTangentPlanes_iff' hF
  refine ⟨h, ?_⟩
  change (boundaryDbarL hq id triangleTangentPlanes).index = 5
  rw [hi]
  change (splitBoundaryDbarL hq triangleTwists).index = 5
  rw [hI, sum_triangleTwists]
  simp

/-- The index is the rank plus the Maslov index of the boundary loop of the minimal disc. -/
theorem triangleDiscDbarL_index_eq_maslov :
    (triangleDiscDbarL hq).index = 3 + trineDiscMaslovLoop.maslovIndex := by
  rw [(triangleDiscDbarL_isFredholm_index hq).2, maslovIndex_trineDiscMaslovLoop]
  norm_num

/-- **Regularity of the minimal disc.** The linearized operator is onto. -/
theorem triangleDiscDbarL_surjective : Function.Surjective (triangleDiscDbarL hq) :=
  boundaryDbarL_surjective_of_triangleHolo _ differentiable_sq hq _ _ _ _
    triangleShear_inv_left triangleShear_inv_right _ _ mem_triangleTangentPlanes_iff'
    (splitBoundaryDbarL_surjective hq triangleTwists neg_one_le_triangleTwists)

section CoordinateChange

variable (P : TrineComplexCoordinates ≃L[ℂ] TrineComplexCoordinates)

/-- The tangent planes of the minimal disc after a constant complex-linear change of
coordinates `P`, such as a cyclic rotation of the three factors. -/
def triangleTangentPlanesOf (z : Circle) : Submodule ℝ TrineComplexCoordinates :=
  (triangleTangentPlanes z).map (P.toLinearEquiv.toLinearMap.restrictScalars ℝ)

private def shearOfConst : TrineComplexCoordinates →L[ℂ] (Fin 3 → ℂ) :=
  triangleShearConst.comp (P.symm : TrineComplexCoordinates →L[ℂ] TrineComplexCoordinates)

private def shearOfQuad : TrineComplexCoordinates →L[ℂ] (Fin 3 → ℂ) :=
  triangleShearQuad.comp (P.symm : TrineComplexCoordinates →L[ℂ] TrineComplexCoordinates)

private def shearOfInvConst : (Fin 3 → ℂ) →L[ℂ] TrineComplexCoordinates :=
  (P : TrineComplexCoordinates →L[ℂ] TrineComplexCoordinates).comp triangleShearInvConst

private def shearOfInvQuad : (Fin 3 → ℂ) →L[ℂ] TrineComplexCoordinates :=
  (P : TrineComplexCoordinates →L[ℂ] TrineComplexCoordinates).comp triangleShearInvQuad

private theorem shearOf_apply (c : ℂ) (v : TrineComplexCoordinates) :
    (shearOfConst P + c • shearOfQuad P) v =
      (triangleShearConst + c • triangleShearQuad) (P.symm v) :=
  rfl

private theorem shearOfInv_apply (c : ℂ) (y : Fin 3 → ℂ) :
    (shearOfInvConst P + c • shearOfInvQuad P) y =
      P ((triangleShearInvConst + c • triangleShearInvQuad) y) := by
  simp only [shearOfInvConst, shearOfInvQuad, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_add, map_smul]

private theorem mem_triangleTangentPlanesOf_iff (z : Circle) (v : TrineComplexCoordinates) :
    v ∈ triangleTangentPlanesOf P z ↔
      (shearOfConst P + (fun w : ℂ ↦ w ^ 2) z • shearOfQuad P) v ∈
        splitRotatingPlanes triangleTwists z := by
  rw [shearOf_apply, ← mem_triangleTangentPlanes_iff']
  constructor
  · rintro ⟨w, hw, rfl⟩
    change P.symm (P w) ∈ _
    rwa [P.symm_apply_apply]
  · intro hv
    exact ⟨P.symm v, hv, P.apply_symm_apply v⟩

private theorem shearOf_inv_left (x : ℂ) :
    (shearOfInvConst P + (fun w : ℂ ↦ w ^ 2) x • shearOfInvQuad P).comp
        (shearOfConst P + (fun w : ℂ ↦ w ^ 2) x • shearOfQuad P) =
      ContinuousLinearMap.id ℂ _ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h := DFunLike.congr_fun (triangleShear_inv_left x) (P.symm v)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h ⊢
  rw [shearOfInv_apply, shearOf_apply, h, P.apply_symm_apply]

private theorem shearOf_inv_right (x : ℂ) :
    (shearOfConst P + (fun w : ℂ ↦ w ^ 2) x • shearOfQuad P).comp
        (shearOfInvConst P + (fun w : ℂ ↦ w ^ 2) x • shearOfInvQuad P) =
      ContinuousLinearMap.id ℂ _ := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  have h := DFunLike.congr_fun (triangleShear_inv_right x) y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h ⊢
  rw [shearOf_apply, shearOfInv_apply, P.symm_apply_apply, h]

set_option maxHeartbeats 1000000 in
/-- After a constant complex-linear change of coordinates, the linearized operator of the
minimal disc is still Fredholm of index five and onto. With `P` a cyclic rotation of the
factors, this is the statement for the discs `β₂` and `β₃`. -/
theorem triangleDiscDbarLOf_isFredholm_index_surjective :
    (boundaryDbarL hq id (triangleTangentPlanesOf P)).IsFredholm ∧
      (boundaryDbarL hq id (triangleTangentPlanesOf P)).index = 5 ∧
      Function.Surjective (boundaryDbarL hq id (triangleTangentPlanesOf P)) := by
  obtain ⟨hF, hI⟩ := splitBoundaryDbarL_isFredholm_index hq triangleTwists
  have hF' : (boundaryDbarL hq id (splitRotatingPlanes triangleTwists)).IsFredholm := hF
  have hΛ := mem_triangleTangentPlanesOf_iff P
  have h₁ := shearOf_inv_left P
  have h₂ := shearOf_inv_right P
  obtain ⟨h, hi⟩ := boundaryDbarL_isFredholm_index_of_triangleHolo (fun w : ℂ ↦ w ^ 2)
    differentiable_sq hq (shearOfConst P) (shearOfQuad P) (shearOfInvConst P) (shearOfInvQuad P)
    h₁ h₂ (triangleTangentPlanesOf P) (splitRotatingPlanes triangleTwists) hΛ hF'
  refine ⟨h, ?_, boundaryDbarL_surjective_of_triangleHolo (fun w : ℂ ↦ w ^ 2) differentiable_sq
    hq (shearOfConst P) (shearOfQuad P) (shearOfInvConst P) (shearOfInvQuad P)
    (shearOf_inv_left P) (shearOf_inv_right P) (triangleTangentPlanesOf P)
    (splitRotatingPlanes triangleTwists) (mem_triangleTangentPlanesOf_iff P)
    (splitBoundaryDbarL_surjective hq triangleTwists neg_one_le_triangleTwists)⟩
  rw [hi]
  change (splitBoundaryDbarL hq triangleTwists).index = 5
  rw [hI, sum_triangleTwists]
  simp

end CoordinateChange

end JainFirst
