module

public import JainFirst.Pairwise.SphereEndShearHamiltonian
public import JainFirst.Pairwise.NativeEdgeCircleLiftArea
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

/-! Native vector-field identification for the sphere-end angular shear. -/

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

def edgeAngleMap : S → N := Prod.map nativeAnglePoint nativeAnglePoint

theorem contMDiff_edgeAngleMap : ContMDiff IS I₂ ∞ edgeAngleMap :=
  contMDiff_nativeAnglePoint.prodMap contMDiff_nativeAnglePoint

theorem edgeAngleMap_isLocalDiffeomorph : IsLocalDiffeomorph IS I₂ ∞ edgeAngleMap :=
  nativeAnglePoint_isLocalDiffeomorph.prodMap nativeAnglePoint_isLocalDiffeomorph

def edgeAnglePairing (v w : Raw) : ℝ :=
  (v.1.1 * w.1.2 - v.1.2 * w.1.1) + (v.2.1 * w.2.2 - v.2.2 * w.2.1)

theorem edgeAngleMap_area (z : S) (v w : TangentSpace IS z) :
    (show ℝ from (σedge).eval₂ (edgeAngleMap z)
      (mfderiv IS I₂ edgeAngleMap z v) (mfderiv IS I₂ edgeAngleMap z w)) =
      edgeAnglePairing v w := by
  rw [edgeAngleMap, mfderiv_prodMap
    (contMDiff_nativeAnglePoint.mdifferentiableAt (by simp))
    (contMDiff_nativeAnglePoint.mdifferentiableAt (by simp))]
  change (show ℝ from (σedge).eval₂ (nativeAnglePoint z.1, nativeAnglePoint z.2)
    ((mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint z.1 v.1),
      (mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint z.2 v.2))
    ((mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint z.1 w.1),
      (mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint z.2 w.2))) = _
  have h := EdgeCircleLift.nativeAnglePoint_product_area z.1 z.2 v.1 w.1 v.2 w.2
  erw [TauCeti.Manifold.tangentSpaceProdEquiv_symm_apply,
    TauCeti.Manifold.tangentSpaceProdEquiv_symm_apply] at h
  exact h

/-- The nonpolar angular/height coordinates, now forgetting only the open-set subtypes. -/
def edgeAngleRead : S → Raw := Prod.map Subtype.val Subtype.val

private theorem contMDiff_edgeAngleRead : ContMDiff IS IS ∞ edgeAngleRead :=
  (contMDiff_subtype_val (I := 𝓘(ℝ, Plane)) (U := angleDomain)).prodMap
    (contMDiff_subtype_val (I := 𝓘(ℝ, Plane)) (U := angleDomain))

private theorem edgeAngleRead_derivative (z : S) (v : TangentSpace IS z) :
    mfderiv IS IS edgeAngleRead z v = (show Raw from v) := by
  rw [edgeAngleRead, mfderiv_prodMap
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Plane)) (U := angleDomain) (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Plane)) (U := angleDomain) (n := ∞)).mdifferentiableAt (by simp)),
    Manifold.mfderiv_subtype_val, Manifold.mfderiv_subtype_val]
  change (Manifold.tangentSpaceOpenEquiv z.1 v.1,
    Manifold.tangentSpaceOpenEquiv z.2 v.2) = (v.1, v.2)
  rw [Manifold.tangentSpaceOpenEquiv_apply, Manifold.tangentSpaceOpenEquiv_apply]

/-- The actual reduced angle and its displayed native shear velocity. -/
def edgeReducedAngle (z : Raw) : ℝ := (z.1.1 - z.2.1) / 2 - Real.pi / 2

def edgeShearVelocity (a ε : ℝ) (z : Raw) : Raw :=
  ((0, ε * EdgeShear.shift a (edgeReducedAngle z) / 2),
    (0, -(ε * EdgeShear.shift a (edgeReducedAngle z) / 2)))

private theorem rawAngularHamiltonian_derivative {a : ℝ} (ha : 1 < a) (ε : ℝ)
    (z v : Raw) :
    fderiv ℝ (fun z : Raw ↦ -ε * EdgeShear.potential a (edgeReducedAngle z)) z v =
      edgeAnglePairing (edgeShearVelocity a ε z) v := by
  have hx := (((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fst.sub
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).fst)).mul_const (1 / 2 : ℝ)).sub_const (Real.pi / 2)
  have he : (fun x : Raw ↦ (x.1.1 - x.2.1) * (1 / 2 : ℝ) - Real.pi / 2) = edgeReducedAngle := by
    funext x
    dsimp [edgeReducedAngle]
    ring
  change HasFDerivAt (fun x : Raw ↦ (x.1.1 - x.2.1) * (1 / 2 : ℝ) - Real.pi / 2) _ z at hx
  rw [he] at hx
  have hd := ((EdgeShear.potential_hasDerivAt ha (edgeReducedAngle z)).comp_hasFDerivAt z hx).const_mul (-ε)
  change HasFDerivAt (fun z : Raw ↦ -ε * EdgeShear.potential a (edgeReducedAngle z)) _ z at hd
  rw [hd.fderiv]
  simp [edgeAnglePairing, edgeShearVelocity, edgeReducedAngle, ContinuousLinearMap.comp_apply]
  ring

/-- The derivative of the native Hamiltonian on every actual chart tangent
is contraction by the explicit height-changing vector. -/
theorem nativeSphereEndAngularHamiltonian_derivative {a : ℝ} (ha : 1 < a) (ε : ℝ)
    (z : S) (v : TangentSpace IS z) :
    mvfderiv I₂ (nativeSphereEndAngularHamiltonian a ε) (edgeAngleMap z)
      (mfderiv IS I₂ edgeAngleMap z v) =
      edgeAnglePairing (edgeShearVelocity a ε (edgeAngleRead z)) v := by
  have hK := contMDiffAt_nativeSphereEndAngularHamiltonian ha ε
    (p := edgeAngleMap z) z.1.property z.2.property
  have hc := mvfderiv_comp_apply z (hK.mdifferentiableAt (by simp))
    (contMDiff_edgeAngleMap.mdifferentiableAt (by simp)) v
  refine hc.symm.trans ?_
  have he : nativeSphereEndAngularHamiltonian a ε ∘ edgeAngleMap =
      (fun z : Raw ↦ -ε * EdgeShear.potential a (edgeReducedAngle z)) ∘ edgeAngleRead :=
    funext fun z ↦ nativeSphereEndAngularHamiltonian_nativeAnglePoint a ε z.1 z.2
  rw [he]
  have hraw : MDifferentiableAt IS 𝓘(ℝ)
      (fun z : Raw ↦ -ε * EdgeShear.potential a (edgeReducedAngle z)) (edgeAngleRead z) := by
    have hx : DifferentiableAt ℝ edgeReducedAngle (edgeAngleRead z) := by
      unfold edgeReducedAngle
      fun_prop
    have h := (((EdgeShear.potential_hasDerivAt ha (edgeReducedAngle (edgeAngleRead z))).differentiableAt.comp
      (edgeAngleRead z) hx).const_mul (-ε)).mdifferentiableAt
    simpa +instances only [ModelProd, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, Function.comp_def] using h
  refine (mvfderiv_comp_apply z hraw (contMDiff_edgeAngleRead.mdifferentiableAt (by simp)) v).trans ?_
  rw [edgeAngleRead_derivative]
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, TauCeti.mvfderiv_eq_fderiv_apply]
  exact rawAngularHamiltonian_derivative ha ε (edgeAngleRead z) v

/-- Equality for Tau Ceti's actual Hamiltonian vector field, not just its
reduction or its coordinate contraction. -/
theorem nativeSphereEndAngularHamiltonian_vectorField {a : ℝ} (ha : 1 < a) (ε : ℝ)
    (z : S) :
    (σedge).hamiltonianVectorField (nativeSphereEndAngularHamiltonian a ε) (edgeAngleMap z) =
      mfderiv IS I₂ edgeAngleMap z (edgeShearVelocity a ε (edgeAngleRead z)) := by
  have hω : (σedge).IsNondegenerate :=
    (isSymplectic_sphereAreaForm.prod isSymplectic_sphereAreaForm).isNondegenerate
  apply (hω.isInvertible_flat (edgeAngleMap z)).injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (edgeAngleMap_isLocalDiffeomorph z).isInvertible_mfderiv (by simp) |>.surjective w
  rw [hω.flat_hamiltonianVectorField, SmoothTwoForm.flat_apply]
  exact (nativeSphereEndAngularHamiltonian_derivative ha ε z v).trans
    (edgeAngleMap_area z (edgeShearVelocity a ε (edgeAngleRead z)) v).symm

/-- The globally smooth cutoff Hamiltonian has the same actual vector field
on the central band containing the moving part of the outgoing arc. -/
theorem nativeSphereEndShearHamiltonian_vectorField {a : ℝ} (ha : 1 < a) (ε : ℝ)
    (z : S) (h₁ : |z.1.val.2| < 1 / 2) (h₂ : |z.2.val.2| < 1 / 2) :
    (σedge).hamiltonianVectorField (nativeSphereEndShearHamiltonian a ε) (edgeAngleMap z) =
      mfderiv IS I₂ edgeAngleMap z (edgeShearVelocity a ε (edgeAngleRead z)) := by
  rw [(nativeSphereEndShearHamiltonian_eventuallyEq a ε (p := edgeAngleMap z) h₁ h₂).hamiltonianVectorField_eq σedge]
  exact nativeSphereEndAngularHamiltonian_vectorField ha ε z

end JainFirst.Pairwise.GraphTrace
