module

public import JainFirst.Pairwise.NativeSphereCylinderArea
public import JainFirst.Pairwise.EdgeCircleLiftArea
public import TauCeti.Geometry.Symplectic.Manifold.Prod

@[expose] public section

/-!
# The explicit edge lift and the actual native product form

This attaches the explicit circle lift to the native product sphere manifold and
Tau Ceti's actual product of round area forms. All maps and derivatives below
are the actual displayed maps; their smoothness is proved.
-/

namespace JainFirst.Pairwise.EdgeCircleLift

noncomputable section
open Set TopologicalSpace TauCeti SphereCylinder
open scoped Manifold ContDiff

/-- The nonpolar angular domain of the edge lift. -/
def angularDomain : Opens AngularSpace :=
  ⟨{z | z.1.2 ∈ Ioo (-1 : ℝ) 1},
    isOpen_Ioo.preimage (continuous_snd.comp continuous_fst)⟩

def nativeLeftCoordinates (z : angularDomain) : angleDomain :=
  ⟨leftCoordinates z, z.property⟩

def nativeRightCoordinates (z : angularDomain) : angleDomain :=
  ⟨rightCoordinates z, right_height_mem z.property⟩

theorem contMDiff_nativeLeftCoordinates :
    ContMDiff 𝓘(ℝ, AngularSpace) 𝓘(ℝ, Plane) ∞ nativeLeftCoordinates := by
  apply (_root_.ContMDiff.subtypeVal_comp_iff angleDomain nativeLeftCoordinates).mp
  exact leftCoordinates.contDiff.contMDiff.comp contMDiff_subtype_val

theorem contMDiff_nativeRightCoordinates :
    ContMDiff 𝓘(ℝ, AngularSpace) 𝓘(ℝ, Plane) ∞ nativeRightCoordinates := by
  apply (_root_.ContMDiff.subtypeVal_comp_iff angleDomain nativeRightCoordinates).mp
  exact rightCoordinates.contDiff.contMDiff.comp contMDiff_subtype_val

theorem nativeLeftCoordinates_derivative (z : angularDomain)
    (v : TangentSpace 𝓘(ℝ, AngularSpace) z) :
    mfderiv 𝓘(ℝ, AngularSpace) 𝓘(ℝ, Plane) nativeLeftCoordinates z v =
      leftCoordinates v := by
  rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply v]
  change mfderiv 𝓘(ℝ, AngularSpace) 𝓘(ℝ, Plane)
    (leftCoordinates ∘ (Subtype.val : angularDomain → AngularSpace)) z v = _
  rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
  change mfderiv 𝓘(ℝ, AngularSpace) 𝓘(ℝ, Plane) leftCoordinates (z : AngularSpace)
    (show AngularSpace from v) = _
  rw [mfderiv_eq_fderiv]
  exact congrArg (fun L : AngularSpace →L[ℝ] Plane ↦ L v) leftCoordinates.fderiv

theorem nativeRightCoordinates_derivative (z : angularDomain)
    (v : TangentSpace 𝓘(ℝ, AngularSpace) z) :
    mfderiv 𝓘(ℝ, AngularSpace) 𝓘(ℝ, Plane) nativeRightCoordinates z v =
      rightCoordinates v := by
  rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply v]
  change mfderiv 𝓘(ℝ, AngularSpace) 𝓘(ℝ, Plane)
    (rightCoordinates ∘ (Subtype.val : angularDomain → AngularSpace)) z v = _
  rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
  change mfderiv 𝓘(ℝ, AngularSpace) 𝓘(ℝ, Plane) rightCoordinates (z : AngularSpace)
    (show AngularSpace from v) = _
  rw [mfderiv_eq_fderiv]
  exact congrArg (fun L : AngularSpace →L[ℝ] Plane ↦ L v) rightCoordinates.fderiv

/-- The sphere-valued map underlying the explicit bundle trivialization. -/
def nativeAngularLift (z : angularDomain) : UnitSphere × UnitSphere :=
  (nativeAnglePoint (nativeLeftCoordinates z), nativeAnglePoint (nativeRightCoordinates z))

theorem nativeAngularLift_coe (z : angularDomain) :
    ((nativeAngularLift z).1.val, (nativeAngularLift z).2.val) = angularLift z := rfl

theorem contMDiff_nativeAngularLift :
    ContMDiff 𝓘(ℝ, AngularSpace) ((𝓡 2).prod (𝓡 2)) ∞ nativeAngularLift :=
  (contMDiff_nativeAnglePoint.comp contMDiff_nativeLeftCoordinates).prodMk
    (contMDiff_nativeAnglePoint.comp contMDiff_nativeRightCoordinates)

/-- The native derivative of the actual product-sphere map. -/
theorem nativeAngularLift_derivative (z : angularDomain)
    (v : TangentSpace 𝓘(ℝ, AngularSpace) z) :
    mfderiv 𝓘(ℝ, AngularSpace) ((𝓡 2).prod (𝓡 2)) nativeAngularLift z v =
      (mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint (nativeLeftCoordinates z)
        (leftCoordinates v),
       mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint (nativeRightCoordinates z)
        (rightCoordinates v)) := by
  have hl := (contMDiff_nativeAnglePoint.comp contMDiff_nativeLeftCoordinates).mdifferentiableAt
    (x := z) (by simp)
  have hr := (contMDiff_nativeAnglePoint.comp contMDiff_nativeRightCoordinates).mdifferentiableAt
    (x := z) (by simp)
  change mfderiv 𝓘(ℝ, AngularSpace) ((𝓡 2).prod (𝓡 2))
    (fun z ↦ ((nativeAnglePoint ∘ nativeLeftCoordinates) z,
      (nativeAnglePoint ∘ nativeRightCoordinates) z)) z v = _
  rw [mfderiv_prodMk hl hr]
  apply Prod.ext
  · change mfderiv 𝓘(ℝ, AngularSpace) (𝓡 2)
      (nativeAnglePoint ∘ nativeLeftCoordinates) z v = _
    rw [mfderiv_comp_apply z
      (contMDiff_nativeAnglePoint.mdifferentiableAt (by simp))
      (contMDiff_nativeLeftCoordinates.mdifferentiableAt (by simp)),
      nativeLeftCoordinates_derivative]
  · change mfderiv 𝓘(ℝ, AngularSpace) (𝓡 2)
      (nativeAnglePoint ∘ nativeRightCoordinates) z v = _
    rw [mfderiv_comp_apply z
      (contMDiff_nativeAnglePoint.mdifferentiableAt (by simp))
      (contMDiff_nativeRightCoordinates.mdifferentiableAt (by simp)),
      nativeRightCoordinates_derivative]

private theorem coordinates_area_cancel (v w : AngularSpace) :
    ((leftCoordinates v).1 * (leftCoordinates w).2 -
      (leftCoordinates v).2 * (leftCoordinates w).1) +
    ((rightCoordinates v).1 * (rightCoordinates w).2 -
      (rightCoordinates v).2 * (rightCoordinates w).1) =
      v.1.1 * w.1.2 - v.1.2 * w.1.1 := by
  simp only [leftCoordinates_apply, rightCoordinates_apply]
  ring

private theorem native_angle_area_real (z : angleDomain)
    (v w : TangentSpace 𝓘(ℝ, Plane) z) :
    (show ℝ from SmoothBundleForm.eval₂ sphereAreaForm (nativeAnglePoint z)
      (mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint z v)
      (mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint z w)) =
      v.1 * w.2 - v.2 * w.1 :=
  nativeAnglePoint_area z v w

/-- Evaluate the actual native product form using the native product tangent equivalence. -/
theorem native_product_area_eval (p q : UnitSphere)
    (v w : TangentSpace (𝓡 2) p) (v' w' : TangentSpace (𝓡 2) q) :
    (show ℝ from SmoothBundleForm.eval₂ (SmoothTwoForm.prod sphereAreaForm sphereAreaForm)
      (p, q)
      ((TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓡 2) (J := 𝓡 2) (p, q)).symm (v, v'))
      ((TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓡 2) (J := 𝓡 2) (p, q)).symm (w, w'))) =
      (show ℝ from SmoothBundleForm.eval₂ sphereAreaForm p v w) +
        (show ℝ from SmoothBundleForm.eval₂ sphereAreaForm q v' w') := by
  rw [SmoothTwoForm.eval₂_prod, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The native product form in two actual sphere angular charts. -/
theorem nativeAnglePoint_product_area (z₁ z₂ : angleDomain)
    (v₁ w₁ : TangentSpace 𝓘(ℝ, Plane) z₁)
    (v₂ w₂ : TangentSpace 𝓘(ℝ, Plane) z₂) :
    (show ℝ from SmoothBundleForm.eval₂ (SmoothTwoForm.prod sphereAreaForm sphereAreaForm)
      (nativeAnglePoint z₁, nativeAnglePoint z₂)
      ((TauCeti.Manifold.tangentSpaceProdEquiv
        (I := 𝓡 2) (J := 𝓡 2) (nativeAnglePoint z₁, nativeAnglePoint z₂)).symm
        (mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint z₁ v₁,
         mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint z₂ v₂))
      ((TauCeti.Manifold.tangentSpaceProdEquiv
        (I := 𝓡 2) (J := 𝓡 2) (nativeAnglePoint z₁, nativeAnglePoint z₂)).symm
        (mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint z₁ w₁,
         mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint z₂ w₂))) =
      (v₁.1 * w₁.2 - v₁.2 * w₁.1) + (v₂.1 * w₂.2 - v₂.2 * w₂.1) := by
  exact (native_product_area_eval _ _ _ _ _ _).trans
    (congrArg₂ (fun a b : ℝ ↦ a + b)
      (native_angle_area_real z₁ v₁ w₁) (native_angle_area_real z₂ v₂ w₂))

/-- The actual native product sphere form on the two component derivatives.
Together with `nativeAngularLift_derivative`, this is the pullback formula
for the actual lift. The fibre direction contributes zero. -/
theorem nativeAngularLift_area (z : angularDomain) (v w : AngularSpace) :
    (show ℝ from SmoothBundleForm.eval₂ (SmoothTwoForm.prod sphereAreaForm sphereAreaForm)
      (nativeAngularLift z)
      ((TauCeti.Manifold.tangentSpaceProdEquiv
        (I := 𝓡 2) (J := 𝓡 2) (nativeAngularLift z)).symm
        (mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint (nativeLeftCoordinates z) (leftCoordinates v),
         mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint (nativeRightCoordinates z) (rightCoordinates v)))
      ((TauCeti.Manifold.tangentSpaceProdEquiv
        (I := 𝓡 2) (J := 𝓡 2) (nativeAngularLift z)).symm
        (mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint (nativeLeftCoordinates z) (leftCoordinates w),
         mfderiv 𝓘(ℝ, Plane) (𝓡 2) nativeAnglePoint (nativeRightCoordinates z) (rightCoordinates w)))) =
      v.1.1 * w.1.2 - v.1.2 * w.1.1 :=
  (nativeAnglePoint_product_area (nativeLeftCoordinates z) (nativeRightCoordinates z)
    (leftCoordinates v) (leftCoordinates w) (rightCoordinates v) (rightCoordinates w)).trans
      (coordinates_area_cancel v w)

end
end JainFirst.Pairwise.EdgeCircleLift
