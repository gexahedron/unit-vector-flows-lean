module

public import JainFirst.Pairwise.TrineAmbientCoordinates
public import JainFirst.Pairwise.NativeSphereCylinderArea
public import JainFirst.TrineAmbientForm
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

@[expose] public section

/-! The explicit trine coordinates as a map into the actual product of spheres,
with its native smoothness, derivative, round-area pullback, and local inverse. -/

noncomputable section
open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "IP" => 𝓘(ℝ, Plane)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The actual open source: positive trine discriminant and three nonpolar heights. -/
def ambientDomain : Opens Space := ⟨{z | momenta z ∈ TrineAngles.domain ∧
    z.1.2 + z.2.1.1 + z.2.2.1 ∈ Ioo (-1 : ℝ) 1 ∧
    -z.2.1.1 ∈ Ioo (-1 : ℝ) 1 ∧ -z.2.2.1 ∈ Ioo (-1 : ℝ) 1}, by
  have hd : IsOpen {z : Space | momenta z ∈ TrineAngles.domain} := by
    change IsOpen {z : Space | 0 < TrineAngles.discriminant (-z.2.1.1) (-z.2.2.1)}
    apply isOpen_lt continuous_const
    dsimp [TrineAngles.discriminant]
    fun_prop
  exact hd.inter ((isOpen_Ioo.preimage (by fun_prop)).inter
    ((isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))))⟩

/-- The first angular-height pair in the actual sphere cylinder. -/
def firstAngle (z : ambientDomain) : SphereCylinder.angleDomain :=
  ⟨(coordinates z).1, by simpa [SphereCylinder.angleDomain, coordinates_apply] using z.property.2.1⟩
/-- The second angular-height pair. -/
def secondAngle (z : ambientDomain) : SphereCylinder.angleDomain :=
  ⟨(coordinates z).2.1, by simpa [SphereCylinder.angleDomain, coordinates_apply] using z.property.2.2.1⟩
/-- The third angular-height pair. -/
def thirdAngle (z : ambientDomain) : SphereCylinder.angleDomain :=
  ⟨(coordinates z).2.2, by simpa [SphereCylinder.angleDomain, coordinates_apply] using z.property.2.2.2⟩

private theorem contMDiff_coordinates_restrict :
    ContMDiff IS IS ∞ (fun z : ambientDomain ↦ coordinates z) := by
  intro z
  apply contMDiffAt_subtype_iff.mpr
  exact (contDiffAt_coordinates z.property.1).contMDiffAt

theorem contMDiff_firstAngle : ContMDiff IS IP ∞ firstAngle := by
  apply (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
  intro z
  change ContMDiffAt IS IP ∞ (fun x : ambientDomain ↦ (coordinates (x : Space)).1) z
  exact ((contDiffAt_coordinates z.property.1).fst.contMDiffAt).comp z
    contMDiff_subtype_val.contMDiffAt

theorem contMDiff_secondAngle : ContMDiff IS IP ∞ secondAngle := by
  apply (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
  intro z
  change ContMDiffAt IS IP ∞ (fun x : ambientDomain ↦ (coordinates (x : Space)).2.1) z
  exact ((contDiffAt_coordinates z.property.1).snd.fst.contMDiffAt).comp z
    contMDiff_subtype_val.contMDiffAt

theorem contMDiff_thirdAngle : ContMDiff IS IP ∞ thirdAngle := by
  apply (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
  intro z
  change ContMDiffAt IS IP ∞ (fun x : ambientDomain ↦ (coordinates (x : Space)).2.2) z
  exact ((contDiffAt_coordinates z.property.1).snd.snd.contMDiffAt).comp z
    contMDiff_subtype_val.contMDiffAt

/-- The displayed sphere map, with no unspecified coordinate-compatibility data. -/
def ambientMap (z : ambientDomain) : TrineProduct :=
  (SphereCylinder.nativeAnglePoint (firstAngle z),
    (SphereCylinder.nativeAnglePoint (secondAngle z),
      SphereCylinder.nativeAnglePoint (thirdAngle z)))

/-- Actual smoothness in the native product-sphere manifold. -/
theorem contMDiff_ambientMap : ContMDiff IS I₃ ∞ ambientMap := by
  exact (SphereCylinder.contMDiff_nativeAnglePoint.comp contMDiff_firstAngle).prodMk
    ((SphereCylinder.contMDiff_nativeAnglePoint.comp contMDiff_secondAngle).prodMk
      (SphereCylinder.contMDiff_nativeAnglePoint.comp contMDiff_thirdAngle))

private theorem firstAngle_derivative (z : ambientDomain) (v : TangentSpace IS z) :
    mfderiv IS IP firstAngle z v = ((fderiv ℝ coordinates (z : Space)) v).1 := by
  rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply]
  change mfderiv IS IP ((fun x : Space ↦ (coordinates x).1) ∘ Subtype.val) z v = _
  rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.mvfderiv_eq_fderiv_apply]
  have hd := (hasFDerivAt_coordinates z.property.1)
  rw [hd.fst.fderiv, hd.fderiv]
  rfl

private theorem secondAngle_derivative (z : ambientDomain) (v : TangentSpace IS z) :
    mfderiv IS IP secondAngle z v = ((fderiv ℝ coordinates (z : Space)) v).2.1 := by
  rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply]
  change mfderiv IS IP ((fun x : Space ↦ (coordinates x).2.1) ∘ Subtype.val) z v = _
  rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.mvfderiv_eq_fderiv_apply]
  have hd := (hasFDerivAt_coordinates z.property.1)
  rw [hd.snd.fst.fderiv, hd.fderiv]
  rfl

private theorem thirdAngle_derivative (z : ambientDomain) (v : TangentSpace IS z) :
    mfderiv IS IP thirdAngle z v = ((fderiv ℝ coordinates (z : Space)) v).2.2 := by
  rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply]
  change mfderiv IS IP ((fun x : Space ↦ (coordinates x).2.2) ∘ Subtype.val) z v = _
  rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.mvfderiv_eq_fderiv_apply]
  have hd := (hasFDerivAt_coordinates z.property.1)
  rw [hd.snd.snd.fderiv, hd.fderiv]
  rfl

/-- The actual native derivative in the three sphere coordinates. -/
theorem ambientMap_derivative (z : ambientDomain) (v : TangentSpace IS z) :
    mfderiv IS I₃ ambientMap z v =
      (mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint (firstAngle z)
        (((fderiv ℝ coordinates (z : Space)) v).1),
       (mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint (secondAngle z)
          (((fderiv ℝ coordinates (z : Space)) v).2.1),
        mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint (thirdAngle z)
          (((fderiv ℝ coordinates (z : Space)) v).2.2))) := by
  have h₁ := (SphereCylinder.contMDiff_nativeAnglePoint.comp contMDiff_firstAngle).mdifferentiableAt
    (x := z) (by simp)
  have h₂ := (SphereCylinder.contMDiff_nativeAnglePoint.comp contMDiff_secondAngle).mdifferentiableAt
    (x := z) (by simp)
  have h₃ := (SphereCylinder.contMDiff_nativeAnglePoint.comp contMDiff_thirdAngle).mdifferentiableAt
    (x := z) (by simp)
  change mfderiv IS I₃ (fun x ↦
    ((SphereCylinder.nativeAnglePoint ∘ firstAngle) x,
      ((SphereCylinder.nativeAnglePoint ∘ secondAngle) x,
       (SphereCylinder.nativeAnglePoint ∘ thirdAngle) x))) z v = _
  rw [mfderiv_prodMk h₁ (h₂.prodMk h₃), mfderiv_prodMk h₂ h₃]
  apply Prod.ext
  · change mfderiv IS (𝓡 2) (SphereCylinder.nativeAnglePoint ∘ firstAngle) z v = _
    rw [mfderiv_comp_apply z
      (SphereCylinder.contMDiff_nativeAnglePoint.mdifferentiableAt (by simp))
      (contMDiff_firstAngle.mdifferentiableAt (by simp)), firstAngle_derivative]
  · apply Prod.ext
    · change mfderiv IS (𝓡 2) (SphereCylinder.nativeAnglePoint ∘ secondAngle) z v = _
      rw [mfderiv_comp_apply z
        (SphereCylinder.contMDiff_nativeAnglePoint.mdifferentiableAt (by simp))
        (contMDiff_secondAngle.mdifferentiableAt (by simp)), secondAngle_derivative]
    · change mfderiv IS (𝓡 2) (SphereCylinder.nativeAnglePoint ∘ thirdAngle) z v = _
      rw [mfderiv_comp_apply z
        (SphereCylinder.contMDiff_nativeAnglePoint.mdifferentiableAt (by simp))
        (contMDiff_thirdAngle.mdifferentiableAt (by simp)), thirdAngle_derivative]

private def combineTangents (p : TrineProduct)
    (v₁ : TangentSpace (𝓡 2) p.1) (v₂ : TangentSpace (𝓡 2) p.2.1)
    (v₃ : TangentSpace (𝓡 2) p.2.2) : TangentSpace I₃ p :=
  (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓡 2)
    (J := (𝓡 2).prod (𝓡 2)) p).symm
      (v₁, (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓡 2)
        (J := 𝓡 2) p.2).symm (v₂, v₃))

private theorem native_triple_eval (p : TrineProduct)
    (v₁ w₁ : TangentSpace (𝓡 2) p.1) (v₂ w₂ : TangentSpace (𝓡 2) p.2.1)
    (v₃ w₃ : TangentSpace (𝓡 2) p.2.2) :
    (show ℝ from trineProductForm.eval₂ p
      (combineTangents p v₁ v₂ v₃) (combineTangents p w₁ w₂ w₃)) =
    (show ℝ from sphereAreaForm.eval₂ p.1 v₁ w₁) +
      ((show ℝ from sphereAreaForm.eval₂ p.2.1 v₂ w₂) +
       (show ℝ from sphereAreaForm.eval₂ p.2.2 v₃ w₃)) := by
  unfold combineTangents trineProductForm
  rw [SmoothTwoForm.eval₂_prod, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, SmoothTwoForm.eval₂_prod,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

private theorem native_angle_area_real (z : SphereCylinder.angleDomain)
    (v w : TangentSpace IP z) :
    (show ℝ from sphereAreaForm.eval₂ (SphereCylinder.nativeAnglePoint z)
      (mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint z v)
      (mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint z w)) = v.1*w.2-v.2*w.1 :=
  SphereCylinder.nativeAnglePoint_area z v w

private theorem native_angles_area (z₁ z₂ z₃ : SphereCylinder.angleDomain)
    (v₁ w₁ : TangentSpace IP z₁) (v₂ w₂ : TangentSpace IP z₂) (v₃ w₃ : TangentSpace IP z₃) :
    (show ℝ from trineProductForm.eval₂
      (SphereCylinder.nativeAnglePoint z₁,
       (SphereCylinder.nativeAnglePoint z₂, SphereCylinder.nativeAnglePoint z₃))
      (combineTangents _
        (mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint z₁ v₁)
        (mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint z₂ v₂)
        (mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint z₃ v₃))
      (combineTangents _
        (mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint z₁ w₁)
        (mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint z₂ w₂)
        (mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint z₃ w₃))) =
      (v₁.1*w₁.2-v₁.2*w₁.1) + ((v₂.1*w₂.2-v₂.2*w₂.1) + (v₃.1*w₃.2-v₃.2*w₃.1)) :=
  (native_triple_eval _ _ _ _ _ _ _).trans
    (congrArg₂ (fun a b : ℝ ↦ a + b) (native_angle_area_real z₁ v₁ w₁)
      (congrArg₂ (fun a b : ℝ ↦ a + b) (native_angle_area_real z₂ v₂ w₂)
        (native_angle_area_real z₃ v₃ w₃)))

private theorem native_coordinates_area (z : ambientDomain) (v w : Space) :
    (show ℝ from trineProductForm.eval₂ (ambientMap z)
      (combineTangents _
        (mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint (firstAngle z)
          (((fderiv ℝ coordinates (z : Space)) v).1))
        (mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint (secondAngle z)
          (((fderiv ℝ coordinates (z : Space)) v).2.1))
        (mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint (thirdAngle z)
          (((fderiv ℝ coordinates (z : Space)) v).2.2)))
      (combineTangents _
        (mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint (firstAngle z)
          (((fderiv ℝ coordinates (z : Space)) w).1))
        (mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint (secondAngle z)
          (((fderiv ℝ coordinates (z : Space)) w).2.1))
        (mfderiv IP (𝓡 2) SphereCylinder.nativeAnglePoint (thirdAngle z)
          (((fderiv ℝ coordinates (z : Space)) w).2.2)))) = area v w := by
  refine (native_angles_area (firstAngle z) (secondAngle z) (thirdAngle z)
    _ _ _ _ _ _).trans ?_
  convert coordinates_area z.property.1 v w using 1; dsimp [area]; ring

/-- Pullback of the actual native product round form, by the actual manifold derivative. -/
theorem ambientMap_area (z : ambientDomain) (v w : TangentSpace IS z) :
    (show ℝ from SmoothBundleForm.eval₂ trineProductForm (ambientMap z)
      (mfderiv IS I₃ ambientMap z v) (mfderiv IS I₃ ambientMap z w)) = area v w := by
  have hv := ambientMap_derivative z v
  have hw := ambientMap_derivative z w
  have he := congrArg₂ (fun u u' : TangentSpace I₃ (ambientMap z) ↦
    (show ℝ from trineProductForm.eval₂ (ambientMap z) u u')) hv hw
  apply he.trans
  simpa only [combineTangents, Manifold.tangentSpaceProdEquiv_symm_apply] using
    native_coordinates_area z v w

end JainFirst.Pairwise.TrineAmbient
