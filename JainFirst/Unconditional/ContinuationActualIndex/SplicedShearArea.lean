module

public import JainFirst.Unconditional.ContinuationActualIndex.SplicedShearDomain

/-! The retained splice is symplectic on the fixed product model at
every source point, not only where its end formula is exact. Thus its
normalization preserves compatibility with one constant model form. -/

@[expose] public noncomputable section

open Manifold TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1600000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))

local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

omit [Fintype D] in
private theorem fibreShear_planar_re_im (k : ℝ) (v : Fibre) :
    ((continuationIndexFibreShear k v).1.1.re,
      (continuationIndexFibreShear k v).1.1.im) = (v.1.1.re, v.1.1.im + k * v.1.1.re) := by
  let y := v.1.1 + (k : ℂ) * ((v.1.1.re : ℂ) * Complex.I)
  change (y.re,y.im) = (v.1.1.re, v.1.1.im + k * v.1.1.re)
  simp [y,Complex.mul_re,Complex.mul_im]

/-- The exact splice, including its transition region, preserves the
continuation's actual product form in the common fixed raw fibre. -/
theorem continuationIndexSplicedShear_preserves_native_pairing
    (p : Target) (km kp : ℝ) (z : Point) (x y : Fibre) :
    (ωE).eval₂ p (continuationIndexSplicedShear km kp z x)
      (continuationIndexSplicedShear km kp z y) = (ωE).eval₂ p x y := by
  let k := z.2 * ((1 - Real.smoothTransition z.1) * km + Real.smoothTransition z.1 * kp)
  let x' := continuationIndexFibreShear k x
  let y' := continuationIndexFibreShear k y
  change (ωE).eval₂ p ((x'.1.1,x.1.2),x.2) ((y'.1.1,y.1.2),y.2) =
    (ωE).eval₂ p ((x.1.1,x.1.2),x.2) ((y.1.1,y.1.2),y.2)
  simp only [nativeLiftedCollarForm, SmoothTwoForm.eval₂_prod, Manifold.tangentSpaceProdEquiv_apply,
    SymplecticForm.constSmooth_apply, stdComplexSymplecticForm_apply]
  let c := sphereAreaForm.eval₂ p.1.2.1 x.1.2.1 y.1.2.1 +
    sphereAreaForm.eval₂ p.1.2.2 x.1.2.2 y.1.2.2
  let d := (sphereProductForm D).eval₂ p.2 x.2 y.2
  change x'.1.1.re * y'.1.1.im - x'.1.1.im * y'.1.1.re + c + d =
    x.1.1.re * y.1.1.im - x.1.1.im * y.1.1.re + c + d
  have hX : (x'.1.1.re,x'.1.1.im) = (x.1.1.re,x.1.1.im + k * x.1.1.re) :=
    fibreShear_planar_re_im k x
  have hY : (y'.1.1.re,y'.1.1.im) = (y.1.1.re,y.1.1.im + k * y.1.1.re) :=
    fibreShear_planar_re_im k y
  rw [(Prod.mk.inj hX).1,(Prod.mk.inj hY).1,(Prod.mk.inj hX).2,(Prod.mk.inj hY).2]
  ring

/-- At each source point use the same shear equivalence to pull back both
the actual principal and its physical compatible form. No new metric is
used to make the normalized principal compatible. -/
theorem continuationIndexSplicedShear_normalized_compatible
    (hω : (ωE).IsNondegenerate) (p : Target) (km kp : ℝ) (z : Point)
    (J : AlmostComplexStructure Fibre)
    (hJ : (hω.symplecticFormAt p).Compatible J) :
    let k := z.2 * ((1 - Real.smoothTransition z.1) * km + Real.smoothTransition z.1 * kp)
    let A := continuationIndexFibreShearEquiv (D := D) k
    (hω.symplecticFormAt p).Compatible (J.transport A.symm.toLinearEquiv) := by
  dsimp only
  let k := z.2 * ((1 - Real.smoothTransition z.1) * km + Real.smoothTransition z.1 * kp)
  let A := continuationIndexFibreShearEquiv (D := D) k
  let σ := hω.symplecticFormAt p
  have hA (x : Fibre) : A x = continuationIndexSplicedShear km kp z x := by
    change A.toContinuousLinearMap x = continuationIndexFibreShear k x
    rw [continuationIndexFibreShearEquiv_toContinuousLinearMap]
  have hσ : σ.transport A.symm.toLinearEquiv = σ := by
    apply SymplecticForm.toBilinForm_injective
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change (σ.transport A.symm.toLinearEquiv) x y = σ x y
    rw [SymplecticForm.transport_apply]
    change σ (A x) (A y) = σ x y
    change hω.symplecticFormAt p (A x) (A y) = hω.symplecticFormAt p x y
    erw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, hA x, hA y]
    exact continuationIndexSplicedShear_preserves_native_pairing p km kp z x y
  have h := hJ.transport A.symm.toLinearEquiv
  rw [hσ] at h
  exact h

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.continuationIndexSplicedShear_preserves_native_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.continuationIndexSplicedShear_preserves_native_pairing

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.continuationIndexSplicedShear_normalized_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.continuationIndexSplicedShear_normalized_compatible
