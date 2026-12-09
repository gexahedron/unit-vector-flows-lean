module

public import JainFirst.Pairwise.TrineAmbientPair
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

@[expose] public section

/-! One native scalar formula for the local Hamiltonian.  It needs no choice
of angular branch and is the same on both clean circles. -/

noncomputable section
open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Read one actual Euclidean coordinate of a native sphere point. -/
def sphereCoordinate (i : Fin 3) (p : UnitSphere) : ℝ := (p : Vec3) i

theorem contMDiff_sphereCoordinate (i : Fin 3) :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (sphereCoordinate i) :=
  (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.contMDiff.comp contMDiff_coe_sphere

/-- The native total height, which is exactly the cotangent coordinate `p`. -/
def totalHeight (u : TrineProduct) : ℝ :=
  sphereCoordinate 2 u.1 + sphereCoordinate 2 u.2.1 + sphereCoordinate 2 u.2.2

theorem contMDiff_totalHeight : ContMDiff I₃ 𝓘(ℝ) ∞ totalHeight :=
  ((contMDiff_sphereCoordinate 2).comp contMDiff_fst |>.add
    ((contMDiff_sphereCoordinate 2).comp (contMDiff_fst.comp contMDiff_snd))).add
    ((contMDiff_sphereCoordinate 2).comp (contMDiff_snd.comp contMDiff_snd))

/-- The open native band where the first sphere is away from its poles. -/
def hamiltonianDomain : Opens TrineProduct :=
  ⟨{u | sphereCoordinate 2 u.1 ∈ Ioo (-1 : ℝ) 1},
    isOpen_Ioo.preimage ((contMDiff_sphereCoordinate 2).continuous.comp continuous_fst)⟩

/-- In the native plus-contraction convention this is `-ε cos q cos p`.
The formula is smooth on `hamiltonianDomain`; division outside that band is
only a total-function extension and no smoothness at the poles is asserted. -/
def ambientHamiltonian (ε : ℝ) (u : TrineProduct) : ℝ :=
  -ε * (sphereCoordinate 0 u.1 / SphereCylinder.radius (sphereCoordinate 2 u.1)) *
    Real.cos (totalHeight u)

/-- Actual native smoothness of the angular-independent scalar formula. -/
theorem contMDiffAt_ambientHamiltonian (ε : ℝ) (u : TrineProduct)
    (hu : u ∈ hamiltonianDomain) : ContMDiffAt I₃ 𝓘(ℝ) ∞ (ambientHamiltonian ε) u := by
  have hr : ContDiffAt ℝ ∞ SphereCylinder.radius (sphereCoordinate 2 u.1) := by
    exact (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt
      (ne_of_gt (sub_pos.mpr (SphereCylinder.height_sq_lt_one ⟨_,hu⟩)))
  have hx : ContMDiffAt I₃ 𝓘(ℝ) ∞ (fun v : TrineProduct ↦ sphereCoordinate 0 v.1) u :=
    ((contMDiff_sphereCoordinate 0).comp contMDiff_fst).contMDiffAt
  have hz : ContMDiffAt I₃ 𝓘(ℝ) ∞ (fun v : TrineProduct ↦ sphereCoordinate 2 v.1) u :=
    ((contMDiff_sphereCoordinate 2).comp contMDiff_fst).contMDiffAt
  have hrad : ContMDiffAt I₃ 𝓘(ℝ) ∞
      (fun v : TrineProduct ↦ SphereCylinder.radius (sphereCoordinate 2 v.1)) u :=
    ContMDiffAt.comp (g := SphereCylinder.radius) u hr.contMDiffAt hz
  have hdiv := hx.div₀ hrad (ne_of_gt (SphereCylinder.radius_pos ⟨_,hu⟩))
  have hcos := Real.contDiff_cos.contMDiff.contMDiffAt.comp u
    (contMDiff_totalHeight.contMDiffAt (x := u))
  exact (contMDiffAt_const.mul hdiv).mul hcos

/-- The actual smooth Hamiltonian on the open native band. -/
def nativeHamiltonian (ε : ℝ) : C^∞⟮I₃, hamiltonianDomain; 𝓘(ℝ), ℝ⟯ :=
  ⟨ambientHamiltonian ε ∘ Subtype.val, fun u ↦
    (contMDiffAt_ambientHamiltonian ε u.val u.property).comp u
      contMDiff_subtype_val.contMDiffAt⟩

theorem ambientMap_mem_hamiltonianDomain (z : ambientDomain) :
    ambientMap z ∈ hamiltonianDomain := by
  change (coordinates z).1.2 ∈ Ioo (-1 : ℝ) 1
  simpa only [coordinates_apply] using z.property.2.1

theorem totalHeight_ambientMap (z : ambientDomain) : totalHeight (ambientMap z)=z.val.1.2 := by
  change (coordinates z).1.2 + (coordinates z).2.1.2 + (coordinates z).2.2.2 = _
  rw [coordinates_apply]
  dsimp
  ring

/-- The single native formula has exactly the established balanced expression
through every angular branch of the actual sphere chart. -/
theorem ambientHamiltonian_ambientMap (ε : ℝ) (z : ambientDomain) :
    ambientHamiltonian ε (ambientMap z) =
      Simplification15.BalancedNative.nativeBalancedHamiltonian ε z.val.1 := by
  have hr : SphereCylinder.radius (z.val.1.2+z.val.2.1.1+z.val.2.2.1) ≠ 0 :=
    ne_of_gt (SphereCylinder.radius_pos ⟨_,z.property.2.1⟩)
  unfold ambientHamiltonian
  rw [totalHeight_ambientMap]
  change -ε * ((SphereCylinder.radius (coordinates z).1.2 * Real.cos (coordinates z).1.1) /
    SphereCylinder.radius (coordinates z).1.2) * Real.cos z.val.1.2 = _
  rw [coordinates_apply]
  dsimp
  rw [mul_div_cancel_left₀ _ hr]
  rfl

theorem totalHeight_swapLast (u : TrineProduct) : totalHeight (swapLast u)=totalHeight u := by
  simp only [totalHeight, swapLast_apply]
  ring

/-- No second-circle Hamiltonian or angular overlap construction is needed. -/
theorem ambientHamiltonian_swapLast (ε : ℝ) (u : TrineProduct) :
    ambientHamiltonian ε (swapLast u)=ambientHamiltonian ε u := by
  unfold ambientHamiltonian
  rw [totalHeight_swapLast]
  rfl

theorem otherAmbientMap_mem_hamiltonianDomain (z : ambientDomain) :
    otherAmbientMap z ∈ hamiltonianDomain :=
  ambientMap_mem_hamiltonianDomain z

theorem ambientHamiltonian_otherAmbientMap (ε : ℝ) (z : ambientDomain) :
    ambientHamiltonian ε (otherAmbientMap z) =
      Simplification15.BalancedNative.nativeBalancedHamiltonian ε z.val.1 := by
  exact (ambientHamiltonian_swapLast ε (ambientMap z)).trans
    (ambientHamiltonian_ambientMap ε z)

/-- The established balanced vector, with all four normal components zero. -/
def balancedVector (ε : ℝ) (z : Space) : Space :=
  ((ε * Real.cos z.1.1 * Real.sin z.1.2, -ε * Real.sin z.1.1 * Real.cos z.1.2),
    ((0,0),(0,0)))

private theorem balancedFull_derivative (ε : ℝ) (z v : Space) :
    fderiv ℝ (fun w : Space ↦ Simplification15.BalancedNative.nativeBalancedHamiltonian ε w.1)
      z v = area (balancedVector ε z) v := by
  have hd := (((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fst.cos.const_mul (-ε)).mul
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).snd.cos)
  change HasFDerivAt
    (fun w : Space ↦ Simplification15.BalancedNative.nativeBalancedHamiltonian ε w.1) _ z at hd
  rw [hd.fderiv]
  simp [area, balancedVector]
  ring

/-- The derivative of the actual native scalar Hamiltonian, evaluated on the
actual sphere-chart derivative, is the standard contraction. -/
theorem ambientHamiltonian_derivative (ε : ℝ) (z : ambientDomain) (v : TangentSpace IS z) :
    mvfderiv I₃ (ambientHamiltonian ε) (ambientMap z)
      (mfderiv IS I₃ ambientMap z v) = area (balancedVector ε z) v := by
  have hc := mvfderiv_comp_apply z
    ((contMDiffAt_ambientHamiltonian ε (ambientMap z)
      (ambientMap_mem_hamiltonianDomain z)).mdifferentiableAt (by simp))
    (contMDiff_ambientMap.mdifferentiableAt (by simp)) v
  refine hc.symm.trans ?_
  have he : ambientHamiltonian ε ∘ ambientMap =
      (fun w : Space ↦ Simplification15.BalancedNative.nativeBalancedHamiltonian ε w.1) ∘
        (Subtype.val : ambientDomain → Space) := funext (ambientHamiltonian_ambientMap ε)
  rw [he, mvfderiv_apply_eq_mfderiv_apply, Manifold.mfderiv_comp_subtype_val_apply,
    ← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]
  exact balancedFull_derivative ε z v

/-- Native nondegeneracy follows directly from the three round sphere forms;
the trine regular-level atlas is not a dependency of this local calculation. -/
theorem ambientForm_nondegenerate : trineProductForm.IsNondegenerate :=
  (isSymplectic_sphereAreaForm.prod
    (isSymplectic_sphereAreaForm.prod isSymplectic_sphereAreaForm)).isNondegenerate

/-- The native Hamiltonian vector field is the derivative transport of the
explicit balanced vector. This is an equality for Tau Ceti's actual field. -/
theorem ambientHamiltonian_vectorField (ε : ℝ) (z : ambientDomain) :
    trineProductForm.hamiltonianVectorField (ambientHamiltonian ε) (ambientMap z) =
      mfderiv IS I₃ ambientMap z (balancedVector ε z) := by
  apply (ambientForm_nondegenerate.isInvertible_flat (ambientMap z)).injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := (ambientMap_localDiffeomorph z).isInvertible_mfderiv (by simp) |>.surjective w
  rw [ambientForm_nondegenerate.flat_hamiltonianVectorField, SmoothTwoForm.flat_apply]
  exact (ambientHamiltonian_derivative ε z v).trans
    (ambientMap_area z (balancedVector ε z) v).symm

end JainFirst.Pairwise.TrineAmbient
