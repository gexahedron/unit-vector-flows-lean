module

public import JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceFrames

/-!
# The actual normal derivative of each axial Morse incidence

Use the standard projective affine chart with pivot coordinate three. Every
actual axial antipode belongs to that chart. The real homogeneous coordinate
is a local defining coordinate for the sheared stable cell, and its derivative
along the actual boundary at the intersection is nonzero. This proves an
actual transverse curve crossing in projective coordinates; it does not identify
a native pearl Fredholm derivative or its quotient completion.
-/

public noncomputable section

open Filter Function Matrix Projectivization Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2

namespace Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- CE03/AD03, adaptation. The two actual projector entries needed for
the real normal coordinate in the chart with pivot three. -/
theorem axialBoundary_projector_normal_entries (i : Fin 3) (w : Circle) :
    projector (projectiveTrineHomeomorph.symm (axialBoundary i w)) 0 3 =
        ![(w : ℂ).im / 2, -(w : ℂ).im / 4, -(w : ℂ).im / 4] i ∧
      projector (projectiveTrineHomeomorph.symm (axialBoundary i w)) 3 3 =
        ![(1 - (w : ℂ).re) / 2, (1 - (w : ℂ).re) / 8,
          (1 - (w : ℂ).re) / 8] i := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [← quaternionProjectorOfRotation_trine, axialBoundary_frame,
    referenceBoundary_frame]
  constructor <;> fin_cases i <;>
    simp [quaternionProjectorOfRotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [congrArg (fun t : ℝ ↦ t * (w : ℂ).re) hs,
      congrArg (fun t : ℝ ↦ t * (w : ℂ).im) hs]

/-- CE03/AD03, adaptation. The fixed nonzero coefficients in the actual
real affine normal coordinate of the three cyclic boundary discs. -/
@[expose] def normalFactor (i : Fin 3) : ℝ := ![1, -2, -2] i

/-- CE03/AD03, adaptation. In the actual projective chart with pivot
three, the real defining coordinate has the global rational boundary formula. -/
theorem axialBoundary_affineNormal (i : Fin 3) (w : Circle) :
    affineChart (3 : Fin 4)
        (projectiveTrineHomeomorph.symm (axialBoundary i w)) (0 : Fin 3) =
      normalFactor i * ((w : ℂ).im / (1 - (w : ℂ).re)) := by
  rw [affineChart_eq_projector_div]
  change projector (projectiveTrineHomeomorph.symm (axialBoundary i w)) 0 3 /
      projector (projectiveTrineHomeomorph.symm (axialBoundary i w)) 3 3 = _
  rw [(axialBoundary_projector_normal_entries i w).1,
    (axialBoundary_projector_normal_entries i w).2]
  by_cases h : 1 - (w : ℂ).re = 0
  · fin_cases i <;> simp [normalFactor, h]
  · fin_cases i <;> simp [normalFactor] <;> field_simp [h] <;> ring

/-- CE03/AD03, adaptation. The actual normal coordinate along the positively
oriented boundary phase has derivatives minus one half, one and one at the
three actual intersections. In particular this is not a squared coordinate. -/
theorem hasDerivAt_axialBoundary_affineNormal (i : Fin 3) :
    HasDerivAt
      (fun t : ℝ ↦ affineChart (3 : Fin 4)
        (projectiveTrineHomeomorph.symm (axialBoundary i (Circle.exp t))) (0 : Fin 3))
      (-normalFactor i / 2) Real.pi := by
  have h := ((Real.hasDerivAt_sin Real.pi).div
    ((hasDerivAt_const Real.pi (1 : ℝ)).sub (Real.hasDerivAt_cos Real.pi))
      (by norm_num)).const_mul (normalFactor i)
  convert h using 1
  · funext t
    rw [axialBoundary_affineNormal]
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Pi.div_apply, Pi.sub_apply]
  · norm_num
    ring

/-- CE03/AD03, adaptation. Each actual normal derivative is nonzero,
before any native regularity, orientation or mod-two incidence comparison. -/
theorem axialBoundary_affineNormal_derivative_ne_zero (i : Fin 3) :
    -normalFactor i / 2 ≠ 0 := by
  fin_cases i <;> norm_num [normalFactor]

/-- CE03/LI02/AD03, adaptation. A single actual open coordinate
neighbourhood in which the sheared stable cell is a regular affine hyperplane. -/
@[expose] def stableOneNormalNeighbourhood : Set (ℙ ℝ (Fin 4 → ℝ)) :=
  affineOpen 3 ∩ shearDiffeomorph ⁻¹' affineOpen 1

/-- CE03/LI02/AD03, adaptation. The normal neighbourhood is open in the actual
projective manifold topology. -/
theorem isOpen_stableOneNormalNeighbourhood : IsOpen stableOneNormalNeighbourhood :=
  (isOpen_affineOpen 3).inter ((isOpen_affineOpen 1).preimage shearDiffeomorph.continuous)

/-- CE03/LI02/AD03, adaptation. Every actual axial intersection lies in
the common normal-coordinate neighbourhood. -/
theorem axialBoundary_antipode_mem_normalNeighbourhood (i : Fin 3) :
    projectiveTrineHomeomorph.symm (axialBoundary i (-1)) ∈
      stableOneNormalNeighbourhood := by
  constructor
  · rw [axialBoundary_antipode, mk_mem_affineOpen_iff]
    fin_cases i <;> norm_num [axialAxis]
  · exact ((shearStableOne_iff _).1
      ((axialBoundary_mem_shearStableOne_iff i (-1)).2 rfl)).1

/-- CE03/LI02/AD03, adaptation. Throughout the actual open neighbourhood,
membership in the actual sheared stable set is exactly vanishing of the real
affine coordinate. Its differential is the nonzero coordinate projection. -/
theorem shearStableOne_iff_affineNormal_zero (p : ℙ ℝ (Fin 4 → ℝ))
    (hp : p ∈ stableOneNormalNeighbourhood) :
    ShearStableOne p ↔ affineChart (3 : Fin 4) p (0 : Fin 3) = 0 := by
  have hchart := affineChart_zero_iff_not_mem_affineOpen (3 : Fin 4) hp.1 (0 : Fin 3)
  change affineChart (3 : Fin 4) p (0 : Fin 3) = 0 ↔ p ∉ affineOpen 0 at hchart
  rw [shearStableOne_iff]
  exact ⟨fun h ↦ hchart.2 (fun h₀ ↦ h.2
      ((shear_mem_affineOpen_zero_iff p).2 h₀)),
    fun h ↦ ⟨hp.2, fun h₀ ↦ hchart.1 h ((shear_mem_affineOpen_zero_iff p).1 h₀)⟩⟩

/-- CE03/LI02/AD03, adaptation. A coordinate proof of transverse actual
curve/stable-cell crossing: an actual open chart neighbourhood, the exact local
stable-cell equation, and a nonzero derivative of its defining coordinate along
the actual axial disc boundary. Native quotient/Fredholm realization is separate. -/
theorem axialBoundary_stableOne_normalTransversality (i : Fin 3) :
    IsOpen stableOneNormalNeighbourhood ∧
      projectiveTrineHomeomorph.symm (axialBoundary i (Circle.exp Real.pi)) ∈
        stableOneNormalNeighbourhood ∧
      (∀ p ∈ stableOneNormalNeighbourhood,
        ShearStableOne p ↔ affineChart (3 : Fin 4) p (0 : Fin 3) = 0) ∧
      HasDerivAt
        (fun t : ℝ ↦ affineChart (3 : Fin 4)
          (projectiveTrineHomeomorph.symm (axialBoundary i (Circle.exp t))) (0 : Fin 3))
        (-normalFactor i / 2) Real.pi ∧
      -normalFactor i / 2 ≠ 0 := by
  have hphase : Circle.exp Real.pi = -1 := by
    apply Circle.ext
    simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  exact ⟨isOpen_stableOneNormalNeighbourhood,
    by simpa only [hphase] using axialBoundary_antipode_mem_normalNeighbourhood i,
    shearStableOne_iff_affineNormal_zero, hasDerivAt_axialBoundary_affineNormal i,
    axialBoundary_affineNormal_derivative_ne_zero i⟩

end Incidence

end JainFirst.PaperFaithful.Pearl2
