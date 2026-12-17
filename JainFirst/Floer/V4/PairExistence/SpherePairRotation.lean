module

public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Reflection
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import all TauCeti.Geometry.Symplectic.Coadjoint.Sphere

/-!
# Smooth transport between nearby round sphere points

Two hyperplane reflections give a special orthogonal matrix carrying a
unit point to any non-antipodal unit point. Its matrix is a smooth function of
the pair on this domain and is the identity along the diagonal.
-/

public noncomputable section

open Function Matrix Set TauCeti WithLp
open scoped ContDiff Matrix.Norms.Operator

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The matrix first reflects in the hyperplane normal to the old point,
then in the hyperplane normal to the sum of the two points. -/
def spherePairRotationMatrix (x y : R³) : M₃ :=
  reflectionMatrix (x + y) (2 / ((x + y) ⬝ᵥ (x + y))) * reflectionMatrix x 2

/-- The pair matrix is special orthogonal at non-antipodal unit pairs. -/
theorem spherePairRotationMatrix_mem_specialOrthogonal {x y : R³}
    (hx : x ⬝ᵥ x = 1) (hxy : (x + y) ⬝ᵥ (x + y) ≠ 0) :
    spherePairRotationMatrix x y ∈ SO₃ := by
  unfold spherePairRotationMatrix
  exact reflectionMatrix_mul_mem_specialOrthogonalGroup
    (div_mul_cancel₀ (2 : ℝ) hxy) (by rw [hx, mul_one])

theorem spherePairRotationMatrix_mulVec {x y : R³}
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : (x + y) ⬝ᵥ (x + y) ≠ 0) :
    spherePairRotationMatrix x y *ᵥ x = y := by
  rw [spherePairRotationMatrix, ← mulVec_mulVec]
  exact reflectionMatrix_add_mulVec_reflectionMatrix_mulVec hx hy hxy

/-- The chosen pair rotation has no motion when both points are equal. -/
theorem spherePairRotationMatrix_self {x : R³} (hx : x ⬝ᵥ x = 1) :
    spherePairRotationMatrix x x = 1 := by
  unfold spherePairRotationMatrix
  have hAdd : x + x = fun i ↦ (2 : ℝ) * x i := funext fun i ↦ by
    simp only [Pi.add_apply]
    ring
  have hDen : (x + x) ⬝ᵥ (x + x) = 4 := by
    simp only [add_dotProduct, dotProduct_add, hx]
    norm_num
  rw [hDen, hAdd, reflectionMatrix_smul]
  norm_num
  exact reflectionMatrix_mul_self (by rw [hx, mul_one])

private theorem contDiff_reflectionMatrix {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : R³ × ℝ ↦ (reflectionMatrix p.1 p.2 : M₃)) := by
  let A : (Fin 3 → Fin 3 → ℝ) →L[ℝ] M₃ :=
    (show (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] M₃ from LinearMap.id).toContinuousLinearMap
  have h : ContDiff ℝ n (fun p : R³ × ℝ ↦ fun i j ↦ reflectionMatrix p.1 p.2 i j) := by
    apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    simp only [reflectionMatrix_apply]
    fun_prop
  exact A.contDiff.comp h

/-- The ambient rotation matrix is smooth wherever its normalizing denominator is nonzero. -/
theorem contDiffOn_spherePairRotationMatrix {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun p : R³ × R³ ↦ spherePairRotationMatrix p.1 p.2)
      {p | (p.1 + p.2) ⬝ᵥ (p.1 + p.2) ≠ 0} := by
  let D := {p : R³ × R³ | (p.1 + p.2) ⬝ᵥ (p.1 + p.2) ≠ 0}
  have hd : ContDiff ℝ n (fun p : R³ × R³ ↦ (p.1 + p.2) ⬝ᵥ (p.1 + p.2)) := by
    simp only [vec3_dotProduct]
    fun_prop
  have hi : ContDiffOn ℝ n (fun p : R³ × R³ ↦
      2 / ((p.1 + p.2) ⬝ᵥ (p.1 + p.2))) D :=
    contDiffOn_const.div hd.contDiffOn (fun _ h ↦ h)
  have h₁ : ContDiffOn ℝ n (fun p : R³ × R³ ↦ reflectionMatrix (p.1 + p.2)
      (2 / ((p.1 + p.2) ⬝ᵥ (p.1 + p.2)))) D :=
    contDiff_reflectionMatrix.comp_contDiffOn
      ((contDiff_fst.add contDiff_snd).contDiffOn.prodMk hi)
  have h₂ : ContDiff ℝ n (fun p : R³ × R³ ↦ reflectionMatrix p.1 2) :=
    contDiff_reflectionMatrix.comp (contDiff_fst.prodMk contDiff_const)
  exact h₁.mul h₂.contDiffOn

/-- The actual sphere inclusion has raw dot-product norm one. -/
theorem unitSphere_dotProduct_self (x : UnitSphere) :
    ofLp (x : Vec3) ⬝ᵥ ofLp (x : Vec3) = 1 :=
  TauCeti.dotProduct_self_eq_one x

/-- The actual smooth rotation of sphere points for a nonzero pair sum. -/
def spherePairRotation (x y : UnitSphere)
    (h : (ofLp (x : Vec3) + ofLp (y : Vec3)) ⬝ᵥ (ofLp (x : Vec3) + ofLp (y : Vec3)) ≠ 0) : SO₃ :=
  ⟨spherePairRotationMatrix (ofLp (x : Vec3)) (ofLp (y : Vec3)),
    spherePairRotationMatrix_mem_specialOrthogonal (unitSphere_dotProduct_self x) h⟩

theorem sphereRotation_spherePairRotation (x y : UnitSphere)
    (h : (ofLp (x : Vec3) + ofLp (y : Vec3)) ⬝ᵥ (ofLp (x : Vec3) + ofLp (y : Vec3)) ≠ 0) :
    TiltedTorus.sphereRotation (spherePairRotation x y h) x = y := by
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  rw [TiltedTorus.sphereRotation_coordinates]
  exact spherePairRotationMatrix_mulVec (unitSphere_dotProduct_self x) (unitSphere_dotProduct_self y) h

end JainFirst.Floer.V4
