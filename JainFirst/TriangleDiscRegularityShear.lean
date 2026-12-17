module

public import JainFirst.TrineMaslovLoop
public import JainFirst.DiscSplitMaslov
-- Read the defining equations of the initial tangent plane of the disc boundary.
import all JainFirst.TrineMaslovLoop
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The holomorphic shear at the boundary of the minimal triangle disc

Along the boundary of the explicit minimal disc `trineDisc` of the equilateral-triangle
Lagrangian (called the trine in the code), the tangent planes in the product chart are
`diag(z⁻¹, z, z)` applied to a fixed totally real plane. This loop does not split under a
constant complex frame. The complex-linear frame

`u ↦ ((2u₁ - τ) / 4, -i (2u₁ + τ) / 4, -i (u₂ - u₃))`, where `τ = u₂ + u₃ + (2 / 3) w² u₁`,

depends polynomially on `w`, so it is holomorphic on the closed disc, and it is invertible
for every `w`. On the unit circle it carries the tangent plane at `z` onto the split plane
`ℝ ⊕ ℝ ⊕ zℝ`, which is the split rotating plane with twists `(0, 0, 2)`.
-/

public noncomputable section

open TauCeti JainFirst.DiscSobolev
open scoped ComplexConjugate unitInterval

namespace JainFirst

/-- The constant part of the triangle shear. -/
@[expose]
def triangleShearConst : TrineComplexCoordinates →L[ℂ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ![(2 * u.1 - (u.2.1 + u.2.2)) / 4,
        -Complex.I * (2 * u.1 + (u.2.1 + u.2.2)) / 4, -Complex.I * (u.2.1 - u.2.2)]
      map_add' := fun u v ↦ by
        funext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by
        funext i
        fin_cases i <;> simp <;> ring }

/-- The coefficient of `w²` in the triangle shear. -/
@[expose]
def triangleShearQuad : TrineComplexCoordinates →L[ℂ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ![-(u.1 / 6), -Complex.I * u.1 / 6, 0]
      map_add' := fun u v ↦ by
        funext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by
        funext i
        fin_cases i <;> simp <;> ring }

/-- The constant part of the inverse triangle shear. -/
@[expose]
def triangleShearInvConst : (Fin 3 → ℂ) →L[ℂ] TrineComplexCoordinates :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ (y 0 + Complex.I * y 1,
        (2 * Complex.I * y 1 - 2 * y 0 + Complex.I * y 2) / 2,
        (2 * Complex.I * y 1 - 2 * y 0 - Complex.I * y 2) / 2)
      map_add' := fun y y' ↦ by
        ext <;> simp <;> ring
      map_smul' := fun c y ↦ by
        ext <;> simp <;> ring }

/-- The coefficient of `w²` in the inverse triangle shear. -/
@[expose]
def triangleShearInvQuad : (Fin 3 → ℂ) →L[ℂ] TrineComplexCoordinates :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ (0, -((y 0 + Complex.I * y 1) / 3), -((y 0 + Complex.I * y 1) / 3))
      map_add' := fun y y' ↦ by
        ext <;> simp <;> ring
      map_smul' := fun c y ↦ by
        ext <;> simp <;> ring }

@[simp]
theorem triangleShearConst_apply (u : TrineComplexCoordinates) :
    triangleShearConst u = ![(2 * u.1 - (u.2.1 + u.2.2)) / 4,
      -Complex.I * (2 * u.1 + (u.2.1 + u.2.2)) / 4, -Complex.I * (u.2.1 - u.2.2)] :=
  rfl

@[simp]
theorem triangleShearQuad_apply (u : TrineComplexCoordinates) :
    triangleShearQuad u = ![-(u.1 / 6), -Complex.I * u.1 / 6, 0] :=
  rfl

@[simp]
theorem triangleShearInvConst_apply (y : Fin 3 → ℂ) :
    triangleShearInvConst y = (y 0 + Complex.I * y 1,
      (2 * Complex.I * y 1 - 2 * y 0 + Complex.I * y 2) / 2,
      (2 * Complex.I * y 1 - 2 * y 0 - Complex.I * y 2) / 2) :=
  rfl

@[simp]
theorem triangleShearInvQuad_apply (y : Fin 3 → ℂ) :
    triangleShearInvQuad y =
      (0, -((y 0 + Complex.I * y 1) / 3), -((y 0 + Complex.I * y 1) / 3)) :=
  rfl

/-- The holomorphic shear `A + w² B` at the point `w` of the closed disc. -/
@[expose]
def triangleShear (w : ℂ) : TrineComplexCoordinates →L[ℂ] (Fin 3 → ℂ) :=
  triangleShearConst + (w ^ 2) • triangleShearQuad

/-- The inverse holomorphic shear `A' + w² B'`. -/
@[expose]
def triangleShearInv (w : ℂ) : (Fin 3 → ℂ) →L[ℂ] TrineComplexCoordinates :=
  triangleShearInvConst + (w ^ 2) • triangleShearInvQuad

theorem triangleShear_apply (w : ℂ) (u : TrineComplexCoordinates) :
    triangleShear w u = ![(2 * u.1 - (u.2.1 + u.2.2 + 2 / 3 * w ^ 2 * u.1)) / 4,
      -Complex.I * (2 * u.1 + (u.2.1 + u.2.2 + 2 / 3 * w ^ 2 * u.1)) / 4,
      -Complex.I * (u.2.1 - u.2.2)] := by
  funext i
  fin_cases i <;> simp [triangleShear] <;> ring

/-- The inverse shear is a left inverse at every point of the plane. -/
theorem triangleShearInv_comp_triangleShear (w : ℂ) :
    (triangleShearInv w).comp (triangleShear w) = ContinuousLinearMap.id ℂ _ := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have h := triangleShear_apply w u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h, triangleShearInv,
    add_apply, smul_apply, triangleShearInvConst_apply,
    triangleShearInvQuad_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero,
    add_zero]
  ext <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The inverse shear is a right inverse at every point of the plane. -/
theorem triangleShear_comp_triangleShearInv (w : ℂ) :
    (triangleShear w).comp (triangleShearInv w) = ContinuousLinearMap.id ℂ _ := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, triangleShear_apply]
  funext i
  fin_cases i <;>
    simp [triangleShearInv] <;> ring_nf <;> simp [Complex.I_sq]

/-- The holomorphic shear as a complex-linear isomorphism at each point. -/
@[expose]
def triangleShearEquiv (w : ℂ) : TrineComplexCoordinates ≃L[ℂ] (Fin 3 → ℂ) :=
  ContinuousLinearEquiv.equivOfInverse (triangleShear w) (triangleShearInv w)
    (fun u ↦ congrArg (fun L : TrineComplexCoordinates →L[ℂ] TrineComplexCoordinates ↦ L u)
      (triangleShearInv_comp_triangleShear w))
    (fun y ↦ congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) ↦ L y)
      (triangleShear_comp_triangleShearInv w))

@[simp]
theorem triangleShearEquiv_apply (w : ℂ) (u : TrineComplexCoordinates) :
    triangleShearEquiv w u = triangleShear w u :=
  rfl

/-- The split twists `(0, 0, 2)` of the minimal triangle disc. -/
def triangleTwists : Fin 3 → ℤ := ![0, 0, 2]

/-- The twists of the minimal triangle disc are all at least `-1`. -/
theorem neg_one_le_triangleTwists (i : Fin 3) : -1 ≤ triangleTwists i := by
  fin_cases i <;> decide

/-- The twists of the minimal triangle disc add up to its Maslov index two. -/
theorem sum_triangleTwists : ∑ i, triangleTwists i = 2 := by
  decide

/-- The tangent plane of the Lagrangian at the boundary point `z` of the minimal disc, in the
product chart at `(∞, 0, 0)`. -/
def triangleTangentPlanes (z : Circle) : Submodule ℝ TrineComplexCoordinates :=
  trineChartTangent (0, trineDiscScale * (z : ℂ), -(trineDiscScale * (z : ℂ)))

/-- The boundary loop of the minimal disc is the loop of these tangent planes. -/
theorem trineDiscMaslovLoop_eq_triangleTangentPlanes (t : I) :
    trineDiscMaslovLoop t = triangleTangentPlanes (Circle.expLoop t) :=
  trineDiscMaslovLoop_apply t

private theorem conj_circle (z : Circle) : conj (z : ℂ) = (z : ℂ)⁻¹ := by
  rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]

/-- The real equations of the initial tangent plane are two complex equations. -/
private theorem initial_iff_complex (w : TrineComplexCoordinates) :
    (w.2.1.re = -(4 / 3) * w.1.re ∧ w.2.2.re = -(4 / 3) * w.1.re ∧
        w.2.1.im + w.2.2.im = (4 / 3) * w.1.im) ↔
      (w.2.1 + w.2.2 + 2 / 3 * w.1 = -2 * conj w.1 ∧
        w.2.1 - w.2.2 = -conj (w.2.1 - w.2.2)) := by
  simp only [Complex.ext_iff]
  simp
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by ring⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, -⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The core computation: the shear at `z` carries the rotated initial plane onto the split
plane with twists `(0, 0, 2)`. -/
private theorem shear_rotation_mem_iff (z : Circle) (w : TrineComplexCoordinates) :
    triangleShear (z : ℂ) (trineBoundaryRotation z w) ∈ splitRotatingPlanes triangleTwists z ↔
      (w.2.1 + w.2.2 + 2 / 3 * w.1 = -2 * conj w.1 ∧
        w.2.1 - w.2.2 = -conj (w.2.1 - w.2.2)) := by
  set ζ : ℂ := (z : ℂ)
  have hζ : ζ ≠ 0 := Circle.coe_ne_zero z
  have hc : conj ζ = ζ⁻¹ := conj_circle z
  have hzz : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ
  set S := w.2.1 + w.2.2 + 2 / 3 * w.1
  set d := w.2.1 - w.2.2
  have hy : triangleShear ζ (trineBoundaryRotation z w) =
      ![(2 * ζ⁻¹ * w.1 - ζ * S) / 4, -Complex.I * (2 * ζ⁻¹ * w.1 + ζ * S) / 4,
        -Complex.I * ζ * d] := by
    rw [triangleShear_apply, trineBoundaryRotation_apply]
    funext i
    fin_cases i <;> simp [S, d] <;> field_simp <;> ring
  have hmem : ∀ y : Fin 3 → ℂ, y ∈ splitRotatingPlanes triangleTwists z ↔
      (y 0 = conj (y 0) ∧ y 1 = conj (y 1) ∧ y 2 = ζ ^ 2 * conj (y 2)) := by
    intro y
    simp only [splitRotatingPlanes, Submodule.mem_pi, Set.mem_univ, true_implies,
      DiscSobolev.mem_rotatingLine, Fin.forall_fin_succ]
    simp [triangleTwists, ζ]
  rw [hy, hmem]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, map_div₀, map_mul, map_neg, map_sub, map_add,
    Complex.conj_I, map_ofNat, hc, map_inv₀]
  have hcS : conj S = conj w.2.1 + conj w.2.2 + 2 / 3 * conj w.1 := by
    simp [S, map_ofNat]
  rw [hcS, inv_inv]
  simp only [neg_neg]
  have hcd : conj d = conj w.2.1 - conj w.2.2 := by simp [d]
  rw [hcd]
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨?_, ?_⟩
    · linear_combination (2 * ζ⁻¹) * (Complex.I * h₁ +
          ((2 * ζ⁻¹ * w.1 + ζ * S + 2 * ζ * conj w.1 +
            ζ⁻¹ * (conj w.2.1 + conj w.2.2 + 2 / 3 * conj w.1)) / 4) * Complex.I_sq - h₀) -
        (S + 2 * conj w.1) * hzz
    · have e : -Complex.I * ζ * d = -Complex.I * ζ * (-(conj w.2.1 - conj w.2.2)) := by
        linear_combination h₂ + (Complex.I * ζ * (conj w.2.1 - conj w.2.2)) * hzz
      have hne : -Complex.I * ζ ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hζ
      exact mul_left_cancel₀ hne e
  · rintro ⟨h₁, h₂⟩
    have h₁' : conj w.2.1 + conj w.2.2 + 2 / 3 * conj w.1 = -2 * w.1 := by
      have := congrArg conj h₁
      simpa [S, map_ofNat] using this
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-ζ / 4) * h₁ + (ζ⁻¹ / 4) * h₁'
    · linear_combination (-Complex.I * ζ / 4) * h₁ + (-Complex.I * ζ⁻¹ / 4) * h₁'
    · linear_combination (-Complex.I * ζ) * h₂ -
        (Complex.I * ζ * (conj w.2.1 - conj w.2.2)) * hzz

/-- Pointwise on the circle, the holomorphic shear identifies the tangent plane of the
Lagrangian along the minimal disc with the split plane of twists `(0, 0, 2)`. -/
theorem mem_triangleTangentPlanes_iff (z : Circle) (v : TrineComplexCoordinates) :
    v ∈ triangleTangentPlanes z ↔
      triangleShear (z : ℂ) v ∈ splitRotatingPlanes triangleTwists z := by
  let R := trineBoundaryRotation z
  have hL : triangleTangentPlanes z = (trineChartTangent trineInitialChartPoint).map
      (R.toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
    rw [triangleTangentPlanes, ← trineBoundaryRotation_disc]
    exact trineChartTangent_rotation z _
  have hmap : v ∈ triangleTangentPlanes z ↔
      R.symm v ∈ trineChartTangent trineInitialChartPoint := by
    rw [hL]
    constructor
    · rintro ⟨w, hw, hwv⟩
      have hw' : R.symm v = w := by
        rw [← hwv]
        exact R.symm_apply_apply w
      rw [hw']
      exact hw
    · intro h
      exact ⟨R.symm v, h, R.apply_symm_apply v⟩
  rw [hmap, mem_trineInitialChartTangent, initial_iff_complex, ← shear_rotation_mem_iff,
    R.apply_symm_apply]

/-- **The holomorphic shear.** At every boundary point of the minimal disc, the shear maps the
tangent plane of the Lagrangian exactly onto the split rotating plane of twists `(0, 0, 2)`. -/
theorem map_triangleTangentPlanes (z : Circle) :
    (triangleTangentPlanes z).map
        ((triangleShearEquiv z).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      splitRotatingPlanes triangleTwists z := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mem_triangleTangentPlanes_iff z v).1 hv
  · intro hy
    refine ⟨(triangleShearEquiv z).symm y, ?_, (triangleShearEquiv z).apply_symm_apply y⟩
    apply (mem_triangleTangentPlanes_iff z _).2
    rw [← triangleShearEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact hy

/-- The holomorphic shear carries the boundary Maslov loop of the minimal disc onto the split
rotating loop of twists `(0, 0, 2)`, pointwise on the circle. -/
theorem map_trineDiscMaslovLoop (t : I) :
    (trineDiscMaslovLoop t).map
        ((triangleShearEquiv (Circle.expLoop t)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      DiscSobolev.splitRotatingLoop triangleTwists t := by
  rw [trineDiscMaslovLoop_eq_triangleTangentPlanes, map_triangleTangentPlanes,
    DiscSobolev.splitRotatingLoop_apply]

/-- The two Maslov indices agree, as they must under a frame change homotopic to a constant. -/
theorem maslovIndex_splitRotatingLoop_triangleTwists :
    (DiscSobolev.splitRotatingLoop triangleTwists).maslovIndex =
      trineDiscMaslovLoop.maslovIndex := by
  rw [DiscSobolev.maslovIndex_splitRotatingLoop, sum_triangleTwists,
    maslovIndex_trineDiscMaslovLoop]

end JainFirst
