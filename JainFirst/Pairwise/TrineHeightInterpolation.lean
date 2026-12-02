module

public import JainFirst.Pairwise.TrineAmbientCoordinates
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# The linear endpoint problem between balanced and height Hessians

In the established trine coordinates `(q,p,a,b,c,d)`, the two boundary
planes are `p=b=d=0` and `p=a=c=0`.  At a critical point the interpolation
between the balanced and first-sphere height Hamiltonians has quadratic part

`κ / 2 * (q² + (1-θ) p² + θ (p+a+c)²)`.

This file computes its Hamiltonian field and its actual flow.  The determinant
of the lower-to-upper endpoint map is `sin κ`, independently of `θ`.
Consequently this entire family is nondegenerate when `0 < |κ| < π`.

The statements concern this concrete quadratic problem.  They do not assert
the attachment of the quadratic Hessian to a native strip derivative, a
uniform weighted spectral gap, or invariance of a Fredholm index under
varying nondegenerate asymptotic operators.
-/

noncomputable section

open Set
open scoped Matrix

namespace JainFirst.Pairwise.TrineHeightInterpolation

open TrineAmbient

set_option backward.isDefEq.respectTransparency false

/-- The quadratic part of the interpolated Hamiltonian. -/
def quadratic (κ θ : ℝ) (z : Space) : ℝ :=
  κ / 2 * (z.1.1 ^ 2 + (1 - θ) * z.1.2 ^ 2 +
    θ * (z.1.2 + z.2.1.1 + z.2.2.1) ^ 2)

/-- Its differential, expressed as a continuous linear functional. -/
def quadraticDerivative (κ θ : ℝ) (z : Space) : Space →L[ℝ] ℝ :=
  (κ * z.1.1) • qL + (κ * (z.1.2 + θ * (z.2.1.1 + z.2.2.1))) • pL +
    (κ * θ * (z.1.2 + z.2.1.1 + z.2.2.1)) • (aL + cL)

/-- Differentiating the quadratic gives the displayed covector. -/
theorem hasFDerivAt_quadratic (κ θ : ℝ) (z : Space) :
    HasFDerivAt (quadratic κ θ) (quadraticDerivative κ θ z) z := by
  have hq := qL.hasFDerivAt (x := z)
  have hp := pL.hasFDerivAt (x := z)
  have hn := (hp.add (aL.hasFDerivAt (x := z))).add (cL.hasFDerivAt (x := z))
  unfold quadratic
  convert (((hq.pow 2).add ((hp.pow 2).const_mul (1 - θ))).add
    ((hn.pow 2).const_mul θ)).const_mul (κ / 2) using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    simp [quadraticDerivative, qL, pL, aL, cL]
    ring

/-- The Hamiltonian field in the convention `ι_X ω = -dH`. -/
def linearField (κ θ : ℝ) (z : Space) : Space :=
  ((-κ * (z.1.2 + θ * (z.2.1.1 + z.2.2.1)), κ * z.1.1),
    ((0, κ * θ * (z.1.2 + z.2.1.1 + z.2.2.1)),
      (0, κ * θ * (z.1.2 + z.2.1.1 + z.2.2.1))))

/-- The displayed field has the required contraction with the actual standard
area pairing used by the trine chart. -/
theorem area_linearField (κ θ : ℝ) (z v : Space) :
    area (linearField κ θ z) v = -(quadraticDerivative κ θ z) v := by
  simp [area, linearField, quadraticDerivative, qL, pL, aL, cL]
  ring

/-- The actual closed form solution of the six-dimensional linear system. -/
def linearFlow (κ θ t : ℝ) (z : Space) : Space :=
  let n := z.2.1.1 + z.2.2.1
  let q := z.1.1 * Real.cos (κ * t) - (z.1.2 + θ * n) * Real.sin (κ * t)
  let p := z.1.1 * Real.sin (κ * t) + (z.1.2 + θ * n) * Real.cos (κ * t) - θ * n
  let shift := θ * (z.1.1 - q) + κ * θ * (1 - θ) * n * t
  ((q, p), ((z.2.1.1, z.2.1.2 + shift), (z.2.2.1, z.2.2.2 + shift)))

@[simp] theorem linearFlow_zero (κ θ : ℝ) (z : Space) :
    linearFlow κ θ 0 z = z := by
  simp [linearFlow]

/-- The explicit formula solves the Hamiltonian differential equation at every
time, with no restriction on the interpolation parameter. -/
theorem hasDerivAt_linearFlow (κ θ : ℝ) (z : Space) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ linearFlow κ θ s z)
      (linearField κ θ (linearFlow κ θ t z)) t := by
  have hc := ((hasDerivAt_id t).const_mul κ).cos
  have hs := ((hasDerivAt_id t).const_mul κ).sin
  have hq := (hc.const_mul z.1.1).sub
    (hs.const_mul (z.1.2 + θ * (z.2.1.1 + z.2.2.1)))
  have hp := ((hs.const_mul z.1.1).add
    (hc.const_mul (z.1.2 + θ * (z.2.1.1 + z.2.2.1)))).sub_const
      (θ * (z.2.1.1 + z.2.2.1))
  have hb := (((hq.const_sub z.1.1).const_mul θ).add
    ((hasDerivAt_id t).const_mul
      (κ * θ * (1 - θ) * (z.2.1.1 + z.2.2.1)))).const_add z.2.1.2
  have hd := (((hq.const_sub z.1.1).const_mul θ).add
    ((hasDerivAt_id t).const_mul
      (κ * θ * (1 - θ) * (z.2.1.1 + z.2.2.1)))).const_add z.2.2.2
  convert (hq.prodMk hp).prodMk
    (((hasDerivAt_const t z.2.1.1).prodMk hb).prodMk
      ((hasDerivAt_const t z.2.2.1).prodMk hd)) using 1 <;>
    ext <;> dsimp [linearFlow, linearField] <;> ring

/-- The tangent lower boundary plane, in the coordinates already used by the
native trine chart. -/
def Lower (z : Space) : Prop := z.1.2 = 0 ∧ z.2.1.2 = 0 ∧ z.2.2.2 = 0

/-- The tangent upper equatorial boundary plane. -/
def Upper (z : Space) : Prop := z.1.2 = 0 ∧ z.2.1.1 = 0 ∧ z.2.2.1 = 0

/-- The lower plane parameterization, ordered by `(q,a,c)`. -/
def lowerVector (v : Fin 3 → ℝ) : Space :=
  ((v 0, 0), ((v 1, 0), (v 2, 0)))

/-- The three coordinates which must vanish at the upper boundary. -/
def upperProjection (z : Space) : Fin 3 → ℝ := ![z.1.2, z.2.1.1, z.2.2.1]

/-- The exact endpoint matrix: only its first row depends on the homotopy. -/
def endpointMatrix (κ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sin κ, θ * (Real.cos κ - 1), θ * (Real.cos κ - 1);
    0, 1, 0;
    0, 0, 1]

/-- The endpoint matrix is derived from the verified flow and the two boundary
planes, rather than supplied as a nondegeneracy assumption. -/
theorem endpointMatrix_mulVec (κ θ : ℝ) (v : Fin 3 → ℝ) :
    endpointMatrix κ θ *ᵥ v = upperProjection (linearFlow κ θ 1 (lowerVector v)) := by
  ext i
  fin_cases i <;> simp [endpointMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, upperProjection, lowerVector, linearFlow]
  ring

/-- In particular, the determinant does not depend on the interpolation
parameter, even outside the interval `[0,1]`. -/
theorem det_endpointMatrix (κ θ : ℝ) : (endpointMatrix κ θ).det = Real.sin κ := by
  simp [endpointMatrix, Matrix.det_fin_three]

/-- The only vector in the lower plane whose time-one image belongs to the
upper plane is zero, whenever the displayed sine is nonzero. -/
theorem lower_upper_eq_zero {κ θ : ℝ} (hκ : Real.sin κ ≠ 0) {z : Space}
    (hLower : Lower z) (hUpper : Upper (linearFlow κ θ 1 z)) : z = 0 := by
  rcases z with ⟨⟨q, p⟩, ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩
  rcases hLower with ⟨hp, hb, hd⟩
  rcases hUpper with ⟨hq, ha, hc⟩
  dsimp at hp hb hd
  dsimp [linearFlow] at ha hc
  subst p; subst b; subst d; subst a; subst c
  simp [linearFlow] at hq
  have hq0 : q = 0 := hq.resolve_right hκ
  simp [hq0]

/-- This criterion is sharp: a multiple of the `q` coordinate gives a
nonzero solution exactly when the sine vanishes. -/
theorem lower_upper_nondegenerate_iff (κ θ : ℝ) :
    (∀ z : Space, Lower z → Upper (linearFlow κ θ 1 z) → z = 0) ↔
      Real.sin κ ≠ 0 := by
  constructor
  · intro h hκ
    have hz := h ((1, 0), ((0, 0), (0, 0))) (by simp [Lower])
      (by simp [Upper, linearFlow, hκ])
    have := congrArg (fun z : Space ↦ z.1.1) hz
    norm_num at this
  · exact fun hκ z hLower hUpper ↦ lower_upper_eq_zero hκ hLower hUpper

/-- Both critical signs occurring for a height of size `ε` are nondegenerate
throughout the interpolation. -/
theorem small_positive_nondegenerate {ε : ℝ} (hε : 0 < ε) (hεπ : ε < Real.pi)
    (θ : ℝ) :
    (∀ z : Space, Lower z → Upper (linearFlow ε θ 1 z) → z = 0) ∧
    (∀ z : Space, Lower z → Upper (linearFlow (-ε) θ 1 z) → z = 0) := by
  have hs : Real.sin ε ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hε hεπ)
  constructor
  · exact (lower_upper_nondegenerate_iff ε θ).2 hs
  · apply (lower_upper_nondegenerate_iff (-ε) θ).2
    simpa only [Real.sin_neg, neg_ne_zero] using hs

end JainFirst.Pairwise.TrineHeightInterpolation
