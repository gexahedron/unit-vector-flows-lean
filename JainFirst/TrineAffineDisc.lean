module

public import JainFirst.TrineTopologicalCore
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The trine disc in affine coordinates

The map with entries `∞`, `ζ / √3`, and `-ζ / √3` is holomorphic and takes the
unit circle into the trine. It meets the diagonal of the two finite factors
simply at the origin and avoids the other two diagonals.
-/

@[expose] public noncomputable section

open scoped Manifold ContDiff EuclideanSpace
open Metric WithLp

namespace JainFirst

/-- The complex-manifold model of the three sphere factors. -/
abbrev RiemannTrineProduct := OnePoint ℂ × OnePoint ℂ × OnePoint ℂ

local notation "Iℂ" => 𝓘(ℂ, ℂ)

/-- The scale of the two affine factors in the disc. -/
def trineDiscScale : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)⁻¹

/-- The affine factor of the trine disc has nonzero scale. -/
theorem trineDiscScale_ne_zero : trineDiscScale ≠ 0 := by
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne')

/-- The explicit disc with constant first factor, extended to the whole affine plane. -/
def trineDisc (z : ℂ) : RiemannTrineProduct :=
  (OnePoint.infty, ↑(trineDiscScale * z), ↑(-(trineDiscScale * z)))

/-- The model disc is holomorphic on the entire plane, including the unit disc. -/
theorem mdifferentiable_trineDisc :
    MDifferentiable Iℂ (ModelWithCorners.prod Iℂ (ModelWithCorners.prod Iℂ Iℂ)) trineDisc := by
  have h : MDifferentiable Iℂ Iℂ (fun z : ℂ => trineDiscScale * z) :=
    (differentiable_id.const_mul trineDiscScale).mdifferentiable
  have hc : MDifferentiable Iℂ Iℂ ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.contMDiff_coe.mdifferentiable (by simp)
  exact mdifferentiable_const.prodMk ((hc.comp h).prodMk (hc.comp h.neg))

/-- The disc expressed in the round-sphere coordinates of the trine regular level. -/
def roundTrineDisc (z : ℂ) : TrineProduct :=
  let p := trineDisc z
  (OnePoint.homeomorphSphere p.1, OnePoint.homeomorphSphere p.2.1,
    OnePoint.homeomorphSphere p.2.2)

/-- The scale has squared modulus one third. -/
theorem normSq_trineDiscScale : Complex.normSq trineDiscScale = 1 / 3 := by
  rw [trineDiscScale, Complex.normSq_inv, Complex.normSq_ofReal, ← pow_two,
    Real.sq_sqrt (by norm_num)]
  norm_num

private theorem sphereCoords_add_neg (w : ℂ) (hw : Complex.normSq w = 1 / 3) :
    OnePoint.sphereCoords (w : OnePoint ℂ) + OnePoint.sphereCoords ((-w : ℂ) : OnePoint ℂ) =
      ![0, 0, -1] := by
  rw [OnePoint.sphereCoords_coe, OnePoint.sphereCoords_coe, Complex.normSq_neg, hw]
  ext i
  fin_cases i <;> simp [Pi.add_apply]
  ring

/-- On the unit circle the explicit disc has boundary on the trine. -/
theorem trineDisc_boundary (z : ℂ) (hz : ‖z‖ = 1) :
    trineMomentCoordinates (roundTrineDisc z) = 0 := by
  apply (trineMomentCoordinates_eq_zero_iff _).2
  apply (trineMoment_eq_zero_iff _).2
  let w := trineDiscScale * z
  have hw : Complex.normSq w = 1 / 3 := by
    rw [show w = trineDiscScale * z from rfl, Complex.normSq_mul, normSq_trineDiscScale,
      ← Complex.sq_norm, hz, one_pow, mul_one]
  apply (WithLp.ofLp_injective (p := 2))
  change ofLp ((OnePoint.homeomorphSphere OnePoint.infty : Vec3) +
    ((OnePoint.homeomorphSphere (w : OnePoint ℂ) : Vec3) +
      (OnePoint.homeomorphSphere ((-w : ℂ) : OnePoint ℂ) : Vec3))) = ofLp (0 : Vec3)
  rw [ofLp_add, ofLp_add, ofLp_zero]
  simp only [OnePoint.coe_homeomorphSphere, ofLp_toLp, OnePoint.sphereCoords_infty,
    sphereCoords_add_neg w hw]
  ext i
  fin_cases i <;> norm_num

/-- The two finite factors meet their diagonal precisely at the origin. -/
theorem trineDisc_finite_eq_iff (z : ℂ) :
    (trineDisc z).2.1 = (trineDisc z).2.2 ↔ z = 0 := by
  change (↑(trineDiscScale * z) : OnePoint ℂ) = ↑(-(trineDiscScale * z)) ↔ z = 0
  rw [OnePoint.coe_injective.eq_iff, eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero,
    mul_eq_zero]
  simp [trineDiscScale_ne_zero]

/-- Both diagonals involving the first factor are disjoint from the disc. -/
theorem trineDisc_avoids_other_diagonals (z : ℂ) :
    (trineDisc z).1 ≠ (trineDisc z).2.1 ∧ (trineDisc z).1 ≠ (trineDisc z).2.2 := by
  simp [trineDisc, OnePoint.infty_ne_coe]

/-- The local defining function of the finite diagonal has nonzero derivative at the
intersection. This gives a simple zero in the affine chart. -/
theorem trineDisc_finite_diagonal_simple :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt
      (fun z : ℂ => OnePoint.affineChart (trineDisc z).2.1 -
        OnePoint.affineChart (trineDisc z).2.2) d 0 := by
  refine ⟨2 * trineDiscScale, mul_ne_zero (by norm_num) trineDiscScale_ne_zero, ?_⟩
  have h : (fun z : ℂ => OnePoint.affineChart (trineDisc z).2.1 -
      OnePoint.affineChart (trineDisc z).2.2) = fun z => (2 * trineDiscScale) * z := by
    funext z
    simp [trineDisc]
    ring
  rw [h]
  simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℂ)).const_mul (2 * trineDiscScale)

end JainFirst
