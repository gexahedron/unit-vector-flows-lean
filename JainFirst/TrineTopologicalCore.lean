module

public import JainFirst.TrineGeometry
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
import Mathlib.Algebra.BigOperators.Fin

/-! Native trine carriers and their zero-set formulas, separated from the
regular-level atlas and symplectic geometry. Definitions are unchanged. -/

@[expose] public noncomputable section

open Metric Module Matrix WithLp LieAlgebra.Orthogonal TauCeti
open scoped BigOperators EuclideanSpace

namespace JainFirst

/-- The three sphere factors in the local vertex problem. -/
abbrev TrineProduct := UnitSphere × UnitSphere × UnitSphere

/-- Sum of the three moment maps for rotations of the individual factors. -/
def trineMoment (p : TrineProduct) : Module.Dual ℝ (so (Fin 3) ℝ) :=
  soThreeDualEquiv ℝ (ofLp (p.1 : Vec3)) +
    (soThreeDualEquiv ℝ (ofLp (p.2.1 : Vec3)) + soThreeDualEquiv ℝ (ofLp (p.2.2 : Vec3)))

/-- The zero level is the trine constraint. -/
theorem trineMoment_eq_zero_iff (p : TrineProduct) :
    trineMoment p = 0 ↔ (p.1 : Vec3) + ((p.2.1 : Vec3) + (p.2.2 : Vec3)) = 0 := by
  rw [trineMoment, ← map_add, ← map_add, LinearEquiv.map_eq_zero_iff,
    ← ofLp_add, ← ofLp_add, ofLp_eq_zero]

/-- Identify the standard basis of three-space with the infinitesimal coordinate rotations. -/
def trineRotationBasis : Basis (Fin 3) ℝ (so (Fin 3) ℝ) :=
  (Pi.basisFun ℝ (Fin 3)).map (soThreeEquiv ℝ)

/-- Coordinates of the trine moment map in the basis of rotations. -/
def trineMomentCoordinates (p : TrineProduct) (i : Fin 3) : ℝ :=
  trineMoment p (trineRotationBasis i)

/-- Reading a functional in the rotation basis preserves its zero set. -/
theorem trineMomentCoordinates_eq_zero_iff (p : TrineProduct) :
    trineMomentCoordinates p = 0 ↔ trineMoment p = 0 := by
  constructor
  · intro hp
    apply trineRotationBasis.ext
    intro i
    change trineMomentCoordinates p i = 0
    exact congrFun hp i
  · intro hp
    funext i
    simp [trineMomentCoordinates, hp]

/-- The regular level is the ordered-trine space, read in product coordinates. -/
theorem trineMomentCoordinates_eq_zero_iff_mem_trine (p : TrineProduct) :
    trineMomentCoordinates p = 0 ↔ ![p.1, p.2.1, p.2.2] ∈ trine := by
  rw [trineMomentCoordinates_eq_zero_iff, trineMoment_eq_zero_iff]
  change _ ↔ (∑ i : Fin 3, (![p.1, p.2.1, p.2.2] i : Vec3)) = 0
  simp [Fin.sum_univ_three, add_assoc]

/-- The regular level defining the trine manifold. -/
abbrev TrineLevel := {p : TrineProduct // trineMomentCoordinates p = 0}


end JainFirst
